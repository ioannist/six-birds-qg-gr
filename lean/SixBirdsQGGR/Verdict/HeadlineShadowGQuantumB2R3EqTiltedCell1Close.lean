import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedFinitePartition

/-!
# Unconditional Whole-Cell Closure of `C1_REGIME3_GENERIC` for `V2.V.ROWS.Q.3.EQ_TILTED`

Imports ONLY frozen `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedFinitePartition`
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Discharges 100% of `EqTiltedCell_C1_REGIME3_GENERIC` (`1 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧
¬ ClockP11 ctx ∧ ¬ ClockP01 ctx`) with ZERO unpaid callbacks:
- **Micro-Case M1 (`edgeCount = 2`, split-order `e ⊆ ord 0`, `f ⊆ ord 1`, collinear clocks):**
  Closed unconditionally to `False` via pure 2×2 commutant capture on `D*g`, `Dᴴ*g`, `D*g*Dᴴ`,
  `Dᴴ*g*D` applied to `Xd` and the Universal `P_- ∘ sliceB` Kernel Lemma.
- **Micro-Case M2 (`edgeCount = 1`, unique cross-order edge `(u, v)`):**
  Closed unconditionally to `hSymAll` (and hence full-cone native PPT → `¬ thresholdCompatible`)
  via arbitrary-`|B|` reduction to `g * siteSupport {u, v} * gᴴ = siteSupport {u, v}`, `Y_M`-eigenbasis
  structural classification on `hAnn(g, Xanti)` + `hAnn(gᴴ, Xanti)`, and the 6-line
  `dim_ℝ K(U_B) ≤ 1` Kernel Theorem on `g*D` and `g*Dᴴ`.
- **Whole-Cell Return & Partition Shrink:**
  Exports `SixBirdsQGGR.Verdict.eq_tilted_cell1_close` (exact `hC1` signature of frozen
  `SixBirdsQGGR.Verdict.eq_tilted_4cell_partition`) and `SixBirdsQGGR.Verdict.eq_tilted_3cells_remaining`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  word_moves_whole_supports siteSupport diagonal_projector_is_support
  siteBlock liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective
  three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices busProj pairProj onSite phasePair_of_card_two
  rayOuter tilted_same_site_moves_two_edges
  PairRayTransport PairRayTransport.v0 PairRayTransport.v1 PairRayTransport.w0 PairRayTransport.w1
  PairRayTransport.U0 PairRayTransport.U1 PairRayTransport.u0 PairRayTransport.u1
  PairRayTransport.nv0 PairRayTransport.nv1 PairRayTransport.nw0 PairRayTransport.nw1
  PairRayTransport.v0supp PairRayTransport.w0supp PairRayTransport.w1supp
  PairRayTransport.in0 PairRayTransport.in1 PairRayTransport.gate0 PairRayTransport.gate1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private eq_tilted_subset_comm_gives_strictB2L_proj eq_tilted_zeroOffPhase_edge2_bare_of_no_split
  kronecker_sub ptr_smul pauliZ_orth_sliceA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path

private lemma pauliZ_sq : pauliZ * pauliZ = (1 : QMat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_trace : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

private lemma qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Shared 2×2 Qubit Algebra, `sliceB` Primitives & Universal Kernel Lemmas -/

section Section1Primitives

/-- Bob-side linear slice `OA ↦ Tr_A((OA ⊗ I_B) ω)` = `sliceA_r3 ctx.swap.ω.matrix OA`. -/
private def sliceB (ctx : QuantumContext B) (OA : QMat) : QMat :=
  sliceA_r3 ctx.swap.ω.matrix OA

private lemma sliceB_add (ctx : QuantumContext B) (A C : QMat) :
    sliceB ctx (A + C) = sliceB ctx A + sliceB ctx C := by
  ext b1 b2; simp [sliceB, sliceA_r3, mul_add, Finset.sum_add_distrib]

private lemma sliceB_sub (ctx : QuantumContext B) (A C : QMat) :
    sliceB ctx (A - C) = sliceB ctx A - sliceB ctx C := by
  ext b1 b2; simp [sliceB, sliceA_r3, mul_sub, Finset.sum_sub_distrib]

private lemma sliceB_smul (ctx : QuantumContext B) (c : ℂ) (A : QMat) :
    sliceB ctx (c • A) = c • sliceB ctx A := by
  ext b1 b2
  simp only [sliceB, sliceA_r3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring

private lemma sliceB_conjTranspose (ctx : QuantumContext B) (A : QMat) :
    (sliceB ctx A)ᴴ = sliceB ctx Aᴴ := by
  have hωH : ctx.swap.ω.matrixᴴ = ctx.swap.ω.matrix := ctx.swap.ω.positive.isHermitian.eq
  ext b1 b2
  simp only [sliceB, sliceA_r3, Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  have hEntry : star (ctx.swap.ω.matrix (b2, a2) (b1, a1)) = ctx.swap.ω.matrix (b1, a1) (b2, a2) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hωH (b1, a1)) (b2, a2)
  rw [hEntry, mul_comm]

private lemma trace_mul_sliceB (ctx : QuantumContext B) (OA OB : QMat) :
    (OB * sliceB ctx OA).trace = (OA * sliceA_r3 ctx.ω.matrix OB).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceB, sliceA_r3,
    QuantumContext.swap, Density.reindex, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Fin.sum_univ_two]
  ring

private lemma sliceB_eq_zero_iff (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (A : QMat) : sliceB ctx A = 0 ↔ ∃ c : ℂ, A = c • pauliZ := by
  constructor
  · intro h0
    apply eq_tilted_annihilator_mem_span_pauliZ ctx h A
    rintro S ⟨OB, rfl⟩
    change (A * sliceA_r3 ctx.ω.matrix OB).trace = 0
    rw [← trace_mul_sliceB ctx A OB, h0, Matrix.mul_zero, Matrix.trace_zero]
  · rintro ⟨c, rfl⟩
    ext b1 b2
    have hTr : (Matrix.single b2 b1 (1 : ℂ) * sliceB ctx (c • pauliZ)).trace = 0 := by
      rw [trace_mul_sliceB, Matrix.smul_mul, Matrix.trace_smul, pauliZ_orth_sliceA ctx h, smul_zero]
    rw [Matrix.trace_mul_comm] at hTr
    simpa [Matrix.trace_mul_single] using hTr

private lemma sliceB_mem_sliceSubspaceB (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (A : QMat) :
    sliceB ctx A 0 0 + (h.lamB : ℂ) * sliceB ctx A 1 1 = 0 :=
  (h.sliceB (sliceB ctx A)).mp ⟨A, rfl⟩

private lemma sliceB_one_herm (ctx : QuantumContext B) :
    (sliceB ctx (1 : QMat))ᴴ = sliceB ctx (1 : QMat) := by
  rw [sliceB_conjTranspose, Matrix.conjTranspose_one]

private lemma sliceB_one_trace (ctx : QuantumContext B) :
    (sliceB ctx (1 : QMat)).trace = 1 := by
  have h1 : ((1 : QMat) * sliceB ctx (1 : QMat)).trace =
      ((1 : QMat) * sliceA_r3 ctx.ω.matrix (1 : QMat)).trace := trace_mul_sliceB ctx 1 1
  simp only [Matrix.one_mul] at h1
  rw [h1]
  have hT : (sliceA_r3 ctx.ω.matrix (1 : QMat)).trace = ctx.ω.matrix.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, sliceA_r3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Matrix.one_apply_ne hb']
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  rw [hT, ctx.ω.trace_one]

private lemma sliceB_one_ne_scalar (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (c : ℂ) :
    sliceB ctx (1 : QMat) ≠ c • (1 : QMat) := by
  intro hEq
  have hL := sliceB_mem_sliceSubspaceB ctx h (1 : QMat)
  have hTr := sliceB_one_trace ctx
  rw [hEq] at hL hTr
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hL hTr
  have hc : c ≠ 0 := by intro h0; rw [h0] at hTr; norm_num at hTr
  have h1lam : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + h.lamB := by linarith [h.hloB]
    exact_mod_cast ne_of_gt hpos
  have hProd : c * ((1 : ℂ) + (h.lamB : ℂ)) = 0 := by linear_combination hL
  exact mul_ne_zero hc h1lam hProd

/-- Frobenius zero lemma for `2×2` matrices: `Tr(Mᴴ * M) = 0 → M = 0`. -/
private lemma qmat_eq_zero_of_trace_conjTranspose_mul_self (M : QMat)
    (h0 : (Mᴴ * M).trace = 0) : M = 0 := by
  have hSum : (∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (M j i) : ℂ)) = 0 := by
    have hExp : (Mᴴ * M).trace = ∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (M j i) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    exact hExp.symm.trans h0
  have hRe : (∑ i : Qubit, ∑ j : Qubit, Complex.normSq (M j i)) = 0 := by
    have := congrArg Complex.re hSum
    simpa [Complex.ofReal_re] using this
  ext a b
  have hRow : (∑ j : Qubit, Complex.normSq (M j b)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).mp hRe b (Finset.mem_univ b)
  have hEnt : Complex.normSq (M a b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hRow a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp hEnt

/-- Unitary midpoint-commutant capture: `U H Uᴴ + Uᴴ H U = 2 • H` forces `Commute U H`! -/
private lemma unitary_commute_of_conj_add_eq_two (U H : QMat)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hH : Hᴴ = H)
    (hMid : U * H * Uᴴ + Uᴴ * H * U = (2 : ℂ) • H) :
    Commute U H := by
  have hTr0 : ((U * H - H * U)ᴴ * (U * H - H * U)).trace = 0 := by
    have hAdj : (U * H - H * U)ᴴ = H * Uᴴ - Uᴴ * H := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH]
    rw [hAdj]
    have hExp : (H * Uᴴ - Uᴴ * H) * (U * H - H * U) =
        H * H - H * (Uᴴ * H * U) - (Uᴴ * H * U) * H + Uᴴ * H * H * U := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U H, hUL, Matrix.one_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hExp]
    have hT1 : (Uᴴ * H * H * U).trace = (H * H).trace := by
      calc (Uᴴ * H * H * U).trace = (U * (Uᴴ * H * H)).trace := by
            rw [Matrix.trace_mul_comm]
        _ = ((U * Uᴴ) * H * H).trace := by simp only [Matrix.mul_assoc]
        _ = (H * H).trace := by rw [hUR, Matrix.one_mul]
    have hT2 : ((Uᴴ * H * U) * H).trace = (H * (Uᴴ * H * U)).trace := Matrix.trace_mul_comm _ _
    have hT3 : (H * (U * H * Uᴴ)).trace = (H * (Uᴴ * H * U)).trace := by
      calc (H * (U * H * Uᴴ)).trace
          = ((H * U * H) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (H * U * H)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * H * U) * H).trace := by simp only [Matrix.mul_assoc]
        _ = (H * (Uᴴ * H * U)).trace := hT2
    have hTM : (H * (U * H * Uᴴ + Uᴴ * H * U)).trace = (2 : ℂ) * (H * H).trace := by
      rw [hMid, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_add, Matrix.trace_add, hT3] at hTM
    simp only [Matrix.trace_add, Matrix.trace_sub, hT1, hT2]
    linear_combination -hTM
  exact sub_eq_zero.mp (qmat_eq_zero_of_trace_conjTranspose_mul_self _ hTr0)

/-- Any traceless `2×2` Hermitian matrix `K` satisfies `K * K = ((K * K).trace / 2) • 1`. -/
private lemma qmat_traceless_herm_sq (K : QMat) (hH : Kᴴ = K) (hTr : K.trace = 0) :
    K * K = ((K * K).trace / 2) • (1 : QMat) := by
  have h11 : K 1 1 = -K 0 0 := by
    have : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr
    linear_combination this
  have h10 : K 1 0 = star (K 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, h11, h10] <;> ring

/-- For any non-scalar `2×2` Hermitian matrix `H`, constructs the canonical traceless Hermitian
involution `ZB` (`ZBᴴ = ZB`, `ZB * ZB = 1`, `ZB.trace = 0`, `Commute ZB H`) such that
`Commute M H ↔ Commute M ZB` and `Commute M H ↔ ∃ α β : ℂ, M = α • 1 + β • H`. -/
private lemma qmat_nonscalar_herm_involution (H : QMat) (hH : Hᴴ = H)
    (hNonSc : ∀ c : ℂ, H ≠ c • (1 : QMat)) :
    ∃ ZB : QMat,
      ZBᴴ = ZB ∧ ZB * ZB = 1 ∧ ZB.trace = 0 ∧ Commute ZB H ∧
      (∀ M : QMat, Commute M H ↔ Commute M ZB) ∧
      (∀ M : QMat, Commute M H ↔ ∃ α β : ℂ, M = α • (1 : QMat) + β • H) := by
  let K : QMat := H - (H.trace / 2) • (1 : QMat)
  have hTrReal : star H.trace = H.trace := by
    have h00 : star (H 0 0) = H 0 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 0
    have h11 : star (H 1 1) = H 1 1 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 1) 1
    simp [Matrix.trace, Fin.sum_univ_two, h00, h11]
  have hKH : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hH, star_div₀, hTrReal, star_ofNat]
  have hKtr : K.trace = 0 := by
    simp only [K, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  have hKne : K ≠ 0 := fun h0 => hNonSc (H.trace / 2) (sub_eq_zero.mp h0)
  have hKK_pos : (0 : ℝ) < ((K * K).trace / 2).re := by
    have hTrEq : (K * K).trace = ∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (K j i) : ℂ) := by
      have : K * K = Kᴴ * K := by rw [hKH]
      rw [this]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have hNonneg : (0 : ℝ) ≤ ((K * K).trace).re := by
      rw [hTrEq]; simp only [Complex.re_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hNe : (K * K).trace ≠ 0 := by
      intro h0
      have : (Kᴴ * K).trace = 0 := by rwa [hKH]
      exact hKne (qmat_eq_zero_of_trace_conjTranspose_mul_self K this)
    have hIm0 : ((K * K).trace).im = 0 := by
      rw [hTrEq]; simp
    have hReNe : ((K * K).trace).re ≠ 0 := by
      intro hr; apply hNe; exact Complex.ext hr hIm0
    have hPos : (0 : ℝ) < ((K * K).trace).re := lt_of_le_of_ne hNonneg hReNe.symm
    have : ((K * K).trace / 2).re = ((K * K).trace).re / 2 := by
      simp [Complex.div_ofNat_re]
    rw [this]; linarith
  let r : ℝ := Real.sqrt (((K * K).trace / 2).re)
  have hrPos : 0 < r := Real.sqrt_pos.mpr hKK_pos
  have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
  have hrSq : ((r : ℂ) ^ 2) = (K * K).trace / 2 := by
    have hIm0 : ((K * K).trace / 2).im = 0 := by
      have hTrEq : (K * K).trace = ∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (K j i) : ℂ) := by
        have : K * K = Kᴴ * K := by rw [hKH]
        rw [this]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      rw [hTrEq]; simp [Complex.div_ofNat_im]
    apply Complex.ext
    · norm_cast; exact Real.sq_sqrt (le_of_lt hKK_pos)
    · simp [sq, hIm0]
  let ZB : QMat := ((r : ℂ)⁻¹) • K
  have hHK : H = (H.trace / 2) • (1 : QMat) + (r : ℂ) • ZB := by
    simp only [ZB, smul_smul, mul_inv_cancel₀ hrNe, one_smul, K, add_sub_cancel]
  have hZBH : ZBᴴ = ZB := by
    simp only [ZB, Matrix.conjTranspose_smul, hKH, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hZBSq : ZB * ZB = 1 := by
    dsimp only [ZB]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, qmat_traceless_herm_sq K hKH hKtr,
      smul_smul, ← hrSq]
    have h1 : (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = 1 := by field_simp [hrNe]
    rw [h1, one_smul]
  have hZBtr : ZB.trace = 0 := by
    simp only [ZB, Matrix.trace_smul, hKtr, smul_zero]
  have hCommEquiv (M : QMat) : Commute M H ↔ Commute M ZB := by
    constructor <;> intro hC
    · show M * ZB = ZB * M
      have h1 := hC.eq; rw [hHK] at h1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul] at h1
      have h2 : (r : ℂ) • (M * ZB) = (r : ℂ) • (ZB * M) := by
        ext i j; have := congrFun (congrFun h1 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
        linear_combination this
      exact smul_right_injective _ hrNe h2
    · show M * H = H * M
      rw [hHK]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hC.eq]
  have hZBCommH : Commute ZB H := (hCommEquiv ZB).mpr (Commute.refl ZB)
  have hSpan (M : QMat) : Commute M H ↔ ∃ α β : ℂ, M = α • (1 : QMat) + β • H := by
    constructor
    · intro hCM
      have hCZ : Commute ZB M := ((hCommEquiv M).mp hCM).symm
      have hZ11 : ZB 1 1 = -ZB 0 0 := by
        have : ZB 0 0 + ZB 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hZBtr
        linear_combination this
      have h00 : ZB 0 1 * M 1 0 = M 0 1 * ZB 1 0 := by
        have := congrFun (congrFun hCZ.eq 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
      have h01 : ZB 0 0 * M 0 1 + ZB 0 1 * M 1 1 = M 0 0 * ZB 0 1 + M 0 1 * ZB 1 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCZ.eq 0) 1
      have h10 : ZB 1 0 * M 0 0 + ZB 1 1 * M 1 0 = M 1 0 * ZB 0 0 + M 1 1 * ZB 1 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCZ.eq 1) 0
      have hLinZ : ∃ a b : ℂ, M = a • (1 : QMat) + b • ZB := by
        by_cases hZ01 : ZB 0 1 ≠ 0
        · refine ⟨M 0 0 - (M 0 1 / ZB 0 1) * ZB 0 0, M 0 1 / ZB 0 1, ?_⟩
          ext x y; fin_cases x <;> fin_cases y <;>
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
          · ring
          · field_simp [hZ01]
          · field_simp [hZ01]; linear_combination h00
          · rw [hZ11] at h01 ⊢; field_simp [hZ01]; linear_combination h01
        · push_neg at hZ01
          have hZ10 : ZB 1 0 = 0 := by
            have := congrFun (congrFun hZBH 1) 0
            simp only [Matrix.conjTranspose_apply, hZ01, star_zero] at this; exact this.symm
          have hZ00 : ZB 0 0 ≠ 0 := by
            intro h0
            have h1 := congrFun (congrFun hZBSq 0) 0
            simp [Matrix.mul_apply, Fin.sum_univ_two, h0, hZ01, hZ10] at h1
          have hM01 : M 0 1 = 0 := by
            rw [hZ01, hZ11] at h01
            exact (mul_eq_zero.mp (by linear_combination h01 : (2 * ZB 0 0) * M 0 1 = 0)).resolve_left
              (mul_ne_zero (by norm_num) hZ00)
          have hM10 : M 1 0 = 0 := by
            rw [hZ10, hZ11] at h10
            exact (mul_eq_zero.mp (by linear_combination -h10 : (2 * ZB 0 0) * M 1 0 = 0)).resolve_left
              (mul_ne_zero (by norm_num) hZ00)
          refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * ZB 0 0), ?_⟩
          ext x y; fin_cases x <;> fin_cases y <;>
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero,
              hZ01, hZ10, hM01, hM10, hZ11, add_zero]
          · field_simp [hZ00]; ring
          · field_simp [hZ00]; ring
      obtain ⟨a, b, hM⟩ := hLinZ
      refine ⟨a - b * (H.trace / 2) / (r : ℂ), b / (r : ℂ), ?_⟩
      rw [hM]
      have hSub : H = (H.trace / 2) • (1 : QMat) + (r : ℂ) • ZB := hHK
      ext x y
      have hEntry := congrFun (congrFun hSub x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEntry ⊢
      rw [hEntry]; field_simp [hrNe]; ring
    · rintro ⟨α, β, rfl⟩
      show (α • (1 : QMat) + β • H) * H = H * (α • (1 : QMat) + β • H)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
  exact ⟨ZB, hZBH, hZBSq, hZBtr, hZBCommH, hCommEquiv, hSpan⟩

/-- **UNIVERSAL `P_- ∘ sliceB` KERNEL LEMMA (ZERO `ω`-DEPENDENCE!):**
Whenever `sliceB ctx A` commutes with `ρ_B := sliceB ctx 1`, `A` MUST be diagonal (`A 0 1 = 0 ∧ A 1 0 = 0`),
i.e., `A ∈ span{1, pauliZ}`! -/
private lemma sliceB_commute_rhoB_imp_diag (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (A : QMat)
    (hComm : Commute (sliceB ctx A) (sliceB ctx (1 : QMat))) :
    A 0 1 = 0 ∧ A 1 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, hSpan⟩ :=
    qmat_nonscalar_herm_involution (sliceB ctx 1) (sliceB_one_herm ctx) (sliceB_one_ne_scalar ctx h)
  obtain ⟨α, β, hEq⟩ := (hSpan (sliceB ctx A)).mp hComm
  have hLA := sliceB_mem_sliceSubspaceB ctx h A
  have hL1 := sliceB_mem_sliceSubspaceB ctx h (1 : QMat)
  have h1lam : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + h.lamB := by linarith [h.hloB]
    exact_mod_cast ne_of_gt hpos
  have hα0 : α = 0 := by
    have h00 := congrFun (congrFun hEq 0) 0
    have h11 := congrFun (congrFun hEq 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    have hProd : α * ((1 : ℂ) + (h.lamB : ℂ)) = 0 := by
      linear_combination hLA - β * hL1 - h00 - (h.lamB : ℂ) * h11
    exact (mul_eq_zero.mp hProd).resolve_right h1lam
  have hZero : sliceB ctx (A - β • (1 : QMat)) = 0 := by
    rw [sliceB_sub, sliceB_smul, hEq, hα0, zero_smul, zero_add, sub_self]
  obtain ⟨γ, hγ⟩ := (sliceB_eq_zero_iff ctx h _).mp hZero
  have hA : A = β • (1 : QMat) + γ • pauliZ := eq_add_of_sub_eq' hγ
  rw [hA]; simp [pauliZ]

/-- If `U` is unitary and commutes with a traceless Hermitian involution `ZB`, and `U` is NOT
a scalar multiple of `1`, then for any `S`, `Uᴴ * S * U = S → Commute S ZB`, and
`Uᴴ * S * U = -S → S ≠ 0 → ∃ μ : ℂ, U = μ • ZB`! -/
private lemma unitary_commute_involution_conj_dich (U ZB : QMat)
    (hUL : Uᴴ * U = 1) (hZBH : ZBᴴ = ZB) (hZBSq : ZB * ZB = 1) (hZBtr : ZB.trace = 0)
    (hComm : Commute U ZB) (hNotSc : ∀ c : ℂ, U ≠ c • (1 : QMat)) :
    (∀ S : QMat, Uᴴ * S * U = S → Commute S ZB) ∧
    (∀ S : QMat, S ≠ 0 → Uᴴ * S * U = -S → ∀ Y : QMat, U * Y * Uᴴ = ZB * Y * ZB ∧ Uᴴ * Y * U = ZB * Y * ZB) := by
  have hNonScZ : ∀ c : ℂ, ZB ≠ c • (1 : QMat) := by
    intro c hEq
    have hTr := hZBtr; rw [hEq] at hTr
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hTr
    have hc : c = 0 := by linear_combination hTr / 2
    rw [hc, zero_smul] at hEq
    have h1 := congrFun (congrFun hZBSq 0) 0
    simp [hEq] at h1
  obtain ⟨_, _, _, _, _, _, hSpan⟩ := qmat_nonscalar_herm_involution ZB hZBH hNonScZ
  obtain ⟨α, β, hU⟩ := (hSpan U).mp hComm
  have hβne : β ≠ 0 := fun h0 => hNotSc α (by simpa [h0] using hU)
  constructor
  · intro S hFix
    have hCS : Commute U S := by
      show U * S = S * U
      calc U * S = U * (Uᴴ * S * U) := by rw [hFix]
        _ = (U * Uᴴ) * S * U := by simp only [Matrix.mul_assoc]
        _ = S * U := by rw [mul_eq_one_comm.mp hUL, Matrix.one_mul]
    show S * ZB = ZB * S
    have hEq := hCS.eq; rw [hU] at hEq
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at hEq
    have h2 : β • (S * ZB) = β • (ZB * S) := by
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    exact smul_right_injective _ hβne h2
  · intro S hSne hFlip
    have hAnti : U * S = -(S * U) := by
      calc U * S = U * (-(Uᴴ * S * U)) := by rw [hFlip, neg_neg]
        _ = -((U * Uᴴ) * S * U) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(S * U) := by rw [mul_eq_one_comm.mp hUL, Matrix.one_mul]
    have hU2 : U * U = (α ^ 2 + β ^ 2) • (1 : QMat) + (2 * α * β) • ZB := by
      rw [hU]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZBSq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hU2S : U * U * S = S * (U * U) := by
      calc U * U * S = U * (U * S) := by simp only [Matrix.mul_assoc]
        _ = U * (-(S * U)) := by rw [hAnti]
        _ = -(U * S) * U := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = S * (U * U) := by rw [hAnti, neg_neg, Matrix.mul_assoc]
    -- Also `Uᴴ * U = 1` gives `(α^* α + β^* β) = 1` and `α^* β + β^* α = 0`, while `U S = -S U`
    -- gives `2 α S = -β (ZB S + S ZB)`! Wait: even simpler, multiply `U S + S U = 0` on left & right by `ZB`!
    -- From `U S + S U = 0`: `2 α S + β (ZB S + S ZB) = 0`.
    -- Multiply by `ZB` on left: `2 α (ZB S) + β (S + ZB S ZB) = 0`.
    -- Multiply `U S + S U = 0` by `ZB` on right: `2 α (S ZB) + β (ZB S ZB + S) = 0`.
    -- Subtract: `2 α (ZB S - S ZB) = 0`!
    -- If `α ≠ 0`, then `ZB S = S ZB`, so `2 α S + 2 β ZB S = 0`, so `U S = (α 1 + β ZB) S = 0`,
    -- impossible since `U` is unitary and `S ≠ 0`!!
    have hSum0 : (2 * α) • S + β • (ZB * S + S * ZB) = 0 := by
      have h0 : U * S + S * U = 0 := by rw [hAnti]; simp
      rw [hU] at h0
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one] at h0
      ext i j; have := congrFun (congrFun h0 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this ⊢
      linear_combination this
    have hα0 : α = 0 := by
      by_contra hαne
      have hL := congrArg (fun X => ZB * X) hSum0
      have hR := congrArg (fun X => X * ZB) hSum0
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, hZBSq, Matrix.one_mul] at hL hR
      have hDiff : (2 * α) • (ZB * S - S * ZB) = 0 := by
        ext i j
        have hl := congrFun (congrFun hL i) j
        have hr := congrFun (congrFun hR i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul, Matrix.mul_assoc, hZBSq, Matrix.mul_one] at hl hr ⊢
        linear_combination hl - hr
      have hCommZS : ZB * S = S * ZB := by
        have h0 : ZB * S - S * ZB = 0 :=
          (smul_eq_zero.mp hDiff).resolve_left (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hαne)
        exact sub_eq_zero.mp h0
      have hUS0 : U * S = 0 := by
        rw [hU, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
        ext i j
        have h0 := congrFun (congrFun hSum0 i) j
        have hc := congrFun (congrFun hCommZS i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0 ⊢
        linear_combination (h0 + β * hc) / 2
      have hS0 : S = 0 := by
        calc S = (Uᴴ * U) * S := by rw [hUL, Matrix.one_mul]
          _ = Uᴴ * (U * S) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hUS0, Matrix.mul_zero]
      exact hSne hS0
    have hUβ : U = β • ZB := by simpa [hα0] using hU
    have hβNorm : star β * β = 1 := by
      have h1 := congrFun (congrFun hUL 0) 0
      rw [hUβ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZBH,
        hZBSq] at h1
      simpa using h1
    intro Y
    constructor
    · rw [hUβ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hβNorm, one_smul, hZBH]
    · rw [hUβ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_comm β (star β), hβNorm, one_smul, hZBH]

/-- Exact similarity invariants for `LA 1 = UA * LA 0 * UAᴴ`: same trace and same determinant,
hence `(LA 1)ᴴ * LA 0` and `LA 1 * (LA 0)ᴴ` both have determinant `1`! -/
private lemma det_eq_of_unitary_sim (L0 L1 U : QMat) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hSim : L1 = U * L0 * Uᴴ) :
    L1.trace = L0.trace ∧ L1.det = L0.det := by
  constructor
  · calc L1.trace = (U * L0 * Uᴴ).trace := by rw [hSim]
      _ = (Uᴴ * (U * L0)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * L0).trace := by simp only [Matrix.mul_assoc]
      _ = L0.trace := by rw [hUL, Matrix.one_mul]
  · calc L1.det = (U * L0 * Uᴴ).det := by rw [hSim]
      _ = U.det * L0.det * Uᴴ.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (U * Uᴴ).det * L0.det := by rw [Matrix.det_mul]; ring
      _ = L0.det := by rw [hUR, Matrix.det_one, one_mul]

private lemma det_unitary_mul_adj_eq_one (L0 L1 U : QMat)
    (hL0L : L0ᴴ * L0 = 1) (hL1L : L1ᴴ * L1 = 1)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hSim : L1 = U * L0 * Uᴴ) :
    (L1ᴴ * L0).det = 1 ∧ (L1 * L0ᴴ).det = 1 := by
  have hDet := (det_eq_of_unitary_sim L0 L1 U hUL hUR hSim).2
  have hDet0 : L0ᴴ.det * L0.det = 1 := by rw [← Matrix.det_mul, hL0L, Matrix.det_one]
  have hDet1 : L1ᴴ.det * L1.det = 1 := by rw [← Matrix.det_mul, hL1L, Matrix.det_one]
  constructor
  · rw [Matrix.det_mul, ← hDet, hDet1]
  · rw [Matrix.det_mul, hDet, mul_comm, hDet0]

omit [Fintype B] [Nonempty B] in
/-- `sharedTemporalOp` conjugate transpose is `sharedTemporalOp` of pointwise conjugate transposes. -/
private lemma sharedTemporalOp_conjTranspose_eq (LA LB : Qubit → QMat) :
    (sharedTemporalOp (B := B) LA LB)ᴴ =
      sharedTemporalOp (B := B) (fun c => (LA c)ᴴ) (fun c => (LB c)ᴴ) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.conjTranspose_apply, sharedTemporalOp_entry]
  by_cases hm : m1 = m2
  · subst hm
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul']
  · simp [hm, Ne.symm hm]

end Section1Primitives

/-! ## Section 2: Micro-Case M1 — Unconditional Closure of `edgeCount = 2` Split-Order Same-Order (`False`) -/

section Section2M1SplitOrderClose

/-- Unified evaluation of `D_L * localLiftA g * D_R` on `Matrix.single (v a) (u a) 1` against
`OA ⊗ₖ OB` for a `PairRayTransport` `x` on `a ∈ {e, f}` when `e ⊆ ord 0`, `f ⊆ ord 1`, and
`a ⊆ ord ca`! Covers `D*g`, `Dᴴ*g`, `g*D`, `g*Dᴴ`, `D*g*Dᴴ`, `Dᴴ*g*D` in one single lemma! -/
private lemma trace_DL_localLiftA_DR_pairRay_single
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (e f : PhasePair h.H h.hermitian) (_hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (P : CMatrix (Bus B) (Bus B)) (a : PhasePair h.H h.hermitian)
    (ca : Qubit) (haC : (PhasePair.u a).1 = ca ∧ (PhasePair.v a).1 = ca)
    (x : PairRayTransport g a e f P)
    (LA_L LB_L LA_R LB_R : Qubit → QMat) (OA OB : QMat) :
    let DL : Gate (Bus B) := sharedTemporalOp (B := B) LA_L LB_L
    let DR : Gate (Bus B) := sharedTemporalOp (B := B) LA_R LB_R
    let W : Gate (Bus B) := DL * localLiftA g * DR
    ((OA ⊗ₖ OB) * partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * Wᴴ)).trace =
    P (PhasePair.u a) (PhasePair.v a) *
      ((((LB_L 0 * LB_R ca) *
          sliceB ctx ((LA_R ca)ᴴ * (PairRayTransport.U0 x)ᴴ * ((LA_L 0)ᴴ * OA * LA_L 0) *
            PairRayTransport.U0 x * LA_R ca) *
          (LB_L 0 * LB_R ca)ᴴ) * OB).trace -
       (((LB_L 1 * LB_R ca) *
          sliceB ctx ((LA_R ca)ᴴ * (PairRayTransport.U1 x)ᴴ * ((LA_L 1)ᴴ * OA * LA_L 1) *
            PairRayTransport.U1 x * LA_R ca) *
          (LB_L 1 * LB_R ca)ᴴ) * OB).trace) := by
  intro DL DR W
  let OA0 : QMat := (LA_L 0)ᴴ * OA * LA_L 0
  let OA1 : QMat := (LA_L 1)ᴴ * OA * LA_L 1
  let OB0 : QMat := (LB_L 0)ᴴ * OB * LB_L 0
  let OB1 : QMat := (LB_L 1)ᴴ * OB * LB_L 1
  have hDLConj :
      DLᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * DL =
      (OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0 + (OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1 := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
    · have hIn (p : Path) :
          (DLᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
          if m1 = m2 then
            ∑ q : Path, ((LA_L m1.1)ᴴ ⊗ₖ (LB_L m1.1)ᴴ) (a1, b1) q * (OA ⊗ₖ OB) q p
          else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
        · by_cases hm : m1 = m2
          · subst hm
            simp only [↓reduceIte, Matrix.conjTranspose_apply, DL, sharedTemporalOp_entry,
              Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, star_mul']
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => by
              simp only [Matrix.conjTranspose_apply, DL, sharedTemporalOp_entry,
                if_neg (Ne.symm hm), star_zero, zero_mul]
        · intro m _ hm
          refine Finset.sum_eq_zero fun q _ => by
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      simp_rw [hIn]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte, DL, sharedTemporalOp_entry, Matrix.add_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_eq]
        have hBlock :
            (∑ x : Path, (∑ q : Path, ((LA_L m1.1)ᴴ a1 q.1 * (LB_L m1.1)ᴴ b1 q.2) *
              (OA q.1 x.1 * OB q.2 x.2)) *
              (LA_L m1.1 x.1 a2 * LB_L m1.1 x.2 b2)) =
            (((LA_L m1.1)ᴴ * OA * LA_L m1.1) a1 a2) * (((LB_L m1.1)ᴴ * OB * LB_L m1.1) b1 b2) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          ring
        rw [hBlock]
        rcases qubit_eq_zero_or_one m1.1 with hc0 | hc1
        · simp [hc0, OA0, OB0]
        · simp [hc1, OA1, OB1]
      · simp only [hm, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm, mul_zero, add_zero]
    · intro m _ hm
      refine Finset.sum_eq_zero fun q _ => by
        simp only [DL, sharedTemporalOp_entry, if_neg hm, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m2)).elim
  have hDRSingle :
      DR * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * DRᴴ =
      ((LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix * (LA_R ca ⊗ₖ LB_R ca)ᴴ) ⊗ₖ
        Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
    · simp only [Matrix.conjTranspose_apply, DR, sharedTemporalOp_entry, ↓reduceIte]
      have hL (q : Path) :
          (DR * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))) (p1, m1) (q, m2) =
          if m1 = PhasePair.v a ∧ m2 = PhasePair.u a then
            ((LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix) p1 q
          else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
        · by_cases h1 : m1 = PhasePair.v a ∧ m2 = PhasePair.u a
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [DR, sharedTemporalOp_entry, ↓reduceIte, Matrix.kroneckerMap_apply,
              Matrix.single_apply, mul_one, haC.2, Matrix.mul_apply, and_self]
          · simp only [h1, ↓reduceIte]
            have h1' : ¬ (PhasePair.v a = m1 ∧ PhasePair.u a = m2) := fun ⟨a1, a2⟩ => h1 ⟨a1.symm, a2.symm⟩
            refine Finset.sum_eq_zero fun r _ => by
              simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, if_neg h1', mul_zero]
        · intro m _ hm
          refine Finset.sum_eq_zero fun r _ => by
            simp [DR, sharedTemporalOp_entry, Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      have hSumL :
          (∑ q : Path, (DR * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)))
              (p1, m1) (q, m2) *
            star ((LA_R m2.1 ⊗ₖ LB_R m2.1) p2 q)) =
          (∑ q : Path, (if m1 = PhasePair.v a ∧ m2 = PhasePair.u a then
              ((LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix) p1 q else 0) *
            star ((LA_R m2.1 ⊗ₖ LB_R m2.1) p2 q)) := by
        refine Finset.sum_congr rfl fun q _ => by rw [hL q]
      rw [hSumL]
      by_cases h1 : m1 = PhasePair.v a ∧ m2 = PhasePair.u a
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, haC.1, Matrix.kroneckerMap_apply, Matrix.single_apply, and_self,
          mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · have h1' : ¬ (PhasePair.v a = m1 ∧ PhasePair.u a = m2) := fun ⟨a1, a2⟩ => h1 ⟨a1.symm, a2.symm⟩
        simp [h1, h1', Matrix.kroneckerMap_apply]
    · intro m _ hm
      refine Finset.sum_eq_zero fun q _ => by
        simp [Matrix.conjTranspose_apply, DR, sharedTemporalOp_entry, Ne.symm hm]
    · intro hm; exact (hm (Finset.mem_univ m2)).elim
  -- Pull `DL` onto `OA ⊗ OB` and `DR` onto `ω ⊗ single (v a) (u a) 1`!
  let ω' : Matter := (LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix * (LA_R ca ⊗ₖ LB_R ca)ᴴ
  have hStep0 :
      ((OA ⊗ₖ OB) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * Wᴴ)).trace =
      (((localLiftA g)ᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0) * localLiftA g) *
          (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace +
      (((localLiftA g)ᴴ * ((OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1) * localLiftA g) *
          (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace := by
    have hLift (M : Gate (Bus B)) :
        ((OA ⊗ₖ OB) * partialTraceRight M).trace =
        (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M).trace :=
      trace_mul_partialTraceRight (OA ⊗ₖ OB) M
    rw [hLift]
    have hW : W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * Wᴴ =
        DL * localLiftA g * (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) *
          (localLiftA g)ᴴ * DLᴴ := by
      simp only [W, ω', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have := congrArg (fun M => DL * localLiftA g * M * (localLiftA g)ᴴ * DLᴴ) hDRSingle
      simpa only [Matrix.mul_assoc] using this
    rw [hW]
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (DL * localLiftA g * (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) *
              (localLiftA g)ᴴ * DLᴴ)).trace
        = (DLᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (DL * localLiftA g * (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) *
              (localLiftA g)ᴴ))).trace := by
          rw [← Matrix.mul_assoc _ _ DLᴴ, Matrix.trace_mul_comm]
      _ = ((DLᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * DL) *
            (localLiftA g * (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) *
              (localLiftA g)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((localLiftA g)ᴴ * ((DLᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * DL) *
            (localLiftA g * (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))))).trace := by
          rw [← Matrix.mul_assoc _ _ (localLiftA g)ᴴ, Matrix.trace_mul_comm]
      _ = (((localLiftA g)ᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0) * localLiftA g) *
            (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace +
          (((localLiftA g)ᴴ * ((OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1) * localLiftA g) *
            (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace := by
          rw [hDLConj]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
  rw [hStep0]
  -- Evaluate each term via `PairRayTransport` (`orderProj 0` selects `U0 x`, `orderProj 1` selects `U1 x`)!
  have hSingleTrace (X Y : QMat) (Q : CMatrix (Bus B) (Bus B)) :
      (((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) *
        (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace =
      (siteBlock (gᴴ * (X ⊗ₖ Q) * g) (PhasePair.u a) (PhasePair.v a) * sliceA_r3 ω' Y).trace := by
    have hEntry (a1 b1 a2 b2 : Qubit) :
        ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g)
          ((a1, b1), PhasePair.u a) ((a2, b2), PhasePair.v a) =
        siteBlock (gᴴ * (X ⊗ₖ Q) * g) (PhasePair.u a) (PhasePair.v a) a1 a2 * Y b1 b2 := by
      have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
          localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
          if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
        by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      have hR :
          (∑ q : Qubit, ∑ r : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, r), m) *
              (if r = b2 then g (q, m) (a2, PhasePair.v a) else 0)) =
          ∑ q : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, b2), m) *
              g (q, m) (a2, PhasePair.v a) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single b2]
        · simp
        · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by simp [hr]
        · intro hr; exact (hr (Finset.mem_univ b2)).elim
      rw [hR]
      have hL (q : Qubit) (m : Bus B) :
          ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, b2), m) =
          (gᴴ * (X ⊗ₖ Q)) (a1, PhasePair.u a) (q, m) * Y b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b1]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by
            simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ↓reduceIte]; ring
        · intro r _ hr; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => by
            simp [hr]
        · intro hr; exact (hr (Finset.mem_univ b1)).elim
      simp_rw [hL]
      change _ = (gᴴ * (X ⊗ₖ Q) * g) (a1, PhasePair.u a) (a2, PhasePair.v a) * Y b1 b2
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
    have hBus :
        (∑ p : Path, ∑ m : Bus B,
          (((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) *
            (ω' ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))) (p, m) (p, m)) =
        ∑ p : Path, ∑ q : Path,
          ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) (p, PhasePair.u a) (q, PhasePair.v a) *
            ω' q p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (PhasePair.u a)]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (PhasePair.v a)]
        · simp [Matrix.kroneckerMap_apply]
        · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
        · intro hn; exact (hn (Finset.mem_univ (PhasePair.v a))).elim
      · intro m _ hm
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hm]
      · intro hm; exact (hm (Finset.mem_univ (PhasePair.u a))).elim
    rw [hBus]
    simp only [Fintype.sum_prod_type, hEntry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      sliceA_r3, Fin.sum_univ_two]
    ring
  -- Evaluate `siteBlock (gᴴ * (X ⊗ₖ orderProj c0) * g) (u a) (v a)` via `PairRayTransport`!
  have hBlockOrder (X : QMat) (c0 : Qubit) :
      siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) (PhasePair.u a) (PhasePair.v a) =
      if c0 = 0 then P (PhasePair.u a) (PhasePair.v a) • ((PairRayTransport.U0 x)ᴴ * X * PairRayTransport.U0 x)
      else (-P (PhasePair.u a) (PhasePair.v a)) • ((PairRayTransport.U1 x)ᴴ * X * PairRayTransport.U1 x) := by
    have hVSum : rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x) +
        rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x) = pairProj a := by
      rw [PairRayTransport.in0 x, PairRayTransport.in1 x, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have hV0uv : rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x) (PhasePair.u a) (PhasePair.v a) =
        P (PhasePair.u a) (PhasePair.v a) := by
      have hEq := congrFun (congrFun (PairRayTransport.in0 x) (PhasePair.u a)) (PhasePair.v a)
      have huIn : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
        rw [PhasePair.vertices a]; simp
      simpa [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huIn] using hEq
    have hV1uv : rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x) (PhasePair.u a) (PhasePair.v a) =
        -P (PhasePair.u a) (PhasePair.v a) := by
      have hSum := congrFun (congrFun hVSum (PhasePair.u a)) (PhasePair.v a)
      simp only [Matrix.add_apply, pairProj, mediatorSupportProj,
        Matrix.diagonal_apply_ne _ (PhasePair.distinct a), hV0uv] at hSum
      exact eq_neg_of_add_eq_zero_right hSum
    have hW0_ord (m : Bus B) (hm : m.1 ≠ 0) : PairRayTransport.w0 x m = 0 :=
      PairRayTransport.w0supp x m (fun hIn => hm (he0 m hIn))
    have hW1_ord (m : Bus B) (hm : m.1 ≠ 1) : PairRayTransport.w1 x m = 0 :=
      PairRayTransport.w1supp x m (fun hIn => hm (hf1 m hIn))
    have hQ0 : (rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x))ᴴ *
        orderProj (B := B) c0 * rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) =
        if c0 = 0 then rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x) else 0 := by
      ext m1 m2
      simp only [Matrix.mul_apply, rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, orderProj, Matrix.diagonal_apply]
      have hStep :
          (∑ k : Bus B, (∑ j : Bus B,
              star (PairRayTransport.w0 x j * star (PairRayTransport.v0 x m1)) *
                (if j = k then (if j.1 = c0 then (1 : ℂ) else 0) else 0)) *
            (PairRayTransport.w0 x k * star (PairRayTransport.v0 x m2))) =
          (∑ k : Bus B, if k.1 = c0 then star (PairRayTransport.w0 x k) * PairRayTransport.w0 x k else 0) *
            (PairRayTransport.v0 x m1 * star (PairRayTransport.v0 x m2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · by_cases hk : k.1 = c0 <;> simp [hk]; ring
        · intro j _ hj; simp [hj]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hStep]
      by_cases hc : c0 = 0
      · subst hc
        have hNw : (∑ k : Bus B, if k.1 = 0 then star (PairRayTransport.w0 x k) * PairRayTransport.w0 x k else 0) = 1 := by
          rw [← PairRayTransport.nw0 x]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 = 0
          · simp [hk]
          · simp [hk, hW0_ord k hk]
        rw [hNw, one_mul, if_pos rfl]; rfl
      · have h0 : (∑ k : Bus B, if k.1 = c0 then star (PairRayTransport.w0 x k) * PairRayTransport.w0 x k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.1 = c0
          · have hk0 : k.1 ≠ 0 := by rw [hk]; exact hc
            simp [hk, hW0_ord k hk0]
          · simp [hk]
        rw [h0, zero_mul, if_neg hc]; rfl
    have hQ1 : (rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x))ᴴ *
        orderProj (B := B) c0 * rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) =
        if c0 = 0 then 0 else rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x) := by
      ext m1 m2
      simp only [Matrix.mul_apply, rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, orderProj, Matrix.diagonal_apply]
      have hStep :
          (∑ k : Bus B, (∑ j : Bus B,
              star (PairRayTransport.w1 x j * star (PairRayTransport.v1 x m1)) *
                (if j = k then (if j.1 = c0 then (1 : ℂ) else 0) else 0)) *
            (PairRayTransport.w1 x k * star (PairRayTransport.v1 x m2))) =
          (∑ k : Bus B, if k.1 = c0 then star (PairRayTransport.w1 x k) * PairRayTransport.w1 x k else 0) *
            (PairRayTransport.v1 x m1 * star (PairRayTransport.v1 x m2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · by_cases hk : k.1 = c0 <;> simp [hk]; ring
        · intro j _ hj; simp [hj]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hStep]
      by_cases hc : c0 = 0
      · subst hc
        have h0 : (∑ k : Bus B, if k.1 = 0 then star (PairRayTransport.w1 x k) * PairRayTransport.w1 x k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.1 = 0
          · have hk1 : k.1 ≠ 1 := by rw [hk]; decide
            simp [hk, hW1_ord k hk1]
          · simp [hk]
        rw [h0, zero_mul, if_pos rfl]; rfl
      · have hc1 : c0 = 1 := (qubit_eq_zero_or_one c0).resolve_left hc
        subst hc1
        have hNw : (∑ k : Bus B, if k.1 = 1 then star (PairRayTransport.w1 x k) * PairRayTransport.w1 x k else 0) = 1 := by
          rw [← PairRayTransport.nw1 x]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 = 1
          · simp [hk]
          · simp [hk, hW1_ord k hk]
        rw [hNw, one_mul, if_neg (by decide : (1 : Qubit) ≠ 0)]; rfl
    have hQ01 : (rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x))ᴴ *
        orderProj (B := B) c0 * rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) = 0 := by
      ext m1 m2
      simp only [Matrix.mul_apply, rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, orderProj, Matrix.diagonal_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : PairRayTransport.w0 x k = 0 ∨ PairRayTransport.w1 x k = 0 := by
        rcases qubit_eq_zero_or_one k.1 with hk0 | hk1
        · exact Or.inr (hW1_ord k (by rw [hk0]; decide))
        · exact Or.inl (hW0_ord k (by rw [hk1]; decide))
      rcases h0 with h0 | h1
      · rw [Finset.sum_eq_single k]
        · simp [h0]
        · intro j _ hj; simp [hj]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · simp [h1]
    have hQ10 : (rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x))ᴴ *
        orderProj (B := B) c0 * rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) = 0 := by
      ext m1 m2
      simp only [Matrix.mul_apply, rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, orderProj, Matrix.diagonal_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : PairRayTransport.w0 x k = 0 ∨ PairRayTransport.w1 x k = 0 := by
        rcases qubit_eq_zero_or_one k.1 with hk0 | hk1
        · exact Or.inr (hW1_ord k (by rw [hk0]; decide))
        · exact Or.inl (hW0_ord k (by rw [hk1]; decide))
      rcases h0 with h0 | h1
      · simp [h0]
      · rw [Finset.sum_eq_single k]
        · simp [h1]
        · intro j _ hj; simp [hj]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hGatePair : g * onSite (pairProj a) =
        PairRayTransport.U0 x ⊗ₖ rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) +
        PairRayTransport.U1 x ⊗ₖ rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) := by
      rw [← hVSum, onSite, Matrix.kronecker_add, Matrix.mul_add]
      exact congrArg₂ (· + ·) (PairRayTransport.gate0 x) (PairRayTransport.gate1 x)
    have hFull :
        onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a) =
        if c0 = 0 then
          ((PairRayTransport.U0 x)ᴴ * X * PairRayTransport.U0 x) ⊗ₖ
            rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x)
        else
          ((PairRayTransport.U1 x)ᴴ * X * PairRayTransport.U1 x) ⊗ₖ
            rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x) := by
      have hH : (onSite (pairProj a))ᴴ = onSite (pairProj a) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [onSite, pairProj, mediatorSupportProj, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
          by_cases hIn : m1 ∈ compSet h.H h.hermitian (PhasePair.comp a) <;>
          simp [ha, hm, Ne.symm]
      calc onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a)
          = (g * onSite (pairProj a))ᴴ * (X ⊗ₖ orderProj (B := B) c0) * (g * onSite (pairProj a)) := by
            rw [Matrix.conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hGatePair, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_kronecker]
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hQ0, hQ1, hQ01, hQ10]
            by_cases hc : c0 = 0 <;> simp [hc, Matrix.mul_assoc]
    ext q1 q2
    have hE := congrFun (congrFun hFull (q1, PhasePair.u a)) (q2, PhasePair.v a)
    have huIn : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    have hvIn : PhasePair.v a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    have hLHS :
        (onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a))
          (q1, PhasePair.u a) (q2, PhasePair.v a) =
        siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) (PhasePair.u a) (PhasePair.v a) q1 q2 := by
      have hP_ent (x1 x2 : Qubit × Bus B) :
          onSite (pairProj a) x1 x2 =
          if x1.1 = x2.1 ∧ x1.2 = x2.2 ∧ x1.2 ∈ compSet h.H h.hermitian (PhasePair.comp a) then 1 else 0 := by
        rcases x1 with ⟨a1, m1⟩; rcases x2 with ⟨a2, m2⟩
        simp only [onSite, pairProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
          by_cases hIn : m1 ∈ compSet h.H h.hermitian (PhasePair.comp a) <;> simp [ha, hm, hIn]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q2]
      · rw [Finset.sum_eq_single (PhasePair.v a)]
        · rw [hP_ent]; simp only [hvIn, and_self, ↓reduceIte, mul_one]
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q1]
          · rw [Finset.sum_eq_single (PhasePair.u a)]
            · rw [hP_ent]; simp [huIn, siteBlock]
            · intro m _ hm; rw [hP_ent]; simp [Ne.symm hm]
            · intro hm; exact (hm (Finset.mem_univ (PhasePair.u a))).elim
          · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by rw [hP_ent]; simp [Ne.symm hq]
          · intro hq; exact (hq (Finset.mem_univ q1)).elim
        · intro m _ hm; rw [hP_ent]; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ (PhasePair.v a))).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by rw [hP_ent]; simp [hq]
      · intro hq; exact (hq (Finset.mem_univ q2)).elim
    rw [hLHS] at hE; rw [hE]
    by_cases hc : c0 = 0
    · simp only [hc, ↓reduceIte, Matrix.kroneckerMap_apply, hV0uv, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [hc, ↓reduceIte, Matrix.kroneckerMap_apply, hV1uv, Matrix.smul_apply, smul_eq_mul]; ring
  -- Finally relate `(M * sliceA_r3 ω' OBc).trace` to `(((LB_L c * LB_R ca) * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca) * (LB_L c * LB_R ca)ᴴ) * OB).trace`!
  have hω'Trace (M Y : QMat) :
      (M * sliceA_r3 ω' Y).trace =
      ((LB_R ca * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca) * (LB_R ca)ᴴ) * Y).trace := by
    have h1 : (M * sliceA_r3 ω' Y).trace = ((M ⊗ₖ Y) * ω').trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
      ring
    have h2 : ((M ⊗ₖ Y) * ω').trace =
        ((((LA_R ca)ᴴ * M * LA_R ca) ⊗ₖ ((LB_R ca)ᴴ * Y * LB_R ca)) * ctx.ω.matrix).trace := by
      dsimp only [ω']
      calc ((M ⊗ₖ Y) * ((LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix * (LA_R ca ⊗ₖ LB_R ca)ᴴ)).trace
          = ((LA_R ca ⊗ₖ LB_R ca)ᴴ * ((M ⊗ₖ Y) * ((LA_R ca ⊗ₖ LB_R ca) * ctx.ω.matrix))).trace := by
            rw [← Matrix.mul_assoc _ _ (LA_R ca ⊗ₖ LB_R ca)ᴴ, Matrix.trace_mul_comm]
        _ = (((LA_R ca ⊗ₖ LB_R ca)ᴴ * (M ⊗ₖ Y) * (LA_R ca ⊗ₖ LB_R ca)) * ctx.ω.matrix).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul]
    have h3 : ((((LA_R ca)ᴴ * M * LA_R ca) ⊗ₖ ((LB_R ca)ᴴ * Y * LB_R ca)) * ctx.ω.matrix).trace =
        (((LB_R ca)ᴴ * Y * LB_R ca) * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca)).trace := by
      rw [trace_mul_sliceB]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
      ring
    have h4 : (((LB_R ca)ᴴ * Y * LB_R ca) * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca)).trace =
        ((LB_R ca * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca) * (LB_R ca)ᴴ) * Y).trace := by
      calc (((LB_R ca)ᴴ * Y * LB_R ca) * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca)).trace
          = ((LB_R ca * sliceB ctx ((LA_R ca)ᴴ * M * LA_R ca)) * ((LB_R ca)ᴴ * Y)).trace := by
            rw [Matrix.mul_assoc ((LB_R ca)ᴴ * Y), Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
  have hConjOB (c : Qubit) (S : QMat) :
      ((LB_R ca * S * (LB_R ca)ᴴ) * ((LB_L c)ᴴ * OB * LB_L c)).trace =
      (((LB_L c * LB_R ca) * S * (LB_L c * LB_R ca)ᴴ) * OB).trace := by
    calc ((LB_R ca * S * (LB_R ca)ᴴ) * ((LB_L c)ᴴ * OB * LB_L c)).trace
        = (LB_L c * ((LB_R ca * S * (LB_R ca)ᴴ) * ((LB_L c)ᴴ * OB))).trace := by
          rw [← Matrix.mul_assoc _ _ (LB_L c), Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hSingleTrace, hSingleTrace, hBlockOrder OA0 0, hBlockOrder OA1 1]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    hω'Trace, OB0, OB1, hConjOB]
  simp only [OA0, OA1, Matrix.mul_assoc]
  ring

/-- Master `2×2` identity for `W = DL * localLiftA g * DR ∈ ctx.G` on `Xd = H_f E_{v_e, u_e} - H_e E_{v_f, u_f}`
when `e ⊆ ord 0`, `f ⊆ ord 1`, `tP ≠ 0`! -/
private lemma m1_DL_g_DR_sliceB_eq
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (P : CMatrix (Bus B) (Bus B)) (dP : Bus B → ℝ) (tP : ℝ) (htP : tP ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H)
    (r : PairRayTransport g e e f P) (s : PairRayTransport g f e f P)
    (LA_L LB_L LA_R LB_R : Qubit → QMat)
    (hWmem : sharedTemporalOp (B := B) LA_L LB_L * localLiftA g * sharedTemporalOp (B := B) LA_R LB_R ∈ ctx.G)
    (OA : QMat) :
    (LB_L 0 * LB_R 0) *
      sliceB ctx ((LA_R 0)ᴴ * (PairRayTransport.U0 r)ᴴ * ((LA_L 0)ᴴ * OA * LA_L 0) *
        PairRayTransport.U0 r * LA_R 0) * (LB_L 0 * LB_R 0)ᴴ -
    (LB_L 1 * LB_R 0) *
      sliceB ctx ((LA_R 0)ᴴ * (PairRayTransport.U1 r)ᴴ * ((LA_L 1)ᴴ * OA * LA_L 1) *
        PairRayTransport.U1 r * LA_R 0) * (LB_L 1 * LB_R 0)ᴴ -
    (LB_L 0 * LB_R 1) *
      sliceB ctx ((LA_R 1)ᴴ * (PairRayTransport.U0 s)ᴴ * ((LA_L 0)ᴴ * OA * LA_L 0) *
        PairRayTransport.U0 s * LA_R 1) * (LB_L 0 * LB_R 1)ᴴ +
    (LB_L 1 * LB_R 1) *
      sliceB ctx ((LA_R 1)ᴴ * (PairRayTransport.U1 s)ᴴ * ((LA_L 1)ᴴ * OA * LA_L 1) *
        PairRayTransport.U1 s * LA_R 1) * (LB_L 1 * LB_R 1)ᴴ = 0 := by
  let W : Gate (Bus B) := sharedTemporalOp (B := B) LA_L LB_L * localLiftA g * sharedTemporalOp (B := B) LA_R LB_R
  let Xd : CMatrix (Bus B) (Bus B) :=
    h.H (PhasePair.u f) (PhasePair.v f) • Matrix.single (PhasePair.v e) (PhasePair.u e) (1 : ℂ) -
    h.H (PhasePair.u e) (PhasePair.v e) • Matrix.single (PhasePair.v f) (PhasePair.u f) (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
    apply (h.kernel Xd).mpr
    refine ⟨fun m => ?_, ?_⟩
    · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (PhasePair.v e = m ∧ PhasePair.u e = m) := fun ⟨a, b⟩ => (PhasePair.distinct e) (b.trans a.symm)
      have h2 : ¬ (PhasePair.v f = m ∧ PhasePair.u f = m) := fun ⟨a, b⟩ => (PhasePair.distinct f) (b.trans a.symm)
      simp [h1, h2]
    · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]; ring
  have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ) = 0 :=
    (ctx.hAnn W hWmem Xd hKer).1
  have hPuv (a : PhasePair h.H h.hermitian) :
      P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
    rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
      Matrix.smul_apply, smul_eq_mul]
  have heC : (PhasePair.u e).1 = 0 ∧ (PhasePair.v e).1 = 0 :=
    ⟨he0 _ (by rw [PhasePair.vertices e]; simp), he0 _ (by rw [PhasePair.vertices e]; simp)⟩
  have hfC : (PhasePair.u f).1 = 1 ∧ (PhasePair.v f).1 = 1 :=
    ⟨hf1 _ (by rw [PhasePair.vertices f]; simp), hf1 _ (by rw [PhasePair.vertices f]; simp)⟩
  have hCoeff : (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e)) (PhasePair.edge f)
  -- Show trace against every `OB = Matrix.single j i 1` vanishes!
  ext i j
  have hTr0 : ((OA ⊗ₖ Matrix.single j i (1 : ℂ)) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ)).trace = 0 := by
    rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
  have hExp :
      ((OA ⊗ₖ Matrix.single j i (1 : ℂ)) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ)).trace =
      h.H (PhasePair.u f) (PhasePair.v f) *
        ((OA ⊗ₖ Matrix.single j i (1 : ℂ)) * partialTraceRight
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) * Wᴴ)).trace -
      h.H (PhasePair.u e) (PhasePair.v e) *
        ((OA ⊗ₖ Matrix.single j i (1 : ℂ)) * partialTraceRight
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) * Wᴴ)).trace := by
    have hK : ctx.ω.matrix ⊗ₖ Xd =
      h.H (PhasePair.u f) (PhasePair.v f) • (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) -
      h.H (PhasePair.u e) (PhasePair.v e) • (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) := by
      dsimp only [Xd]; rw [kronecker_sub, Matrix.kronecker_smul, Matrix.kronecker_smul]
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, HeadlineShadowGDecision.partialTraceRight_sub, ptr_smul, ptr_smul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [hExp] at hTr0
  rw [trace_DL_localLiftA_DR_pairRay_single ctx h g e f hef he0 hf1 P e 0 heC r LA_L LB_L LA_R LB_R OA,
    trace_DL_localLiftA_DR_pairRay_single ctx h g e f hef he0 hf1 P f 1 hfC s LA_L LB_L LA_R LB_R OA,
    hPuv e, hPuv f] at hTr0
  have hFactor :
      ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
      ((
        (LB_L 0 * LB_R 0) *
          sliceB ctx ((LA_R 0)ᴴ * (PairRayTransport.U0 r)ᴴ * ((LA_L 0)ᴴ * OA * LA_L 0) *
            PairRayTransport.U0 r * LA_R 0) * (LB_L 0 * LB_R 0)ᴴ -
        (LB_L 1 * LB_R 0) *
          sliceB ctx ((LA_R 0)ᴴ * (PairRayTransport.U1 r)ᴴ * ((LA_L 1)ᴴ * OA * LA_L 1) *
            PairRayTransport.U1 r * LA_R 0) * (LB_L 1 * LB_R 0)ᴴ -
        (LB_L 0 * LB_R 1) *
          sliceB ctx ((LA_R 1)ᴴ * (PairRayTransport.U0 s)ᴴ * ((LA_L 0)ᴴ * OA * LA_L 0) *
            PairRayTransport.U0 s * LA_R 1) * (LB_L 0 * LB_R 1)ᴴ +
        (LB_L 1 * LB_R 1) *
          sliceB ctx ((LA_R 1)ᴴ * (PairRayTransport.U1 s)ᴴ * ((LA_L 1)ᴴ * OA * LA_L 1) *
            PairRayTransport.U1 s * LA_R 1) * (LB_L 1 * LB_R 1)ᴴ
      ) * Matrix.single j i (1 : ℂ)).trace = 0 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    linear_combination hTr0
  have hZero := (mul_eq_zero.mp hFactor).resolve_left hCoeff
  simpa [Matrix.trace_mul_single] using hZero

omit [Fintype B] [Nonempty B] in
/-- Helper: `sharedTemporalOp (fun _ => 1) (fun _ => 1) = 1`. -/
private lemma sharedTemporalOp_one_eq :
    sharedTemporalOp (B := B) (fun _ => (1 : QMat)) (fun _ => (1 : QMat)) = 1 := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases hm : m1 = m2 <;> by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [sharedTemporalOp_entry, Matrix.kroneckerMap_apply, Matrix.one_apply, hm, ha, hb]

/-- Pure-Alice `K_fwd`/`K_bwd` 4-case contradiction (Links 4 & 5 of Certificate C-M1):
given equatorial unit Pauli `M1` (`M1ᴴ = M1`, `M1^2 = 1`, `M1 0 0 = 0`, `M1 1 1 = 0`),
orthogonal equatorial `M0 = I • (pauliZ * M1)` (`M0ᴴ = M0`, `M0^2 = 1`, `M0 * M1 = -I • pauliZ`),
and `LA 0, LA 1` in `C1_REGIME3_GENERIC` satisfying:
- `LA 0 * M1 * (LA 0)ᴴ = -(LA 1 * M1 * (LA 1)ᴴ)` (`s_1 = -1`),
- `(LA 0)ᴴ * M1 * LA 0 = -((LA 1)ᴴ * M1 * LA 1)` (`s_{-1} = -1`),
- `LA 0 * K_fwd(Q) * (LA 0)ᴴ` diagonal and `(LA 0)ᴴ * K_bwd(P) * LA 0` diagonal (where `Q = LA0ᴴ LA1`,
  `P = LA1 LA0ᴴ`, and `K(X) = X₀^2 • Z - X₀ X₁ • M0` for `X = I • (x₀ Z + x₁ M0)` — noting `cos(a) = 0`
  from `S`-gate phase gives `K_fwd = ±4 sin³t (sin t Z - cos t M0)`!!),
derives `False`! -/
private lemma m1_pure_alice_four_case_false
    (LA0 LA1 UA M0 M1 : QMat)
    (hL0L : LA0ᴴ * LA0 = 1) (hL0R : LA0 * LA0ᴴ = 1)
    (hL1L : LA1ᴴ * LA1 = 1) (hL1R : LA1 * LA1ᴴ = 1)
    (hUL : UAᴴ * UA = 1) (hUR : UA * UAᴴ = 1)
    (hSim : LA1 = UA * LA0 * UAᴴ)
    (hR00 : ∀ w : ℂ, LA0ᴴ * pauliZ * LA0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, LA1ᴴ * pauliZ * LA1 ≠ w • pauliZ)
    (hM1H : M1ᴴ = M1) (hM1Sq : M1 * M1 = 1)
    (hM1AntiZ : M1 * pauliZ = -(pauliZ * M1))
    (hM0Def : M0 = Complex.I • (pauliZ * M1))
    (hS1 : LA0 * M1 * LA0ᴴ = -(LA1 * M1 * LA1ᴴ))
    (hSm1 : LA0ᴴ * M1 * LA0 = -(LA1ᴴ * M1 * LA1))
    -- Using `cos(a) = 0` (`S`-gate phase!), `K_fwd` for `Q = LA0ᴴ * LA1` is proportional to
    -- `sin t • Z - cos t • M0` when `sin t ≠ 0`! More generally, for ANY real `c2 ∈ [0, 1]` (`cos²(a/2)`):
    (c2 : ℝ) (_hc2Lo : 0 ≤ c2) (_hc2Hi : c2 ≤ 1)
    (hFwdDiag : ∀ (x y : ℝ),
      LA0ᴴ * LA1 = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) →
      x ^ 2 + y ^ 2 = 1 →
      let Kfwd : QMat :=
        ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0
      y ≠ 0 → (LA0 * Kfwd * LA0ᴴ) 0 1 = 0 ∧ (LA0 * Kfwd * LA0ᴴ) 1 0 = 0)
    (hBwdDiag : ∀ (x y : ℝ),
      LA1 * LA0ᴴ = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) →
      x ^ 2 + y ^ 2 = 1 →
      let Kbwd : QMat :=
        ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0
      y ≠ 0 → (LA0ᴴ * Kbwd * LA0) 0 1 = 0 ∧ (LA0ᴴ * Kbwd * LA0) 1 0 = 0) :
    False := by
  -- Useful Pauli algebra identities for `(pauliZ, M0, M1)`:
  have hM100 : M1 0 0 = 0 ∧ M1 1 1 = 0 := by
    have h00 := congrFun (congrFun hM1AntiZ 0) 0
    have h11 := congrFun (congrFun hM1AntiZ 1) 1
    simp only [Matrix.mul_apply, Matrix.neg_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, 
      mul_one, mul_zero, add_zero, zero_mul, zero_add, mul_neg,
      neg_mul, one_mul, neg_neg] at h00 h11
    exact ⟨by linear_combination h00 / 2, by linear_combination -h11 / 2⟩
  have hM1tr : M1.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, hM100.1, hM100.2]
  have hM0H : M0ᴴ = M0 := by
    rw [hM0Def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H, pauliZ_herm,
      Complex.star_def, Complex.conj_I, hM1AntiZ, smul_neg, neg_smul, neg_neg]
  have hM0Sq : M0 * M0 = 1 := by
    rw [hM0Def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * M1) * (pauliZ * M1))
        = -(pauliZ * (M1 * pauliZ) * M1) := by simp only [Matrix.mul_assoc]
      _ = -(pauliZ * (-(pauliZ * M1)) * M1) := by rw [hM1AntiZ]
      _ = (pauliZ * pauliZ) * (M1 * M1) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hM1Sq, Matrix.one_mul]
  have hM0AntiZ : M0 * pauliZ = -(pauliZ * M0) := by
    rw [hM0Def, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hM1AntiZ,
      Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hM0AntiM1 : M0 * M1 = -(M1 * M0) := by
    rw [hM0Def, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one,
      ← Matrix.mul_assoc, hM1AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one,
      smul_neg, neg_neg]
  have hM0tr : M0.trace = 0 := by
    rw [hM0Def, Matrix.trace_smul]
    have h0 : (pauliZ * M1).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, 
        hM100.1, hM100.2]
      ring
    rw [h0, smul_zero]
  have hM0M1 : M0 * M1 = Complex.I • pauliZ := by
    rw [hM0Def, Matrix.smul_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one]
  -- Helper: any unitary `X` with `X.det = 1` and `X * M1 = -(M1 * X)` has the form
  -- `X = I • (x • Z + y • M0)` with `x, y : ℝ` and `x^2 + y^2 = 1`!
  have hAntiForm (X : QMat) (hXL : Xᴴ * X = 1) (hXdet : X.det = 1)
      (hXAnti : X * M1 = -(M1 * X)) :
      ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ X = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) := by
    -- Express `X` in the orthonormal basis `(1, Z, M0, M1)`:
    let cI : ℂ := X.trace / 2
    let cZ : ℂ := (X * pauliZ).trace / 2
    let c0 : ℂ := (X * M0).trace / 2
    let c1 : ℂ := (X * M1).trace / 2
    have hTrZ1 : (pauliZ * M1).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, 
        hM100.1, hM100.2]
      ring
    have hTrZ0 : (pauliZ * M0).trace = 0 := by
      rw [hM0Def, Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul,
        Matrix.trace_smul, hM1tr, smul_zero]
    have hTr01 : (M0 * M1).trace = 0 := by
      rw [hM0M1, Matrix.trace_smul, pauliZ_trace, smul_zero]
    -- Since `X * M1 = -(M1 * X)`, `X = -(M1 * X * M1)`:
    have hXflip : M1 * X * M1 = -X := by
      have hMX : M1 * X = -(X * M1) := by rw [hXAnti, neg_neg]
      calc M1 * X * M1 = -(X * M1) * M1 := by rw [hMX]
        _ = -(X * (M1 * M1)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -X := by rw [hM1Sq, Matrix.mul_one]
    have hcI0 : cI = 0 := by
      have hT : X.trace = -X.trace := by
        calc X.trace = (X * (M1 * M1)).trace := by rw [hM1Sq, Matrix.mul_one]
          _ = (M1 * X * M1).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = -X.trace := by rw [hXflip, Matrix.trace_neg]
      simp only [cI]; linear_combination hT / 4
    have hc10 : c1 = 0 := by
      have hT : (X * M1).trace = -(X * M1).trace := by
        calc (X * M1).trace = (M1 * X).trace := Matrix.trace_mul_comm _ _
          _ = -(X * M1).trace := by
            have : M1 * X = -(X * M1) := by rw [hXAnti, neg_neg]
            rw [this, Matrix.trace_neg]
      simp only [c1]; linear_combination hT / 4
    -- Now `X = cZ • Z + c0 • M0`! Verify by inner products against `1, Z, M0, M1` (or entries)!
    -- Better: verify directly that `(X - (cZ • Z + c0 • M0))` is orthogonal to `1, Z, M0, M1`,
    -- and `{1, Z, M0, M1}` spans all `2×2` matrices because `M1 0 1 ≠ 0`!
    have hM101 : M1 0 1 ≠ 0 := by
      intro h0
      have h10 : M1 1 0 = 0 := by
        have := congrFun (congrFun hM1H 1) 0
        simp [Matrix.conjTranspose_apply, h0] at this; exact this.symm
      have h1 := congrFun (congrFun hM1Sq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, h0, h10] at h1
    have hM110 : M1 1 0 = star (M1 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM1H 1) 0).symm
    have hM1n : M1 0 1 * star (M1 0 1) = 1 := by
      have h1 := congrFun (congrFun hM1Sq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, zero_mul, zero_add, hM110,
        Matrix.one_apply_eq] at h1
      exact h1
    have hXDecomp : X = cZ • pauliZ + c0 • M0 := by
      have hM0_01 : M0 0 1 = Complex.I * M1 0 1 := by
        rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
      have hM0_10 : M0 1 0 = -Complex.I * star (M1 0 1) := by
        rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM110]; ring
      have hM0_00 : M0 0 0 = 0 := by
        rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM100.1]; ring
      have hM0_11 : M0 1 1 = 0 := by
        rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM100.2]; ring
      have hXtr0 : X 0 0 + X 1 1 = 0 := by
        have : X.trace = 0 := by have := hcI0; simp only [cI] at this; linear_combination 2 * this
        simpa [Matrix.trace, Fin.sum_univ_two] using this
      have hXM1_0 : X 0 1 * star (M1 0 1) + X 1 0 * M1 0 1 = 0 := by
        have : (X * M1).trace = 0 := by have := hc10; simp only [c1] at this; linear_combination 2 * this
        simpa [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, hM100.1, hM100.2, hM110] using this
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, hM0_00, hM0_11,
          hM0_01, hM0_10, cZ, c0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          mul_zero, add_zero, zero_add]
      · linear_combination hXtr0 / 2
      · have hProd : (X 0 1 * star (M1 0 1) - X 1 0 * M1 0 1) * M1 0 1 =
            2 * X 0 1 * (M1 0 1 * star (M1 0 1)) - (X 0 1 * star (M1 0 1) + X 1 0 * M1 0 1) * M1 0 1 := by ring
        rw [hM1n, hXM1_0, mul_one, zero_mul, sub_zero] at hProd
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (-(hProd) + (X 0 1 * star (M1 0 1) - X 1 0 * M1 0 1) * M1 0 1 * hI2) / 2
      · have hProd : (X 0 1 * star (M1 0 1) - X 1 0 * M1 0 1) * star (M1 0 1) =
            (X 0 1 * star (M1 0 1) + X 1 0 * M1 0 1) * star (M1 0 1) - 2 * X 1 0 * (M1 0 1 * star (M1 0 1)) := by ring
        rw [hM1n, hXM1_0, mul_one, zero_mul, zero_sub] at hProd
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (hProd - (X 0 1 * star (M1 0 1) - X 1 0 * M1 0 1) * star (M1 0 1) * hI2) / 2
      · linear_combination hXtr0 / 2
    -- Since `X = cZ • Z + c0 • M0` has `Xᴴ * X = 1` and `X.det = 1`, `Xᴴ = -X` (because `X` is traceless
    -- with `det = 1`, so `X^2 = -1`, hence `Xᴴ = -X`!!):
    have hXSq : X * X = -(1 : QMat) := by
      have hCH : X * X - X.trace • X + X.det • (1 : QMat) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
      have hTr0 : X.trace = 0 := by have := hcI0; simp only [cI] at this; linear_combination 2 * this
      rw [hTr0, zero_smul, sub_zero, hXdet, one_smul] at hCH
      exact eq_neg_of_add_eq_zero_left hCH
    have hXSkew : Xᴴ = -X := by
      calc Xᴴ = Xᴴ * (1 : QMat) := by rw [Matrix.mul_one]
        _ = Xᴴ * (-(X * X)) := by rw [hXSq, neg_neg]
        _ = -((Xᴴ * X) * X) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -X := by rw [hXL, Matrix.one_mul]
    -- Extract real `x, y` via `cZ = I * x`, `c0 = I * y`:
    have hSkewCoeffs : star cZ = -cZ ∧ star c0 = -c0 := by
      have hAdj : Xᴴ = star cZ • pauliZ + star c0 • M0 := by
        rw [hXDecomp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          pauliZ_herm, hM0H]
      have hNeg : -X = (-cZ) • pauliZ + (-c0) • M0 := by
        rw [hXDecomp]; ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hEq := hAdj.symm.trans (hXSkew.trans hNeg)
      have hZ : (star cZ) * 2 = (-cZ) * 2 := by
        have := congrArg (fun M => (M * pauliZ).trace) hEq
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          pauliZ_sq, smul_eq_mul] at this
        have hT0Z : (M0 * pauliZ).trace = 0 := by rw [Matrix.trace_mul_comm]; exact hTrZ0
        have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
        rw [hT0Z, hT1, mul_zero, add_zero] at this
        simpa [mul_zero, add_zero] using this
      have h0 : (star c0) * 2 = (-c0) * 2 := by
        have := congrArg (fun M => (M * M0).trace) hEq
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          hM0Sq, smul_eq_mul, hTrZ0, mul_zero, zero_add] at this
        have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
        rw [hT1] at this; exact this
      exact ⟨by linear_combination hZ / 2, by linear_combination h0 / 2⟩
    let x : ℝ := cZ.im
    let y : ℝ := c0.im
    have hcZ_eq : cZ = Complex.I * (x : ℂ) := by
      apply Complex.ext
      · have hRe := congrArg Complex.re hSkewCoeffs.1
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hRe
        simp [x]; linarith
      · simp [x]
    have hc0_eq : c0 = Complex.I * (y : ℂ) := by
      apply Complex.ext
      · have hRe := congrArg Complex.re hSkewCoeffs.2
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hRe
        simp [y]; linarith
      · simp [y]
    have hNorm : x ^ 2 + y ^ 2 = 1 := by
      have hSq : X * X = (cZ ^ 2 + c0 ^ 2) • (1 : QMat) := by
        rw [hXDecomp]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          pauliZ_sq, hM0Sq, hM0AntiZ]
        ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have h00 := congrFun (congrFun (hSq.symm.trans hXSq) 0) 0
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        hcZ_eq, hc0_eq] at h00
      have hRe := congrArg Complex.re h00
      simp [sq] at hRe; linarith
    refine ⟨x, y, hNorm, ?_⟩
    rw [hXDecomp, hcZ_eq, hc0_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  -- Apply `hAntiForm` to `Q := LA0ᴴ * LA1` and `P := LA1 * LA0ᴴ`!
  have hDetSim := det_unitary_mul_adj_eq_one LA0 LA1 UA hL0L hL1L hUL hUR hSim
  have hQUnit : (LA0ᴴ * LA1)ᴴ * (LA0ᴴ * LA1) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc LA1ᴴ * LA0 * (LA0ᴴ * LA1) = LA1ᴴ * (LA0 * LA0ᴴ) * LA1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL0R, Matrix.mul_one, hL1L]
  have hQDet : (LA0ᴴ * LA1).det = 1 := by
    have h1 : (LA1ᴴ * LA0) * (LA0ᴴ * LA1) = 1 := by
      calc LA1ᴴ * LA0 * (LA0ᴴ * LA1) = LA1ᴴ * (LA0 * LA0ᴴ) * LA1 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL0R, Matrix.mul_one, hL1L]
    have h2 : (LA1ᴴ * LA0).det * (LA0ᴴ * LA1).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
    rw [hDetSim.1, one_mul] at h2; exact h2
  have hQAnti : (LA0ᴴ * LA1) * M1 = -(M1 * (LA0ᴴ * LA1)) := by
    calc (LA0ᴴ * LA1) * M1 = LA0ᴴ * (LA1 * M1 * LA1ᴴ) * LA1 := by
          simp only [Matrix.mul_assoc, hL1L, Matrix.mul_one]
      _ = LA0ᴴ * (-(LA0 * M1 * LA0ᴴ)) * LA1 := by
          have : LA1 * M1 * LA1ᴴ = -(LA0 * M1 * LA0ᴴ) := by rw [hS1, neg_neg]
          rw [this]
      _ = -((LA0ᴴ * LA0) * M1 * (LA0ᴴ * LA1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(M1 * (LA0ᴴ * LA1)) := by rw [hL0L, Matrix.one_mul]
  have hPUnit : (LA1 * LA0ᴴ)ᴴ * (LA1 * LA0ᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc LA0 * LA1ᴴ * (LA1 * LA0ᴴ) = LA0 * (LA1ᴴ * LA1) * LA0ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL1L, Matrix.mul_one, hL0R]
  have hPAnti : (LA1 * LA0ᴴ) * M1 = -(M1 * (LA1 * LA0ᴴ)) := by
    calc (LA1 * LA0ᴴ) * M1 = LA1 * (LA0ᴴ * M1 * LA0) * LA0ᴴ := by
          simp only [Matrix.mul_assoc, hL0R, Matrix.mul_one]
      _ = LA1 * (-(LA1ᴴ * M1 * LA1)) * LA0ᴴ := by rw [hSm1]
      _ = -((LA1 * LA1ᴴ) * M1 * (LA1 * LA0ᴴ)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(M1 * (LA1 * LA0ᴴ)) := by rw [hL1R, Matrix.one_mul]
  obtain ⟨xt, yt, hNormT, hQForm⟩ := hAntiForm (LA0ᴴ * LA1) hQUnit hQDet hQAnti
  obtain ⟨xs, ys, hNormS, hPForm⟩ := hAntiForm (LA1 * LA0ᴴ) hPUnit hDetSim.2 hPAnti
  -- Note `LA0 * (LA0ᴴ * LA1) * LA0ᴴ = LA1 * LA0ᴴ`!
  have hConjQP : LA0 * (LA0ᴴ * LA1) * LA0ᴴ = LA1 * LA0ᴴ := by
    calc LA0 * (LA0ᴴ * LA1) * LA0ᴴ = (LA0 * LA0ᴴ) * LA1 * LA0ᴴ := by simp only [Matrix.mul_assoc]
      _ = LA1 * LA0ᴴ := by rw [hL0R, Matrix.one_mul]
  -- Helper: any traceless diagonal matrix is `w • pauliZ`!
  have hDiagTr0_spanZ (D : QMat) (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0) (hDtr : D.trace = 0) :
      ∃ w : ℂ, D = w • pauliZ := by
    have h11 : D 1 1 = -D 0 0 := by
      have : D 0 0 + D 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hDtr
      linear_combination this
    refine ⟨D 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hD01, hD10, h11]
  -- Helper: for any `x, y : ℝ` with `x^2 + y^2 = 1` and `y ≠ 0`, `K(x, y) := (1 - 2 c2 x^2) Z - (2 c2 x y) M0`
  -- is NOT proportional to `x Z + y M0` (cross product = `-y ≠ 0`)!
  have hCrossNe (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) (hy : y ≠ 0) (μ : ℂ) :
      ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0 ≠
      μ • ((x : ℂ) • pauliZ + (y : ℂ) • M0) := by
    intro hEq
    have hTrZ0 : (pauliZ * M0).trace = 0 := by
      rw [hM0Def, Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul,
        Matrix.trace_smul, hM1tr, smul_zero]
    have hT0Z : (M0 * pauliZ).trace = 0 := by rw [Matrix.trace_mul_comm]; exact hTrZ0
    have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    have hZ := congrArg (fun M => (M * pauliZ).trace) hEq
    have h0 := congrArg (fun M => (M * M0).trace) hEq
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, pauliZ_sq, hM0Sq, hT0Z, hTrZ0, hT1, smul_eq_mul, mul_zero, sub_zero,
      add_zero, zero_add] at hZ h0
    have hCross : (y : ℂ) * ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) -
        (x : ℂ) * (-((2 * c2 * x * y : ℝ) : ℂ)) = 0 := by
      linear_combination ((y : ℂ) * hZ - (x : ℂ) * h0) / 2
    have hSimp : (y : ℂ) = 0 := by
      have : (y : ℂ) * ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) -
          (x : ℂ) * (-((2 * c2 * x * y : ℝ) : ℂ)) = (y : ℂ) := by
        push_cast; ring
      rwa [this] at hCross
    exact hy (Complex.ofReal_eq_zero.mp hSimp)
  -- Split into the 4 cases of `(yt = 0 / ≠ 0) × (ys = 0 / ≠ 0)`!
  by_cases hyt : yt = 0
  · by_cases hys : ys = 0
    · -- Case (0, 0): `Q = ±I • Z` and `P = ±I • Z` → `LA0 * Z * LA0ᴴ = ±Z` → `ClockP00`!
      have hxt : xt ^ 2 = 1 := by nlinarith [hNormT, hyt]
      have hxt_ne : (xt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hxt; norm_num at hxt)
      rw [hQForm, hPForm, hyt, hys] at hConjQP
      simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_smul, Matrix.smul_mul] at hConjQP
      have hZ : LA0 * pauliZ * LA0ᴴ = ((xs / xt : ℝ) : ℂ) • pauliZ := by
        have h1 : (Complex.I * (xt : ℂ)) • (LA0 * pauliZ * LA0ᴴ) = (Complex.I * (xs : ℂ)) • pauliZ := by
          simpa only [smul_smul] using hConjQP
        have h2 : LA0 * pauliZ * LA0ᴴ = ((xs : ℂ) / (xt : ℂ)) • pauliZ := by
          apply smul_right_injective _ (mul_ne_zero Complex.I_ne_zero hxt_ne)
          show (Complex.I * (xt : ℂ)) • (LA0 * pauliZ * LA0ᴴ) =
            (Complex.I * (xt : ℂ)) • (((xs : ℂ) / (xt : ℂ)) • pauliZ)
          rw [h1, smul_smul]; congr 1; field_simp [hxt_ne]
        simpa [Complex.ofReal_div] using h2
      apply hR00 (((xs / xt : ℝ) : ℂ))
      calc LA0ᴴ * pauliZ * LA0 = LA0ᴴ * (((xs / xt : ℝ) : ℂ) • (LA0 * pauliZ * LA0ᴴ)) * LA0 := by
            rw [hZ, smul_smul]
            have hxs : xs ^ 2 = 1 := by nlinarith [hNormS, hys]
            have hsq : (((xs / xt : ℝ) : ℂ) * ((xs / xt : ℝ) : ℂ)) = 1 := by
              norm_cast; field_simp [show xt ≠ 0 by intro h0; rw [h0] at hxt; norm_num at hxt]
              rw [hxs, hxt]
            rw [hsq, one_smul]
        _ = ((xs / xt : ℝ) : ℂ) • pauliZ := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            calc LA0ᴴ * (LA0 * pauliZ * LA0ᴴ) * LA0
                = (LA0ᴴ * LA0) * pauliZ * (LA0ᴴ * LA0) := by simp only [Matrix.mul_assoc]
              _ = pauliZ := by rw [hL0L, Matrix.one_mul, Matrix.mul_one]
    · -- Case (0, 1): `yt = 0`, `ys ≠ 0`!
      have hxt : xt ^ 2 = 1 := by nlinarith [hNormT, hyt]
      have hxt_ne : (xt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hxt; norm_num at hxt)
      -- From `hConjQP`: `LA0 * Z * LA0ᴴ = (1 / xt) • (xs Z + ys M0)`!
      have hL0ZL0H : LA0 * pauliZ * LA0ᴴ = ((1 / xt : ℝ) : ℂ) • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0) := by
        rw [hQForm, hPForm, hyt] at hConjQP
        simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul] at hConjQP
        apply smul_right_injective _ (mul_ne_zero Complex.I_ne_zero hxt_ne)
        show (Complex.I * (xt : ℂ)) • (LA0 * pauliZ * LA0ᴴ) =
          (Complex.I * (xt : ℂ)) • (((1 / xt : ℝ) : ℂ) • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0))
        rw [hConjQP, smul_smul, Complex.ofReal_div, Complex.ofReal_one]
        congr 1; field_simp [hxt_ne]
      -- From `hBwdDiag`: `LA0ᴴ * Kbwd * LA0` is diagonal traceless → `= w • Z`, so `Kbwd = w • (LA0 Z LA0ᴴ)`!
      let Kbwd : QMat := ((1 - 2 * c2 * xs ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * xs * ys : ℝ) : ℂ) • M0
      obtain ⟨h01, h10⟩ := hBwdDiag xs ys hPForm hNormS hys
      have hTrK : (LA0ᴴ * Kbwd * LA0).trace = 0 := by
        calc (LA0ᴴ * Kbwd * LA0).trace = (LA0 * (LA0ᴴ * Kbwd)).trace := Matrix.trace_mul_comm _ _
          _ = Kbwd.trace := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
          _ = 0 := by simp [Kbwd, Matrix.trace_sub, Matrix.trace_smul, pauliZ_trace, hM0tr]
      obtain ⟨w, hw⟩ := hDiagTr0_spanZ _ h01 h10 hTrK
      have hKbwdEq : Kbwd = (w * ((1 / xt : ℝ) : ℂ)) • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0) := by
        calc Kbwd = LA0 * (LA0ᴴ * Kbwd * LA0) * LA0ᴴ := by
              simp only [Matrix.mul_assoc, hL0R, Matrix.mul_one, ← Matrix.mul_assoc LA0 LA0ᴴ, Matrix.one_mul]
          _ = w • (LA0 * pauliZ * LA0ᴴ) := by rw [hw, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by rw [hL0ZL0H, smul_smul]
      exact hCrossNe xs ys hNormS hys (w * ((1 / xt : ℝ) : ℂ)) hKbwdEq
  · by_cases hys : ys = 0
    · -- Case (1, 0): `yt ≠ 0`, `ys = 0`!
      have hxs : xs ^ 2 = 1 := by nlinarith [hNormS, hys]
      have hxs_ne : (xs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hxs; norm_num at hxs)
      have hL0HZL0 : LA0ᴴ * pauliZ * LA0 = ((1 / xs : ℝ) : ℂ) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) := by
        have hRev : LA0ᴴ * (LA1 * LA0ᴴ) * LA0 = LA0ᴴ * LA1 := by
          simp only [Matrix.mul_assoc, hL0L, Matrix.mul_one]
        rw [hQForm, hPForm, hys] at hRev
        simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul] at hRev
        apply smul_right_injective _ (mul_ne_zero Complex.I_ne_zero hxs_ne)
        show (Complex.I * (xs : ℂ)) • (LA0ᴴ * pauliZ * LA0) =
          (Complex.I * (xs : ℂ)) • (((1 / xs : ℝ) : ℂ) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0))
        rw [hRev, smul_smul, Complex.ofReal_div, Complex.ofReal_one]
        congr 1; field_simp [hxs_ne]
      let Kfwd : QMat := ((1 - 2 * c2 * xt ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * xt * yt : ℝ) : ℂ) • M0
      obtain ⟨h01, h10⟩ := hFwdDiag xt yt hQForm hNormT hyt
      have hTrK : (LA0 * Kfwd * LA0ᴴ).trace = 0 := by
        calc (LA0 * Kfwd * LA0ᴴ).trace = (LA0ᴴ * (LA0 * Kfwd)).trace := Matrix.trace_mul_comm _ _
          _ = Kfwd.trace := by rw [← Matrix.mul_assoc, hL0L, Matrix.one_mul]
          _ = 0 := by simp [Kfwd, Matrix.trace_sub, Matrix.trace_smul, pauliZ_trace, hM0tr]
      obtain ⟨w, hw⟩ := hDiagTr0_spanZ _ h01 h10 hTrK
      have hKfwdEq : Kfwd = (w * ((1 / xs : ℝ) : ℂ)) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) := by
        calc Kfwd = LA0ᴴ * (LA0 * Kfwd * LA0ᴴ) * LA0 := by
              simp only [Matrix.mul_assoc, hL0L, Matrix.mul_one, ← Matrix.mul_assoc LA0ᴴ LA0, Matrix.one_mul]
          _ = w • (LA0ᴴ * pauliZ * LA0) := by rw [hw, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by rw [hL0HZL0, smul_smul]
      exact hCrossNe xt yt hNormT hyt (w * ((1 / xs : ℝ) : ℂ)) hKfwdEq
    · -- Case (1, 1): `yt ≠ 0` AND `ys ≠ 0`!
      -- Both `Q = I • (xt Z + yt M0)` and `Kfwd = (1 - 2 c2 xt^2) Z - 2 c2 xt yt M0` map under
      -- `LA0 · LA0ᴴ` into `span{Z, M0}` (`Q ↦ P`, `Kfwd ↦ w • Z`), and `Kfwd` & `Q` span `span{Z, M0}`
      -- (determinant `yt ≠ 0`), so `LA0 · LA0ᴴ` maps `span{Z, M0}` into `span{Z, M0}`, hence `LA0 * M1 * LA0ᴴ = ± M1`!
      let Kfwd : QMat := ((1 - 2 * c2 * xt ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * xt * yt : ℝ) : ℂ) • M0
      obtain ⟨h01, h10⟩ := hFwdDiag xt yt hQForm hNormT hyt
      have hTrK : (LA0 * Kfwd * LA0ᴴ).trace = 0 := by
        calc (LA0 * Kfwd * LA0ᴴ).trace = (LA0ᴴ * (LA0 * Kfwd)).trace := Matrix.trace_mul_comm _ _
          _ = Kfwd.trace := by rw [← Matrix.mul_assoc, hL0L, Matrix.one_mul]
          _ = 0 := by simp [Kfwd, Matrix.trace_sub, Matrix.trace_smul, pauliZ_trace, hM0tr]
      obtain ⟨w, hw⟩ := hDiagTr0_spanZ _ h01 h10 hTrK
      have hImg1 : LA0 * ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) * LA0ᴴ = (xs : ℂ) • pauliZ + (ys : ℂ) • M0 := by
        rw [hQForm, hPForm, Matrix.mul_smul, Matrix.smul_mul] at hConjQP
        exact smul_right_injective _ Complex.I_ne_zero hConjQP
      -- Solve for `LA0 * Z * LA0ᴴ` and `LA0 * M0 * LA0ᴴ` in `span{Z, M0}` using determinant `yt ≠ 0`!
      have hOrthM1 (N : QMat) (hN : ∃ a b : ℂ, N = a • pauliZ + b • M0) : (N * M1).trace = 0 := by
        rcases hN with ⟨a, b, rfl⟩
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul]
        have hTZ1 : (pauliZ * M1).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, 
            hM100.1, hM100.2]
          ring
        have hT01 : (M0 * M1).trace = 0 := by rw [hM0M1, Matrix.trace_smul, pauliZ_trace, smul_zero]
        rw [hTZ1, hT01, smul_zero, smul_zero, add_zero]
      have hZ_orth : (LA0 * pauliZ * LA0ᴴ * M1).trace = 0 := by
        have hComb : (yt : ℂ) • pauliZ = (yt : ℂ) • Kfwd + ((2 * c2 * xt * yt : ℝ) : ℂ) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) := by
          dsimp only [Kfwd]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        have hC : (LA0 * ((yt : ℂ) • pauliZ) * LA0ᴴ * M1).trace =
            (LA0 * ((yt : ℂ) • Kfwd + ((2 * c2 * xt * yt : ℝ) : ℂ) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0)) * LA0ᴴ * M1).trace :=
          congrArg (fun X => (LA0 * X * LA0ᴴ * M1).trace) hComb
        have hL1 : (LA0 * ((yt : ℂ) • pauliZ) * LA0ᴴ * M1).trace = (yt : ℂ) * (LA0 * pauliZ * LA0ᴴ * M1).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hR1 : (LA0 * ((yt : ℂ) • Kfwd + ((2 * c2 * xt * yt : ℝ) : ℂ) • ((xt : ℂ) • pauliZ + (yt : ℂ) • M0)) * LA0ᴴ * M1).trace =
            (yt : ℂ) * ((LA0 * Kfwd * LA0ᴴ) * M1).trace +
            ((2 * c2 * xt * yt : ℝ) : ℂ) * ((LA0 * ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) * LA0ᴴ) * M1).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        rw [hL1, hR1, hw, hImg1] at hC
        have h0a := hOrthM1 (w • pauliZ) ⟨w, 0, by simp⟩
        have h0b := hOrthM1 ((xs : ℂ) • pauliZ + (ys : ℂ) • M0) ⟨xs, ys, rfl⟩
        rw [h0a, h0b, mul_zero, mul_zero, add_zero] at hC
        exact (mul_eq_zero.mp hC).resolve_left (Complex.ofReal_ne_zero.mpr hyt)
      have hM0_orth : (LA0 * M0 * LA0ᴴ * M1).trace = 0 := by
        have hC : ((LA0 * ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) * LA0ᴴ) * M1).trace =
            (((xs : ℂ) • pauliZ + (ys : ℂ) • M0) * M1).trace := congrArg (fun X => (X * M1).trace) hImg1
        have hL1 : ((LA0 * ((xt : ℂ) • pauliZ + (yt : ℂ) • M0) * LA0ᴴ) * M1).trace =
            (xt : ℂ) * (LA0 * pauliZ * LA0ᴴ * M1).trace + (yt : ℂ) * (LA0 * M0 * LA0ᴴ * M1).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        rw [hL1, hZ_orth, mul_zero, zero_add] at hC
        have h0b := hOrthM1 ((xs : ℂ) • pauliZ + (ys : ℂ) • M0) ⟨xs, ys, rfl⟩
        rw [h0b] at hC
        exact (mul_eq_zero.mp hC).resolve_left (Complex.ofReal_ne_zero.mpr hyt)
      -- Hence `LA0ᴴ * M1 * LA0` is orthogonal to `1, Z, M0`, so `LA0ᴴ * M1 * LA0 = ε • M1` (`ε ∈ {+1, -1}`)!
      have hM1_conj : ∃ ε : ℂ, ε ^ 2 = 1 ∧ LA0ᴴ * M1 * LA0 = ε • M1 := by
        let N : QMat := LA0ᴴ * M1 * LA0
        have hNH : Nᴴ = N := by
          simp only [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM1H, Matrix.mul_assoc]
        have hNSq : N * N = 1 := by
          calc N * N = LA0ᴴ * M1 * (LA0 * LA0ᴴ) * M1 * LA0 := by simp only [N, Matrix.mul_assoc]
            _ = 1 := by rw [hL0R, Matrix.mul_one, Matrix.mul_assoc LA0ᴴ M1 M1, hM1Sq, Matrix.mul_one, hL0L]
        have hNtr : N.trace = 0 := by
          calc N.trace = (LA0 * (LA0ᴴ * M1)).trace := Matrix.trace_mul_comm _ _
            _ = M1.trace := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
            _ = 0 := hM1tr
        have hNZ : (N * pauliZ).trace = 0 := by
          calc (N * pauliZ).trace = (LA0 * (LA0ᴴ * M1 * LA0 * pauliZ) * LA0ᴴ).trace := by
                rw [Matrix.trace_mul_comm _ LA0ᴴ, ← Matrix.mul_assoc LA0ᴴ LA0, hL0L, Matrix.one_mul]
            _ = (M1 * (LA0 * pauliZ * LA0ᴴ)).trace := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc LA0 LA0ᴴ, hL0R, Matrix.one_mul]
            _ = (LA0 * pauliZ * LA0ᴴ * M1).trace := Matrix.trace_mul_comm _ _
            _ = 0 := hZ_orth
        have hN0 : (N * M0).trace = 0 := by
          calc (N * M0).trace = (LA0 * (LA0ᴴ * M1 * LA0 * M0) * LA0ᴴ).trace := by
                rw [Matrix.trace_mul_comm _ LA0ᴴ, ← Matrix.mul_assoc LA0ᴴ LA0, hL0L, Matrix.one_mul]
            _ = (M1 * (LA0 * M0 * LA0ᴴ)).trace := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc LA0 LA0ᴴ, hL0R, Matrix.one_mul]
            _ = (LA0 * M0 * LA0ᴴ * M1).trace := Matrix.trace_mul_comm _ _
            _ = 0 := hM0_orth
        have hN00 : N 0 0 = 0 ∧ N 1 1 = 0 := by
          have h1 : N 0 0 + N 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hNtr
          have h2 : N 0 0 - N 1 1 = 0 := by
            simpa [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, pauliZ] using hNZ
          exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
        have hM101 : M1 0 1 ≠ 0 := by
          intro h0
          have h10 : M1 1 0 = 0 := by
            have := congrFun (congrFun hM1H 1) 0; simp [Matrix.conjTranspose_apply, h0] at this; exact this.symm
          have h1 := congrFun (congrFun hM1Sq 0) 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, h0, h10] at h1
        have hM110 : M1 1 0 = star (M1 0 1) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM1H 1) 0).symm
        have hM1n : M1 0 1 * star (M1 0 1) = 1 := by
          have h1 := congrFun (congrFun hM1Sq 0) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, zero_mul, zero_add, hM110,
            Matrix.one_apply_eq] at h1; exact h1
        have hN10 : N 1 0 = star (N 0 1) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hNH 1) 0).symm
        have hM100_01 : M0 0 1 = Complex.I * M1 0 1 := by
          rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
        have hM100_10 : M0 1 0 = -Complex.I * star (M1 0 1) := by
          rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM110]; ring
        have hCrossN : N 0 1 * star (M1 0 1) = N 1 0 * M1 0 1 := by
          have h0 : (-Complex.I) * (N 0 1 * star (M1 0 1)) + Complex.I * (N 1 0 * M1 0 1) = 0 := by
            have := hN0
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
              hN00.1, hN00.2, hM100_01, hM100_10, zero_mul, zero_add, add_zero] at this
            linear_combination this
          have : Complex.I * (N 1 0 * M1 0 1 - N 0 1 * star (M1 0 1)) = 0 := by linear_combination h0
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)).symm
        let ε : ℂ := N 0 1 * star (M1 0 1)
        have hNeq : N = ε • M1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
              hN00.1, hN00.2, hM100.1, hM100.2, mul_zero, ε, hM110]
          · calc N 0 1 = N 0 1 * (M1 0 1 * star (M1 0 1)) := by rw [hM1n, mul_one]
              _ = N 0 1 * star (M1 0 1) * M1 0 1 := by ring
          · calc N 1 0 = N 1 0 * (M1 0 1 * star (M1 0 1)) := by rw [hM1n, mul_one]
              _ = (N 1 0 * M1 0 1) * star (M1 0 1) := by ring
              _ = N 0 1 * star (M1 0 1) * star (M1 0 1) := by rw [← hCrossN]
        have hε2 : ε ^ 2 = 1 := by
          have h1 := congrFun (congrFun hNSq 0) 0
          rw [hNeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM1Sq] at h1
          simpa [sq] using h1
        exact ⟨ε, hε2, hNeq⟩
      obtain ⟨ε, hε2, hM1c⟩ := hM1_conj
      have hTrEq : LA1.trace = LA0.trace := (det_eq_of_unitary_sim LA0 LA1 UA hUL hUR hSim).1
      rcases sq_eq_one_iff.mp hε2 with rfl | rfl
      · -- `ε = +1`: `LA0` commutes with `M1`, so `LA1 = LA0 * Q` anticommutes with `M1`, hence `Tr(LA1) = 0`,
        -- hence `Tr(LA0) = 0`, hence `LA0 = μ • M1`, hence `LA0ᴴ * Z * LA0 = -Z` (`ClockP00`)!
        have hCommL0 : Commute LA0 M1 := by
          show LA0 * M1 = M1 * LA0
          calc LA0 * M1 = LA0 * (LA0ᴴ * M1 * LA0) := by rw [hM1c, one_smul]
            _ = (LA0 * LA0ᴴ) * M1 * LA0 := by simp only [Matrix.mul_assoc]
            _ = M1 * LA0 := by rw [hL0R, Matrix.one_mul]
        have hL1AntiM1 : M1 * LA1 * M1 = -LA1 := by
          have hL1 : LA0 * (LA0ᴴ * LA1) = LA1 := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
          calc M1 * LA1 * M1 = M1 * (LA0 * (LA0ᴴ * LA1)) * M1 := by rw [hL1]
            _ = (M1 * LA0) * ((LA0ᴴ * LA1) * M1) := by simp only [Matrix.mul_assoc]
            _ = (LA0 * M1) * (-(M1 * (LA0ᴴ * LA1))) := by rw [← hCommL0.eq, hQAnti]
            _ = -(LA0 * (M1 * M1) * (LA0ᴴ * LA1)) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -LA1 := by rw [hM1Sq, Matrix.mul_one, hL1]
        have hTr1 : LA1.trace = 0 := by
          have hT : LA1.trace = -LA1.trace := by
            calc LA1.trace = (LA1 * (M1 * M1)).trace := by rw [hM1Sq, Matrix.mul_one]
              _ = (M1 * LA1 * M1).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
              _ = -LA1.trace := by rw [hL1AntiM1, Matrix.trace_neg]
          linear_combination hT / 2
        have hTr0 : LA0.trace = 0 := hTrEq.symm.trans hTr1
        have hNonScM1 : ∀ c : ℂ, M1 ≠ c • (1 : QMat) := by
          intro c hEq
          have h00 := congrFun (congrFun hEq 0) 0; simp [hM100.1] at h00
          rw [← h00, zero_smul] at hEq
          have h1 := congrFun (congrFun hM1Sq 0) 0; simp [hEq] at h1
        obtain ⟨_, _, _, _, _, _, hSpanM1⟩ := qmat_nonscalar_herm_involution M1 hM1H hNonScM1
        obtain ⟨α, β, hL0⟩ := (hSpanM1 LA0).mp hCommL0
        have hα0 : α = 0 := by
          have hT := hTr0; rw [hL0, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hM1tr,
            smul_zero, add_zero] at hT
          have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
          rw [hT1, smul_eq_mul] at hT; linear_combination hT / 2
        have hL0β : LA0 = β • M1 := by simpa [hα0] using hL0
        have hβNorm : star β * β = 1 := by
          have h1 := congrFun (congrFun hL0L 0) 0
          rw [hL0β, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM1H, hM1Sq] at h1
          simpa using h1
        apply hR00 (-1)
        rw [hL0β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, mul_comm β (star β), hβNorm, one_smul, hM1AntiZ,
          Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one, neg_one_smul]
      · -- `ε = -1`: `LA0` anticommutes with `M1`, so `Tr(LA0) = 0`, hence `Tr(LA1) = 0`, and
        -- `LA1 = LA0 * Q` commutes with `M1`, hence `LA1 = μ • M1`, hence `LA1ᴴ * Z * LA1 = -Z` (`ClockP11`)!
        have hL0AntiM1 : M1 * LA0 * M1 = -LA0 := by
          calc M1 * LA0 * M1 = (LA0 * LA0ᴴ) * M1 * LA0 * M1 := by rw [hL0R, Matrix.one_mul]
            _ = LA0 * (LA0ᴴ * M1 * LA0) * M1 := by simp only [Matrix.mul_assoc]
            _ = LA0 * (-M1) * M1 := by rw [hM1c, neg_one_smul]
            _ = -(LA0 * (M1 * M1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = -LA0 := by rw [hM1Sq, Matrix.mul_one]
        have hTr0 : LA0.trace = 0 := by
          have hT : LA0.trace = -LA0.trace := by
            calc LA0.trace = (LA0 * (M1 * M1)).trace := by rw [hM1Sq, Matrix.mul_one]
              _ = (M1 * LA0 * M1).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
              _ = -LA0.trace := by rw [hL0AntiM1, Matrix.trace_neg]
          linear_combination hT / 2
        have hTr1 : LA1.trace = 0 := hTrEq.trans hTr0
        have hCommL1 : Commute LA1 M1 := by
          show LA1 * M1 = M1 * LA1
          have hL1 : LA0 * (LA0ᴴ * LA1) = LA1 := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
          have hL0M1 : LA0 * M1 = -(M1 * LA0) := by
            calc LA0 * M1 = -(M1 * LA0 * M1) * M1 := by rw [hL0AntiM1, neg_neg]
              _ = -(M1 * LA0 * (M1 * M1)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
              _ = -(M1 * LA0) := by rw [hM1Sq, Matrix.mul_one]
          calc LA1 * M1 = (LA0 * (LA0ᴴ * LA1)) * M1 := by rw [hL1]
            _ = LA0 * ((LA0ᴴ * LA1) * M1) := by simp only [Matrix.mul_assoc]
            _ = LA0 * (-(M1 * (LA0ᴴ * LA1))) := by rw [hQAnti]
            _ = -(LA0 * M1) * (LA0ᴴ * LA1) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = M1 * LA1 := by rw [hL0M1, neg_neg, Matrix.mul_assoc, hL1]
        have hNonScM1 : ∀ c : ℂ, M1 ≠ c • (1 : QMat) := by
          intro c hEq
          have h00 := congrFun (congrFun hEq 0) 0; simp [hM100.1] at h00
          rw [← h00, zero_smul] at hEq
          have h1 := congrFun (congrFun hM1Sq 0) 0; simp [hEq] at h1
        obtain ⟨_, _, _, _, _, _, hSpanM1⟩ := qmat_nonscalar_herm_involution M1 hM1H hNonScM1
        obtain ⟨α, β, hL1⟩ := (hSpanM1 LA1).mp hCommL1
        have hα0 : α = 0 := by
          have hT := hTr1; rw [hL1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hM1tr,
            smul_zero, add_zero] at hT
          have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
          rw [hT1, smul_eq_mul] at hT; linear_combination hT / 2
        have hL1β : LA1 = β • M1 := by simpa [hα0] using hL1
        have hβNorm : star β * β = 1 := by
          have h1 := congrFun (congrFun hL1L 0) 0
          rw [hL1β, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM1H, hM1Sq] at h1
          simpa using h1
        apply hR11 (-1)
        rw [hL1β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, mul_comm β (star β), hβNorm, one_smul, hM1AntiZ,
          Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one, neg_one_smul]

/-- Standalone pure `2×2` sign & `K`-formula table for both Branch 1 and Branch 2 of Micro-Case M1. -/
private lemma m1_split_branch_table
    (U0r U1r U0s U1s : QMat)
    (hU0r : U0rᴴ * U0r = 1) (hU1r : U1rᴴ * U1r = 1)
    (hU0s : U0sᴴ * U0s = 1) (hU1s : U1sᴴ * U1s = 1)
    (hK0 : ∀ OA : QMat,
      ((U0rᴴ * OA * U0r - U1rᴴ * OA * U1r) - (U0sᴴ * OA * U0s - U1sᴴ * OA * U1s)) 0 1 = 0)
    (hDich :
      (U0r 0 1 = 0 ∧ U0r 1 0 = 0 ∧ U1s 0 1 = 0 ∧ U1s 1 0 = 0 ∧
        U1r 0 0 = 0 ∧ U1r 1 1 = 0 ∧ U0s 0 0 = 0 ∧ U0s 1 1 = 0 ∧
        U0r 1 1 ^ 2 = -(U0r 0 0 ^ 2)) ∨
      (U0r 0 0 = 0 ∧ U0r 1 1 = 0 ∧ U1s 0 0 = 0 ∧ U1s 1 1 = 0 ∧
        U1r 0 1 = 0 ∧ U1r 1 0 = 0 ∧ U0s 0 1 = 0 ∧ U0s 1 0 = 0 ∧
        U1r 1 1 ^ 2 = -(U1r 0 0 ^ 2))) :
    ∃ (M0 M1 M1p : QMat) (c2 : ℝ),
      0 ≤ c2 ∧ c2 ≤ 1 ∧
      M1ᴴ = M1 ∧ M1 * M1 = 1 ∧ M1 * pauliZ = -(pauliZ * M1) ∧
      M0 = Complex.I • (pauliZ * M1) ∧
      M1p 0 1 ≠ 0 ∧
      (∀ O : QMat, (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 0 1 = ((O * M1).trace) * M1p 0 1 ∧
                   (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 1 0 = ((O * M1).trace) * M1p 1 0 ∧
                   (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 0 0 + (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 1 1 = 0) ∧
      (∀ O : QMat, (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 0 1 = ((O * M1).trace) * M1p 0 1 ∧
                   (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 1 0 = ((O * M1).trace) * M1p 1 0 ∧
                   (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 0 0 + (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 1 1 = 0) ∧
      (∀ (x y : ℝ) (Q : QMat),
        Q = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) → x ^ 2 + y ^ 2 = 1 →
        let A0 := pauliZ
        let A1 := Qᴴ * pauliZ * Q
        let K : QMat := (U0rᴴ * A0 * U0r + U1rᴴ * A1 * U1r) + Q * (U0sᴴ * A0 * U0s + U1sᴴ * A1 * U1s) * Qᴴ
        ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          K = ((sgn * 4 * y ^ 2 : ℝ) : ℂ) •
            (((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0)) := by
  have hDiagNorm (U : QMat) (hU : Uᴴ * U = 1) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) :
      star (U 0 0) * U 0 0 = 1 ∧ star (U 1 1) * U 1 1 = 1 := by
    have h00 := congrFun (congrFun hU 0) 0
    have h11 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10,
      star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h00 h11
    exact ⟨h00, h11⟩
  have hOffNorm (U : QMat) (hU : Uᴴ * U = 1) (h00 : U 0 0 = 0) (h11 : U 1 1 = 0) :
      star (U 1 0) * U 1 0 = 1 ∧ star (U 0 1) * U 0 1 = 1 := by
    have h0 := congrFun (congrFun hU 0) 0
    have h1 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11,
      star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h0 h1
    exact ⟨h0, h1⟩
  have hUnitSqrt (z : ℂ) (hz : star z * z = 1) : ∃ w : ℂ, star w * w = 1 ∧ w * w = z := by
    have hNorm : ‖z‖ = 1 := by
      have hns : Complex.normSq z = 1 := by
        have : (Complex.normSq z : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self]; exact hz
        exact_mod_cast this
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have : z.re ^ 2 + z.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hns
      rw [this, Real.sqrt_one]
    let θ : ℝ := Complex.arg z
    let w : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    refine ⟨w, ?_, ?_⟩
    · simp only [w, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp only [w, ← Complex.exp_add]
      have hSum : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
          (θ : ℂ) * Complex.I := by push_cast; ring
      rw [hSum]
      simpa [hNorm] using Complex.norm_mul_exp_arg_mul_I z
  -- Helper proving the core algebraic consequences from `(M0, M1, w)` once `hM1Sq, hM1AntiZ` are in hand:
  have hM0Props (w : ℂ) (hwUnit : star w * w = 1) :
      let M1 : QMat := Matrix.of ![![0, w], ![star w, 0]]
      let M0 : QMat := Complex.I • (pauliZ * M1)
      M1ᴴ = M1 ∧ M1 * M1 = 1 ∧ M1 * pauliZ = -(pauliZ * M1) ∧
      M0 0 0 = 0 ∧ M0 1 1 = 0 ∧ M0 0 1 = Complex.I * w ∧ M0 1 0 = -Complex.I * star w ∧
      M0ᴴ = M0 ∧ M0 * M0 = 1 ∧ M0 * pauliZ = -(pauliZ * M0) ∧ M0 * M1 = -(M1 * M0) := by
    intro M1 M0
    have hM1H : M1ᴴ = M1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M1]
    have hM1Sq : M1 * M1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, M1, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
          mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination hwUnit
      · exact hwUnit
    have hM1AntiZ : M1 * pauliZ = -(pauliZ * M1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, M1, pauliZ, Matrix.mul_apply, Matrix.neg_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    have hM0_00 : M0 0 0 = 0 := by simp [M0, M1, pauliZ]
    have hM0_11 : M0 1 1 = 0 := by simp [M0, M1, pauliZ]
    have hM0_01 : M0 0 1 = Complex.I * w := by simp [M0, M1, pauliZ]
    have hM0_10 : M0 1 0 = -Complex.I * star w := by simp [M0, M1, pauliZ]
    have hM0H : M0ᴴ = M0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM0_00, hM0_11, hM0_01, hM0_10]
    have hM0Sq : M0 * M0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
          hM0_00, hM0_11, hM0_01, hM0_10, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination -(w * star w) * Complex.I_mul_I + hwUnit
      · linear_combination -(w * star w) * Complex.I_mul_I + hwUnit
    have hM0AntiZ : M0 * pauliZ = -(pauliZ * M0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hM0_00, hM0_11, hM0_01, hM0_10] <;> ring
    have hM0AntiM1 : M0 * M1 = -(M1 * M0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two,
          M1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hM0_00, hM0_11, hM0_01, hM0_10] <;> ring
    exact ⟨hM1H, hM1Sq, hM1AntiZ, hM0_00, hM0_11, hM0_01, hM0_10, hM0H, hM0Sq, hM0AntiZ, hM0AntiM1⟩
  have hQProps (M0 M1 : QMat) (hM0H : M0ᴴ = M0) (hM0Sq : M0 * M0 = 1)
      (hM0AntiZ : M0 * pauliZ = -(pauliZ * M0)) (hM1AntiZ : M1 * pauliZ = -(pauliZ * M1))
      (hM0AntiM1 : M0 * M1 = -(M1 * M0)) (x y : ℝ) (Q : QMat)
      (hQ : Q = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0)) (hxy : x ^ 2 + y ^ 2 = 1) :
      Qᴴ = -Q ∧ Q * Qᴴ = 1 ∧
      Qᴴ * pauliZ * Q = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • M0 ∧
      Q * pauliZ * Qᴴ = Qᴴ * pauliZ * Q ∧ Q * M1 * Qᴴ = -M1 := by
    have hQH : Qᴴ = -Q := by
      rw [hQ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, pauliZ_herm, hM0H, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, neg_smul]
    have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; norm_num
    have hxyC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
    have hQMulQH : Q * Qᴴ = 1 := by
      rw [hQH, hQ]
      calc (Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0)) *
            (-(Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0)))
          = (-(Complex.I * Complex.I)) • (((x : ℂ) • pauliZ + (y : ℂ) • M0) *
              ((x : ℂ) • pauliZ + (y : ℂ) • M0)) := by
            simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul]
        _ = 1 := by
            rw [hI, one_smul]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, 
              pauliZ_sq, hM0Sq, hM0AntiZ, smul_neg]
            ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
            linear_combination (1 : QMat) i j * hxyC
    have hA1 : Qᴴ * pauliZ * Q = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • M0 := by
      have hZMZ : pauliZ * M0 * pauliZ = -M0 := by
        rw [Matrix.mul_assoc, hM0AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
      have hZM0 : pauliZ * (M0 * M0) = pauliZ := by rw [hM0Sq, Matrix.mul_one]
      rw [hQH, hQ]
      calc -(Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0)) * pauliZ *
            (Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0))
          = (-(Complex.I * Complex.I)) • (((x : ℂ) • pauliZ + (y : ℂ) • M0) * pauliZ *
              ((x : ℂ) • pauliZ + (y : ℂ) • M0)) := by
            simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, smul_neg]
        _ = (((x : ℂ) • (1 : QMat) - (y : ℂ) • (pauliZ * M0)) * ((x : ℂ) • pauliZ + (y : ℂ) • M0)) := by
            rw [hI, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, pauliZ_sq,
              hM0AntiZ, smul_neg, sub_eq_add_neg]
        _ = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • M0 := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, 
              Matrix.one_mul, hZMZ,
              Matrix.mul_assoc pauliZ M0 M0, hZM0]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul]; push_cast; ring
    have hQZ : Q * pauliZ * Qᴴ = Qᴴ * pauliZ * Q := by
      rw [hQH]; simp only [Matrix.mul_neg, Matrix.neg_mul]
    have hQM1 : Q * M1 * Qᴴ = -M1 := by
      have hZAntiM1 : pauliZ * M1 = -(M1 * pauliZ) := by rw [hM1AntiZ, neg_neg]
      have hAnti : Q * M1 = -(M1 * Q) := by
        rw [hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          hZAntiM1, hM0AntiM1]
        ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      calc Q * M1 * Qᴴ = -(M1 * Q) * Qᴴ := by rw [hAnti]
        _ = -(M1 * (Q * Qᴴ)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -M1 := by rw [hQMulQH, Matrix.mul_one]
    exact ⟨hQH, hQMulQH, hA1, hQZ, hQM1⟩
  rcases hDich with
    ⟨hU0r01, hU0r10, hU1s01, hU1s10, hU1r00, hU1r11, hU0s00, hU0s11, hSphase⟩ |
    ⟨hU0r00, hU0r11, hU1s00, hU1s11, hU1r01, hU1r10, hU0s01, hU0s10, hSphase⟩
  · -- Branch 1
    have hn0r := hDiagNorm U0r hU0r hU0r01 hU0r10
    have hn1s := hDiagNorm U1s hU1s hU1s01 hU1s10
    have hn1r := hOffNorm U1r hU1r hU1r00 hU1r11
    have hn0s := hOffNorm U0s hU0s hU0s00 hU0s11
    let α : ℂ := star (U0r 0 0) * U0r 1 1
    let α1s : ℂ := star (U1s 0 0) * U1s 1 1
    let β : ℂ := star (U1r 1 0) * U1r 0 1
    let β0s : ℂ := star (U0s 1 0) * U0s 0 1
    have hα_unit : star α * α = 1 := by
      simp only [α, star_mul', star_star]
      calc U0r 0 0 * star (U0r 1 1) * (star (U0r 0 0) * U0r 1 1)
          = (star (U0r 0 0) * U0r 0 0) * (star (U0r 1 1) * U0r 1 1) := by ring
        _ = 1 := by rw [hn0r.1, hn0r.2, mul_one]
    have hβ_unit : star β * β = 1 := by
      simp only [β, star_mul', star_star]
      calc U1r 1 0 * star (U1r 0 1) * (star (U1r 1 0) * U1r 0 1)
          = (star (U1r 1 0) * U1r 1 0) * (star (U1r 0 1) * U1r 0 1) := by ring
        _ = 1 := by rw [hn1r.1, hn1r.2, mul_one]
    have hα_sq : α ^ 2 = -1 := by
      calc α ^ 2 = (star (U0r 0 0)) ^ 2 * (U0r 1 1) ^ 2 := by dsimp only [α]; ring
        _ = (star (U0r 0 0)) ^ 2 * (-(U0r 0 0 ^ 2)) := by rw [hSphase]
        _ = -((star (U0r 0 0) * U0r 0 0) ^ 2) := by ring
        _ = -1 := by rw [hn0r.1]; ring
    have hα_star : star α = -α := by
      calc star α = star α * (-α ^ 2) := by rw [hα_sq, neg_neg, mul_one]
        _ = -(star α * α) * α := by ring
        _ = -α := by rw [hα_unit, neg_one_mul]
    have hK0_rel : α1s = -α ∧ β0s = -β := by
      have hE01 := hK0 (Matrix.single 0 1 (1 : ℂ))
      have hE10 := hK0 (Matrix.single 1 0 (1 : ℂ))
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.single_apply, hU0r01, hU0r10, hU1s01, hU1s10, hU1r00, hU1r11, hU0s00, hU0s11,
        star_zero, mul_zero, zero_mul, add_zero, zero_add, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte, mul_one] at hE01 hE10
      exact ⟨by linear_combination hE01, by linear_combination -hE10⟩
    have hProdUnit : star (star α * β) * (star α * β) = 1 := by
      simp only [star_mul', star_star]
      calc α * star β * (star α * β) = (star α * α) * (star β * β) := by ring
        _ = 1 := by rw [hα_unit, hβ_unit, mul_one]
    obtain ⟨w, hwUnit, hwSq⟩ := hUnitSqrt (star α * β) hProdUnit
    let M1 : QMat := Matrix.of ![![0, w], ![star w, 0]]
    let M1p : QMat := Matrix.of ![![0, α * w], ![star (α * w), 0]]
    let M0 : QMat := Complex.I • (pauliZ * M1)
    obtain ⟨hM1H, hM1Sq, hM1AntiZ, hM0_00, hM0_11, hM0_01, hM0_10, hM0H', hM0Sq', hM0AntiZ', hM0AntiM1'⟩ :=
      hM0Props w hwUnit
    change M0 0 0 = 0 at hM0_00
    change M0 1 1 = 0 at hM0_11
    change M0 0 1 = Complex.I * w at hM0_01
    change M0 1 0 = -Complex.I * star w at hM0_10
    change M0ᴴ = M0 at hM0H'
    change M0 * M0 = 1 at hM0Sq'
    change M0 * pauliZ = -(pauliZ * M0) at hM0AntiZ'
    change M0 * M1 = -(M1 * M0) at hM0AntiM1'
    have hM1p01 : M1p 0 1 ≠ 0 := by
      simp only [M1p, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_ne_zero (fun h0 => by rw [h0] at hα_unit; simp at hα_unit)
        (fun h0 => by rw [h0] at hwUnit; simp at hwUnit)
    have hβw : β * star w = α * w := by
      calc β * star w = α * (star α * β) * star w := by rw [← mul_assoc, mul_comm α (star α), hα_unit, one_mul]
        _ = α * (w * w) * star w := by rw [← hwSq]
        _ = α * w * (star w * w) := by ring
        _ = α * w := by rw [hwUnit, mul_one]
    have hConj0r (O : QMat) :
        (U0rᴴ * O * U0r) 0 0 = O 0 0 ∧ (U0rᴴ * O * U0r) 1 1 = O 1 1 ∧
        (U0rᴴ * O * U0r) 0 1 = α * O 0 1 ∧ (U0rᴴ * O * U0r) 1 0 = star α * O 1 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU0r01, hU0r10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, α, star_mul', star_star]
      · calc star (U0r 0 0) * O 0 0 * U0r 0 0 = (star (U0r 0 0) * U0r 0 0) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn0r.1, one_mul]
      · calc star (U0r 1 1) * O 1 1 * U0r 1 1 = (star (U0r 1 1) * U0r 1 1) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn0r.2, one_mul]
      · ring
      · ring
    have hConj1s (O : QMat) :
        (U1sᴴ * O * U1s) 0 0 = O 0 0 ∧ (U1sᴴ * O * U1s) 1 1 = O 1 1 ∧
        (U1sᴴ * O * U1s) 0 1 = -α * O 0 1 ∧ (U1sᴴ * O * U1s) 1 0 = -star α * O 1 0 := by
      have hstar : star α1s = -star α := by rw [hK0_rel.1, star_neg]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU1s01, hU1s10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · calc star (U1s 0 0) * O 0 0 * U1s 0 0 = (star (U1s 0 0) * U1s 0 0) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn1s.1, one_mul]
      · calc star (U1s 1 1) * O 1 1 * U1s 1 1 = (star (U1s 1 1) * U1s 1 1) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn1s.2, one_mul]
      · calc star (U1s 0 0) * O 0 1 * U1s 1 1 = α1s * O 0 1 := by dsimp only [α1s]; ring
          _ = -α * O 0 1 := by rw [hK0_rel.1]
      · calc star (U1s 1 1) * O 1 0 * U1s 0 0 = star α1s * O 1 0 := by
                simp only [α1s, star_mul', star_star]; ring
          _ = -star α * O 1 0 := by rw [hstar]
    have hConj1r (O : QMat) :
        (U1rᴴ * O * U1r) 0 0 = O 1 1 ∧ (U1rᴴ * O * U1r) 1 1 = O 0 0 ∧
        (U1rᴴ * O * U1r) 0 1 = β * O 1 0 ∧ (U1rᴴ * O * U1r) 1 0 = star β * O 0 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU1r00, hU1r11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, β, star_mul', star_star]
      · calc star (U1r 1 0) * O 1 1 * U1r 1 0 = (star (U1r 1 0) * U1r 1 0) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn1r.1, one_mul]
      · calc star (U1r 0 1) * O 0 0 * U1r 0 1 = (star (U1r 0 1) * U1r 0 1) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn1r.2, one_mul]
      · ring
      · ring
    have hConj0s (O : QMat) :
        (U0sᴴ * O * U0s) 0 0 = O 1 1 ∧ (U0sᴴ * O * U0s) 1 1 = O 0 0 ∧
        (U0sᴴ * O * U0s) 0 1 = -β * O 1 0 ∧ (U0sᴴ * O * U0s) 1 0 = -star β * O 0 1 := by
      have hstar : star β0s = -star β := by rw [hK0_rel.2, star_neg]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU0s00, hU0s11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · calc star (U0s 1 0) * O 1 1 * U0s 1 0 = (star (U0s 1 0) * U0s 1 0) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn0s.1, one_mul]
      · calc star (U0s 0 1) * O 0 0 * U0s 0 1 = (star (U0s 0 1) * U0s 0 1) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn0s.2, one_mul]
      · calc star (U0s 1 0) * O 1 0 * U0s 0 1 = β0s * O 1 0 := by dsimp only [β0s]; ring
          _ = -β * O 1 0 := by rw [hK0_rel.2]
      · calc star (U0s 0 1) * O 0 1 * U0s 1 0 = star β0s * O 0 1 := by
                simp only [β0s, star_mul', star_star]; ring
          _ = -star β * O 0 1 := by rw [hstar]
    have hTrM1 (O : QMat) : (O * M1).trace = O 0 1 * star w + O 1 0 * w := by
      simp [M1, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    have hβ_eq : β = α * (w * w) := by
      calc β = α * (star α * β) := by rw [← mul_assoc, mul_comm α (star α), hα_unit, one_mul]
        _ = α * (w * w) := by rw [hwSq]
    have hβs_eq : star β = star α * (star w * star w) := by
      rw [hβ_eq]; simp only [star_mul']
    refine ⟨M0, M1, M1p, 1 / 2, by norm_num, by norm_num, hM1H, hM1Sq, hM1AntiZ, rfl, hM1p01,
      ?_, ?_, ?_⟩
    · intro O
      have c0 := hConj0r O; have cs := hConj0s O
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.sub_apply, c0.2.2.1, cs.2.2.1, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβ_eq]
        linear_combination -(α * O 0 1) * hwUnit
      · simp only [Matrix.sub_apply, c0.2.2.2, cs.2.2.2, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβs_eq, star_mul']
        linear_combination -(star α * O 1 0) * hwUnit
      · simp only [Matrix.sub_apply, c0.1, c0.2.1, cs.1, cs.2.1]; ring
    · intro O
      have c1 := hConj1r O; have cs := hConj1s O
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.sub_apply, c1.2.2.1, cs.2.2.1, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβ_eq]
        linear_combination -(α * O 0 1) * hwUnit
      · simp only [Matrix.sub_apply, c1.2.2.2, cs.2.2.2, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβs_eq, star_mul']
        linear_combination -(star α * O 1 0) * hwUnit
      · simp only [Matrix.sub_apply, c1.1, c1.2.1, cs.1, cs.2.1]; ring
    · intro x y Q hQ hxy
      refine ⟨1, Or.inl rfl, ?_⟩
      obtain ⟨_, _, hA1, hQZ, hQM1⟩ := hQProps M0 M1 hM0H' hM0Sq' hM0AntiZ' hM1AntiZ hM0AntiM1' x y Q hQ hxy
      have h0rZ : U0rᴴ * pauliZ * U0r = pauliZ := by
        have c := hConj0r pauliZ
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, c.1, c.2.1, c.2.2.1, c.2.2.2] <;>
          simp [pauliZ]
      have h0sZ : U0sᴴ * pauliZ * U0s = -pauliZ := by
        have c := hConj0s pauliZ
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, c.1, c.2.1, c.2.2.1, c.2.2.2] <;>
          simp [pauliZ]
      have h1rA1 := hConj1r (Qᴴ * pauliZ * Q)
      have h1sA1 := hConj1s (Qᴴ * pauliZ * Q)
      have hA1_00 : (Qᴴ * pauliZ * Q) 0 0 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) := by rw [hA1]; simp [pauliZ, hM0_00]
      have hA1_11 : (Qᴴ * pauliZ * Q) 1 1 = -((x ^ 2 - y ^ 2 : ℝ) : ℂ) := by rw [hA1]; simp [pauliZ, hM0_11]
      have hA1_01 : (Qᴴ * pauliZ * Q) 0 1 = ((2 * x * y : ℝ) : ℂ) * (Complex.I * w) := by rw [hA1]; simp [pauliZ, hM0_01]
      have hA1_10 : (Qᴴ * pauliZ * Q) 1 0 = ((2 * x * y : ℝ) : ℂ) * (-Complex.I * star w) := by rw [hA1]; simp [pauliZ, hM0_10]
      let R_r : QMat := U0rᴴ * pauliZ * U0r + U1rᴴ * (Qᴴ * pauliZ * Q) * U1r
      let R_s : QMat := U0sᴴ * pauliZ * U0s + U1sᴴ * (Qᴴ * pauliZ * Q) * U1s
      have hxyC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
      have hβs_w : star β * w = -(α * star w) := by
        calc star β * w = star α * (star w * star w) * w := by rw [hβs_eq]
          _ = (-α) * star w * (star w * w) := by rw [hα_star]; ring
          _ = -(α * star w) := by rw [hwUnit]; ring
      have hRr : R_r = ((2 * y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • ((-(Complex.I * α)) • M1) := by
        dsimp only [R_r]; rw [h0rZ]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            h1rA1.1, h1rA1.2.1, h1rA1.2.2.1, h1rA1.2.2.2, hA1_00, hA1_11, hA1_01, hA1_10];
           simp only [pauliZ, M1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, add_zero, zero_add])
        · push_cast; linear_combination -hxyC
        · push_cast; linear_combination -(2 * (x : ℂ) * (y : ℂ) * Complex.I) * hβw
        · push_cast; linear_combination (2 * (x : ℂ) * (y : ℂ) * Complex.I) * hβs_w
        · push_cast; linear_combination hxyC
      have hRs : R_s = ((-2 * y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • ((-(Complex.I * α)) • M1) := by
        dsimp only [R_s]; rw [h0sZ]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.neg_apply, h1sA1.1, h1sA1.2.1, h1sA1.2.2.1, h1sA1.2.2.2, hA1_00, hA1_11,
            hA1_01, hA1_10];
           simp only [pauliZ, M1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, add_zero, zero_add])
        · push_cast; linear_combination hxyC
        · push_cast; ring
        · push_cast; linear_combination (2 * (x : ℂ) * (y : ℂ) * Complex.I * star w) * hα_star
        · push_cast; linear_combination -hxyC
      change R_r + Q * R_s * Qᴴ = _
      rw [hRr, hRs]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQZ, hA1, hQM1]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; linear_combination 2 * (y : ℂ) ^ 2 * pauliZ i j * hxyC
  · -- Branch 2
    have hn1r := hDiagNorm U1r hU1r hU1r01 hU1r10
    have hn0s := hDiagNorm U0s hU0s hU0s01 hU0s10
    have hn0r := hOffNorm U0r hU0r hU0r00 hU0r11
    have hn1s := hOffNorm U1s hU1s hU1s00 hU1s11
    let α : ℂ := star (U1r 0 0) * U1r 1 1
    let α0s : ℂ := star (U0s 0 0) * U0s 1 1
    let β : ℂ := star (U0r 1 0) * U0r 0 1
    let β1s : ℂ := star (U1s 1 0) * U1s 0 1
    have hα_unit : star α * α = 1 := by
      simp only [α, star_mul', star_star]
      calc U1r 0 0 * star (U1r 1 1) * (star (U1r 0 0) * U1r 1 1)
          = (star (U1r 0 0) * U1r 0 0) * (star (U1r 1 1) * U1r 1 1) := by ring
        _ = 1 := by rw [hn1r.1, hn1r.2, mul_one]
    have hβ_unit : star β * β = 1 := by
      simp only [β, star_mul', star_star]
      calc U0r 1 0 * star (U0r 0 1) * (star (U0r 1 0) * U0r 0 1)
          = (star (U0r 1 0) * U0r 1 0) * (star (U0r 0 1) * U0r 0 1) := by ring
        _ = 1 := by rw [hn0r.1, hn0r.2, mul_one]
    have hα_sq : α ^ 2 = -1 := by
      calc α ^ 2 = (star (U1r 0 0)) ^ 2 * (U1r 1 1) ^ 2 := by dsimp only [α]; ring
        _ = (star (U1r 0 0)) ^ 2 * (-(U1r 0 0 ^ 2)) := by rw [hSphase]
        _ = -((star (U1r 0 0) * U1r 0 0) ^ 2) := by ring
        _ = -1 := by rw [hn1r.1]; ring
    have hα_star : star α = -α := by
      calc star α = star α * (-α ^ 2) := by rw [hα_sq, neg_neg, mul_one]
        _ = -(star α * α) * α := by ring
        _ = -α := by rw [hα_unit, neg_one_mul]
    have hK0_rel : α0s = -α ∧ β1s = -β := by
      have hE01 := hK0 (Matrix.single 0 1 (1 : ℂ))
      have hE10 := hK0 (Matrix.single 1 0 (1 : ℂ))
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.single_apply, hU0r00, hU0r11, hU1s00, hU1s11, hU1r01, hU1r10, hU0s01, hU0s10,
        star_zero, mul_zero, zero_mul, add_zero, zero_add, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte, mul_one] at hE01 hE10
      exact ⟨by linear_combination -hE01, by linear_combination hE10⟩
    have hProdUnit : star (star α * β) * (star α * β) = 1 := by
      simp only [star_mul', star_star]
      calc α * star β * (star α * β) = (star α * α) * (star β * β) := by ring
        _ = 1 := by rw [hα_unit, hβ_unit, mul_one]
    obtain ⟨w, hwUnit, hwSq⟩ := hUnitSqrt (star α * β) hProdUnit
    let M1 : QMat := Matrix.of ![![0, w], ![star w, 0]]
    let M1p : QMat := Matrix.of ![![0, α * w], ![star (α * w), 0]]
    let M0 : QMat := Complex.I • (pauliZ * M1)
    obtain ⟨hM1H, hM1Sq, hM1AntiZ, hM0_00, hM0_11, hM0_01, hM0_10, hM0H', hM0Sq', hM0AntiZ', hM0AntiM1'⟩ :=
      hM0Props w hwUnit
    change M0 0 0 = 0 at hM0_00
    change M0 1 1 = 0 at hM0_11
    change M0 0 1 = Complex.I * w at hM0_01
    change M0 1 0 = -Complex.I * star w at hM0_10
    change M0ᴴ = M0 at hM0H'
    change M0 * M0 = 1 at hM0Sq'
    change M0 * pauliZ = -(pauliZ * M0) at hM0AntiZ'
    change M0 * M1 = -(M1 * M0) at hM0AntiM1'
    have hM1p01 : M1p 0 1 ≠ 0 := by
      simp only [M1p, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_ne_zero (fun h0 => by rw [h0] at hα_unit; simp at hα_unit)
        (fun h0 => by rw [h0] at hwUnit; simp at hwUnit)
    have hβw : β * star w = α * w := by
      calc β * star w = α * (star α * β) * star w := by rw [← mul_assoc, mul_comm α (star α), hα_unit, one_mul]
        _ = α * (w * w) * star w := by rw [← hwSq]
        _ = α * w * (star w * w) := by ring
        _ = α * w := by rw [hwUnit, mul_one]
    have hConj1r (O : QMat) :
        (U1rᴴ * O * U1r) 0 0 = O 0 0 ∧ (U1rᴴ * O * U1r) 1 1 = O 1 1 ∧
        (U1rᴴ * O * U1r) 0 1 = α * O 0 1 ∧ (U1rᴴ * O * U1r) 1 0 = star α * O 1 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU1r01, hU1r10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, α, star_mul', star_star]
      · calc star (U1r 0 0) * O 0 0 * U1r 0 0 = (star (U1r 0 0) * U1r 0 0) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn1r.1, one_mul]
      · calc star (U1r 1 1) * O 1 1 * U1r 1 1 = (star (U1r 1 1) * U1r 1 1) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn1r.2, one_mul]
      · ring
      · ring
    have hConj0s (O : QMat) :
        (U0sᴴ * O * U0s) 0 0 = O 0 0 ∧ (U0sᴴ * O * U0s) 1 1 = O 1 1 ∧
        (U0sᴴ * O * U0s) 0 1 = -α * O 0 1 ∧ (U0sᴴ * O * U0s) 1 0 = -star α * O 1 0 := by
      have hstar : star α0s = -star α := by rw [hK0_rel.1, star_neg]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU0s01, hU0s10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · calc star (U0s 0 0) * O 0 0 * U0s 0 0 = (star (U0s 0 0) * U0s 0 0) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn0s.1, one_mul]
      · calc star (U0s 1 1) * O 1 1 * U0s 1 1 = (star (U0s 1 1) * U0s 1 1) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn0s.2, one_mul]
      · calc star (U0s 0 0) * O 0 1 * U0s 1 1 = α0s * O 0 1 := by dsimp only [α0s]; ring
          _ = -α * O 0 1 := by rw [hK0_rel.1]
      · calc star (U0s 1 1) * O 1 0 * U0s 0 0 = star α0s * O 1 0 := by
                simp only [α0s, star_mul', star_star]; ring
          _ = -star α * O 1 0 := by rw [hstar]
    have hConj0r (O : QMat) :
        (U0rᴴ * O * U0r) 0 0 = O 1 1 ∧ (U0rᴴ * O * U0r) 1 1 = O 0 0 ∧
        (U0rᴴ * O * U0r) 0 1 = β * O 1 0 ∧ (U0rᴴ * O * U0r) 1 0 = star β * O 0 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU0r00, hU0r11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, β, star_mul', star_star]
      · calc star (U0r 1 0) * O 1 1 * U0r 1 0 = (star (U0r 1 0) * U0r 1 0) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn0r.1, one_mul]
      · calc star (U0r 0 1) * O 0 0 * U0r 0 1 = (star (U0r 0 1) * U0r 0 1) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn0r.2, one_mul]
      · ring
      · ring
    have hConj1s (O : QMat) :
        (U1sᴴ * O * U1s) 0 0 = O 1 1 ∧ (U1sᴴ * O * U1s) 1 1 = O 0 0 ∧
        (U1sᴴ * O * U1s) 0 1 = -β * O 1 0 ∧ (U1sᴴ * O * U1s) 1 0 = -star β * O 0 1 := by
      have hstar : star β1s = -star β := by rw [hK0_rel.2, star_neg]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU1s00, hU1s11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · calc star (U1s 1 0) * O 1 1 * U1s 1 0 = (star (U1s 1 0) * U1s 1 0) * O 1 1 := by ring
          _ = O 1 1 := by rw [hn1s.1, one_mul]
      · calc star (U1s 0 1) * O 0 0 * U1s 0 1 = (star (U1s 0 1) * U1s 0 1) * O 0 0 := by ring
          _ = O 0 0 := by rw [hn1s.2, one_mul]
      · calc star (U1s 1 0) * O 1 0 * U1s 0 1 = β1s * O 1 0 := by dsimp only [β1s]; ring
          _ = -β * O 1 0 := by rw [hK0_rel.2]
      · calc star (U1s 0 1) * O 0 1 * U1s 1 0 = star β1s * O 0 1 := by
                simp only [β1s, star_mul', star_star]; ring
          _ = -star β * O 0 1 := by rw [hstar]
    have hTrM1 (O : QMat) : (O * M1).trace = O 0 1 * star w + O 1 0 * w := by
      simp [M1, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    have hβ_eq : β = α * (w * w) := by
      calc β = α * (star α * β) := by rw [← mul_assoc, mul_comm α (star α), hα_unit, one_mul]
        _ = α * (w * w) := by rw [hwSq]
    have hβs_eq : star β = star α * (star w * star w) := by
      rw [hβ_eq]; simp only [star_mul']
    refine ⟨M0, M1, M1p, 1 / 2, by norm_num, by norm_num, hM1H, hM1Sq, hM1AntiZ, rfl, hM1p01,
      ?_, ?_, ?_⟩
    · intro O
      have c0 := hConj0r O; have cs := hConj0s O
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.sub_apply, c0.2.2.1, cs.2.2.1, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβ_eq]
        linear_combination -(α * O 0 1) * hwUnit
      · simp only [Matrix.sub_apply, c0.2.2.2, cs.2.2.2, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβs_eq, star_mul']
        linear_combination -(star α * O 1 0) * hwUnit
      · simp only [Matrix.sub_apply, c0.1, c0.2.1, cs.1, cs.2.1]; ring
    · intro O
      have c1 := hConj1r O; have cs := hConj1s O
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.sub_apply, c1.2.2.1, cs.2.2.1, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβ_eq]
        linear_combination -(α * O 0 1) * hwUnit
      · simp only [Matrix.sub_apply, c1.2.2.2, cs.2.2.2, hTrM1, M1p, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hβs_eq, star_mul']
        linear_combination -(star α * O 1 0) * hwUnit
      · simp only [Matrix.sub_apply, c1.1, c1.2.1, cs.1, cs.2.1]; ring
    · intro x y Q hQ hxy
      refine ⟨-1, Or.inr rfl, ?_⟩
      obtain ⟨_, _, hA1, hQZ, hQM1⟩ := hQProps M0 M1 hM0H' hM0Sq' hM0AntiZ' hM1AntiZ hM0AntiM1' x y Q hQ hxy
      have h0rZ : U0rᴴ * pauliZ * U0r = -pauliZ := by
        have c := hConj0r pauliZ
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, c.1, c.2.1, c.2.2.1, c.2.2.2] <;>
          simp [pauliZ]
      have h0sZ : U0sᴴ * pauliZ * U0s = pauliZ := by
        have c := hConj0s pauliZ
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, c.1, c.2.1, c.2.2.1, c.2.2.2] <;>
          simp [pauliZ]
      have h1rA1 := hConj1r (Qᴴ * pauliZ * Q)
      have h1sA1 := hConj1s (Qᴴ * pauliZ * Q)
      have hA1_00 : (Qᴴ * pauliZ * Q) 0 0 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) := by rw [hA1]; simp [pauliZ, hM0_00]
      have hA1_11 : (Qᴴ * pauliZ * Q) 1 1 = -((x ^ 2 - y ^ 2 : ℝ) : ℂ) := by rw [hA1]; simp [pauliZ, hM0_11]
      have hA1_01 : (Qᴴ * pauliZ * Q) 0 1 = ((2 * x * y : ℝ) : ℂ) * (Complex.I * w) := by rw [hA1]; simp [pauliZ, hM0_01]
      have hA1_10 : (Qᴴ * pauliZ * Q) 1 0 = ((2 * x * y : ℝ) : ℂ) * (-Complex.I * star w) := by rw [hA1]; simp [pauliZ, hM0_10]
      let R_r : QMat := U0rᴴ * pauliZ * U0r + U1rᴴ * (Qᴴ * pauliZ * Q) * U1r
      let R_s : QMat := U0sᴴ * pauliZ * U0s + U1sᴴ * (Qᴴ * pauliZ * Q) * U1s
      have hxyC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
      have hβs_w : star β * w = -(α * star w) := by
        calc star β * w = star α * (star w * star w) * w := by rw [hβs_eq]
          _ = (-α) * star w * (star w * w) := by rw [hα_star]; ring
          _ = -(α * star w) := by rw [hwUnit]; ring
      have hRr : R_r = ((-2 * y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • ((Complex.I * α) • M1) := by
        dsimp only [R_r]; rw [h0rZ]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.neg_apply, h1rA1.1, h1rA1.2.1, h1rA1.2.2.1, h1rA1.2.2.2, hA1_00, hA1_11,
            hA1_01, hA1_10];
           simp only [pauliZ, M1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, add_zero, zero_add])
        · push_cast; linear_combination hxyC
        · push_cast; ring
        · push_cast; linear_combination -(2 * (x : ℂ) * (y : ℂ) * Complex.I * star w) * hα_star
        · push_cast; linear_combination -hxyC
      have hRs : R_s = ((2 * y ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * x * y : ℝ) : ℂ) • ((Complex.I * α) • M1) := by
        dsimp only [R_s]; rw [h0sZ]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            h1sA1.1, h1sA1.2.1, h1sA1.2.2.1, h1sA1.2.2.2, hA1_00, hA1_11, hA1_01, hA1_10];
           simp only [pauliZ, M1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, add_zero, zero_add])
        · push_cast; linear_combination -hxyC
        · push_cast; linear_combination (2 * (x : ℂ) * (y : ℂ) * Complex.I) * hβw
        · push_cast; linear_combination -(2 * (x : ℂ) * (y : ℂ) * Complex.I) * hβs_w
        · push_cast; linear_combination hxyC
      change R_r + Q * R_s * Qᴴ = _
      rw [hRr, hRs]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQZ, hA1, hQM1]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; linear_combination -(2 * (y : ℂ) ^ 2 * pauliZ i j * hxyC)

/-- **MICRO-CASE M1 COMPLETE CLOSURE (`False`!):**
When `e ⊆ ord 0`, `f ⊆ ord 1`, and `¬ClockP00 ∧ ¬ClockP11`, NO splitting gate `g` (`tP, tQ, tR ≠ 0`,
`ZeroOffPhaseA ctx h (g * g)`) can exist — ZERO clock non-collinearity assumption! -/
private theorem eq_tilted_c1_edge2_split_order_no_split
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroGG : ZeroOffPhaseA ctx h (g * g))
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (P Q R : CMatrix (Bus B) (Bus B))
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hQT : Q.trace = 2)
    (hRH : R.IsHermitian) (hRI : R * R = R) (hRT : R.trace = 2)
    (hP : gᴴ * onSite (pairProj e) * g = onSite P)
    (hQ : g * onSite (pairProj e) * gᴴ = onSite Q)
    (hR : g * onSite (pairProj f) * gᴴ = onSite R)
    (dP dQ dR : Bus B → ℝ) (tP tQ tR : ℝ)
    (htP : tP ≠ 0) (htQ : tQ ≠ 0) (htR : tR ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • h.H)
    (hRForm : R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H) :
    False := by
  obtain ⟨r, s, hDich⟩ := eq_tilted_zeroOffPhase_edge2_split_forces_S_phase ctx h g hg hZeroGG
    e f hef P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
    hPForm hQForm hRForm
  set U0r := PairRayTransport.U0 r
  set U1r := PairRayTransport.U1 r
  set U0s := PairRayTransport.U0 s
  set U1s := PairRayTransport.U1 s
  have hU0r : U0rᴴ * U0r = 1 := PairRayTransport.u0 r
  have hU1r : U1rᴴ * U1r = 1 := PairRayTransport.u1 r
  have hU0s : U0sᴴ * U0s = 1 := PairRayTransport.u0 s
  have hU1s : U1sᴴ * U1s = 1 := PairRayTransport.u1 s
  have hD : sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G := ctx.hD_mem
  have hDH : sharedTemporalOp (B := B) (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) ∈ ctx.G := by
    rw [← sharedTemporalOp_conjTranspose_eq]; exact ctx.hG_adj _ hD
  have hOneOp : sharedTemporalOp (B := B) (fun _ => (1 : QMat)) (fun _ => (1 : QMat)) = 1 :=
    sharedTemporalOp_one_eq
  -- Group memberships for `g`, `D*g`, `Dᴴ*g`, `D*g*Dᴴ`, `Dᴴ*g*D`:
  have hG_mem : sharedTemporalOp (B := B) (fun _ => 1) (fun _ => 1) * localLiftA g *
      sharedTemporalOp (B := B) (fun _ => 1) (fun _ => 1) ∈ ctx.G := by
    simpa only [hOneOp, Matrix.one_mul, Matrix.mul_one] using hg
  have hDG_mem : sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g *
      sharedTemporalOp (B := B) (fun _ => 1) (fun _ => 1) ∈ ctx.G := by
    simpa only [hOneOp, Matrix.mul_one] using ctx.hG_mul _ hD _ hg
  have hDHG_mem : sharedTemporalOp (B := B) (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) * localLiftA g *
      sharedTemporalOp (B := B) (fun _ => 1) (fun _ => 1) ∈ ctx.G := by
    simpa only [hOneOp, Matrix.mul_one] using ctx.hG_mul _ hDH _ hg
  have hDGDH_mem : sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g *
      sharedTemporalOp (B := B) (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hD _ hg) _ hDH
  have hDHGD_mem : sharedTemporalOp (B := B) (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) * localLiftA g *
      sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hDH _ hg) _ hD
  -- Link 1: `D*g*Dᴴ` and `Dᴴ*g*D` at `OA = 1` force `Commute (LB 1 * (LB 0)ᴴ) ρ_B` and `Commute ((LB 1)ᴴ * LB 0) ρ_B`!
  let VL : QMat := ctx.LB 1 * (ctx.LB 0)ᴴ
  let VR : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hVL_unit : VLᴴ * VL = 1 ∧ VL * VLᴴ = 1 := by
    constructor
    · simp only [VL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ctx.LB 0 * (ctx.LB 1)ᴴ * (ctx.LB 1 * (ctx.LB 0)ᴴ)
          = ctx.LB 0 * ((ctx.LB 1)ᴴ * ctx.LB 1) * (ctx.LB 0)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 1).1, Matrix.mul_one, (ctx.hLB_unit 0).2]
    · simp only [VL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ctx.LB 1 * (ctx.LB 0)ᴴ * (ctx.LB 0 * (ctx.LB 1)ᴴ)
          = ctx.LB 1 * ((ctx.LB 0)ᴴ * ctx.LB 0) * (ctx.LB 1)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 0).1, Matrix.mul_one, (ctx.hLB_unit 1).2]
  have hVR_unit : VRᴴ * VR = 1 ∧ VR * VRᴴ = 1 := by
    constructor
    · simp only [VR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (ctx.LB 0)ᴴ * ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0)
          = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
    · simp only [VR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (ctx.LB 1)ᴴ * ctx.LB 0 * ((ctx.LB 0)ᴴ * ctx.LB 1)
          = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hUnitId (A U C : QMat) (hA : Aᴴ * A = 1) (hU : Uᴴ * U = 1) (hC : Cᴴ * C = 1) :
      Cᴴ * Uᴴ * (Aᴴ * 1 * A) * U * C = 1 := by
    rw [Matrix.mul_one, hA, Matrix.mul_one, Matrix.mul_assoc Cᴴ Uᴴ U, hU, Matrix.mul_one, hC]
  have hVL_comm : Commute VL (sliceB ctx 1) := by
    have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
      ctx.LA ctx.LB (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) hDGDH_mem 1
    have h1 := hUnitId (ctx.LA 0) U0r (ctx.LA 0)ᴴ (ctx.hLA_unit 0).1 hU0r (by simpa using (ctx.hLA_unit 0).2)
    have h2 := hUnitId (ctx.LA 1) U1r (ctx.LA 0)ᴴ (ctx.hLA_unit 1).1 hU1r (by simpa using (ctx.hLA_unit 0).2)
    have h3 := hUnitId (ctx.LA 0) U0s (ctx.LA 1)ᴴ (ctx.hLA_unit 0).1 hU0s (by simpa using (ctx.hLA_unit 1).2)
    have h4 := hUnitId (ctx.LA 1) U1s (ctx.LA 1)ᴴ (ctx.hLA_unit 1).1 hU1s (by simpa using (ctx.hLA_unit 1).2)
    rw [h1, h2, h3, h4] at hEq
    simp only [(ctx.hLB_unit 0).2, (ctx.hLB_unit 1).2,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at hEq
    have hVLH : ctx.LB 0 * (ctx.LB 1)ᴴ = VLᴴ := by
      simp [VL, Matrix.conjTranspose_mul]
    rw [hVLH] at hEq
    have hMid : VL * sliceB ctx 1 * VLᴴ + VLᴴ * sliceB ctx 1 * VL = (2 : ℂ) • sliceB ctx 1 := by
      change (ctx.LB 1 * (ctx.LB 0)ᴴ) * sliceB ctx 1 * (ctx.LB 1 * (ctx.LB 0)ᴴ)ᴴ +
          VLᴴ * sliceB ctx 1 * VL = (2 : ℂ) • sliceB ctx 1
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.conjTranspose_conjTranspose, smul_eq_mul] at this ⊢
      linear_combination -this
    exact unitary_commute_of_conj_add_eq_two VL (sliceB ctx 1) hVL_unit.1 hVL_unit.2
      (sliceB_one_herm ctx) hMid
  have hVR_comm : Commute VR (sliceB ctx 1) := by
    have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
      (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) ctx.LA ctx.LB hDHGD_mem 1
    have h1 := hUnitId (ctx.LA 0)ᴴ U0r (ctx.LA 0) (by simpa using (ctx.hLA_unit 0).2) hU0r (ctx.hLA_unit 0).1
    have h2 := hUnitId (ctx.LA 1)ᴴ U1r (ctx.LA 0) (by simpa using (ctx.hLA_unit 1).2) hU1r (ctx.hLA_unit 0).1
    have h3 := hUnitId (ctx.LA 0)ᴴ U0s (ctx.LA 1) (by simpa using (ctx.hLA_unit 0).2) hU0s (ctx.hLA_unit 1).1
    have h4 := hUnitId (ctx.LA 1)ᴴ U1s (ctx.LA 1) (by simpa using (ctx.hLA_unit 1).2) hU1s (ctx.hLA_unit 1).1
    rw [h1, h2, h3, h4] at hEq
    simp only [(ctx.hLB_unit 0).1, (ctx.hLB_unit 1).1,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at hEq
    have hVRH : (ctx.LB 0)ᴴ * ctx.LB 1 = VRᴴ := by
      simp [VR, Matrix.conjTranspose_mul]
    rw [hVRH] at hEq
    have hMid : VR * sliceB ctx 1 * VRᴴ + VRᴴ * sliceB ctx 1 * VR = (2 : ℂ) • sliceB ctx 1 := by
      change ((ctx.LB 1)ᴴ * ctx.LB 0) * sliceB ctx 1 * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ +
          VRᴴ * sliceB ctx 1 * VR = (2 : ℂ) • sliceB ctx 1
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.conjTranspose_conjTranspose, smul_eq_mul] at this ⊢
      linear_combination -this
    exact unitary_commute_of_conj_add_eq_two VR (sliceB ctx 1) hVR_unit.1 hVR_unit.2
      (sliceB_one_herm ctx) hMid
  -- Extract canonical `ZB` commuting with `sliceB ctx 1`:
  obtain ⟨ZB, hZBH, hZBSq, hZBtr, _, hCommEquiv, _⟩ :=
    qmat_nonscalar_herm_involution (sliceB ctx 1) (sliceB_one_herm ctx) (sliceB_one_ne_scalar ctx h)
  have hVL_commZ : Commute VL ZB := (hCommEquiv VL).mp hVL_comm
  have hVR_commZ : Commute VR ZB := (hCommEquiv VR).mp hVR_comm
  have hVL_notSc : ∀ c : ℂ, VL ≠ c • (1 : QMat) := by
    intro c hEq
    apply ctx.hTO_not_prop.2 (star c)
    calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 0)ᴴ)ᴴ * ctx.LB 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
            (ctx.hLB_unit 1).1, Matrix.mul_one]
      _ = star c • ctx.LB 1 := by rw [show ctx.LB 1 * (ctx.LB 0)ᴴ = VL from rfl, hEq,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]
  have hVR_notSc : ∀ c : ℂ, VR ≠ c • (1 : QMat) := by
    intro c hEq
    apply ctx.hTO_not_prop.2 c
    calc ctx.LB 0 = ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0) := by
          rw [← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = c • ctx.LB 1 := by rw [show (ctx.LB 1)ᴴ * ctx.LB 0 = VR from rfl, hEq, Matrix.mul_smul, Matrix.mul_one]
  -- Now extract `(α, β)` phases from `k = 0` (`W = g`) and unify Branch 1 and Branch 2!
  -- Wait: in BOTH Branch 1 and Branch 2, we extract unit phases `a0, b0 : ℂ` (`|a0| = |b0| = 1`)
  -- and equatorial unit Paulis `M1, M1p, M0` such that:
  --   `U0rᴴ * M1 * U0r = +M1p`, `U1rᴴ * M1 * U1r = +M1p`, `U0sᴴ * M1 * U0s = -M1p`, `U1sᴴ * M1 * U1s = -M1p`!
  --   `U0rᴴ * O * U0r - U0sᴴ * O * U0s = 2 ⟨M1, O⟩ M1p + (±2) ⟨Z, O⟩ Z`
  --   `U1rᴴ * O * U1r - U1sᴴ * O * U1s = 2 ⟨M1, O⟩ M1p + (∓2) ⟨Z, O⟩ Z`!
  have hK0 (OA : QMat) :
      ((U0rᴴ * OA * U0r - U1rᴴ * OA * U1r) - (U0sᴴ * OA * U0s - U1sᴴ * OA * U1s)) 0 1 = 0 := by
    have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) hG_mem OA
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at hEq
    have hZ : sliceB ctx ((U0rᴴ * OA * U0r - U1rᴴ * OA * U1r) - (U0sᴴ * OA * U0s - U1sᴴ * OA * U1s)) = 0 := by
      simp only [sliceB_sub]
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
      linear_combination this
    obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h _).mp hZ
    have h01 := congrFun (congrFun hc 0) 1
    simpa [pauliZ] using h01
  -- Helper: from `D * g` (`m1_DL_g_DR_sliceB_eq` with `LA, LB, 1, 1`) and `Dᴴ * g`, derive the pure-Alice equations!
  -- Let's extract the unified sign table for BOTH Branch 1 and Branch 2 into one clean existential!
  -- Now finish Links 3, 4, 5 using standalone `m1_split_branch_table`!
  obtain ⟨M0, M1, M1p, c2, hc2Lo, hc2Hi, hM1H, hM1Sq, hM1AntiZ, hM0Def, hM1p01,
    hDiff0, hDiff1, hKForm⟩ := m1_split_branch_table U0r U1r U0s U1s hU0r hU1r hU0s hU1s hK0 hDich
  let M1p' : QMat := Matrix.of ![![0, M1p 0 1], ![M1p 1 0, 0]]
  have hM1p'_01 : M1p' 0 1 ≠ 0 := by simpa [M1p'] using hM1p01
  have hM1p'_ne : sliceB ctx M1p' ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h M1p').mp h0
    have h01 := congrFun (congrFun hc 0) 1
    simp [pauliZ] at h01
    exact hM1p'_01 h01
  have hSlice0 (O : QMat) : sliceB ctx (U0rᴴ * O * U0r - U0sᴴ * O * U0s) = (O * M1).trace • sliceB ctx M1p' := by
    have hd := hDiff0 O
    have hSub : (U0rᴴ * O * U0r - U0sᴴ * O * U0s) - (O * M1).trace • M1p' =
        (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 0 0 • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          M1p', pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hd.1, hd.2.1, mul_zero, sub_zero, sub_self, mul_one, mul_neg]
      have hTr := hd.2.2; simp only [Matrix.sub_apply] at hTr; linear_combination hTr
    have hZ0 : sliceB ctx ((U0rᴴ * O * U0r - U0sᴴ * O * U0s) - (O * M1).trace • M1p') = 0 :=
      (sliceB_eq_zero_iff ctx h _).mpr ⟨_, hSub⟩
    rw [sliceB_sub, sliceB_smul, sub_eq_zero] at hZ0; exact hZ0
  have hSlice1 (O : QMat) : sliceB ctx (U1rᴴ * O * U1r - U1sᴴ * O * U1s) = (O * M1).trace • sliceB ctx M1p' := by
    have hd := hDiff1 O
    have hSub : (U1rᴴ * O * U1r - U1sᴴ * O * U1s) - (O * M1).trace • M1p' =
        (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 0 0 • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          M1p', pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hd.1, hd.2.1, mul_zero, sub_zero, sub_self, mul_one, mul_neg]
      have hTr := hd.2.2; simp only [Matrix.sub_apply] at hTr; linear_combination hTr
    have hZ0 : sliceB ctx ((U1rᴴ * O * U1r - U1sᴴ * O * U1s) - (O * M1).trace • M1p') = 0 :=
      (sliceB_eq_zero_iff ctx h _).mpr ⟨_, hSub⟩
    rw [sliceB_sub, sliceB_smul, sub_eq_zero] at hZ0; exact hZ0
  -- Link 3a (`D * g`): forces `VRᴴ * sliceB M1p' * VR = -sliceB M1p'` AND `LA 0 * M1 * LA 0ᴴ = -(LA 1 * M1 * LA 1ᴴ)`!
  have hLink3a :
      ctx.LA 0 * M1 * (ctx.LA 0)ᴴ = -(ctx.LA 1 * M1 * (ctx.LA 1)ᴴ) ∧
      (∀ Y : QMat, VR * Y * VRᴴ = ZB * Y * ZB ∧ VRᴴ * Y * VR = ZB * Y * ZB) := by
    have hDg (OA : QMat) :
        (((ctx.LA 0)ᴴ * OA * ctx.LA 0) * M1).trace • sliceB ctx M1p' =
        (((ctx.LA 1)ᴴ * OA * ctx.LA 1) * M1).trace • (VRᴴ * sliceB ctx M1p' * VR) := by
      have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
        ctx.LA ctx.LB (fun _ => 1) (fun _ => 1) hDG_mem OA
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at hEq
      have hSub : ctx.LB 0 * sliceB ctx (U0rᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0r -
            U0sᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0s) * (ctx.LB 0)ᴴ =
          ctx.LB 1 * sliceB ctx (U1rᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1r -
            U1sᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1s) * (ctx.LB 1)ᴴ := by
        simp only [sliceB_sub, Matrix.mul_sub, Matrix.sub_mul]
        ext i j; have := congrFun (congrFun hEq i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
        linear_combination this
      rw [hSlice0, hSlice1] at hSub
      have hConj := congrArg (fun M => (ctx.LB 0)ᴴ * M * ctx.LB 0) hSub
      simp only [Matrix.mul_smul, Matrix.smul_mul] at hConj
      have hL : (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx M1p' * (ctx.LB 0)ᴴ) * ctx.LB 0 = sliceB ctx M1p' := by
        calc (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx M1p' * (ctx.LB 0)ᴴ) * ctx.LB 0
            = ((ctx.LB 0)ᴴ * ctx.LB 0) * sliceB ctx M1p' * ((ctx.LB 0)ᴴ * ctx.LB 0) := by simp only [Matrix.mul_assoc]
          _ = sliceB ctx M1p' := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
      have hR : (ctx.LB 0)ᴴ * (ctx.LB 1 * sliceB ctx M1p' * (ctx.LB 1)ᴴ) * ctx.LB 0 =
          VRᴴ * sliceB ctx M1p' * VR := by
        simp only [VR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hL, hR] at hConj; exact hConj
    let X0 : QMat := ctx.LA 0 * M1 * (ctx.LA 0)ᴴ
    let X1 : QMat := ctx.LA 1 * M1 * (ctx.LA 1)ᴴ
    let t : ℂ := (X0 * X1).trace
    have h00 : (((ctx.LA 0)ᴴ * X0 * ctx.LA 0) * M1).trace = 2 := by
      have hId : (ctx.LA 0)ᴴ * X0 * ctx.LA 0 = M1 := by
        dsimp only [X0]
        calc (ctx.LA 0)ᴴ * (ctx.LA 0 * M1 * (ctx.LA 0)ᴴ) * ctx.LA 0
            = ((ctx.LA 0)ᴴ * ctx.LA 0) * M1 * ((ctx.LA 0)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
          _ = M1 := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
      rw [hId, hM1Sq]; simp [Matrix.trace]
    have h11 : (((ctx.LA 1)ᴴ * X1 * ctx.LA 1) * M1).trace = 2 := by
      have hId : (ctx.LA 1)ᴴ * X1 * ctx.LA 1 = M1 := by
        dsimp only [X1]
        calc (ctx.LA 1)ᴴ * (ctx.LA 1 * M1 * (ctx.LA 1)ᴴ) * ctx.LA 1
            = ((ctx.LA 1)ᴴ * ctx.LA 1) * M1 * ((ctx.LA 1)ᴴ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
          _ = M1 := by rw [(ctx.hLA_unit 1).1, Matrix.one_mul, Matrix.mul_one]
      rw [hId, hM1Sq]; simp [Matrix.trace]
    have h10 : (((ctx.LA 1)ᴴ * X0 * ctx.LA 1) * M1).trace = t := by
      dsimp only [t, X1]
      calc (((ctx.LA 1)ᴴ * X0 * ctx.LA 1) * M1).trace
          = ((ctx.LA 1)ᴴ * (X0 * ctx.LA 1 * M1)).trace := by simp only [Matrix.mul_assoc]
        _ = (X0 * (ctx.LA 1 * M1 * (ctx.LA 1)ᴴ)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h01 : (((ctx.LA 0)ᴴ * X1 * ctx.LA 0) * M1).trace = t := by
      dsimp only [t, X0]
      calc (((ctx.LA 0)ᴴ * X1 * ctx.LA 0) * M1).trace
          = ((ctx.LA 0)ᴴ * (X1 * ctx.LA 0 * M1)).trace := by simp only [Matrix.mul_assoc]
        _ = (X1 * (ctx.LA 0 * M1 * (ctx.LA 0)ᴴ)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((ctx.LA 0 * M1 * (ctx.LA 0)ᴴ) * X1).trace := Matrix.trace_mul_comm _ _
    have hEq0 := hDg X0; rw [h00, h10] at hEq0
    have hEq1 := hDg X1; rw [h01, h11] at hEq1
    have htSq : t ^ 2 = 4 := by
      have hScal : (t ^ 2 - 4) • sliceB ctx M1p' = 0 := by
        have h1 : (4 : ℂ) • sliceB ctx M1p' = (t ^ 2) • sliceB ctx M1p' := by
          calc (4 : ℂ) • sliceB ctx M1p' = (2 : ℂ) • ((2 : ℂ) • sliceB ctx M1p') := by rw [smul_smul]; norm_num
            _ = (2 : ℂ) • (t • (VRᴴ * sliceB ctx M1p' * VR)) := by rw [hEq0]
            _ = t • ((2 : ℂ) • (VRᴴ * sliceB ctx M1p' * VR)) := by rw [smul_smul, smul_smul, mul_comm]
            _ = t • (t • sliceB ctx M1p') := by rw [← hEq1]
            _ = (t ^ 2) • sliceB ctx M1p' := by rw [smul_smul, sq]
        rw [sub_smul, ← h1, sub_self]
      have h0 : t ^ 2 - 4 = 0 := (smul_eq_zero.mp hScal).resolve_right hM1p'_ne
      linear_combination h0
    have htDich : t = 2 ∨ t = -2 := by
      have : (t - 2) * (t + 2) = 0 := by linear_combination htSq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hDichVR := unitary_commute_involution_conj_dich VR ZB hVR_unit.1 hZBH hZBSq hZBtr hVR_commZ hVR_notSc
    rcases htDich with ht2 | htm2
    · -- `t = 2` gives `VRᴴ * sliceB M1p' * VR = sliceB M1p'`, impossible by `sliceB_commute_rhoB_imp_diag`!
      exfalso
      rw [ht2] at hEq0
      have hFix : VRᴴ * sliceB ctx M1p' * VR = sliceB ctx M1p' :=
        (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hEq0).symm
      have hCommZ : Commute (sliceB ctx M1p') ZB := hDichVR.1 _ hFix
      have hCommRho : Commute (sliceB ctx M1p') (sliceB ctx 1) := (hCommEquiv _).mpr hCommZ
      exact hM1p'_01 (sliceB_commute_rhoB_imp_diag ctx h M1p' hCommRho).1
    · -- `t = -2`: both `VR` conjugation = `ZB` conjugation AND `X0 + X1 = 0`!
      rw [htm2] at hEq0
      have hFlip : VRᴴ * sliceB ctx M1p' * VR = -sliceB ctx M1p' := by
        have : (2 : ℂ) • (VRᴴ * sliceB ctx M1p' * VR) = (2 : ℂ) • (-sliceB ctx M1p') := by
          rw [smul_neg, hEq0, neg_smul, neg_neg]
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) this
      have hX0H : X0ᴴ = X0 := by
        simp only [X0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM1H, Matrix.mul_assoc]
      have hX1H : X1ᴴ = X1 := by
        simp only [X1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM1H, Matrix.mul_assoc]
      have hX0Sq : X0 * X0 = 1 := by
        dsimp only [X0]
        calc ctx.LA 0 * M1 * (ctx.LA 0)ᴴ * (ctx.LA 0 * M1 * (ctx.LA 0)ᴴ)
            = ctx.LA 0 * M1 * ((ctx.LA 0)ᴴ * ctx.LA 0) * M1 * (ctx.LA 0)ᴴ := by simp only [Matrix.mul_assoc]
          _ = ctx.LA 0 * (M1 * M1) * (ctx.LA 0)ᴴ := by rw [(ctx.hLA_unit 0).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM1Sq, Matrix.mul_one, (ctx.hLA_unit 0).2]
      have hX1Sq : X1 * X1 = 1 := by
        dsimp only [X1]
        calc ctx.LA 1 * M1 * (ctx.LA 1)ᴴ * (ctx.LA 1 * M1 * (ctx.LA 1)ᴴ)
            = ctx.LA 1 * M1 * ((ctx.LA 1)ᴴ * ctx.LA 1) * M1 * (ctx.LA 1)ᴴ := by simp only [Matrix.mul_assoc]
          _ = ctx.LA 1 * (M1 * M1) * (ctx.LA 1)ᴴ := by rw [(ctx.hLA_unit 1).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM1Sq, Matrix.mul_one, (ctx.hLA_unit 1).2]
      have hSum0 : X0 + X1 = 0 := by
        apply qmat_eq_zero_of_trace_conjTranspose_mul_self
        rw [Matrix.conjTranspose_add, hX0H, hX1H, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          hX0Sq, hX1Sq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_mul_comm X1 X0]
        have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
        have ht : (X0 * X1).trace = -2 := htm2
        rw [hT1, ht]; norm_num
      exact ⟨eq_neg_of_add_eq_zero_left hSum0, hDichVR.2 _ hM1p'_ne hFlip⟩
  -- Link 3b (`Dᴴ * g`): forces `VLᴴ * sliceB M1p' * VL = -sliceB M1p'` AND `LA 0ᴴ * M1 * LA 0 = -(LA 1ᴴ * M1 * LA 1)`!
  have hLink3b :
      (ctx.LA 0)ᴴ * M1 * ctx.LA 0 = -((ctx.LA 1)ᴴ * M1 * ctx.LA 1) ∧
      (∀ Y : QMat, VL * Y * VLᴴ = ZB * Y * ZB ∧ VLᴴ * Y * VL = ZB * Y * ZB) := by
    have hDhg (OA : QMat) :
        ((ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * M1).trace • sliceB ctx M1p' =
        ((ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * M1).trace • (VLᴴ * sliceB ctx M1p' * VL) := by
      have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
        (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) (fun _ => 1) (fun _ => 1) hDHG_mem OA
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose] at hEq
      have hSub : (ctx.LB 0)ᴴ * sliceB ctx (U0rᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0r -
            U0sᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0s) * ctx.LB 0 =
          (ctx.LB 1)ᴴ * sliceB ctx (U1rᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1r -
            U1sᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1s) * ctx.LB 1 := by
        simp only [sliceB_sub, Matrix.mul_sub, Matrix.sub_mul]
        ext i j; have := congrFun (congrFun hEq i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
        linear_combination this
      rw [hSlice0, hSlice1] at hSub
      have hConj := congrArg (fun M => ctx.LB 0 * M * (ctx.LB 0)ᴴ) hSub
      simp only [Matrix.mul_smul, Matrix.smul_mul] at hConj
      have hL : ctx.LB 0 * ((ctx.LB 0)ᴴ * sliceB ctx M1p' * ctx.LB 0) * (ctx.LB 0)ᴴ = sliceB ctx M1p' := by
        calc ctx.LB 0 * ((ctx.LB 0)ᴴ * sliceB ctx M1p' * ctx.LB 0) * (ctx.LB 0)ᴴ
            = (ctx.LB 0 * (ctx.LB 0)ᴴ) * sliceB ctx M1p' * (ctx.LB 0 * (ctx.LB 0)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = sliceB ctx M1p' := by rw [(ctx.hLB_unit 0).2, Matrix.one_mul, Matrix.mul_one]
      have hR : ctx.LB 0 * ((ctx.LB 1)ᴴ * sliceB ctx M1p' * ctx.LB 1) * (ctx.LB 0)ᴴ =
          VLᴴ * sliceB ctx M1p' * VL := by
        simp only [VL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hL, hR] at hConj; exact hConj
    let X0 : QMat := (ctx.LA 0)ᴴ * M1 * ctx.LA 0
    let X1 : QMat := (ctx.LA 1)ᴴ * M1 * ctx.LA 1
    let t : ℂ := (X0 * X1).trace
    have h00 : ((ctx.LA 0 * X0 * (ctx.LA 0)ᴴ) * M1).trace = 2 := by
      have hId : ctx.LA 0 * X0 * (ctx.LA 0)ᴴ = M1 := by
        dsimp only [X0]
        calc ctx.LA 0 * ((ctx.LA 0)ᴴ * M1 * ctx.LA 0) * (ctx.LA 0)ᴴ
            = (ctx.LA 0 * (ctx.LA 0)ᴴ) * M1 * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = M1 := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_one]
      rw [hId, hM1Sq]; simp [Matrix.trace]
    have h11 : ((ctx.LA 1 * X1 * (ctx.LA 1)ᴴ) * M1).trace = 2 := by
      have hId : ctx.LA 1 * X1 * (ctx.LA 1)ᴴ = M1 := by
        dsimp only [X1]
        calc ctx.LA 1 * ((ctx.LA 1)ᴴ * M1 * ctx.LA 1) * (ctx.LA 1)ᴴ
            = (ctx.LA 1 * (ctx.LA 1)ᴴ) * M1 * (ctx.LA 1 * (ctx.LA 1)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = M1 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul, Matrix.mul_one]
      rw [hId, hM1Sq]; simp [Matrix.trace]
    have h10 : ((ctx.LA 1 * X0 * (ctx.LA 1)ᴴ) * M1).trace = t := by
      dsimp only [t, X1]
      calc ((ctx.LA 1 * X0 * (ctx.LA 1)ᴴ) * M1).trace
          = (ctx.LA 1 * (X0 * (ctx.LA 1)ᴴ * M1)).trace := by simp only [Matrix.mul_assoc]
        _ = (X0 * ((ctx.LA 1)ᴴ * M1 * ctx.LA 1)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h01 : ((ctx.LA 0 * X1 * (ctx.LA 0)ᴴ) * M1).trace = t := by
      dsimp only [t, X0]
      calc ((ctx.LA 0 * X1 * (ctx.LA 0)ᴴ) * M1).trace
          = (ctx.LA 0 * (X1 * (ctx.LA 0)ᴴ * M1)).trace := by simp only [Matrix.mul_assoc]
        _ = (X1 * ((ctx.LA 0)ᴴ * M1 * ctx.LA 0)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (((ctx.LA 0)ᴴ * M1 * ctx.LA 0) * X1).trace := Matrix.trace_mul_comm _ _
    have hEq0 := hDhg X0; rw [h00, h10] at hEq0
    have hEq1 := hDhg X1; rw [h01, h11] at hEq1
    have htSq : t ^ 2 = 4 := by
      have hScal : (t ^ 2 - 4) • sliceB ctx M1p' = 0 := by
        have h1 : (4 : ℂ) • sliceB ctx M1p' = (t ^ 2) • sliceB ctx M1p' := by
          calc (4 : ℂ) • sliceB ctx M1p' = (2 : ℂ) • ((2 : ℂ) • sliceB ctx M1p') := by rw [smul_smul]; norm_num
            _ = (2 : ℂ) • (t • (VLᴴ * sliceB ctx M1p' * VL)) := by rw [hEq0]
            _ = t • ((2 : ℂ) • (VLᴴ * sliceB ctx M1p' * VL)) := by rw [smul_smul, smul_smul, mul_comm]
            _ = t • (t • sliceB ctx M1p') := by rw [← hEq1]
            _ = (t ^ 2) • sliceB ctx M1p' := by rw [smul_smul, sq]
        rw [sub_smul, ← h1, sub_self]
      have h0 : t ^ 2 - 4 = 0 := (smul_eq_zero.mp hScal).resolve_right hM1p'_ne
      linear_combination h0
    have htDich : t = 2 ∨ t = -2 := by
      have : (t - 2) * (t + 2) = 0 := by linear_combination htSq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hDichVL := unitary_commute_involution_conj_dich VL ZB hVL_unit.1 hZBH hZBSq hZBtr hVL_commZ hVL_notSc
    rcases htDich with ht2 | htm2
    · exfalso
      rw [ht2] at hEq0
      have hFix : VLᴴ * sliceB ctx M1p' * VL = sliceB ctx M1p' :=
        (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hEq0).symm
      have hCommZ : Commute (sliceB ctx M1p') ZB := hDichVL.1 _ hFix
      have hCommRho : Commute (sliceB ctx M1p') (sliceB ctx 1) := (hCommEquiv _).mpr hCommZ
      exact hM1p'_01 (sliceB_commute_rhoB_imp_diag ctx h M1p' hCommRho).1
    · rw [htm2] at hEq0
      have hFlip : VLᴴ * sliceB ctx M1p' * VL = -sliceB ctx M1p' := by
        have : (2 : ℂ) • (VLᴴ * sliceB ctx M1p' * VL) = (2 : ℂ) • (-sliceB ctx M1p') := by
          rw [smul_neg, hEq0, neg_smul, neg_neg]
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) this
      have hX0H : X0ᴴ = X0 := by
        simp only [X0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM1H, Matrix.mul_assoc]
      have hX1H : X1ᴴ = X1 := by
        simp only [X1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM1H, Matrix.mul_assoc]
      have hX0Sq : X0 * X0 = 1 := by
        dsimp only [X0]
        calc (ctx.LA 0)ᴴ * M1 * ctx.LA 0 * ((ctx.LA 0)ᴴ * M1 * ctx.LA 0)
            = (ctx.LA 0)ᴴ * M1 * (ctx.LA 0 * (ctx.LA 0)ᴴ) * M1 * ctx.LA 0 := by simp only [Matrix.mul_assoc]
          _ = (ctx.LA 0)ᴴ * (M1 * M1) * ctx.LA 0 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM1Sq, Matrix.mul_one, (ctx.hLA_unit 0).1]
      have hX1Sq : X1 * X1 = 1 := by
        dsimp only [X1]
        calc (ctx.LA 1)ᴴ * M1 * ctx.LA 1 * ((ctx.LA 1)ᴴ * M1 * ctx.LA 1)
            = (ctx.LA 1)ᴴ * M1 * (ctx.LA 1 * (ctx.LA 1)ᴴ) * M1 * ctx.LA 1 := by simp only [Matrix.mul_assoc]
          _ = (ctx.LA 1)ᴴ * (M1 * M1) * ctx.LA 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM1Sq, Matrix.mul_one, (ctx.hLA_unit 1).1]
      have hSum0 : X0 + X1 = 0 := by
        apply qmat_eq_zero_of_trace_conjTranspose_mul_self
        rw [Matrix.conjTranspose_add, hX0H, hX1H, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          hX0Sq, hX1Sq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_mul_comm X1 X0]
        have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
        have ht : (X0 * X1).trace = -2 := htm2
        rw [hT1, ht]; norm_num
      exact ⟨eq_neg_of_add_eq_zero_left hSum0, hDichVL.2 _ hM1p'_ne hFlip⟩
  -- Link 4: Universal `P_- ∘ sliceB` Kernel Lemma on `D*g*Dᴴ` (`hFwdDiag`) and `Dᴴ*g*D` (`hBwdDiag`)!
  have hCommOfZFlip (S T : QMat) (hEq : S - ZB * T * ZB = 0) : Commute (S + T) ZB := by
    have hST : S = ZB * T * ZB := sub_eq_zero.mp hEq
    have hZSZ : ZB * S * ZB = T := by
      rw [hST]
      calc ZB * (ZB * T * ZB) * ZB = (ZB * ZB) * T * (ZB * ZB) := by simp only [Matrix.mul_assoc]
        _ = T := by rw [hZBSq, Matrix.one_mul, Matrix.mul_one]
    have hConj : ZB * (S + T) * ZB = S + T := by
      rw [Matrix.mul_add, Matrix.add_mul, hZSZ, ← hST, add_comm]
    show (S + T) * ZB = ZB * (S + T)
    calc (S + T) * ZB = (ZB * (S + T) * ZB) * ZB := by rw [hConj]
      _ = ZB * (S + T) * (ZB * ZB) := by simp only [Matrix.mul_assoc]
      _ = ZB * (S + T) := by rw [hZBSq, Matrix.mul_one]
  have hFwdDiag : ∀ (x y : ℝ),
      (ctx.LA 0)ᴴ * ctx.LA 1 = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) →
      x ^ 2 + y ^ 2 = 1 →
      let Kfwd : QMat :=
        ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0
      y ≠ 0 → (ctx.LA 0 * Kfwd * (ctx.LA 0)ᴴ) 0 1 = 0 ∧ (ctx.LA 0 * Kfwd * (ctx.LA 0)ᴴ) 1 0 = 0 := by
    intro x y hQ hxy Kfwd hy
    let Qm : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
    let OA : QMat := ctx.LA 0 * pauliZ * (ctx.LA 0)ᴴ
    have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
      ctx.LA ctx.LB (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) hDGDH_mem OA
    have hVLH : ctx.LB 0 * (ctx.LB 1)ᴴ = VLᴴ := by simp [VL, Matrix.conjTranspose_mul]
    simp only [(ctx.hLB_unit 0).2, (ctx.hLB_unit 1).2, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hVLH] at hEq
    change _ - VL * _ * VLᴴ - VLᴴ * _ * VL + _ = 0 at hEq
    rw [(hLink3b.2 _).1, (hLink3b.2 _).2] at hEq
    have hEq' :
        (sliceB ctx (ctx.LA 0 * U0rᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0r * (ctx.LA 0)ᴴ) +
         sliceB ctx (ctx.LA 1 * U1sᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1s * (ctx.LA 1)ᴴ)) -
        ZB * (sliceB ctx (ctx.LA 0 * U1rᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1r * (ctx.LA 0)ᴴ) +
              sliceB ctx (ctx.LA 1 * U0sᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0s * (ctx.LA 1)ᴴ)) * ZB = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul]
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
      linear_combination this
    have hCommZ := hCommOfZFlip _ _ hEq'
    have hA0 : (ctx.LA 0)ᴴ * OA * ctx.LA 0 = pauliZ := by
      dsimp only [OA]
      calc (ctx.LA 0)ᴴ * (ctx.LA 0 * pauliZ * (ctx.LA 0)ᴴ) * ctx.LA 0
          = ((ctx.LA 0)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
    have hA1 : (ctx.LA 1)ᴴ * OA * ctx.LA 1 = Qmᴴ * pauliZ * Qm := by
      dsimp only [OA, Qm]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hL1 : ctx.LA 1 = ctx.LA 0 * Qm := by
      dsimp only [Qm]; rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul]
    have hL1H : (ctx.LA 1)ᴴ = Qmᴴ * (ctx.LA 0)ᴴ := by
      rw [hL1, Matrix.conjTranspose_mul]
    obtain ⟨sgn, hsgn, hK⟩ := hKForm x y Qm hQ hxy
    have hSumEq :
        (sliceB ctx (ctx.LA 0 * U0rᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0r * (ctx.LA 0)ᴴ) +
         sliceB ctx (ctx.LA 1 * U1sᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1s * (ctx.LA 1)ᴴ)) +
        (sliceB ctx (ctx.LA 0 * U1rᴴ * ((ctx.LA 1)ᴴ * OA * ctx.LA 1) * U1r * (ctx.LA 0)ᴴ) +
         sliceB ctx (ctx.LA 1 * U0sᴴ * ((ctx.LA 0)ᴴ * OA * ctx.LA 0) * U0s * (ctx.LA 1)ᴴ)) =
        sliceB ctx (ctx.LA 0 * (((sgn * 4 * y ^ 2 : ℝ) : ℂ) • Kfwd) * (ctx.LA 0)ᴴ) := by
      rw [← sliceB_add, ← sliceB_add, ← sliceB_add]
      congr 1
      rw [← hK, hA0, hA1, hL1]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply]; ring
    rw [hSumEq] at hCommZ
    have hDiag := sliceB_commute_rhoB_imp_diag ctx h _ ((hCommEquiv _).mpr hCommZ)
    have hScalNe : ((sgn * 4 * y ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      exact_mod_cast mul_ne_zero (mul_ne_zero hsne (by norm_num)) (pow_ne_zero 2 hy)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hDiag
    exact ⟨(mul_eq_zero.mp hDiag.1).resolve_left hScalNe, (mul_eq_zero.mp hDiag.2).resolve_left hScalNe⟩
  have hBwdDiag : ∀ (x y : ℝ),
      ctx.LA 1 * (ctx.LA 0)ᴴ = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) →
      x ^ 2 + y ^ 2 = 1 →
      let Kbwd : QMat :=
        ((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0
      y ≠ 0 → ((ctx.LA 0)ᴴ * Kbwd * ctx.LA 0) 0 1 = 0 ∧ ((ctx.LA 0)ᴴ * Kbwd * ctx.LA 0) 1 0 = 0 := by
    intro x y hPm hxy Kbwd hy
    let Pm : QMat := ctx.LA 1 * (ctx.LA 0)ᴴ
    let OA : QMat := (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0
    have hEq := m1_DL_g_DR_sliceB_eq ctx h g e f hef he0 hf1 P dP tP htP hPForm r s
      (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) ctx.LA ctx.LB hDHGD_mem OA
    have hVRH : (ctx.LB 0)ᴴ * ctx.LB 1 = VRᴴ := by simp [VR, Matrix.conjTranspose_mul]
    simp only [(ctx.hLB_unit 0).1, (ctx.hLB_unit 1).1, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hVRH] at hEq
    change _ - VR * _ * VRᴴ - VRᴴ * _ * VR + _ = 0 at hEq
    rw [(hLink3a.2 _).1, (hLink3a.2 _).2] at hEq
    have hEq' :
        (sliceB ctx ((ctx.LA 0)ᴴ * U0rᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0r * ctx.LA 0) +
         sliceB ctx ((ctx.LA 1)ᴴ * U1sᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1s * ctx.LA 1)) -
        ZB * (sliceB ctx ((ctx.LA 0)ᴴ * U1rᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1r * ctx.LA 0) +
              sliceB ctx ((ctx.LA 1)ᴴ * U0sᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0s * ctx.LA 1)) * ZB = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul]
      ext i j; have := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
      linear_combination this
    have hCommZ := hCommOfZFlip _ _ hEq'
    have hM0H : M0ᴴ = M0 := by
      rw [hM0Def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H, pauliZ_herm,
        Complex.star_def, Complex.conj_I, hM1AntiZ, smul_neg, neg_smul, neg_neg]
    have hPmH : Pmᴴ = -Pm := by
      dsimp only [Pm]
      rw [hPm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, pauliZ_herm, hM0H, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, neg_smul]
    have hA0 : ctx.LA 0 * OA * (ctx.LA 0)ᴴ = pauliZ := by
      dsimp only [OA]
      calc ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * (ctx.LA 0)ᴴ
          = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_one]
    have hA1 : ctx.LA 1 * OA * (ctx.LA 1)ᴴ = Pmᴴ * pauliZ * Pm := by
      have h1 : ctx.LA 1 * OA * (ctx.LA 1)ᴴ = Pm * pauliZ * Pmᴴ := by
        dsimp only [OA, Pm]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hPmH]; simp only [Matrix.mul_neg, Matrix.neg_mul]
    have hL1 : ctx.LA 1 = Pm * ctx.LA 0 := by
      dsimp only [Pm]; rw [Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.mul_one]
    have hL1H : (ctx.LA 1)ᴴ = (ctx.LA 0)ᴴ * Pmᴴ := by
      rw [hL1, Matrix.conjTranspose_mul]
    obtain ⟨sgn, hsgn, hK⟩ := hKForm x y Pm hPm hxy
    have hSumEq :
        (sliceB ctx ((ctx.LA 0)ᴴ * U0rᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0r * ctx.LA 0) +
         sliceB ctx ((ctx.LA 1)ᴴ * U1sᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1s * ctx.LA 1)) +
        (sliceB ctx ((ctx.LA 0)ᴴ * U1rᴴ * (ctx.LA 1 * OA * (ctx.LA 1)ᴴ) * U1r * ctx.LA 0) +
         sliceB ctx ((ctx.LA 1)ᴴ * U0sᴴ * (ctx.LA 0 * OA * (ctx.LA 0)ᴴ) * U0s * ctx.LA 1)) =
        sliceB ctx ((ctx.LA 0)ᴴ * (((sgn * 4 * y ^ 2 : ℝ) : ℂ) • Kbwd) * ctx.LA 0) := by
      rw [← sliceB_add, ← sliceB_add, ← sliceB_add]
      congr 1
      rw [← hK, hA0, hA1, hL1]
      have hSwap (X : QMat) : Pmᴴ * X * Pm = Pm * X * Pmᴴ := by
        rw [hPmH]; simp only [Matrix.mul_neg, Matrix.neg_mul]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have hS1 : (ctx.LA 0)ᴴ * (Pmᴴ * (U1sᴴ * (Pmᴴ * (pauliZ * (Pm * (U1s * (Pm * ctx.LA 0))))))) =
          (ctx.LA 0)ᴴ * (Pm * (U1sᴴ * (Pmᴴ * (pauliZ * (Pm * (U1s * (Pmᴴ * ctx.LA 0))))))) := by
        calc (ctx.LA 0)ᴴ * (Pmᴴ * (U1sᴴ * (Pmᴴ * (pauliZ * (Pm * (U1s * (Pm * ctx.LA 0)))))))
            = (ctx.LA 0)ᴴ * (Pmᴴ * (U1sᴴ * (Pmᴴ * pauliZ * Pm) * U1s) * Pm) * ctx.LA 0 := by simp only [Matrix.mul_assoc]
          _ = (ctx.LA 0)ᴴ * (Pm * (U1sᴴ * (Pmᴴ * pauliZ * Pm) * U1s) * Pmᴴ) * ctx.LA 0 := by rw [hSwap]
          _ = (ctx.LA 0)ᴴ * (Pm * (U1sᴴ * (Pmᴴ * (pauliZ * (Pm * (U1s * (Pmᴴ * ctx.LA 0))))))) := by simp only [Matrix.mul_assoc]
      have hS0 : (ctx.LA 0)ᴴ * (Pmᴴ * (U0sᴴ * (pauliZ * (U0s * (Pm * ctx.LA 0))))) =
          (ctx.LA 0)ᴴ * (Pm * (U0sᴴ * (pauliZ * (U0s * (Pmᴴ * ctx.LA 0))))) := by
        calc (ctx.LA 0)ᴴ * (Pmᴴ * (U0sᴴ * (pauliZ * (U0s * (Pm * ctx.LA 0)))))
            = (ctx.LA 0)ᴴ * (Pmᴴ * (U0sᴴ * pauliZ * U0s) * Pm) * ctx.LA 0 := by simp only [Matrix.mul_assoc]
          _ = (ctx.LA 0)ᴴ * (Pm * (U0sᴴ * pauliZ * U0s) * Pmᴴ) * ctx.LA 0 := by rw [hSwap]
          _ = (ctx.LA 0)ᴴ * (Pm * (U0sᴴ * (pauliZ * (U0s * (Pmᴴ * ctx.LA 0))))) := by simp only [Matrix.mul_assoc]
      rw [hS1, hS0]
      ext i j; simp only [Matrix.add_apply]; ring
    rw [hSumEq] at hCommZ
    have hDiag := sliceB_commute_rhoB_imp_diag ctx h _ ((hCommEquiv _).mpr hCommZ)
    have hScalNe : ((sgn * 4 * y ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      exact_mod_cast mul_ne_zero (mul_ne_zero hsne (by norm_num)) (pow_ne_zero 2 hy)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hDiag
    exact ⟨(mul_eq_zero.mp hDiag.1).resolve_left hScalNe, (mul_eq_zero.mp hDiag.2).resolve_left hScalNe⟩
  -- Link 5: Pure-Alice 4-case contradiction!
  obtain ⟨UA, hUL, hUR, hSim⟩ := ctx.hLA_sim
  exact m1_pure_alice_four_case_false (ctx.LA 0) (ctx.LA 1) UA M0 M1
    (ctx.hLA_unit 0).1 (ctx.hLA_unit 0).2 (ctx.hLA_unit 1).1 (ctx.hLA_unit 1).2
    hUL hUR hSim hR00 hR11 hM1H hM1Sq hM1AntiZ hM0Def hLink3a.1 hLink3b.1
    c2 hc2Lo hc2Hi hFwdDiag hBwdDiag

/-- **100% UNCONDITIONAL CLOSURE OF ALL-SAME-ORDER `edgeCount = 2` IN `C1_REGIME3_GENERIC` (`False`):**
Closes BOTH single-order (`e, f ⊆ ord c`) AND split-order (`e ⊆ ord 0, f ⊆ ord 1`) two-edge
matchings with ZERO clock non-collinearity premise! -/
private theorem false_of_eq_tilted_c1_edge2_all_sameOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) :
    False := by
  have hEdgeOrd (e : PhasePair h.H h.hermitian) :
      ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = (PhasePair.u e).1 := by
    intro z hz
    rw [PhasePair.vertices e] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact (hAllSame _ _ (PhasePair.edge e)).symm
  have hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ comp : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian comp).card ∧
        gA * siteSupport (compSet h.H h.hermitian comp) * gAᴴ = siteSupport S := by
    intro gA hgA
    refine eq_tilted_zeroOffPhase_edge2_bare_of_no_split ctx h hTwo hZeroAll ?_ gA hgA
    intro g hg e1 e2 he12 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR
      htP htQ htR hPForm hQForm hRForm
    have hggMem : localLiftA (g * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
    have hZeroGG := hZeroAll _ hggMem
    rcases qubit_eq_zero_or_one (PhasePair.u e1).1 with hu1 | hu1 <;>
      rcases qubit_eq_zero_or_one (PhasePair.u e2).1 with hu2 | hu2
    · exact eq_tilted_zeroOffPhase_edge2_split_single_order_false ctx h g hg hZeroGG
        e1 e2 he12 0 ⟨hu1, (hAllSame _ _ (PhasePair.edge e1)).symm.trans hu1⟩
        ⟨hu2, (hAllSame _ _ (PhasePair.edge e2)).symm.trans hu2⟩ hR00
        P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
    · exact eq_tilted_c1_edge2_split_order_no_split ctx h g hg hZeroGG e1 e2 he12
        (fun z hz => (hEdgeOrd e1 z hz).trans hu1) (fun z hz => (hEdgeOrd e2 z hz).trans hu2)
        hR00 hR11 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
        hPForm hQForm hRForm
    · -- Swap `e1` (order 1) and `e2` (order 0): prove `Q + R = pairProj e1 + pairProj e2` (trace 4 projection
      -- supported on `e1 ∪ e2`), so `gᴴ * onSite (pairProj e2) * g = onSite (pairProj e1 + pairProj e2 - P)`
      -- with `-tP ≠ 0`, then apply `eq_tilted_c1_edge2_split_order_no_split` to `(e2, e1)`!
      have hDisj : Disjoint (compSet h.H h.hermitian (PhasePair.comp e1))
          (compSet h.H h.hermitian (PhasePair.comp e2)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 : z.1 = 1 := (hEdgeOrd e1 z hz1).trans hu1
        have h2 : z.1 = 0 := (hEdgeOrd e2 z hz2).trans hu2
        rw [h1] at h2; exact absurd h2 (by decide)
      have hSuppQR (M : CMatrix (Bus B) (Bus B)) (dM : Bus B → ℝ) (tM : ℝ) (htM : tM ≠ 0)
          (hMI : M * M = M) (hMT : M.trace = 2)
          (hMF : M = Matrix.diagonal (fun i => (dM i : ℂ)) + (tM : ℂ) • h.H) :
          ∀ x : Bus B, x ∉ compSet h.H h.hermitian (PhasePair.comp e1) →
            x ∉ compSet h.H h.hermitian (PhasePair.comp e2) → dM x = 0 ∧ ∀ y, M x y = 0 ∧ M y x = 0 := by
        have hEdgeSum (a : PhasePair h.H h.hermitian) : dM (PhasePair.u a) + dM (PhasePair.v a) = 1 := by
          have hMul := congrFun (congrFun hMI (PhasePair.u a)) (PhasePair.v a)
          rw [Matrix.mul_apply] at hMul
          have hNz : ∀ k : Bus B, M (PhasePair.u a) k * M k (PhasePair.v a) ≠ 0 →
              k = PhasePair.u a ∨ k = PhasePair.v a := by
            intro k hk
            by_contra hNeither
            push_neg at hNeither
            have hHuk : h.H (PhasePair.u a) k = 0 := by
              by_contra hne
              have huMem : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
                rw [PhasePair.vertices a]; simp
              have hHku : h.H k (PhasePair.u a) ≠ 0 := by
                have := congrFun (congrFun h.hermitian k) (PhasePair.u a)
                simp only [Matrix.conjTranspose_apply] at this
                rw [← this]; exact star_ne_zero.mpr hne
              have hkEq : compOf h.H h.hermitian k = compOf h.H h.hermitian (PhasePair.u a) :=
                Quotient.sound (Relation.ReflTransGen.single ⟨hNeither.1, hHku⟩)
              have hkMem : k ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
                simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at huMem ⊢
                exact hkEq.trans huMem
              rw [PhasePair.vertices a] at hkMem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hkMem
              rcases hkMem with rfl | rfl
              · exact hNeither.1 rfl
              · exact hNeither.2 rfl
            have hMuk : M (PhasePair.u a) k = 0 := by
              rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_ne _ (Ne.symm hNeither.1),
                Matrix.smul_apply, hHuk, smul_zero, add_zero]
            exact hk (by rw [hMuk, zero_mul])
          have hSum : (∑ k : Bus B, M (PhasePair.u a) k * M k (PhasePair.v a)) =
              M (PhasePair.u a) (PhasePair.u a) * M (PhasePair.u a) (PhasePair.v a) +
              M (PhasePair.u a) (PhasePair.v a) * M (PhasePair.v a) (PhasePair.v a) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({PhasePair.u a, PhasePair.v a} : Finset (Bus B)))]
            · rw [Finset.sum_pair (PhasePair.distinct a)]
            · intro k _ hk; by_contra hne
              rcases hNz k hne with rfl | rfl <;> simp at hk
          rw [hSum] at hMul
          have hMuu : M (PhasePair.u a) (PhasePair.u a) = (dM (PhasePair.u a) : ℂ) := by
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
          have hMvv : M (PhasePair.v a) (PhasePair.v a) = (dM (PhasePair.v a) : ℂ) := by
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
          have hMuv : M (PhasePair.u a) (PhasePair.v a) = (tM : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
              Matrix.smul_apply, smul_eq_mul]
          have hMuvNe : M (PhasePair.u a) (PhasePair.v a) ≠ 0 := by
            rw [hMuv]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htM) (PhasePair.edge a)
          rw [hMuu, hMvv] at hMul
          have hEq : (((dM (PhasePair.u a) + dM (PhasePair.v a) : ℝ) : ℂ) - 1) *
              M (PhasePair.u a) (PhasePair.v a) = 0 := by push_cast; linear_combination hMul
          have hC : ((dM (PhasePair.u a) + dM (PhasePair.v a) : ℝ) : ℂ) = 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hMuvNe)
          exact_mod_cast hC
        have hSingleH (x : Bus B) (hx1 : x ∉ compSet h.H h.hermitian (PhasePair.comp e1))
            (hx2 : x ∉ compSet h.H h.hermitian (PhasePair.comp e2)) : ∀ y : Bus B, h.H x y = 0 := by
          intro y; by_contra hxy
          have hne : x ≠ y := fun hEq => hxy (by rw [hEq]; exact h.diagonal_zero y)
          let cx := compOf h.H h.hermitian x
          have hxMem : x ∈ compSet h.H h.hermitian cx := by
            simp [compSet, cx]
          have hyMem : y ∈ compSet h.H h.hermitian cx := by
            simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, cx]
            have hyx : h.H y x ≠ 0 := by
              have := congrFun (congrFun h.hermitian y) x
              simp only [Matrix.conjTranspose_apply] at this
              rw [← this]; exact star_ne_zero.mpr hxy
            exact Quotient.sound (Relation.ReflTransGen.single ⟨hne.symm, hyx⟩)
          have hSub2 : ({x, y} : Finset (Bus B)) ⊆ compSet h.H h.hermitian cx := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard2 : (compSet h.H h.hermitian cx).card = 2 := by
            have hGe : 2 ≤ (compSet h.H h.hermitian cx).card := by
              calc 2 = ({x, y} : Finset (Bus B)).card := (Finset.card_pair hne).symm
                _ ≤ (compSet h.H h.hermitian cx).card := Finset.card_le_card hSub2
            exact le_antisymm (h.small cx) hGe
          have hcx1 : cx ≠ PhasePair.comp e1 := fun hEq => hx1 (hEq ▸ hxMem)
          have hcx2 : cx ≠ PhasePair.comp e2 := fun hEq => hx2 (hEq ▸ hxMem)
          let S3 : Finset (GraphComp h.H h.hermitian) := {PhasePair.comp e1, PhasePair.comp e2, cx}
          have hSub : S3 ⊆ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 2) := by
            intro c hc
            simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hc with rfl | rfl | rfl
            · rw [PhasePair.vertices e1, Finset.card_pair (PhasePair.distinct e1)]
            · rw [PhasePair.vertices e2, Finset.card_pair (PhasePair.distinct e2)]
            · exact hcard2
          have hCard3 : S3.card = 3 := by
            simp only [S3]
            rw [Finset.card_insert_of_notMem, Finset.card_pair hcx2.symm]
            simp [he12, hcx1.symm]
          have hLe : 3 ≤ h.edgeCount := by
            rw [← hCard3]; exact Finset.card_le_card hSub
          omega
        have hSingleNonneg (x : Bus B) (hx1 : x ∉ compSet h.H h.hermitian (PhasePair.comp e1))
            (hx2 : x ∉ compSet h.H h.hermitian (PhasePair.comp e2)) : 0 ≤ dM x := by
          have hMxx : M x x = (dM x : ℂ) := by
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
          have hMxy : ∀ y, y ≠ x → M x y = 0 := fun y hy => by
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_ne _ (Ne.symm hy), Matrix.smul_apply,
              hSingleH x hx1 hx2 y, smul_zero, add_zero]
          have hSq := congrFun (congrFun hMI x) x
          rw [Matrix.mul_apply, Finset.sum_eq_single x] at hSq
          · rw [hMxx] at hSq
            have hR : dM x * dM x = dM x := by exact_mod_cast hSq
            nlinarith [sq_nonneg (dM x)]
          · intro k _ hk; rw [hMxy k hk, zero_mul]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        -- Trace of `M` equals `∑ dM i = 2`, while sum over `e1 ∪ e2` is ALREADY `1 + 1 = 2`!
        let U4 : Finset (Bus B) :=
          compSet h.H h.hermitian (PhasePair.comp e1) ∪ compSet h.H h.hermitian (PhasePair.comp e2)
        have hSumU4 : (∑ i ∈ U4, dM i) = 2 := by
          rw [Finset.sum_union hDisj, PhasePair.vertices e1, PhasePair.vertices e2,
            Finset.sum_pair (PhasePair.distinct e1), Finset.sum_pair (PhasePair.distinct e2),
            hEdgeSum e1, hEdgeSum e2]; norm_num
        have hSumAll : (∑ i : Bus B, dM i) = 2 := by
          have hT : (∑ i : Bus B, (dM i : ℂ)) = 2 := by
            simpa [Matrix.trace, Matrix.diag_apply, hMF, h.diagonal_zero] using hMT
          exact_mod_cast hT
        have hSumRest : (∑ i ∈ Finset.univ \ U4, dM i) = 0 := by
          have hSplit := Finset.sum_sdiff (Finset.subset_univ U4) (f := dM)
          linarith
        intro x hx1 hx2
        have hxMem : x ∈ Finset.univ \ U4 := by simp [U4, hx1, hx2]
        have hdx0 : dM x = 0 := by
          have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U4, Finset.mem_union, not_or] at hi
            exact hSingleNonneg i hi.1 hi.2).mp hSumRest
          exact hAll0 x hxMem
        refine ⟨hdx0, fun y => ⟨?_, ?_⟩⟩
        · by_cases hy : x = y
          · subst hy; rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_eq, hdx0, Complex.ofReal_zero,
              Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
          · rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_ne _ hy, zero_add, Matrix.smul_apply,
              hSingleH x hx1 hx2 y, smul_zero]
        · by_cases hy : y = x
          · subst hy; rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_eq, hdx0, Complex.ofReal_zero,
              Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
          · have hHyx : h.H y x = 0 := by
              have := congrFun (congrFun h.hermitian y) x
              simp only [Matrix.conjTranspose_apply] at this
              rw [← this, hSingleH x hx1 hx2 y, star_zero]
            rw [hMF, Matrix.add_apply, Matrix.diagonal_apply_ne _ hy, zero_add, Matrix.smul_apply,
              hHyx, smul_zero]
      have hSuppQ := hSuppQR Q dQ tQ htQ hQI hQT hQForm
      have hSuppR := hSuppQR R dR tR htR hRI hRT hRForm
      -- Show `Q + R = pairProj e1 + pairProj e2` via Frobenius norm of `S := (pairProj e1 + pairProj e2) - (Q + R)`!
      have hPe1Pe2 : pairProj e1 * pairProj e2 = 0 := by
        ext i j
        simp only [Matrix.mul_apply, pairProj, mediatorSupportProj, Matrix.diagonal_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : i = k
        · subst h1
          by_cases h2 : i = j
          · subst h2
            by_cases hi1 : i ∈ compSet h.H h.hermitian (PhasePair.comp e1)
            · have hi2 : i ∉ compSet h.H h.hermitian (PhasePair.comp e2) := Finset.disjoint_left.mp hDisj hi1
              simp [hi1, hi2]
            · simp [hi1]
          · simp [h2]
        · simp [h1]
      have hQR0 : Q * R = 0 := by
        have hOn : onSite (Q * R) = 0 := by
          have h1 : onSite Q * onSite R = onSite (Q * R) := by
            simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          rw [← h1, ← hQ, ← hR]
          have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
          calc g * onSite (pairProj e1) * gᴴ * (g * onSite (pairProj e2) * gᴴ)
              = g * onSite (pairProj e1) * (gᴴ * g) * onSite (pairProj e2) * gᴴ := by simp only [Matrix.mul_assoc]
            _ = g * (onSite (pairProj e1) * onSite (pairProj e2)) * gᴴ := by rw [hgL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = g * onSite (pairProj e1 * pairProj e2) * gᴴ := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = 0 := by rw [hPe1Pe2, onSite, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
        ext i j; have := congrFun (congrFun hOn (0, i)) (0, j)
        simpa [onSite, Matrix.kroneckerMap_apply] using this
      have hRQ0 : R * Q = 0 := by
        calc R * Q = (Q * R)ᴴ := by rw [Matrix.conjTranspose_mul, hQH, hRH]
          _ = 0 := by rw [hQR0, Matrix.conjTranspose_zero]
      let E12 : CMatrix (Bus B) (Bus B) := pairProj e1 + pairProj e2
      have hE12H : E12.IsHermitian := by
        show (pairProj e1 + pairProj e2)ᴴ = pairProj e1 + pairProj e2
        rw [Matrix.conjTranspose_add]
        congr 1 <;> (ext i j; by_cases hij : i = j <;> simp [pairProj, mediatorSupportProj, hij, Ne.symm])
      have hE12Sq : E12 * E12 = E12 := by
        have hDiagSq (S : Finset (Bus B)) : mediatorSupportProj S * mediatorSupportProj S = mediatorSupportProj S := by
          ext i j; simp only [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> by_cases hi : i ∈ S <;> simp [hij, hi]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hSq1 : pairProj e1 * pairProj e1 = pairProj e1 := hDiagSq _
        have hSq2 : pairProj e2 * pairProj e2 = pairProj e2 := hDiagSq _
        have hPe2Pe1 : pairProj e2 * pairProj e1 = 0 := by
          ext i j
          simp only [Matrix.mul_apply, pairProj, mediatorSupportProj, Matrix.diagonal_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : i = k
          · subst h1
            by_cases h2 : i = j
            · subst h2
              by_cases hi1 : i ∈ compSet h.H h.hermitian (PhasePair.comp e1)
              · have hi2 : i ∉ compSet h.H h.hermitian (PhasePair.comp e2) := Finset.disjoint_left.mp hDisj hi1
                simp [hi1, hi2]
              · simp [hi1]
            · simp [h2]
          · simp [h1]
        simp only [E12, Matrix.add_mul, Matrix.mul_add, hSq1, hSq2, hPe1Pe2, hPe2Pe1, add_zero, zero_add]
      have hE12MulQR : E12 * (Q + R) = Q + R := by
        ext i j
        simp only [E12, Matrix.mul_apply, Matrix.add_apply, pairProj, mediatorSupportProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hi1 : i ∈ compSet h.H h.hermitian (PhasePair.comp e1)
          · have hi2 : i ∉ compSet h.H h.hermitian (PhasePair.comp e2) := Finset.disjoint_left.mp hDisj hi1
            simp [hi1, hi2]
          · by_cases hi2 : i ∈ compSet h.H h.hermitian (PhasePair.comp e2)
            · simp [hi1, hi2]
            · simp [hi1, hi2, (hSuppQ i hi1 hi2).2 j |>.1, (hSuppR i hi1 hi2).2 j |>.1]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hQRMulE12 : (Q + R) * E12 = Q + R := by
        calc (Q + R) * E12 = (E12 * (Q + R))ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, hQH, hRH, hE12H]
          _ = Q + R := by rw [hE12MulQR, Matrix.conjTranspose_add, hQH, hRH]
      have hQReqE12 : Q + R = E12 := by
        let S : CMatrix (Bus B) (Bus B) := E12 - (Q + R)
        have hSH : Sᴴ = S := by
          simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hE12H.eq, hQH.eq, hRH.eq]
        have hSSq : S * S = S := by
          have hQRSq : (Q + R) * (Q + R) = Q + R := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQI, hRI, hQR0, hRQ0, add_zero, zero_add]
          calc S * S = E12 * E12 - E12 * (Q + R) - (Q + R) * E12 + (Q + R) * (Q + R) := by
                simp only [S, Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
            _ = S := by
                rw [hE12Sq, hE12MulQR, hQRMulE12, hQRSq]
                simp only [S]; ext i j; simp
        have hE12Tr : E12.trace = 4 := by
          have hT (a : PhasePair h.H h.hermitian) : (pairProj a).trace = 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, pairProj, mediatorSupportProj, Matrix.diagonal_apply_eq,
              PhasePair.vertices a]
            rw [Finset.sum_boole]
            have hEq : Finset.univ.filter (fun x => x ∈ ({PhasePair.u a, PhasePair.v a} : Finset (Bus B))) =
                {PhasePair.u a, PhasePair.v a} := by ext x; simp
            rw [hEq, Finset.card_pair (PhasePair.distinct a)]; norm_num
          simp only [E12, Matrix.trace_add, hT e1, hT e2]; norm_num
        have hSTr : (Sᴴ * S).trace = 0 := by
          rw [hSH, hSSq]; simp only [S, Matrix.trace_sub, Matrix.trace_add, hE12Tr, hQT, hRT]; norm_num
        have hS0 : S = 0 := by
          have hSum0 : (∑ i : Bus B, ∑ j : Bus B, Complex.normSq (S j i)) = 0 := by
            have hRe := congrArg Complex.re hSTr
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.zero_re, Complex.re_sum] at hRe
            have hTerm (i j : Bus B) : (star (S j i) * S j i).re = Complex.normSq (S j i) := by
              rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
            simpa only [hTerm] using hRe
          ext i j
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hSum0 j (Finset.mem_univ j)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            Complex.normSq_nonneg _).mp h1 i (Finset.mem_univ i)
          exact Complex.normSq_eq_zero.mp h2
        exact (sub_eq_zero.mp hS0).symm
      -- Now `gᴴ * onSite (pairProj e2) * g = onSite (E12 - P)` with `tP2 = -tP ≠ 0`!
      let P2 : CMatrix (Bus B) (Bus B) := E12 - P
      let dP2 : Bus B → ℝ := fun i =>
        (if i ∈ compSet h.H h.hermitian (PhasePair.comp e1) then 1 else 0) +
        (if i ∈ compSet h.H h.hermitian (PhasePair.comp e2) then 1 else 0) - dP i
      have hP2Form : P2 = Matrix.diagonal (fun i => (dP2 i : ℂ)) + ((-tP : ℝ) : ℂ) • h.H := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [P2, E12, dP2, hPForm, pairProj, mediatorSupportProj, Matrix.sub_apply,
            Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero,
            smul_zero, add_zero]
          split_ifs <;> push_cast <;> ring
        · simp only [P2, E12, hPForm, pairProj, mediatorSupportProj, Matrix.sub_apply,
            Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul,
            zero_add, zero_sub]
          push_cast; ring
      have hP2Map : gᴴ * onSite (pairProj e2) * g = onSite P2 := by
        have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hE12Inv : gᴴ * onSite E12 * g = onSite E12 := by
          have hFwd : g * onSite E12 * gᴴ = onSite E12 := by
            calc g * onSite E12 * gᴴ
                = g * onSite (pairProj e1) * gᴴ + g * onSite (pairProj e2) * gᴴ := by
                    simp only [E12, onSite, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
              _ = onSite Q + onSite R := by rw [hQ, hR]
              _ = onSite (Q + R) := by simp only [onSite, Matrix.kronecker_add]
              _ = onSite E12 := by rw [hQReqE12]
          calc gᴴ * onSite E12 * g = gᴴ * (g * onSite E12 * gᴴ) * g := by rw [hFwd]
            _ = (gᴴ * g) * onSite E12 * (gᴴ * g) := by simp only [Matrix.mul_assoc]
            _ = onSite E12 := by rw [hgL, Matrix.one_mul, Matrix.mul_one]
        calc gᴴ * onSite (pairProj e2) * g
            = gᴴ * onSite E12 * g - gᴴ * onSite (pairProj e1) * g := by
                have : pairProj e2 = E12 - pairProj e1 := by simp [E12]
                rw [this]; simp only [onSite, kronecker_sub, Matrix.mul_sub, Matrix.sub_mul]
          _ = onSite E12 - onSite P := by rw [hE12Inv, hP]
          _ = onSite P2 := by simp only [P2, onSite, kronecker_sub]
      have hP2H : P2.IsHermitian := by
        show (E12 - P)ᴴ = E12 - P; rw [Matrix.conjTranspose_sub, hE12H, hPH]
      have hP2I : P2 * P2 = P2 := by
        have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        have hSq2 : pairProj e2 * pairProj e2 = pairProj e2 := by
          ext i j; simp only [Matrix.mul_apply, pairProj, mediatorSupportProj, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> by_cases hi : i ∈ compSet h.H h.hermitian (PhasePair.comp e2) <;> simp [hij, hi]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hOn : onSite (P2 * P2) = onSite P2 := by
          calc onSite (P2 * P2) = onSite P2 * onSite P2 := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = (gᴴ * onSite (pairProj e2) * g) * (gᴴ * onSite (pairProj e2) * g) := by rw [hP2Map]
            _ = gᴴ * onSite (pairProj e2) * (g * gᴴ) * onSite (pairProj e2) * g := by simp only [Matrix.mul_assoc]
            _ = gᴴ * (onSite (pairProj e2) * onSite (pairProj e2)) * g := by rw [hgR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = gᴴ * onSite (pairProj e2 * pairProj e2) * g := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = onSite P2 := by rw [hSq2, hP2Map]
        ext i j; have := congrFun (congrFun hOn (0, i)) (0, j)
        simpa [onSite, Matrix.kroneckerMap_apply] using this
      exact eq_tilted_c1_edge2_split_order_no_split ctx h g hg hZeroGG e2 e1 he12.symm
        (fun z hz => (hEdgeOrd e2 z hz).trans hu2) (fun z hz => (hEdgeOrd e1 z hz).trans hu1)
        hR00 hR11 P2 R Q hP2H hP2I hRH hRI hRT hQH hQI hQT hP2Map hR hQ
        dP2 dR dQ (-tP) tR tQ (neg_ne_zero.mpr htP) htR htQ hP2Form hRForm hQForm
    · exact eq_tilted_zeroOffPhase_edge2_split_single_order_false ctx h g hg hZeroGG
        e1 e2 he12 1 ⟨hu1, (hAllSame _ _ (PhasePair.edge e1)).symm.trans hu1⟩
        ⟨hu2, (hAllSame _ _ (PhasePair.edge e2)).symm.trans hu2⟩ hR11
        P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · obtain ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ := hNonZ
    have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
        siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 := by
      intro i j hHij
      have hNotZij := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2 i j hHij
      intro h0; exact hNotZij 0 (by simpa using h0)
    have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
      fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hMoveAll : ∀ l ∈ wordLetters, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWordMem l hl
      cases l with
      | siteA gA =>
        have hgAH : localLiftA gAᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hMem
        have hProdMem : localLiftA (gA₀ * gAᴴ) ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₀ _ hgAH
        exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem O
          hEdgeNz (hZeroAll _ hProdMem) (hBareAll gA hMem)
          (fun d => by simpa only [Matrix.conjTranspose_conjTranspose] using hBareAll gAᴴ hgAH d)
      | siteB gB =>
        by_cases hActB : ∃ kB : SiteGate B, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB
        · obtain ⟨kB, hkB, hAct⟩ := hActB
          exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
            h.nonzero hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
            kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct gB ((liftA_mem_swap_iff ctx gB).mpr hMem)
        · push_neg at hActB
          have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
            change 2 ≤ h.edgeCount; omega
          obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
          have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hActB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
    have hWhole : ∀ comp : GraphComp h.H h.hermitian, ∃ d : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian comp) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian d) := by
      rw [← hWordT]
      intro comp
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hMoveAll comp
      exact ⟨d, hd⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hWhole
  · push_neg at hNonZ
    exact false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z ctx h wordLetters hWordMem hWordT
      (by omega) hAllSame hR00 hR11 hZeroAll (fun g O u v hg huv => hNonZ g O u v hg huv)

end Section2M1SplitOrderClose

/-! ## Section 3: Micro-Case M2 — Unconditional Closure of `edgeCount = 1` Cross-Order (`hSymAll`) -/

section Section3M2CrossOrderSym

private lemma pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- Every `2×2` traceless Hermitian involution `Z` (`Zᴴ = Z`, `Z * Z = 1`, `Z.trace = 0`)
is unitarily conjugate to `pauliZ`. -/
private lemma qmat_traceless_involution_diag (Z : QMat)
    (hZH : Zᴴ = Z) (hZSq : Z * Z = 1) (hZtr : Z.trace = 0) :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Z = U * pauliZ * Uᴴ := by
  have hZ00_re : star (Z 0 0) = Z 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hZH 0) 0
  have hZ11 : Z 1 1 = -Z 0 0 := by
    have : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hZtr
    linear_combination this
  have hZ10 : Z 1 0 = star (Z 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hZH 1) 0).symm
  let z : ℝ := (Z 0 0).re
  have hzC : (z : ℂ) = Z 0 0 := by
    apply Complex.ext
    · rfl
    · have hIm := congrArg Complex.im hZ00_re
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at hIm ⊢
      linarith
  have hNormEq : z ^ 2 + Complex.normSq (Z 0 1) = 1 := by
    have h00 := congrFun (congrFun hZSq 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hZ10, ← hzC] at h00
    have hRe := congrArg Complex.re h00
    have hMul : (Z 0 1 * star (Z 0 1)).re = Complex.normSq (Z 0 1) := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simpa [sq, hMul] using hRe
  by_cases hw : Z 0 1 = 0
  · have hz2 : z ^ 2 = 1 := by simpa [hw] using hNormEq
    rcases sq_eq_one_iff.mp hz2 with hz1 | hzm1
    · refine ⟨1, by simp, by simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ, hZ11, hZ10, hw, ← hzC, hz1]
    · let X : QMat := Matrix.of ![![0, 1], ![1, 0]]
      have hXU : Xᴴ * X = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨X, hXU, mul_eq_one_comm.mp hXU, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, hZ11, hZ10, hw, ← hzC, hzm1]
  · have hnsPos : 0 < Complex.normSq (Z 0 1) := Complex.normSq_pos.mpr hw
    have h1mzPos : 0 < 1 - z := by nlinarith [sq_nonneg (z - 1)]
    have hDpos : 0 < 2 * (1 - z) := by linarith
    let s : ℝ := Real.sqrt (2 * (1 - z))
    have hsPos : 0 < s := Real.sqrt_pos.mpr hDpos
    have hsNe : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
    have hsSq : (s : ℂ) ^ 2 = (2 : ℂ) * (1 - (z : ℂ)) := by
      have : s ^ 2 = 2 * (1 - z) := Real.sq_sqrt (le_of_lt hDpos)
      exact_mod_cast this
    have hNormC : (starRingEnd ℂ) (Z 0 1) * Z 0 1 = 1 - (z : ℂ) ^ 2 := by
      have h1 : (Complex.normSq (Z 0 1) : ℂ) = 1 - (z : ℂ) ^ 2 := by
        exact_mod_cast (by linarith : Complex.normSq (Z 0 1) = 1 - z ^ 2)
      rw [← Complex.normSq_eq_conj_mul_self, h1]
    let c : ℂ := (s : ℂ)⁻¹
    have hcStar : (starRingEnd ℂ) c = c := by simp [c]
    have hcSq : c * c * (2 * (1 - (z : ℂ))) = 1 := by
      dsimp only [c]; rw [← hsSq]; field_simp [hsNe]
    let w : ℂ := Z 0 1
    let u00 : ℂ := c * w
    let u10 : ℂ := c * (1 - (z : ℂ))
    let u01 : ℂ := -c * (1 - (z : ℂ))
    let u11 : ℂ := c * (starRingEnd ℂ) w
    let U : QMat := Matrix.of ![![u00, u01], ![u10, u11]]
    have hU : Uᴴ * U = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, U, u00, u01, u10, u11, w, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_sub,
          map_one, Complex.conj_ofReal, hcStar, RingHomCompTriple.comp_apply,
          RingHom.id_apply, ↓reduceIte, Fin.reduceEq]
      · linear_combination (c * c) * hNormC + hcSq
      · ring
      · ring
      · linear_combination (c * c) * hNormC + hcSq
    refine ⟨U, hU, mul_eq_one_comm.mp hU, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, U, u00, u01, u10, u11, w, pauliZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_sub, map_one,
        Complex.conj_ofReal, hcStar, Complex.conj_conj, hZ11, hZ10, ← hzC]
    · linear_combination -(c * c) * hNormC - (z : ℂ) * hcSq
    · linear_combination -(Z 0 1) * hcSq
    · linear_combination -((starRingEnd ℂ) (Z 0 1)) * hcSq
    · linear_combination (c * c) * hNormC + (z : ℂ) * hcSq

/-- Every `2×2` Hermitian matrix `H` is unitarily diagonalizable with real eigenvalues. -/
private lemma qmat_herm_diag (H : QMat) (hH : Hᴴ = H) :
    ∃ (U : QMat) (d0 d1 : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = U * Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] * Uᴴ := by
  by_cases hSc : ∃ c : ℂ, H = c • (1 : QMat)
  · obtain ⟨c, rfl⟩ := hSc
    have hcStar : star c = c := by
      have h00 := congrFun (congrFun hH 0) 0
      simpa [Matrix.conjTranspose_apply] using h00
    have hcR : (c.re : ℂ) = c := by
      apply Complex.ext
      · rfl
      · have hIm := congrArg Complex.im hcStar
        simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at hIm ⊢; linarith
    refine ⟨1, c.re, c.re, by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcR]
  · push_neg at hSc
    obtain ⟨ZB, hZBH, hZBSq, hZBtr, hZBCommH, _, hSpan⟩ := qmat_nonscalar_herm_involution H hH hSc
    obtain ⟨U, hUL, hUR, hZDiag⟩ := qmat_traceless_involution_diag ZB hZBH hZBSq hZBtr
    -- Since `H` commutes with `ZB = U * pauliZ * Uᴴ`, `D := Uᴴ * H * U` commutes with `pauliZ`, hence is diagonal!
    let D : QMat := Uᴴ * H * U
    have hDH : Dᴴ = D := by
      simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
    have hDZ : D * pauliZ = pauliZ * D := by
      have hC : H * ZB = ZB * H := hZBCommH.eq.symm
      calc D * pauliZ = Uᴴ * (H * (U * pauliZ * (Uᴴ * U))) := by
            rw [hUL, Matrix.mul_one]; dsimp only [D]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (H * ZB) * U := by rw [hZDiag]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (ZB * H) * U := by rw [hC]
        _ = (Uᴴ * U) * pauliZ * (Uᴴ * H * U) := by
            rw [hZDiag]; simp only [Matrix.mul_assoc]
        _ = pauliZ * D := by
            rw [hUL, Matrix.one_mul]
    have hD01 : D 0 1 = 0 := by
      have h := congrFun (congrFun hDZ 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination -h / 2
    have hD10 : D 1 0 = 0 := by
      have h := congrFun (congrFun hDZ 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination h / 2
    have hD00 : ((D 0 0).re : ℂ) = D 0 0 := by
      have h00 : star (D 0 0) = D 0 0 := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hDH 0) 0
      apply Complex.ext; rfl
      have hIm := congrArg Complex.im h00; simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at hIm ⊢; linarith
    have hD11 : ((D 1 1).re : ℂ) = D 1 1 := by
      have h11 : star (D 1 1) = D 1 1 := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hDH 1) 1
      apply Complex.ext; rfl
      have hIm := congrArg Complex.im h11; simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at hIm ⊢; linarith
    have hDeq : D = Matrix.diagonal ![((D 0 0).re : ℂ), ((D 1 1).re : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hD00, hD11, hD01, hD10]
    refine ⟨U, (D 0 0).re, (D 1 1).re, hUL, hUR, ?_⟩
    rw [← hDeq]; dsimp only [D]
    calc H = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * H * U) * Uᴴ := by simp only [Matrix.mul_assoc]

/-- Every `2×2` unitary matrix `W` is unitarily diagonalizable with unit-modulus eigenvalues. -/
private lemma qmat_unitary_diag (W : QMat) (hWL : Wᴴ * W = 1) :
    ∃ (V : QMat) (l0 l1 : ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ star l0 * l0 = 1 ∧ star l1 * l1 = 1 ∧
      W = V * Matrix.diagonal ![l0, l1] * Vᴴ := by
  have hWR : W * Wᴴ = 1 := mul_eq_one_comm.mp hWL
  let H1 : QMat := ((1 / 2 : ℂ)) • (W + Wᴴ)
  let H2 : QMat := (-(Complex.I / 2)) • (W - Wᴴ)
  have hH1 : H1ᴴ = H1 := by
    simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have hS : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hS, add_comm]
  have hH2 : H2ᴴ = H2 := by
    simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hS : star (-(Complex.I / 2)) = Complex.I / 2 := by
      rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [hS]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hWDecomp : W = H1 + Complex.I • H2 := by
    ext i j; simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (W i j - Wᴴ i j) / 2 * hI2
  have hComm : H1 * H2 = H2 * H1 := by
    dsimp only [H1, H2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      hWL, hWR]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hDiagFrom (V : QMat) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
      (h01 : (Vᴴ * W * V) 0 1 = 0) (h10 : (Vᴴ * W * V) 1 0 = 0) :
      ∃ (l0 l1 : ℂ), star l0 * l0 = 1 ∧ star l1 * l1 = 1 ∧
        W = V * Matrix.diagonal ![l0, l1] * Vᴴ := by
    let D := Vᴴ * W * V
    have hDU : Dᴴ * D = 1 := by
      dsimp only [D]
      calc (Vᴴ * W * V)ᴴ * (Vᴴ * W * V)
          = Vᴴ * Wᴴ * (V * Vᴴ) * W * V := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Vᴴ * (Wᴴ * W) * V := by rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWL, Matrix.mul_one, hVL]
    have h01' : D 0 1 = 0 := h01
    have h10' : D 1 0 = 0 := h10
    have hD0 : star (D 0 0) * D 0 0 = 1 := by
      have h := congrFun (congrFun hDU 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01', h10'] using h
    have hD1 : star (D 1 1) * D 1 1 = 1 := by
      have h := congrFun (congrFun hDU 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01', h10'] using h
    have hDeq : D = Matrix.diagonal ![D 0 0, D 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01', h10']
    refine ⟨D 0 0, D 1 1, hD0, hD1, ?_⟩
    rw [← hDeq]; dsimp only [D]
    calc W = (V * Vᴴ) * W * (V * Vᴴ) := by rw [hVR, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * W * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  obtain ⟨V, d0, d1, hVL, hVR, hH1D⟩ := qmat_herm_diag H1 hH1
  by_cases hd : d0 = d1
  · subst hd
    have hH1Sc : H1 = (d0 : ℂ) • (1 : QMat) := by
      rw [hH1D]
      have hDiag : Matrix.diagonal ![((d0 : ℂ)), ((d0 : ℂ))] = (d0 : ℂ) • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hDiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVR]
    obtain ⟨V2, e0, e1, hV2L, hV2R, hH2D⟩ := qmat_herm_diag H2 hH2
    have hV2W : V2ᴴ * W * V2 = (d0 : ℂ) • (1 : QMat) + Complex.I • Matrix.diagonal ![((e0 : ℂ)), ((e1 : ℂ))] := by
      rw [hWDecomp, hH1Sc, hH2D]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, hV2L]
      rw [← Matrix.mul_assoc V2ᴴ V2, hV2L, Matrix.one_mul]
    obtain ⟨l0, l1, hl0, hl1, hW⟩ := hDiagFrom V2 hV2L hV2R
      (by rw [hV2W]; simp) (by rw [hV2W]; simp)
    exact ⟨V2, l0, l1, hV2L, hV2R, hl0, hl1, hW⟩
  · let D2 := Vᴴ * H2 * V
    have hD1 : Vᴴ * H1 * V = Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] := by
      rw [hH1D]
      calc Vᴴ * (V * Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] := by rw [hVL, Matrix.one_mul, Matrix.mul_one]
    have hCommD : Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] * D2 =
        D2 * Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] := by
      rw [← hD1]; dsimp only [D2]
      calc Vᴴ * H1 * V * (Vᴴ * H2 * V) = Vᴴ * H1 * (V * Vᴴ) * H2 * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (H1 * H2) * V := by rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * (H2 * H1) * V := by rw [hComm]
        _ = Vᴴ * H2 * (V * Vᴴ) * H1 * V := by rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * H2 * V * (Vᴴ * H1 * V) := by simp only [Matrix.mul_assoc]
    have hneC : ((d0 : ℂ) - (d1 : ℂ)) ≠ 0 := by
      intro h0; exact hd (by exact_mod_cast sub_eq_zero.mp h0)
    have hD2_01 : D2 0 1 = 0 := by
      have h := congrFun (congrFun hCommD 0) 1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h
      exact (mul_eq_zero.mp (by linear_combination h : ((d0 : ℂ) - (d1 : ℂ)) * D2 0 1 = 0)).resolve_left hneC
    have hD2_10 : D2 1 0 = 0 := by
      have h := congrFun (congrFun hCommD 1) 0
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h
      exact (mul_eq_zero.mp (by linear_combination -h : ((d0 : ℂ) - (d1 : ℂ)) * D2 1 0 = 0)).resolve_left hneC
    have hVW : Vᴴ * W * V = Matrix.diagonal ![((d0 : ℂ)), ((d1 : ℂ))] + Complex.I • D2 := by
      rw [hWDecomp, ← hD1]; dsimp only [D2]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    obtain ⟨l0, l1, hl0, hl1, hW⟩ := hDiagFrom V hVL hVR
      (by rw [hVW]; simp [hD2_01]) (by rw [hVW]; simp [hD2_10])
    exact ⟨V, l0, l1, hVL, hVR, hl0, hl1, hW⟩

/-- If `U` is a non-scalar `2×2` unitary and `V` is unitary, then `{V (W - Uᴴ W U) Vᴴ | W : QMat}`
has complex dimension `2` and CANNOT be contained in `ℂ • pauliZ`. -/
private lemma qmat_conj_diff_not_in_span_Z (U V : QMat)
    (hUL : Uᴴ * U = 1) (hVL : Vᴴ * V = 1)
    (hNonSc : ∀ c : ℂ, U ≠ c • (1 : QMat))
    (hSpan : ∀ W : QMat, ∃ z : ℂ, V * (W - Uᴴ * W * U) * Vᴴ = z • pauliZ) :
    False := by
  obtain ⟨W0, l0, l1, hW0L, hW0R, hl0, hl1, hU⟩ := qmat_unitary_diag U hUL
  have hlne : l0 ≠ l1 := by
    intro hEq; subst hEq; apply hNonSc l0
    rw [hU]
    have : Matrix.diagonal ![l0, l0] = l0 • (1 : QMat) := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW0R]
  have h1 : 1 - star l0 * l1 ≠ 0 := by
    intro h0
    have hEq : star l0 * l1 = 1 := sub_eq_zero.mp h0 |>.symm
    apply hlne
    calc l0 = l0 * (star l0 * l1) := by rw [hEq, mul_one]
      _ = (star l0 * l0) * l1 := by ring
      _ = l1 := by rw [hl0, one_mul]
  have h2 : 1 - star l1 * l0 ≠ 0 := by
    intro h0
    have : star (1 - star l1 * l0) = 0 := by rw [h0, star_zero]
    simp only [star_sub, star_one, star_mul', star_star] at this
    exact h1 (by linear_combination this)
  let Q : QMat := V * W0
  have hQL : Qᴴ * Q = 1 := by
    dsimp only [Q]
    calc (V * W0)ᴴ * (V * W0) = W0ᴴ * (Vᴴ * V) * W0 := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVL, Matrix.mul_one, hW0L]
  have hEval (a b : Qubit) :
      V * (W0 * Matrix.single a b (1 : ℂ) * W0ᴴ - Uᴴ * (W0 * Matrix.single a b (1 : ℂ) * W0ᴴ) * U) * Vᴴ =
      (1 - star (![l0, l1] a) * ![l0, l1] b) • (Q * Matrix.single a b (1 : ℂ) * Qᴴ) := by
    have hDConj : (Matrix.diagonal ![l0, l1])ᴴ * Matrix.single a b (1 : ℂ) * Matrix.diagonal ![l0, l1] =
        (star (![l0, l1] a) * ![l0, l1] b) • Matrix.single a b (1 : ℂ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
        · intro k _ hk; simp [hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro k _ hk; simp [hk]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hUConj : Uᴴ * (W0 * Matrix.single a b (1 : ℂ) * W0ᴴ) * U =
        W0 * ((star (![l0, l1] a) * ![l0, l1] b) • Matrix.single a b (1 : ℂ)) * W0ᴴ := by
      rw [hU]
      calc (W0 * Matrix.diagonal ![l0, l1] * W0ᴴ)ᴴ * (W0 * Matrix.single a b 1 * W0ᴴ) *
              (W0 * Matrix.diagonal ![l0, l1] * W0ᴴ)
          = W0 * ((Matrix.diagonal ![l0, l1])ᴴ * ((W0ᴴ * W0) * Matrix.single a b 1) *
              ((W0ᴴ * W0) * Matrix.diagonal ![l0, l1])) * W0ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = W0 * ((Matrix.diagonal ![l0, l1])ᴴ * Matrix.single a b 1 * Matrix.diagonal ![l0, l1]) * W0ᴴ := by
            rw [hW0L, Matrix.one_mul, Matrix.one_mul]
        _ = _ := by rw [hDConj]
    rw [hUConj]
    simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    rw [sub_smul, one_smul]
  obtain ⟨z01, hz01⟩ := hSpan (W0 * Matrix.single 0 1 (1 : ℂ) * W0ᴴ)
  rw [hEval 0 1] at hz01
  have hQ01 : Q * Matrix.single 0 1 (1 : ℂ) * Qᴴ = (z01 / (1 - star l0 * l1)) • pauliZ := by
    calc Q * Matrix.single 0 1 1 * Qᴴ
        = (1 - star l0 * l1)⁻¹ • ((1 - star l0 * l1) • (Q * Matrix.single 0 1 1 * Qᴴ)) := by
          rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      _ = (z01 / (1 - star l0 * l1)) • pauliZ := by
          simpa [div_eq_inv_mul, smul_smul] using congrArg (fun M => (1 - star l0 * l1)⁻¹ • M) hz01
  -- Look at `Q * E01 * Qᴴ` squared = `0`! Since `pauliZ^2 = 1`, `z01 / (1 - star l0 * l1) = 0`, so `Q * E01 * Qᴴ = 0`!
  have hSq0 : (Q * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Qᴴ) *
      (Q * Matrix.single 0 1 (1 : ℂ) * Qᴴ) = 0 := by
    have hE01Sq : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 0 1 (1 : ℂ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc (Q * Matrix.single 0 1 1 * Qᴴ) * (Q * Matrix.single 0 1 1 * Qᴴ)
        = Q * (Matrix.single 0 1 1 * (Qᴴ * Q) * Matrix.single 0 1 1) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQL, Matrix.mul_one, hE01Sq, Matrix.mul_zero, Matrix.zero_mul]
  rw [hQ01, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_sq] at hSq0
  have hScal0 : z01 / (1 - star l0 * l1) = 0 := by
    have h00 := congrFun (congrFun hSq0 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h00
    exact mul_self_eq_zero.mp h00
  rw [hScal0, zero_smul] at hQ01
  have hE01_0 : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) = 0 := by
    calc Matrix.single 0 1 1 = (Qᴴ * Q) * Matrix.single 0 1 1 * (Qᴴ * Q) := by
          rw [hQL, Matrix.one_mul, Matrix.mul_one]
      _ = Qᴴ * (Q * Matrix.single 0 1 1 * Qᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ01, Matrix.mul_zero, Matrix.zero_mul]
  have hContra := congrFun (congrFun hE01_0 0) 1
  simp at hContra

/-- `(1, 0)` block of `g₀ᴴ (O ⊗ₖ 1) g₀` in terms of the four `Y_M`-eigenbasis blocks `(A, B, C, D)`
of `g̃ = (1 ⊗ₖ HYᴴ) * g₀ * (1 ⊗ₖ HY)`. -/
private def M10_of_blocks (A B C D O : QMat) : QMat :=
  (Complex.I / 2) •
    (((Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D)) +
     ((Aᴴ * O * B + Cᴴ * O * D) - (Bᴴ * O * A + Dᴴ * O * C)))

/-- **STAGE 2 PURE `2×2` STRUCTURAL CLASSIFICATION OF NON-`hSymAll` `4×4` UNITARIES IN `Y_M`-EIGENBASIS:**
Given `g̃ = [[A, B], [C, D]]` unitary satisfying `(A1)`, `(A2)`, and `¬hSymAll`, produces EITHER:
- (`Re(α) ≠ 0`): two Hermitian observables `O1, O2` with `M10(O1) = (i s) • Z` and `M10(O2) = r • Z` (`s, r ∈ ℝ \ {0}`), OR
- (`Re(α) = 0`): two Hermitian observables `O1, O3` with `M10(O1) = (i s) • Z` and `M10(O3) = r • 1` (`s, r ∈ ℝ \ {0}`). -/
private lemma m2_Y_basis_blocks_structure (A B C D : QMat)
    (hU_L1 : Aᴴ * A + Cᴴ * C = 1) (hU_L2 : Bᴴ * B + Dᴴ * D = 1)
    (hU_L12 : Aᴴ * B + Cᴴ * D = 0)
    (hU_R1 : A * Aᴴ + B * Bᴴ = 1) (hU_R2 : C * Cᴴ + D * Dᴴ = 1)
    (_hU_R12 : A * Cᴴ + B * Dᴴ = 0)
    (hA1 : ∀ O : QMat, ∃ z : ℂ, (Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D) = z • pauliZ)
    (hA2 : ∀ O : QMat, ∃ z : ℂ, (A * O * Aᴴ + B * O * Bᴴ) - (C * O * Cᴴ + D * O * Dᴴ) = z • pauliZ)
    (hNe : ∃ O₀ : QMat, (Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (Bᴴ * O₀ * B + Dᴴ * O₀ * D) ≠ 0) :
    (∃ (O1 O2 : QMat) (s r : ℝ), O1ᴴ = O1 ∧ O2ᴴ = O2 ∧ s ≠ 0 ∧ r ≠ 0 ∧
      M10_of_blocks A B C D O1 = (Complex.I * (s : ℂ)) • pauliZ ∧
      M10_of_blocks A B C D O2 = (r : ℂ) • pauliZ) ∨
    (∃ (O1 O3 : QMat) (s r : ℝ), O1ᴴ = O1 ∧ O3ᴴ = O3 ∧ s ≠ 0 ∧ r ≠ 0 ∧
      M10_of_blocks A B C D O1 = (Complex.I * (s : ℂ)) • pauliZ ∧
      M10_of_blocks A B C D O3 = (r : ℂ) • (1 : QMat)) := by
  -- Step 2.1: Equal Gram matrices (`D Dᴴ = A Aᴴ`, `C Cᴴ = B Bᴴ`, `Dᴴ D = Aᴴ A`, `Cᴴ C = Bᴴ B`) from `Tr(Z) = 0`!
  have hGramR : D * Dᴴ = A * Aᴴ ∧ C * Cᴴ = B * Bᴴ := by
    have hTr0 (O : QMat) : (O * (A * Aᴴ + C * Cᴴ - B * Bᴴ - D * Dᴴ)).trace = 0 := by
      obtain ⟨z, hz⟩ := hA1 O
      have hT : ((Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D)).trace = 0 := by
        rw [hz, Matrix.trace_smul, pauliZ_trace, smul_zero]
      have hCyc (X : QMat) : (Xᴴ * O * X).trace = (O * (X * Xᴴ)).trace := by
        calc (Xᴴ * O * X).trace = (X * (Xᴴ * O)).trace := Matrix.trace_mul_comm _ _
          _ = ((X * Xᴴ) * O).trace := by simp only [Matrix.mul_assoc]
          _ = (O * (X * Xᴴ)).trace := Matrix.trace_mul_comm _ _
      simp only [Matrix.trace_sub, Matrix.trace_add, hCyc] at hT
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
      linear_combination hT
    have hEq0 : A * Aᴴ + C * Cᴴ - B * Bᴴ - D * Dᴴ = 0 := by
      ext i j
      have h := hTr0 (Matrix.single j i (1 : ℂ))
      rw [Matrix.trace_mul_comm] at h
      simpa [Matrix.trace_mul_single] using h
    constructor
    · ext i j
      have h0 := congrFun (congrFun hEq0 i) j
      have h1 := congrFun (congrFun hU_R1 i) j
      have h2 := congrFun (congrFun hU_R2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 h1 h2
      linear_combination (h2 - h1 - h0) / 2
    · ext i j
      have h0 := congrFun (congrFun hEq0 i) j
      have h1 := congrFun (congrFun hU_R1 i) j
      have h2 := congrFun (congrFun hU_R2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 h1 h2
      linear_combination (h2 - h1 + h0) / 2
  have hGramL : Dᴴ * D = Aᴴ * A ∧ Cᴴ * C = Bᴴ * B := by
    have hTr0 (O : QMat) : (O * (Aᴴ * A + Bᴴ * B - Cᴴ * C - Dᴴ * D)).trace = 0 := by
      obtain ⟨z, hz⟩ := hA2 O
      have hT : ((A * O * Aᴴ + B * O * Bᴴ) - (C * O * Cᴴ + D * O * Dᴴ)).trace = 0 := by
        rw [hz, Matrix.trace_smul, pauliZ_trace, smul_zero]
      have hCyc (X : QMat) : (X * O * Xᴴ).trace = (O * (Xᴴ * X)).trace := by
        calc (X * O * Xᴴ).trace = (Xᴴ * (X * O)).trace := Matrix.trace_mul_comm _ _
          _ = ((Xᴴ * X) * O).trace := by simp only [Matrix.mul_assoc]
          _ = (O * (Xᴴ * X)).trace := Matrix.trace_mul_comm _ _
      simp only [Matrix.trace_sub, Matrix.trace_add, hCyc] at hT
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
      linear_combination hT
    have hEq0 : Aᴴ * A + Bᴴ * B - Cᴴ * C - Dᴴ * D = 0 := by
      ext i j
      have h := hTr0 (Matrix.single j i (1 : ℂ))
      rw [Matrix.trace_mul_comm] at h
      simpa [Matrix.trace_mul_single] using h
    constructor
    · ext i j
      have h0 := congrFun (congrFun hEq0 i) j
      have h1 := congrFun (congrFun hU_L1 i) j
      have h2 := congrFun (congrFun hU_L2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 h1 h2
      linear_combination (h2 - h1 - h0) / 2
    · ext i j
      have h0 := congrFun (congrFun hEq0 i) j
      have h1 := congrFun (congrFun hU_L1 i) j
      have h2 := congrFun (congrFun hU_L2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 h1 h2
      linear_combination (h1 - h2 - h0) / 2
  -- Step 2.2: Equal singular values (`Aᴴ * A = c2 • 1` with `c2 ∈ (0, 1)`)!
  have hAHA_H : (Aᴴ * A)ᴴ = Aᴴ * A := by simp [Matrix.conjTranspose_mul]
  have hAAH_H : (A * Aᴴ)ᴴ = A * Aᴴ := by simp [Matrix.conjTranspose_mul]
  obtain ⟨V, l0, l1, hVL, hVR, hAHA_D⟩ := qmat_herm_diag (Aᴴ * A) hAHA_H
  obtain ⟨U, r0, r1, hUL, hUR, hAAH_D⟩ := qmat_herm_diag (A * Aᴴ) hAAH_H
  -- Note `Aᴴ * A` and `A * Aᴴ` have the same trace and same trace-of-square, hence same unordered eigenvalues!
  -- Even simpler: prove `l0 = l1` directly! Suppose `l0 ≠ l1`:
  have hEqSing : l0 = l1 := by
    by_contra hne
    -- First show `{r0, r1} = {l0, l1}` via `Tr(Aᴴ A) = Tr(A Aᴴ)` and `Tr((Aᴴ A)^2) = Tr((A Aᴴ)^2)`:
    have hTr1 : r0 + r1 = l0 + l1 := by
      have hC : (A * Aᴴ).trace = (Aᴴ * A).trace := Matrix.trace_mul_comm A Aᴴ
      rw [hAAH_D, hAHA_D] at hC
      have hT (W : QMat) (hWR' : W * Wᴴ = 1) (x y : ℝ) :
          (W * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] * Wᴴ).trace = ((x + y : ℝ) : ℂ) := by
        calc (W * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] * Wᴴ).trace
            = (Wᴴ * (W * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))])).trace := Matrix.trace_mul_comm _ _
          _ = ((Wᴴ * W) * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))]).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal ![((x : ℂ)), ((y : ℂ))]).trace := by rw [mul_eq_one_comm.mp hWR', Matrix.one_mul]
          _ = ((x + y : ℝ) : ℂ) := by simp [Matrix.trace, Fin.sum_univ_two]
      rw [hT U hUR r0 r1, hT V hVR l0 l1] at hC
      exact_mod_cast hC
    have hTr2 : r0 ^ 2 + r1 ^ 2 = l0 ^ 2 + l1 ^ 2 := by
      have hC : ((A * Aᴴ) * (A * Aᴴ)).trace = ((Aᴴ * A) * (Aᴴ * A)).trace := by
        calc ((A * Aᴴ) * (A * Aᴴ)).trace = (A * (Aᴴ * A * Aᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Aᴴ * A * Aᴴ) * A).trace := Matrix.trace_mul_comm _ _
          _ = ((Aᴴ * A) * (Aᴴ * A)).trace := by simp only [Matrix.mul_assoc]
      have hSq (W : QMat) (hWL' : Wᴴ * W = 1) (x y : ℝ) :
          ((W * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] * Wᴴ) *
            (W * Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] * Wᴴ)).trace = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
        calc _ = (W * (Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] * (Wᴴ * W) *
                  Matrix.diagonal ![((x : ℂ)), ((y : ℂ))]) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Wᴴ * (W * (Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] *
                  Matrix.diagonal ![((x : ℂ)), ((y : ℂ))]))).trace := by
                rw [hWL', Matrix.mul_one]; exact Matrix.trace_mul_comm _ _
          _ = ((Wᴴ * W) * (Matrix.diagonal ![((x : ℂ)), ((y : ℂ))] *
                  Matrix.diagonal ![((x : ℂ)), ((y : ℂ))])).trace := by simp only [Matrix.mul_assoc]
          _ = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
                rw [hWL', Matrix.one_mul]; simp [Matrix.trace, Fin.sum_univ_two, sq]
      rw [hAAH_D, hAHA_D, hSq U hUL r0 r1, hSq V hVL l0 l1] at hC
      exact_mod_cast hC
    have hPair : (r0 = l0 ∧ r1 = l1) ∨ (r0 = l1 ∧ r1 = l0) := by
      have hProdEq : r0 * r1 = l0 * l1 := by
        linear_combination ((r0 + r1 + l0 + l1) * hTr1 - hTr2) / 2
      have hProd : (r0 - l0) * (r0 - l1) = 0 := by
        linear_combination r0 * hTr1 - hProdEq
      rcases mul_eq_zero.mp hProd with h0 | h1
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    -- Align `U` so `Uᴴ * (A * Aᴴ) * U = diag(l0, l1)`:
    have hUAligned : ∃ U' : QMat, U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 ∧
        U'ᴴ * (A * Aᴴ) * U' = Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
      · refine ⟨U, hUL, hUR, ?_⟩
        rw [hAAH_D]
        calc Uᴴ * (U * Matrix.diagonal ![((r0 : ℂ)), ((r1 : ℂ))] * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal ![((r0 : ℂ)), ((r1 : ℂ))] * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ![((r0 : ℂ)), ((r1 : ℂ))] := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
      · let X : QMat := Matrix.of ![![0, 1], ![1, 0]]
        have hXU : Xᴴ * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨U * X, ?_, ?_, ?_⟩
        · calc (U * X)ᴴ * (U * X) = Xᴴ * (Uᴴ * U) * X := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUL, Matrix.mul_one, hXU]
        · calc (U * X) * (U * X)ᴴ = U * (X * Xᴴ) * Uᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [mul_eq_one_comm.mp hXU, Matrix.mul_one, hUR]
        · rw [hAAH_D, h0, h1]
          calc (U * X)ᴴ * (U * Matrix.diagonal ![((l1 : ℂ)), ((l0 : ℂ))] * Uᴴ) * (U * X)
              = Xᴴ * ((Uᴴ * U) * Matrix.diagonal ![((l1 : ℂ)), ((l0 : ℂ))] * (Uᴴ * U)) * X := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = Xᴴ * Matrix.diagonal ![((l1 : ℂ)), ((l0 : ℂ))] * X := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
            _ = Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨U', hU'L, hU'R, hAAH_D'⟩ := hUAligned
    have hAHA_D' : Vᴴ * (Aᴴ * A) * V = Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] := by
      rw [hAHA_D]
      calc Vᴴ * (V * Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] := by rw [hVL, Matrix.one_mul, Matrix.mul_one]
    -- Show ANY `X` with `X (Aᴴ A) = (A Aᴴ) X` has `U'ᴴ X V` diagonal!
    have hDiagOfIntertwine (X : QMat) (hInt : X * (Aᴴ * A) = (A * Aᴴ) * X) :
        (U'ᴴ * X * V) 0 1 = 0 ∧ (U'ᴴ * X * V) 1 0 = 0 := by
      let M : QMat := U'ᴴ * X * V
      have hM : M * Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] =
          Matrix.diagonal ![((l0 : ℂ)), ((l1 : ℂ))] * M := by
        dsimp only [M]
        conv_lhs => rw [← hAHA_D']
        conv_rhs => rw [← hAAH_D']
        calc U'ᴴ * X * V * (Vᴴ * (Aᴴ * A) * V) = U'ᴴ * X * (V * Vᴴ) * (Aᴴ * A) * V := by simp only [Matrix.mul_assoc]
          _ = U'ᴴ * (X * (Aᴴ * A)) * V := by rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U'ᴴ * ((A * Aᴴ) * X) * V := by rw [hInt]
          _ = U'ᴴ * (A * Aᴴ) * (U' * U'ᴴ) * X * V := by rw [hU'R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U'ᴴ * (A * Aᴴ) * U' * (U'ᴴ * X * V) := by simp only [Matrix.mul_assoc]
      have hneC : ((l0 : ℂ) - (l1 : ℂ)) ≠ 0 := fun h0 => hne (by exact_mod_cast sub_eq_zero.mp h0)
      constructor
      · have h := congrFun (congrFun hM 0) 1
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp (by linear_combination -h : ((l0 : ℂ) - (l1 : ℂ)) * M 0 1 = 0)).resolve_left hneC
      · have h := congrFun (congrFun hM 1) 0
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp (by linear_combination h : ((l0 : ℂ) - (l1 : ℂ)) * M 1 0 = 0)).resolve_left hneC
    have hAd := hDiagOfIntertwine A (by simp only [Matrix.mul_assoc])
    have hDd := hDiagOfIntertwine D (by rw [← hGramL.1, ← hGramR.1]; simp only [Matrix.mul_assoc])
    have hBB_L : Bᴴ * B = 1 - Aᴴ * A := eq_sub_of_add_eq' (by rw [← hGramL.2]; exact hU_L1)
    have hBB_R : B * Bᴴ = 1 - A * Aᴴ := eq_sub_of_add_eq' hU_R1
    have hBd := hDiagOfIntertwine B (by
      have h1 : B * (1 - Aᴴ * A) = (1 - A * Aᴴ) * B := by
        rw [← hBB_L, ← hBB_R]; simp only [Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at h1
      exact sub_right_inj.mp h1)
    have hCd := hDiagOfIntertwine C (by
      have h1 : C * (1 - Aᴴ * A) = (1 - A * Aᴴ) * C := by
        rw [← hBB_L, ← hGramL.2, ← hBB_R, ← hGramR.2]; simp only [Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at h1
      exact sub_right_inj.mp h1)
    -- In the `(U', V)` basis, `Vᴴ Φ(U' O' U'ᴴ) V` is purely off-diagonal with entry `κ * O' 0 1`!
    let A' := U'ᴴ * A * V
    let B' := U'ᴴ * B * V
    let C' := U'ᴴ * C * V
    let D' := U'ᴴ * D * V
    have hA'd : A' 0 1 = 0 ∧ A' 1 0 = 0 := hAd
    have hB'd : B' 0 1 = 0 ∧ B' 1 0 = 0 := hBd
    have hC'd : C' 0 1 = 0 ∧ C' 1 0 = 0 := hCd
    have hD'd : D' 0 1 = 0 ∧ D' 1 0 = 0 := hDd
    have hConjBlk (X : QMat) (O' : QMat) :
        Vᴴ * (Xᴴ * (U' * O' * U'ᴴ) * X) * V = (U'ᴴ * X * V)ᴴ * O' * (U'ᴴ * X * V) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hNormEq0 : star (A' 0 0) * A' 0 0 + star (C' 0 0) * C' 0 0 -
        (star (B' 0 0) * B' 0 0 + star (D' 0 0) * D' 0 0) = 0 := by
      have h1 : A'ᴴ * A' + C'ᴴ * C' = 1 := by
        dsimp only [A', C']
        calc _ = Vᴴ * (Aᴴ * ((U' * U'ᴴ) * A) + Cᴴ * ((U' * U'ᴴ) * C)) * V := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Vᴴ * (Aᴴ * A + Cᴴ * C) * V := by simp only [hU'R, Matrix.one_mul]
          _ = 1 := by rw [hU_L1, Matrix.mul_one, hVL]
      have h2 : B'ᴴ * B' + D'ᴴ * D' = 1 := by
        dsimp only [B', D']
        calc _ = Vᴴ * (Bᴴ * ((U' * U'ᴴ) * B) + Dᴴ * ((U' * U'ᴴ) * D)) * V := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Vᴴ * (Bᴴ * B + Dᴴ * D) * V := by simp only [hU'R, Matrix.one_mul]
          _ = 1 := by rw [hU_L2, Matrix.mul_one, hVL]
      have h10 := congrFun (congrFun h1 0) 0
      have h20 := congrFun (congrFun h2 0) 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, hA'd.2, hB'd.2, hC'd.2, hD'd.2, star_zero, mul_zero, add_zero] at h10 h20
      linear_combination h10 - h20
    have hNormEq1 : star (A' 1 1) * A' 1 1 + star (C' 1 1) * C' 1 1 -
        (star (B' 1 1) * B' 1 1 + star (D' 1 1) * D' 1 1) = 0 := by
      have h1 : A'ᴴ * A' + C'ᴴ * C' = 1 := by
        dsimp only [A', C']
        calc _ = Vᴴ * (Aᴴ * ((U' * U'ᴴ) * A) + Cᴴ * ((U' * U'ᴴ) * C)) * V := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Vᴴ * (Aᴴ * A + Cᴴ * C) * V := by simp only [hU'R, Matrix.one_mul]
          _ = 1 := by rw [hU_L1, Matrix.mul_one, hVL]
      have h2 : B'ᴴ * B' + D'ᴴ * D' = 1 := by
        dsimp only [B', D']
        calc _ = Vᴴ * (Bᴴ * ((U' * U'ᴴ) * B) + Dᴴ * ((U' * U'ᴴ) * D)) * V := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Vᴴ * (Bᴴ * B + Dᴴ * D) * V := by simp only [hU'R, Matrix.one_mul]
          _ = 1 := by rw [hU_L2, Matrix.mul_one, hVL]
      have h11 := congrFun (congrFun h1 1) 1
      have h21 := congrFun (congrFun h2 1) 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, hA'd.1, hB'd.1, hC'd.1, hD'd.1, star_zero, mul_zero, zero_add] at h11 h21
      linear_combination h11 - h21
    let κ : ℂ := star (A' 0 0) * A' 1 1 + star (C' 0 0) * C' 1 1 -
        (star (B' 0 0) * B' 1 1 + star (D' 0 0) * D' 1 1)
    have hPhiPrime (O' : QMat) :
        Vᴴ * ((Aᴴ * (U' * O' * U'ᴴ) * A + Cᴴ * (U' * O' * U'ᴴ) * C) -
              (Bᴴ * (U' * O' * U'ᴴ) * B + Dᴴ * (U' * O' * U'ᴴ) * D)) * V =
        Matrix.of ![![0, κ * O' 0 1], ![star κ * O' 1 0, 0]] := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hConjBlk]
      change (A'ᴴ * O' * A' + C'ᴴ * O' * C') - (B'ᴴ * O' * B' + D'ᴴ * O' * D') = _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hA'd.1, hA'd.2, hB'd.1, hB'd.2, hC'd.1, hC'd.2, hD'd.1, hD'd.2,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, κ, star_sub, star_add, star_mul', star_star]
      · linear_combination O' 0 0 * hNormEq0
      · ring
      · ring
      · linear_combination O' 1 1 * hNormEq1
    by_cases hκ : κ = 0
    · obtain ⟨O₀, hO₀⟩ := hNe
      apply hO₀
      have hO : O₀ = U' * (U'ᴴ * O₀ * U') * U'ᴴ := by
        calc O₀ = (U' * U'ᴴ) * O₀ * (U' * U'ᴴ) := by rw [hU'R, Matrix.one_mul, Matrix.mul_one]
          _ = U' * (U'ᴴ * O₀ * U') * U'ᴴ := by simp only [Matrix.mul_assoc]
      have hZ := hPhiPrime (U'ᴴ * O₀ * U')
      rw [← hO, hκ, star_zero, zero_mul, zero_mul] at hZ
      have h0 : Matrix.of ![![(0 : ℂ), 0], ![0, 0]] = (0 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h0] at hZ
      calc (Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (Bᴴ * O₀ * B + Dᴴ * O₀ * D)
          = (V * Vᴴ) * ((Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (Bᴴ * O₀ * B + Dᴴ * O₀ * D)) * (V * Vᴴ) := by
            rw [hVR, Matrix.one_mul, Matrix.mul_one]
        _ = V * (Vᴴ * ((Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (Bᴴ * O₀ * B + Dᴴ * O₀ * D)) * V) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
    · obtain ⟨z01, hz01⟩ := hA1 (U' * Matrix.single 0 1 (1 : ℂ) * U'ᴴ)
      have h1 := hPhiPrime (Matrix.single 0 1 (1 : ℂ))
      rw [hz01] at h1
      have hE01 : Matrix.of ![![0, κ * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) 0 1],
          ![star κ * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) 1 0, 0]] =
          κ • Matrix.single 0 1 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hE01] at h1
      have hSq0 : (Vᴴ * (z01 • pauliZ) * V) * (Vᴴ * (z01 • pauliZ) * V) = 0 := by
        rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 0 1 (1 : ℂ) = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [this, smul_zero]
      have hz0 : z01 = 0 := by
        have hLHS : (Vᴴ * (z01 • pauliZ) * V) * (Vᴴ * (z01 • pauliZ) * V) = (z01 * z01) • (1 : QMat) := by
          calc (Vᴴ * (z01 • pauliZ) * V) * (Vᴴ * (z01 • pauliZ) * V)
              = (z01 * z01) • (Vᴴ * (pauliZ * (V * Vᴴ) * pauliZ) * V) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            _ = (z01 * z01) • (1 : QMat) := by rw [hVR, Matrix.mul_one, pauliZ_sq, Matrix.mul_one, hVL]
        rw [hLHS] at hSq0
        have h00 := congrFun (congrFun hSq0 0) 0
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h00
        exact mul_self_eq_zero.mp h00
      rw [hz0, zero_smul, Matrix.mul_zero, Matrix.zero_mul] at h1
      have h01 := congrFun (congrFun h1 0) 1
      simp at h01
      exact hκ h01.symm
  -- Now `Aᴴ * A = l0 • 1`, `Bᴴ * B = (1 - l0) • 1` with `0 ≤ l0 ≤ 1`!
  subst hEqSing
  have hAHA_sc : Aᴴ * A = (l0 : ℂ) • (1 : QMat) := by
    rw [hAHA_D]
    have : Matrix.diagonal ![((l0 : ℂ)), ((l0 : ℂ))] = (l0 : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVR]
  have hBHB_sc : Bᴴ * B = ((1 - l0 : ℝ) : ℂ) • (1 : QMat) := by
    have h1 : Bᴴ * B = 1 - Aᴴ * A := eq_sub_of_add_eq' (by rw [← hGramL.2]; exact hU_L1)
    rw [h1, hAHA_sc]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hl0_nonneg : 0 ≤ l0 := by
    have h00 := congrFun (congrFun hAHA_sc 0) 0
    have hRe := congrArg Complex.re h00
    have hTerm (k : Qubit) : (star (A k 0) * A k 0).re = Complex.normSq (A k 0) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.re_sum, hTerm, Complex.ofReal_re] at hRe
    rw [← hRe]; exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hl0_le1 : l0 ≤ 1 := by
    have h00 := congrFun (congrFun hBHB_sc 0) 0
    have hRe := congrArg Complex.re h00
    have hTerm (k : Qubit) : (star (B k 0) * B k 0).re = Complex.normSq (B k 0) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.re_sum, hTerm, Complex.ofReal_re] at hRe
    have hnn : 0 ≤ 1 - l0 := by rw [← hRe]; exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    linarith
  -- Exclude `l0 = 0` and `l0 = 1` using `qmat_conj_diff_not_in_span_Z`:
  have hl0_pos : 0 < l0 := by
    by_contra hle; have h0 : l0 = 0 := le_antisymm (not_lt.mp hle) hl0_nonneg
    have hA0 : A = 0 := qmat_eq_zero_of_trace_conjTranspose_mul_self A (by rw [hAHA_sc, h0]; simp)
    have hD0 : D = 0 := qmat_eq_zero_of_trace_conjTranspose_mul_self D (by rw [hGramL.1, hAHA_sc, h0]; simp)
    have hBU : Bᴴ * B = 1 := by simpa [h0] using hBHB_sc
    have hCU : Cᴴ * C = 1 := by rw [hGramL.2]; exact hBU
    have hCR : C * Cᴴ = 1 := mul_eq_one_comm.mp hCU
    let W := B * Cᴴ
    have hWU : Wᴴ * W = 1 := by
      dsimp only [W]; calc (B * Cᴴ)ᴴ * (B * Cᴴ) = C * (Bᴴ * B) * Cᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hBU, Matrix.mul_one, hCR]
    have hWNotSc : ∀ c : ℂ, W ≠ c • (1 : QMat) := by
      intro c hEq
      have hc : star c * c = 1 := by
        have h := congrFun (congrFun hWU 0) 0
        rw [hEq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul] at h
        simpa [Complex.star_def] using h
      obtain ⟨O₀, hO₀⟩ := hNe; apply hO₀
      have hBC : B = c • C := by
        calc B = (B * Cᴴ) * C := by rw [Matrix.mul_assoc, hCU, Matrix.mul_one]
          _ = c • C := by rw [show B * Cᴴ = W from rfl, hEq, Matrix.smul_mul, Matrix.one_mul]
      have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
      rw [hA0, hD0, hBC]
      simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul, sub_self]
    exact qmat_conj_diff_not_in_span_Z W Cᴴ hWU (by simpa using hCR) hWNotSc fun X => by
      obtain ⟨z, hz⟩ := hA1 X
      refine ⟨z, ?_⟩
      rw [hA0, hD0] at hz
      have hLHS : Cᴴ * (X - Wᴴ * X * W) * Cᴴᴴ = Cᴴ * X * C - Bᴴ * X * B := by
        dsimp only [W]
        simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have h1 : Cᴴ * (C * (Bᴴ * (X * (B * (Cᴴ * C))))) = Bᴴ * (X * B) := by
          rw [hCU, Matrix.mul_one, ← Matrix.mul_assoc Cᴴ C, hCU, Matrix.one_mul]
        rw [h1]
      rw [hLHS]
      simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using hz
  have hl0_lt1 : l0 < 1 := by
    by_contra hge; have h1 : l0 = 1 := le_antisymm hl0_le1 (not_lt.mp hge)
    have hB0 : B = 0 := qmat_eq_zero_of_trace_conjTranspose_mul_self B (by rw [hBHB_sc, h1]; simp)
    have hC0 : C = 0 := qmat_eq_zero_of_trace_conjTranspose_mul_self C (by rw [hGramL.2, hBHB_sc, h1]; simp)
    have hAU : Aᴴ * A = 1 := by simpa [h1] using hAHA_sc
    have hDU : Dᴴ * D = 1 := by rw [hGramL.1]; exact hAU
    have hAR : A * Aᴴ = 1 := mul_eq_one_comm.mp hAU
    let W := D * Aᴴ
    have hWU : Wᴴ * W = 1 := by
      dsimp only [W]; calc (D * Aᴴ)ᴴ * (D * Aᴴ) = A * (Dᴴ * D) * Aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hDU, Matrix.mul_one, hAR]
    have hWNotSc : ∀ c : ℂ, W ≠ c • (1 : QMat) := by
      intro c hEq
      have hc : star c * c = 1 := by
        have h := congrFun (congrFun hWU 0) 0
        rw [hEq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul] at h
        simpa [Complex.star_def] using h
      obtain ⟨O₀, hO₀⟩ := hNe; apply hO₀
      have hDA : D = c • A := by
        calc D = (D * Aᴴ) * A := by rw [Matrix.mul_assoc, hAU, Matrix.mul_one]
          _ = c • A := by rw [show D * Aᴴ = W from rfl, hEq, Matrix.smul_mul, Matrix.one_mul]
      have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
      rw [hB0, hC0, hDA]
      simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul, sub_self]
    exact qmat_conj_diff_not_in_span_Z W Aᴴ hWU (by simpa using hAR) hWNotSc fun X => by
      obtain ⟨z, hz⟩ := hA1 X
      refine ⟨z, ?_⟩
      rw [hB0, hC0] at hz
      have hLHS : Aᴴ * (X - Wᴴ * X * W) * Aᴴᴴ = Aᴴ * X * A - Dᴴ * X * D := by
        dsimp only [W]
        simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have h1 : Aᴴ * (A * (Dᴴ * (X * (D * (Aᴴ * A))))) = Dᴴ * (X * D) := by
          rw [hAU, Matrix.mul_one, ← Matrix.mul_assoc Aᴴ A, hAU, Matrix.one_mul]
        rw [h1]
      rw [hLHS]
      simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using hz
  -- Step 2.3: Write `A = c UA`, `B = s UA Q`, `C = s P UA`, `D = -c P UA Q` (`c = √l0`, `s = √(1-l0)`)!
  let cR : ℝ := Real.sqrt l0
  let sR : ℝ := Real.sqrt (1 - l0)
  have hcPos : 0 < cR := Real.sqrt_pos.mpr hl0_pos
  have hsPos : 0 < sR := Real.sqrt_pos.mpr (by linarith)
  have hcNe : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcPos)
  have hsNe : (sR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
  have hcSq : (cR : ℂ) ^ 2 = (l0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hl0_pos)
  have hsSq : (sR : ℂ) ^ 2 = ((1 - l0 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith)
  let UA : QMat := (cR : ℂ)⁻¹ • A
  let UB : QMat := (sR : ℂ)⁻¹ • B
  let UC : QMat := (sR : ℂ)⁻¹ • C
  let UD : QMat := (cR : ℂ)⁻¹ • D
  have hA_eq : A = (cR : ℂ) • UA := by simp [UA, smul_smul, mul_inv_cancel₀ hcNe]
  have hB_eq : B = (sR : ℂ) • UB := by simp [UB, smul_smul, mul_inv_cancel₀ hsNe]
  have hC_eq : C = (sR : ℂ) • UC := by simp [UC, smul_smul, mul_inv_cancel₀ hsNe]
  have hD_eq : D = (cR : ℂ) • UD := by simp [UD, smul_smul, mul_inv_cancel₀ hcNe]
  have hUA_L : UAᴴ * UA = 1 := by
    dsimp only [UA]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAHA_sc, smul_smul]
    have : star (cR : ℂ)⁻¹ * (cR : ℂ)⁻¹ * (l0 : ℂ) = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hcSq]; field_simp [hcNe]
    rw [this, one_smul]
  have hUB_L : UBᴴ * UB = 1 := by
    dsimp only [UB]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBHB_sc, smul_smul]
    have : star (sR : ℂ)⁻¹ * (sR : ℂ)⁻¹ * ((1 - l0 : ℝ) : ℂ) = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hsSq]; field_simp [hsNe]
    rw [this, one_smul]
  have hUC_L : UCᴴ * UC = 1 := by
    dsimp only [UC]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGramL.2, hBHB_sc, smul_smul]
    have : star (sR : ℂ)⁻¹ * (sR : ℂ)⁻¹ * ((1 - l0 : ℝ) : ℂ) = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hsSq]; field_simp [hsNe]
    rw [this, one_smul]
  have hUD_L : UDᴴ * UD = 1 := by
    dsimp only [UD]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGramL.1, hAHA_sc, smul_smul]
    have : star (cR : ℂ)⁻¹ * (cR : ℂ)⁻¹ * (l0 : ℂ) = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hcSq]; field_simp [hcNe]
    rw [this, one_smul]
  have hUA_R : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA_L
  have hUC_R : UC * UCᴴ = 1 := mul_eq_one_comm.mp hUC_L
  let P : QMat := UC * UAᴴ
  let Q : QMat := UAᴴ * UB
  have hP_L : Pᴴ * P = 1 := by
    dsimp only [P]; calc (UC * UAᴴ)ᴴ * (UC * UAᴴ) = UA * (UCᴴ * UC) * UAᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUC_L, Matrix.mul_one, hUA_R]
  have hQ_L : Qᴴ * Q = 1 := by
    dsimp only [Q]; calc (UAᴴ * UB)ᴴ * (UAᴴ * UB) = UBᴴ * (UA * UAᴴ) * UB := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUA_R, Matrix.mul_one, hUB_L]
  have hUC_P : UC = P * UA := by dsimp only [P]; rw [Matrix.mul_assoc, hUA_L, Matrix.mul_one]
  have hUB_Q : UB = UA * Q := by dsimp only [Q]; rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul]
  have hUD_PQ : UD = -(P * UA * Q) := by
    have h0 : UAᴴ * UB + UCᴴ * UD = 0 := by
      have h := hU_L12; rw [hA_eq, hB_eq, hC_eq, hD_eq] at h
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal] at h
      have hF : ((cR : ℂ) * (sR : ℂ)) • (UAᴴ * UB + UCᴴ * UD) = 0 := by
        rw [smul_add]; convert h using 1; congr 1; ring_nf
      exact (smul_eq_zero.mp hF).resolve_left (mul_ne_zero hcNe hsNe)
    calc UD = UC * (UCᴴ * UD) := by rw [← Matrix.mul_assoc, hUC_R, Matrix.one_mul]
      _ = UC * (-(UAᴴ * UB)) := by rw [eq_neg_of_add_eq_zero_right h0]
      _ = -(P * UA * Q) := by rw [Matrix.mul_neg, hUC_P]
  -- Prove `l0 = 1/2` AND `P` is a traceless Hermitian involution up to unit phase (`P = β • E1p`)!
  let Pp : QMat := UAᴴ * P * UA
  have hPp_L : Ppᴴ * Pp = 1 := by
    dsimp only [Pp]
    calc (UAᴴ * P * UA)ᴴ * (UAᴴ * P * UA)
        = UAᴴ * (Pᴴ * ((UA * UAᴴ) * P)) * UA := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUA_R, Matrix.one_mul, hP_L, Matrix.mul_one, hUA_L]
  obtain ⟨VP, p0, p1, hVPL, hVPR, hp0, hp1, hPp_D⟩ := qmat_unitary_diag Pp hPp_L
  let μP : ℂ := star p0 * p1
  have hμP_unit : star μP * μP = 1 := by
    dsimp only [μP]; simp only [star_mul', star_star]
    calc p0 * star p1 * (star p0 * p1) = (star p0 * p0) * (star p1 * p1) := by ring
      _ = 1 := by rw [hp0, hp1, mul_one]
  -- Core rank-collapse: `((l0 : ℂ) + ((1 - l0 : ℝ) : ℂ) * μP) = 0`!
  have hCollapseP : (l0 : ℂ) + ((1 - l0 : ℝ) : ℂ) * μP = 0 := by
    by_contra hNz
    let z1 : ℂ := (l0 : ℂ) + ((1 - l0 : ℝ) : ℂ) * μP
    let z2 : ℂ := ((1 - l0 : ℝ) : ℂ) + (l0 : ℂ) * μP
    have hNormEqZ : Complex.normSq z1 = Complex.normSq z2 := by
      have h1 : (Complex.normSq z1 : ℂ) = star z1 * z1 := by rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      have h2 : (Complex.normSq z2 : ℂ) = star z2 * z2 := by rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      have hEq : star z1 * z1 = star z2 * z2 := by
        have hμ : (starRingEnd ℂ) μP * μP = 1 := hμP_unit
        simp only [z1, z2, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        linear_combination -((l0 : ℂ) ^ 2 - (1 - (l0 : ℂ)) ^ 2) * hμ
      exact_mod_cast (h1.trans (hEq.trans h2.symm))
    let r : ℝ := ‖z1‖
    have hrPos : 0 < r := norm_pos_iff.mpr hNz
    have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
    have hrSq1 : (starRingEnd ℂ) z1 * z1 = (r : ℂ) ^ 2 := by
      have : Complex.normSq z1 = r ^ 2 := by dsimp only [r]; rw [Complex.normSq_eq_norm_sq]
      rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast this
    have hrSq2 : (starRingEnd ℂ) z2 * z2 = (r : ℂ) ^ 2 := by
      have : Complex.normSq z2 = r ^ 2 := by rw [← hNormEqZ]; dsimp only [r]; rw [Complex.normSq_eq_norm_sq]
      rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast this
    let α1 : ℂ := z1 / (r : ℂ)
    let β1 : ℂ := z2 / (r : ℂ)
    have hα1 : (starRingEnd ℂ) α1 * α1 = 1 := by
      simp only [α1, map_div₀, Complex.conj_ofReal]
      calc (starRingEnd ℂ) z1 / (r : ℂ) * (z1 / (r : ℂ)) = ((starRingEnd ℂ) z1 * z1) / (r : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hrSq1]; exact div_self (pow_ne_zero 2 hrNe)
    have hβ1 : (starRingEnd ℂ) β1 * β1 = 1 := by
      simp only [β1, map_div₀, Complex.conj_ofReal]
      calc (starRingEnd ℂ) z2 / (r : ℂ) * (z2 / (r : ℂ)) = ((starRingEnd ℂ) z2 * z2) / (r : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hrSq2]; exact div_self (pow_ne_zero 2 hrNe)
    let Rα : QMat := Matrix.diagonal ![1, α1]
    let Rβ : QMat := Matrix.diagonal ![1, β1]
    have hRαU : Rαᴴ * Rα = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rα, Matrix.mul_apply, Fin.sum_univ_two, hα1]
    have hRβU : Rβᴴ * Rβ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rβ, Matrix.mul_apply, Fin.sum_univ_two, hβ1]
    let Q' : QMat := VPᴴ * Q * VP
    have hQ'U : Q'ᴴ * Q' = 1 := by
      dsimp only [Q']
      calc (VPᴴ * Q * VP)ᴴ * (VPᴴ * Q * VP) = VPᴴ * (Qᴴ * ((VP * VPᴴ) * Q)) * VP := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hVPR, Matrix.one_mul, hQ_L, Matrix.mul_one, hVPL]
    let Ueff : QMat := Rαᴴ * Rβ * Q'
    have hUeffU : Ueffᴴ * Ueff = 1 := by
      dsimp only [Ueff]
      calc (Rαᴴ * Rβ * Q')ᴴ * (Rαᴴ * Rβ * Q') = Q'ᴴ * (Rβᴴ * ((Rα * Rαᴴ) * Rβ)) * Q' := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [mul_eq_one_comm.mp hRαU, Matrix.one_mul, hRβU, Matrix.mul_one, hQ'U]
    -- Map `W ↦ X' := S⁻¹(Rα * W * Rαᴴ)` and `O := UA * VP * X' * VPᴴ * UAᴴ`:
    let Sinv (Y : QMat) : QMat := Matrix.of ![![Y 0 0, Y 0 1 / (r : ℂ)], ![Y 1 0 / (r : ℂ), Y 1 1]]
    have hEvalW (W : QMat) :
        let O : QMat := UA * VP * Sinv (Rα * W * Rαᴴ) * VPᴴ * UAᴴ
        (Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D) = VP * (W - Ueffᴴ * W * Ueff) * VPᴴ := by
      intro O
      have hXeq : UAᴴ * O * UA = VP * Sinv (Rα * W * Rαᴴ) * VPᴴ := by
        dsimp only [O]
        calc UAᴴ * (UA * VP * Sinv (Rα * W * Rαᴴ) * VPᴴ * UAᴴ) * UA
            = (UAᴴ * UA) * (VP * Sinv (Rα * W * Rαᴴ) * VPᴴ) * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
          _ = VP * Sinv (Rα * W * Rαᴴ) * VPᴴ := by rw [hUA_L, Matrix.one_mul, Matrix.mul_one]
      have hPConj : (P * UA)ᴴ * O * (P * UA) = Ppᴴ * (UAᴴ * O * UA) * Pp := by
        dsimp only [Pp]
        calc (P * UA)ᴴ * O * (P * UA) = UAᴴ * Pᴴ * (UA * UAᴴ) * O * (UA * UAᴴ) * P * UA := by
              rw [hUA_R, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hPhiX : (Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D) =
          ((l0 : ℂ) • (UAᴴ * O * UA) + ((1 - l0 : ℝ) : ℂ) • (Ppᴴ * (UAᴴ * O * UA) * Pp)) -
          Qᴴ * (((1 - l0 : ℝ) : ℂ) • (UAᴴ * O * UA) + (l0 : ℂ) • (Ppᴴ * (UAᴴ * O * UA) * Pp)) * Q := by
        rw [hA_eq, hB_eq, hC_eq, hD_eq, hUB_Q, hUC_P, hUD_PQ]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, smul_smul, Complex.star_def,
          Complex.conj_ofReal]
        have hc2 : (cR : ℂ) * (cR : ℂ) = (l0 : ℂ) := by rw [← sq, hcSq]
        have hs2 : (sR : ℂ) * (sR : ℂ) = ((1 - l0 : ℝ) : ℂ) := by rw [← sq, hsSq]
        rw [hc2, hs2]
        have h1 : (UA * Q)ᴴ * O * (UA * Q) = Qᴴ * (UAᴴ * O * UA) * Q := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have h2 : (P * UA * Q)ᴴ * O * (P * UA * Q) = Qᴴ * ((P * UA)ᴴ * O * (P * UA)) * Q := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, h2, hPConj]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hPhiX, hXeq]
      let Y := Sinv (Rα * W * Rαᴴ)
      have hPpY : Ppᴴ * (VP * Y * VPᴴ) * Pp = VP * ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) * VPᴴ := by
        rw [hPp_D]
        calc (VP * Matrix.diagonal ![p0, p1] * VPᴴ)ᴴ * (VP * Y * VPᴴ) * (VP * Matrix.diagonal ![p0, p1] * VPᴴ)
            = VP * ((Matrix.diagonal ![p0, p1])ᴴ * ((VPᴴ * VP) * Y) * ((VPᴴ * VP) * Matrix.diagonal ![p0, p1])) * VPᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = _ := by rw [hVPL, Matrix.one_mul, Matrix.one_mul]
      have hp0' : (starRingEnd ℂ) p0 * p0 = 1 := hp0
      have hp1' : (starRingEnd ℂ) p1 * p1 = 1 := hp1
      have hM1 : (l0 : ℂ) • Y + ((1 - l0 : ℝ) : ℂ) • ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) = W := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Y, Sinv, Rα, Matrix.add_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
            smul_eq_mul, Complex.star_def, map_one, map_zero, mul_one, one_mul, mul_zero, zero_mul,
            add_zero, zero_add]
        · push_cast; linear_combination W 0 0 * ((1 - (l0 : ℂ)) * hp0')
        · have hz1 : z1 = (r : ℂ) * α1 := by dsimp only [α1]; field_simp [hrNe]
          calc (l0 : ℂ) * (W 0 1 * (starRingEnd ℂ) α1 / (r : ℂ)) +
                ((1 - l0 : ℝ) : ℂ) * ((starRingEnd ℂ) p0 * (W 0 1 * (starRingEnd ℂ) α1 / (r : ℂ)) * p1)
              = z1 * (starRingEnd ℂ) α1 / (r : ℂ) * W 0 1 := by
                dsimp only [z1, μP]; simp only [Complex.star_def]; push_cast; ring
            _ = ((starRingEnd ℂ) α1 * α1) * W 0 1 := by rw [hz1]; field_simp [hrNe]
            _ = W 0 1 := by rw [hα1, one_mul]
        · have hz1 : (starRingEnd ℂ) z1 = (r : ℂ) * (starRingEnd ℂ) α1 := by
            dsimp only [α1]; rw [map_div₀, Complex.conj_ofReal]; field_simp [hrNe]
          have hSz1 : (l0 : ℂ) + ((1 - l0 : ℝ) : ℂ) * ((starRingEnd ℂ) p1 * p0) = (starRingEnd ℂ) z1 := by
            dsimp only [z1, μP]
            simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
          calc (l0 : ℂ) * (α1 * W 1 0 / (r : ℂ)) +
                ((1 - l0 : ℝ) : ℂ) * ((starRingEnd ℂ) p1 * (α1 * W 1 0 / (r : ℂ)) * p0)
              = ((l0 : ℂ) + ((1 - l0 : ℝ) : ℂ) * ((starRingEnd ℂ) p1 * p0)) * α1 / (r : ℂ) * W 1 0 := by ring
            _ = ((starRingEnd ℂ) α1 * α1) * W 1 0 := by rw [hSz1, hz1]; field_simp [hrNe]
            _ = W 1 0 := by rw [hα1, one_mul]
        · push_cast; linear_combination W 1 1 * ((1 - (l0 : ℂ)) * hp1') +
            ((l0 : ℂ) + (1 - (l0 : ℂ)) * ((starRingEnd ℂ) p1 * p1)) * W 1 1 * hα1
      have hM2 : ((1 - l0 : ℝ) : ℂ) • Y + (l0 : ℂ) • ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) =
          Rβᴴ * (Rα * W * Rαᴴ) * Rβ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Y, Sinv, Rα, Rβ, Matrix.add_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
            smul_eq_mul, Complex.star_def, map_one, map_zero, mul_one, one_mul, mul_zero, zero_mul,
            add_zero, zero_add]
        · push_cast; linear_combination W 0 0 * ((l0 : ℂ) * hp0')
        · have hz2 : z2 = (r : ℂ) * β1 := by dsimp only [β1]; field_simp [hrNe]
          calc ((1 - l0 : ℝ) : ℂ) * (W 0 1 * (starRingEnd ℂ) α1 / (r : ℂ)) +
                (l0 : ℂ) * ((starRingEnd ℂ) p0 * (W 0 1 * (starRingEnd ℂ) α1 / (r : ℂ)) * p1)
              = z2 / (r : ℂ) * (W 0 1 * (starRingEnd ℂ) α1) := by
                dsimp only [z2, μP]; simp only [Complex.star_def]; push_cast; ring
            _ = W 0 1 * (starRingEnd ℂ) α1 * β1 := by rw [hz2]; field_simp [hrNe]
        · have hz2 : (starRingEnd ℂ) z2 = (r : ℂ) * (starRingEnd ℂ) β1 := by
            dsimp only [β1]; rw [map_div₀, Complex.conj_ofReal]; field_simp [hrNe]
          have hSz2 : ((1 - l0 : ℝ) : ℂ) + (l0 : ℂ) * ((starRingEnd ℂ) p1 * p0) = (starRingEnd ℂ) z2 := by
            dsimp only [z2, μP]
            simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
          calc ((1 - l0 : ℝ) : ℂ) * (α1 * W 1 0 / (r : ℂ)) +
                (l0 : ℂ) * ((starRingEnd ℂ) p1 * (α1 * W 1 0 / (r : ℂ)) * p0)
              = (((1 - l0 : ℝ) : ℂ) + (l0 : ℂ) * ((starRingEnd ℂ) p1 * p0)) / (r : ℂ) * (α1 * W 1 0) := by ring
            _ = (starRingEnd ℂ) β1 * (α1 * W 1 0) := by rw [hSz2, hz2]; field_simp [hrNe]
        · calc ((1 - l0 : ℝ) : ℂ) * (α1 * W 1 1 * (starRingEnd ℂ) α1) +
                (l0 : ℂ) * ((starRingEnd ℂ) p1 * (α1 * W 1 1 * (starRingEnd ℂ) α1) * p1)
              = (1 - (l0 : ℂ) + (l0 : ℂ) * ((starRingEnd ℂ) p1 * p1)) * ((starRingEnd ℂ) α1 * α1) * W 1 1 := by push_cast; ring
            _ = ((starRingEnd ℂ) β1 * β1) * ((starRingEnd ℂ) α1 * α1) * W 1 1 := by rw [hp1', hβ1]; ring
            _ = (starRingEnd ℂ) β1 * (α1 * W 1 1 * (starRingEnd ℂ) α1) * β1 := by ring
      rw [hPpY]
      have hT1 : (l0 : ℂ) • (VP * Y * VPᴴ) +
          ((1 - l0 : ℝ) : ℂ) • (VP * ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) * VPᴴ) =
          VP * W * VPᴴ := by
        rw [← hM1]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hT2 : Qᴴ * (((1 - l0 : ℝ) : ℂ) • (VP * Y * VPᴴ) +
          (l0 : ℂ) • (VP * ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) * VPᴴ)) * Q =
          VP * (Ueffᴴ * W * Ueff) * VPᴴ := by
        have hIn : ((1 - l0 : ℝ) : ℂ) • (VP * Y * VPᴴ) +
            (l0 : ℂ) • (VP * ((Matrix.diagonal ![p0, p1])ᴴ * Y * Matrix.diagonal ![p0, p1]) * VPᴴ) =
            VP * (Rβᴴ * (Rα * W * Rαᴴ) * Rβ) * VPᴴ := by
          rw [← hM2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hIn]
        have hQVP : Q = VP * Q' * VPᴴ := by
          dsimp only [Q']
          calc Q = (VP * VPᴴ) * Q * (VP * VPᴴ) := by rw [hVPR, Matrix.one_mul, Matrix.mul_one]
            _ = VP * (VPᴴ * Q * VP) * VPᴴ := by simp only [Matrix.mul_assoc]
        calc Qᴴ * (VP * (Rβᴴ * (Rα * W * Rαᴴ) * Rβ) * VPᴴ) * Q
            = VP * (Q'ᴴ * ((VPᴴ * VP) * (Rβᴴ * (Rα * W * Rαᴴ) * Rβ) * (VPᴴ * VP)) * Q') * VPᴴ := by
              conv_lhs => rw [hQVP]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = VP * (Ueffᴴ * W * Ueff) * VPᴴ := by
              rw [hVPL, Matrix.one_mul, Matrix.mul_one]
              simp only [Ueff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hT1, hT2]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    by_cases hUeffSc : ∃ c : ℂ, Ueff = c • (1 : QMat)
    · obtain ⟨c, hc⟩ := hUeffSc
      have hcU : star c * c = 1 := by
        have h := congrFun (congrFun hUeffU 0) 0
        rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul] at h
        simpa [Complex.star_def] using h
      obtain ⟨O₀, hO₀⟩ := hNe; apply hO₀
      let Y₀ : QMat := VPᴴ * (UAᴴ * O₀ * UA) * VP
      let M₀ : QMat := Matrix.of ![![Y₀ 0 0, (r : ℂ) * Y₀ 0 1], ![(r : ℂ) * Y₀ 1 0, Y₀ 1 1]]
      let W₀ : QMat := Rαᴴ * M₀ * Rα
      have hOeq : UA * VP * Sinv (Rα * W₀ * Rαᴴ) * VPᴴ * UAᴴ = O₀ := by
        have hS : Sinv (Rα * W₀ * Rαᴴ) = Y₀ := by
          have hMid : Rα * W₀ * Rαᴴ = M₀ := by
            dsimp only [W₀]
            calc Rα * (Rαᴴ * M₀ * Rα) * Rαᴴ = (Rα * Rαᴴ) * M₀ * (Rα * Rαᴴ) := by simp only [Matrix.mul_assoc]
              _ = M₀ := by rw [mul_eq_one_comm.mp hRαU, Matrix.one_mul, Matrix.mul_one]
          rw [hMid]; ext i j; fin_cases i <;> fin_cases j <;> simp [Sinv, M₀, mul_div_cancel_left₀ _ hrNe]
        rw [hS]; dsimp only [Y₀]
        calc UA * VP * (VPᴴ * (UAᴴ * O₀ * UA) * VP) * VPᴴ * UAᴴ
            = UA * ((VP * VPᴴ) * (UAᴴ * O₀ * UA) * (VP * VPᴴ)) * UAᴴ := by simp only [Matrix.mul_assoc]
          _ = (UA * UAᴴ) * O₀ * (UA * UAᴴ) := by rw [hVPR, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = O₀ := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
      have hZero := hEvalW W₀
      dsimp only at hZero
      rw [hOeq, hc] at hZero
      have hcU' : c * star c = 1 := by rw [mul_comm]; exact hcU
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, hcU', one_smul, sub_self, Matrix.mul_zero,
        Matrix.zero_mul] at hZero
      exact hZero
    · push_neg at hUeffSc
      exact qmat_conj_diff_not_in_span_Z Ueff VP hUeffU hVPL hUeffSc fun W => by
        rw [← hEvalW W]; exact hA1 _
  -- From `(l0 : ℂ) + (1 - l0) * μP = 0` with `0 < l0 < 1` and `|μP| = 1`, we get `l0 = 1/2` and `μP = -1`!
  have hl0_half : l0 = 1 / 2 ∧ μP = -1 := by
    have hμ_eq : μP = -((l0 : ℂ) / ((1 - l0 : ℝ) : ℂ)) := by
      have h1ml : ((1 - l0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [h1ml]; linear_combination hCollapseP
    have hNorm : (l0 / (1 - l0)) ^ 2 = 1 := by
      have h := hμP_unit; rw [hμ_eq] at h
      have h1 : ((-(l0 / (1 - l0)) : ℝ) : ℂ) = -((l0 : ℂ) / ((1 - l0 : ℝ) : ℂ)) := by push_cast; ring
      rw [← h1, Complex.star_def, Complex.conj_ofReal] at h
      have hR : (-(l0 / (1 - l0))) * (-(l0 / (1 - l0))) = 1 := by exact_mod_cast h
      linarith [sq (l0 / (1 - l0))]
    have hPos : 0 < l0 / (1 - l0) := div_pos hl0_pos (by linarith)
    have hRatio1 : l0 / (1 - l0) = 1 := by nlinarith [sq_nonneg (l0 / (1 - l0) - 1)]
    have hlHalf : l0 = 1 / 2 := by
      have : l0 = 1 - l0 := (div_eq_one_iff_eq (by linarith)).mp hRatio1
      linarith
    refine ⟨hlHalf, ?_⟩
    rw [hμ_eq, hlHalf]; norm_num
  -- So `p1 = -p0`, hence `Pp = p0 • (VP * Z * VPᴴ)`, so `P = p0 • E1p` where `E1p` is a traceless Hermitian involution!
  let β : ℂ := p0
  have hβ_unit : star β * β = 1 := hp0
  have hp1_eq : p1 = -β := by
    calc p1 = (star p0 * p0) * p1 := by rw [hp0, one_mul]
      _ = p0 * (star p0 * p1) := by ring
      _ = -β := by rw [show star p0 * p1 = μP from rfl, hl0_half.2]; ring
  let E1p : QMat := UA * VP * pauliZ * VPᴴ * UAᴴ
  have hE1p_H : E1pᴴ = E1p := by
    simp only [E1p, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
  have hE1p_Sq : E1p * E1p = 1 := by
    dsimp only [E1p]
    calc _ = UA * (VP * (pauliZ * (VPᴴ * ((UAᴴ * UA) * VP)) * pauliZ) * VPᴴ) * UAᴴ := by simp only [Matrix.mul_assoc]
      _ = UA * (VP * VPᴴ) * UAᴴ := by rw [hUA_L, Matrix.one_mul, hVPL, Matrix.mul_one, pauliZ_sq, Matrix.mul_one]
      _ = 1 := by rw [hVPR, Matrix.mul_one, hUA_R]
  have hE1p_Tr : E1p.trace = 0 := by
    dsimp only [E1p]
    calc (UA * VP * pauliZ * VPᴴ * UAᴴ).trace
        = (UAᴴ * (UA * VP * pauliZ * VPᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((UAᴴ * UA) * (VP * pauliZ * VPᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (VP * pauliZ * VPᴴ).trace := by rw [hUA_L, Matrix.one_mul]
      _ = (VPᴴ * (VP * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by rw [← Matrix.mul_assoc, hVPL, Matrix.one_mul, pauliZ_trace]
  have hP_eq : P = β • E1p := by
    have hD : Matrix.diagonal ![p0, p1] = β • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hp1_eq, β]
    calc P = (UA * UAᴴ) * P * (UA * UAᴴ) := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
      _ = UA * (UAᴴ * P * UA) * UAᴴ := by simp only [Matrix.mul_assoc]
      _ = UA * (VP * (β • pauliZ) * VPᴴ) * UAᴴ := by rw [show UAᴴ * P * UA = Pp from rfl, hPp_D, hD]
      _ = β • E1p := by dsimp only [E1p]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  -- Symmetrically from `(A2)`, `Q = α • E1` where `E1` is a traceless Hermitian involution!
  obtain ⟨VQ, q0, q1, hVQL, hVQR, hq0, hq1, hQ_D⟩ := qmat_unitary_diag Q hQ_L
  let μQ : ℂ := star q0 * q1
  have hQ_neg : μQ = -1 := by
    by_contra hNeM1
    have h1pμ : 1 + μQ ≠ 0 := by intro h0; apply hNeM1; linear_combination h0
    have h1pμs : 1 + star μQ ≠ 0 := by
      intro h0; apply h1pμ
      have := congrArg star h0; simpa using this
    have hE1pNotSc : ∀ c : ℂ, E1p ≠ c • (1 : QMat) := by
      intro c hEq
      have hT := hE1p_Tr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq
      have h1 := congrFun (congrFun hE1p_Sq 0) 0; simp [hEq] at h1
    apply qmat_conj_diff_not_in_span_Z E1p 1 (by rw [hE1p_H, hE1p_Sq]) (by simp) hE1pNotSc
    intro W
    let Y : QMat := VQᴴ * (UAᴴ * W * UA) * VQ
    let X : QMat := Matrix.of ![![Y 0 0, (2 / (1 + star μQ)) * Y 0 1], ![(2 / (1 + μQ)) * Y 1 0, Y 1 1]]
    let O : QMat := VQ * X * VQᴴ
    obtain ⟨z, hz⟩ := hA2 O
    refine ⟨z, ?_⟩
    have hq0' : (starRingEnd ℂ) q0 * q0 = 1 := hq0
    have hq1' : (starRingEnd ℂ) q1 * q1 = 1 := hq1
    have hAvg : (1 / 2 : ℂ) • (O + Q * O * Qᴴ) = UAᴴ * W * UA := by
      have hIn : (1 / 2 : ℂ) • (X + Matrix.diagonal ![q0, q1] * X * (Matrix.diagonal ![q0, q1])ᴴ) = Y := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, X, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq, smul_eq_mul,
            Complex.star_def, map_zero, mul_zero, zero_mul, add_zero, zero_add]
        · linear_combination (1 / 2 : ℂ) * Y 0 0 * hq0'
        · have hqm : q0 * (starRingEnd ℂ) q1 = (starRingEnd ℂ) μQ := by simp [μQ, mul_comm]
          have h1pμs' : 1 + (starRingEnd ℂ) μQ ≠ 0 := h1pμs
          rw [show q0 * (2 / (1 + (starRingEnd ℂ) μQ) * Y 0 1) * (starRingEnd ℂ) q1 =
            (q0 * (starRingEnd ℂ) q1) * (2 / (1 + (starRingEnd ℂ) μQ) * Y 0 1) by ring, hqm]
          field_simp [h1pμs']
        · have hqm : q1 * (starRingEnd ℂ) q0 = μQ := by dsimp only [μQ]; simp only [Complex.star_def]; ring
          rw [show q1 * (2 / (1 + μQ) * Y 1 0) * (starRingEnd ℂ) q0 =
            (q1 * (starRingEnd ℂ) q0) * (2 / (1 + μQ) * Y 1 0) by ring, hqm]
          field_simp [h1pμ]
        · linear_combination (1 / 2 : ℂ) * Y 1 1 * hq1'
      have hQO : Q * O * Qᴴ = VQ * (Matrix.diagonal ![q0, q1] * X * (Matrix.diagonal ![q0, q1])ᴴ) * VQᴴ := by
        rw [hQ_D]; dsimp only [O]
        calc (VQ * Matrix.diagonal ![q0, q1] * VQᴴ) * (VQ * X * VQᴴ) * (VQ * Matrix.diagonal ![q0, q1] * VQᴴ)ᴴ
            = VQ * (Matrix.diagonal ![q0, q1] * ((VQᴴ * VQ) * X) * ((VQᴴ * VQ) * (Matrix.diagonal ![q0, q1])ᴴ)) * VQᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = _ := by rw [hVQL, Matrix.one_mul, Matrix.one_mul]
      rw [hQO]
      calc (1 / 2 : ℂ) • (VQ * X * VQᴴ + VQ * (Matrix.diagonal ![q0, q1] * X * (Matrix.diagonal ![q0, q1])ᴴ) * VQᴴ)
          = VQ * ((1 / 2 : ℂ) • (X + Matrix.diagonal ![q0, q1] * X * (Matrix.diagonal ![q0, q1])ᴴ)) * VQᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = VQ * Y * VQᴴ := by rw [hIn]
        _ = UAᴴ * W * UA := by
            dsimp only [Y]
            calc VQ * (VQᴴ * (UAᴴ * W * UA) * VQ) * VQᴴ
                = (VQ * VQᴴ) * (UAᴴ * W * UA) * (VQ * VQᴴ) := by simp only [Matrix.mul_assoc]
              _ = UAᴴ * W * UA := by rw [hVQR, Matrix.one_mul, Matrix.mul_one]
    have hPhi2 : (A * O * Aᴴ + B * O * Bᴴ) - (C * O * Cᴴ + D * O * Dᴴ) = W - E1pᴴ * W * E1p := by
      have hUWA : UA * (UAᴴ * W * UA) * UAᴴ = W := by
        calc UA * (UAᴴ * W * UA) * UAᴴ = (UA * UAᴴ) * W * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
          _ = W := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
      have hc2 : (cR : ℂ) * (cR : ℂ) = 1 / 2 := by rw [← sq, hcSq, hl0_half.1]; norm_num
      have hs2 : (sR : ℂ) * (sR : ℂ) = 1 / 2 := by rw [← sq, hsSq, hl0_half.1]; norm_num
      have h1 : A * O * Aᴴ + B * O * Bᴴ = W := by
        rw [hA_eq, hB_eq, hUB_Q]
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.conj_ofReal, hc2, hs2]
        calc (1 / 2 : ℂ) • (UA * O * UAᴴ) + (1 / 2 : ℂ) • ((UA * Q) * O * (UA * Q)ᴴ)
            = UA * ((1 / 2 : ℂ) • (O + Q * O * Qᴴ)) * UAᴴ := by
              simp only [Matrix.conjTranspose_mul, smul_add, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = UA * (UAᴴ * W * UA) * UAᴴ := by rw [hAvg]
          _ = W := hUWA
      have h2 : C * O * Cᴴ + D * O * Dᴴ = E1pᴴ * W * E1p := by
        have hβ2 : β * (starRingEnd ℂ) β = 1 := by rw [mul_comm]; exact hβ_unit
        rw [hC_eq, hD_eq, hUC_P, hUD_PQ, hP_eq]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, 
          neg_neg, smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, Matrix.mul_assoc]
        have hLHS :
            ((sR : ℂ) * (starRingEnd ℂ) β * ((sR : ℂ) * β)) • (E1p * (UA * (O * (UAᴴ * E1pᴴ)))) +
            ((cR : ℂ) * ((starRingEnd ℂ) β * (cR : ℂ) * β)) • (E1p * (UA * (Q * (O * (Qᴴ * (UAᴴ * E1pᴴ)))))) =
            E1p * (UA * ((1 / 2 : ℂ) • (O + Q * O * Qᴴ)) * UAᴴ) * E1pᴴ := by
          have hsβ : (sR : ℂ) * (starRingEnd ℂ) β * ((sR : ℂ) * β) = 1 / 2 := by
            calc _ = ((sR : ℂ) * (sR : ℂ)) * (β * (starRingEnd ℂ) β) := by ring
              _ = 1 / 2 := by rw [hs2, hβ2, mul_one]
          have hcβ : (cR : ℂ) * ((starRingEnd ℂ) β * (cR : ℂ) * β) = 1 / 2 := by
            calc _ = ((cR : ℂ) * (cR : ℂ)) * (β * (starRingEnd ℂ) β) := by ring
              _ = 1 / 2 := by rw [hc2, hβ2, mul_one]
          rw [hsβ, hcβ]
          simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        have hMatch :
            ((sR : ℂ) * (starRingEnd ℂ) β * ((sR : ℂ) * β)) • (E1p * (UA * (O * (UAᴴ * E1pᴴ)))) +
            ((cR : ℂ) * ((starRingEnd ℂ) β * (cR : ℂ) * β)) • (E1p * (UA * (Q * (O * (Qᴴ * (UAᴴ * E1pᴴ)))))) =
            E1pᴴ * (W * E1p) := by
          rw [hLHS, hAvg, hUWA, hE1p_H]; simp only [Matrix.mul_assoc]
        convert hMatch using 2; congr 1; ring
      exact congrArg₂ (· - ·) h1 h2
    simpa [hPhi2] using hz
  -- Now `Q = α • E1` where `E1` is a traceless Hermitian involution!
  let α : ℂ := q0
  have hα_unit : star α * α = 1 := hq0
  have hq1_eq : q1 = -α := by
    calc q1 = (star q0 * q0) * q1 := by rw [hq0, one_mul]
      _ = q0 * (star q0 * q1) := by ring
      _ = -α := by rw [show star q0 * q1 = μQ from rfl, hQ_neg]; ring
  let E1 : QMat := VQ * pauliZ * VQᴴ
  have hE1_H : E1ᴴ = E1 := by
    simp only [E1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
  have hE1_Sq : E1 * E1 = 1 := by
    dsimp only [E1]
    calc _ = VQ * (pauliZ * (VQᴴ * VQ) * pauliZ) * VQᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVQL, Matrix.mul_one, pauliZ_sq, Matrix.mul_one, hVQR]
  have hE1_Tr : E1.trace = 0 := by
    dsimp only [E1]
    calc (VQ * pauliZ * VQᴴ).trace = (VQᴴ * (VQ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by rw [← Matrix.mul_assoc, hVQL, Matrix.one_mul, pauliZ_trace]
  have hQ_eq : Q = α • E1 := by
    have hD : Matrix.diagonal ![q0, q1] = α • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hq1_eq, α]
    rw [hQ_D, hD]; dsimp only [E1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  -- Step 2.4: Exact block formulas for `M00 - M11` and `M01 - M10`!
  have hc2 : (cR : ℂ) * (cR : ℂ) = 1 / 2 := by rw [← sq, hcSq, hl0_half.1]; norm_num
  have hs2 : (sR : ℂ) * (sR : ℂ) = 1 / 2 := by rw [← sq, hsSq, hl0_half.1]; norm_num
  have hcs : (cR : ℂ) * (sR : ℂ) = 1 / 2 := by
    have : cR = sR := by dsimp only [cR, sR]; rw [hl0_half.1]; norm_num
    rw [← this]; exact hc2
  have hM00_sub_M11 (O : QMat) :
      (Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D) =
      (1 / 2 : ℂ) • (UAᴴ * (O + E1p * O * E1p) * UA - E1 * (UAᴴ * (O + E1p * O * E1p) * UA) * E1) := by
    have hα2 : (starRingEnd ℂ) α * α = 1 := hα_unit
    have hβ2 : (starRingEnd ℂ) β * β = 1 := hβ_unit
    have hAA : Aᴴ * O * A = (1 / 2 : ℂ) • (UAᴴ * O * UA) := by
      rw [hA_eq]; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, hc2]
    have hCC : Cᴴ * O * C = (1 / 2 : ℂ) • (UAᴴ * E1p * O * E1p * UA) := by
      rw [hC_eq, hUC_P, hP_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1p_H, Matrix.mul_assoc]
      congr 1
      calc (sR : ℂ) * β * ((sR : ℂ) * (starRingEnd ℂ) β) = ((sR : ℂ) * (sR : ℂ)) * ((starRingEnd ℂ) β * β) := by ring
        _ = 1 / 2 := by rw [hs2, hβ2, mul_one]
    have hBB : Bᴴ * O * B = (1 / 2 : ℂ) • (E1 * UAᴴ * O * UA * E1) := by
      rw [hB_eq, hUB_Q, hQ_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1_H, Matrix.mul_assoc]
      congr 1
      calc (sR : ℂ) * α * ((sR : ℂ) * (starRingEnd ℂ) α) = ((sR : ℂ) * (sR : ℂ)) * ((starRingEnd ℂ) α * α) := by ring
        _ = 1 / 2 := by rw [hs2, hα2, mul_one]
    have hDD : Dᴴ * O * D = (1 / 2 : ℂ) • (E1 * UAᴴ * E1p * O * E1p * UA * E1) := by
      rw [hD_eq, hUD_PQ, hP_eq, hQ_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, 
        neg_neg, smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1p_H, hE1_H, Matrix.mul_assoc]
      congr 1
      calc _ = ((cR : ℂ) * (cR : ℂ)) * ((starRingEnd ℂ) α * α) * ((starRingEnd ℂ) β * β) := by ring
        _ = 1 / 2 := by rw [hc2, hα2, hβ2, mul_one, mul_one]
    rw [hAA, hCC, hBB, hDD]
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub, Matrix.mul_assoc]
  have hM01_sub_M10 (O : QMat) :
      (Aᴴ * O * B + Cᴴ * O * D) - (Bᴴ * O * A + Dᴴ * O * C) =
      (1 / 2 : ℂ) • (α • (UAᴴ * (O - E1p * O * E1p) * UA * E1) -
        star α • (E1 * (UAᴴ * (O - E1p * O * E1p) * UA))) := by
    have hM1 : UAᴴ * (O - E1p * O * E1p) * UA * E1 =
        UAᴴ * O * UA * E1 - UAᴴ * E1p * O * E1p * UA * E1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hM2 : E1 * (UAᴴ * (O - E1p * O * E1p) * UA) =
        E1 * UAᴴ * O * UA - E1 * UAᴴ * E1p * O * E1p * UA := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hM1, hM2, hA_eq, hB_eq, hC_eq, hD_eq, hUB_Q, hUC_P, hUD_PQ, hP_eq, hQ_eq]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_smul,
      Complex.star_def, Complex.conj_ofReal, map_mul, hE1p_H, hE1_H, Matrix.mul_assoc]
    have hβ2 : starRingEnd ℂ β * β = 1 := hβ_unit
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    linear_combination
      (α * (UAᴴ * (O * (UA * E1))) i j) * hcs -
      (α * (UAᴴ * (E1p * (O * (E1p * (UA * E1))))) i j) * ((cR : ℂ) * (sR : ℂ) * hβ2 + hcs) -
      (starRingEnd ℂ α * (E1 * (UAᴴ * (O * UA))) i j) * hcs +
      (starRingEnd ℂ α * (E1 * (UAᴴ * (E1p * (O * (E1p * UA))))) i j) * ((cR : ℂ) * (sR : ℂ) * hβ2 + hcs)
  -- Evaluate `(A1)` at `O = E1p`: `Φ(E1p) = UAᴴ E1p UA - E1 (UAᴴ E1p UA) E1 = z0 • pauliZ` with `z0 ≠ 0`!
  obtain ⟨z0, hz0⟩ := hA1 E1p
  have hPhiE1p : UAᴴ * E1p * UA - E1 * (UAᴴ * E1p * UA) * E1 = z0 • pauliZ := by
    have h1 := hM00_sub_M11 E1p
    have hE3 : E1p * E1p * E1p = E1p := by rw [hE1p_Sq, Matrix.one_mul]
    rw [hE3] at h1
    have h2 : (1 / 2 : ℂ) • (UAᴴ * (E1p + E1p) * UA - E1 * (UAᴴ * (E1p + E1p) * UA) * E1) =
        UAᴴ * E1p * UA - E1 * (UAᴴ * E1p * UA) * E1 := by
      simp only [Matrix.mul_add, Matrix.add_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2] at h1; exact h1.symm.trans hz0
  have hz0_ne : z0 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hPhiE1p
    obtain ⟨O₀, hO₀⟩ := hNe; apply hO₀
    rw [hM00_sub_M11 O₀]
    -- `O₀ + E1p * O₀ * E1p` commutes with `E1p`, so it lies in `span{1, E1p}`!
    have hE1pNotSc : ∀ c : ℂ, E1p ≠ c • (1 : QMat) := by
      intro c hEq; have hT := hE1p_Tr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq; have h1 := congrFun (congrFun hE1p_Sq 0) 0; simp [hEq] at h1
    obtain ⟨_, _, _, _, _, _, hSpanE1p⟩ := qmat_nonscalar_herm_involution E1p hE1p_H hE1pNotSc
    have hCommAvg : Commute (O₀ + E1p * O₀ * E1p) E1p := by
      show (O₀ + E1p * O₀ * E1p) * E1p = E1p * (O₀ + E1p * O₀ * E1p)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
      rw [← Matrix.mul_assoc E1p E1p, hE1p_Sq, Matrix.one_mul, add_comm]
    obtain ⟨a, b, hAvg⟩ := (hSpanE1p _).mp hCommAvg
    rw [hAvg]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUA_L, hE1_Sq]
    have hZ1 : E1 * (UAᴴ * E1p * UA) * E1 = UAᴴ * E1p * UA := (sub_eq_zero.mp hPhiE1p).symm
    have hZ2 : E1 * (UAᴴ * E1p * UA * E1) = UAᴴ * E1p * UA := by
      simpa only [Matrix.mul_assoc] using hZ1
    simp only [Matrix.mul_assoc]
    have hS : b • (UAᴴ * (E1p * UA)) - b • (E1 * (UAᴴ * (E1p * (UA * E1)))) = 0 := by
      rw [← smul_sub, show E1 * (UAᴴ * (E1p * (UA * E1))) = UAᴴ * (E1p * UA) from by
        simpa only [Matrix.mul_assoc] using hZ1, sub_self, smul_zero]
    ext i j; have hS' := congrFun (congrFun hS i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hS' ⊢
    linear_combination (1 / 2 : ℂ) * hS'
  -- From `hPhiE1p`, `E1 * pauliZ = -(pauliZ * E1)` (equatorial `E1`!) AND `z0` is real!
  have hE1_AntiZ : E1 * pauliZ = -(pauliZ * E1) := by
    have hAnti : E1 * (UAᴴ * E1p * UA - E1 * (UAᴴ * E1p * UA) * E1) =
        -((UAᴴ * E1p * UA - E1 * (UAᴴ * E1p * UA) * E1) * E1) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hE1_Sq, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
    rw [hPhiE1p, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at hAnti
    exact smul_right_injective _ hz0_ne hAnti
  -- Symmetrically from `(A2)` at `O = E1`, `E1p * pauliZ = -(pauliZ * E1p)` (equatorial `E1p`!) AND `UA * E1 * UAᴴ`!
  have hPhi2E1 : UA * E1 * UAᴴ - E1p * (UA * E1 * UAᴴ) * E1p =
      (A * E1 * Aᴴ + B * E1 * Bᴴ) - (C * E1 * Cᴴ + D * E1 * Dᴴ) := by
    have hα2 : α * (starRingEnd ℂ) α = 1 := by rw [mul_comm]; exact hα_unit
    have hβ2 : β * (starRingEnd ℂ) β = 1 := by rw [mul_comm]; exact hβ_unit
    have h1 : E1 * (E1 * (E1 * UAᴴ)) = E1 * UAᴴ := by
      rw [← Matrix.mul_assoc E1 E1, hE1_Sq, Matrix.one_mul]
    have h2 : E1 * (E1 * (E1 * (UAᴴ * E1p))) = E1 * (UAᴴ * E1p) := by
      rw [← Matrix.mul_assoc E1 E1, hE1_Sq, Matrix.one_mul]
    have hAA : A * E1 * Aᴴ = (1 / 2 : ℂ) • (UA * E1 * UAᴴ) := by
      rw [hA_eq]; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, hc2]
    have hBB : B * E1 * Bᴴ = (1 / 2 : ℂ) • (UA * E1 * UAᴴ) := by
      rw [hB_eq, hUB_Q, hQ_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1_H, Matrix.mul_assoc, h1]
      congr 1
      calc (sR : ℂ) * (starRingEnd ℂ) α * ((sR : ℂ) * α) = ((sR : ℂ) * (sR : ℂ)) * (α * (starRingEnd ℂ) α) := by ring
        _ = 1 / 2 := by rw [hs2, hα2, mul_one]
    have hCC : C * E1 * Cᴴ = (1 / 2 : ℂ) • (E1p * (UA * E1 * UAᴴ) * E1p) := by
      rw [hC_eq, hUC_P, hP_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1p_H, Matrix.mul_assoc]
      congr 1
      calc (sR : ℂ) * (starRingEnd ℂ) β * ((sR : ℂ) * β) = ((sR : ℂ) * (sR : ℂ)) * (β * (starRingEnd ℂ) β) := by ring
        _ = 1 / 2 := by rw [hs2, hβ2, mul_one]
    have hDD : D * E1 * Dᴴ = (1 / 2 : ℂ) • (E1p * (UA * E1 * UAᴴ) * E1p) := by
      rw [hD_eq, hUD_PQ, hP_eq, hQ_eq]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, 
        neg_neg, smul_smul, Complex.star_def, map_mul, Complex.conj_ofReal, hE1p_H, hE1_H, Matrix.mul_assoc, h2]
      congr 1
      calc _ = ((cR : ℂ) * (cR : ℂ)) * (α * (starRingEnd ℂ) α) * (β * (starRingEnd ℂ) β) := by ring
        _ = 1 / 2 := by rw [hc2, hα2, hβ2, mul_one, mul_one]
    rw [hAA, hBB, hCC, hDD]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨z0', hz0'⟩ := hA2 E1
  rw [← hPhi2E1] at hz0'
  -- Note `z0' ≠ 0` because `Tr(E1p * UA * E1 * UAᴴ)`? Wait: check `Tr(Z * (UA E1 UAᴴ - E1p UA E1 UAᴴ E1p))`!
  -- Actually `UAᴴ E1p UA - E1 (UAᴴ E1p UA) E1 = z0 Z` with `z0 ≠ 0`, and `Tr(Z * UAᴴ E1p UA) = z0`!
  -- Wait: `Tr(E1 * UAᴴ E1p UA)` might be anything, we want `Tr(UA E1 UAᴴ * E1p)`... No:
  -- `UAᴴ E1p UA` is traceless Hermitian (`(UAᴴ E1p UA)^2 = 1`), write in ONB `(E1, E2, Z)`!
  let E2 : QMat := Complex.I • (pauliZ * E1)
  have hE2_H : E2ᴴ = E2 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2_Sq : E2 * E2 = 1 := by
    dsimp only [E2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * E1) * (pauliZ * E1)) = -(pauliZ * (E1 * pauliZ) * E1) := by simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliZ) * (E1 * E1) := by rw [hE1_AntiZ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hE1_Sq, Matrix.one_mul]
  have hE2_E1 : E2 * E1 = Complex.I • pauliZ := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
  have hE1_E2 : E1 * E2 = -(Complex.I • pauliZ) := by
    dsimp only [E2]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE1_AntiZ, Matrix.neg_mul,
      Matrix.mul_assoc, hE1_Sq, Matrix.mul_one, smul_neg]
  have hE2_AntiZ : E2 * pauliZ = -(pauliZ * E2) := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hE1_AntiZ,
      Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hE2_Tr : E2.trace = 0 := by
    have h0 : E2 * E1 = -(E1 * E2) := by rw [hE2_E1, hE1_E2, neg_neg]
    have hT : E2.trace = -E2.trace := by
      calc E2.trace = (E2 * (E1 * E1)).trace := by rw [hE1_Sq, Matrix.mul_one]
        _ = (E1 * E2 * E1).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = -(E2 * E1 * E1).trace := by rw [hE1_E2, ← hE2_E1, Matrix.neg_mul, Matrix.trace_neg]
        _ = -E2.trace := by rw [Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
    linear_combination hT / 2
  -- Check `z0` is real (`(z0 : ℂ) = 2 * s`, `s ≠ 0`), and `UAᴴ E1p UA = x1 • E1 + s • Z`!
  have hX1_decomp : ∃ x1 s : ℝ, s ≠ 0 ∧ x1 ^ 2 + s ^ 2 = 1 ∧
      UAᴴ * E1p * UA = (x1 : ℂ) • E1 + (s : ℂ) • pauliZ := by
    let X := UAᴴ * E1p * UA
    have hXH : Xᴴ = X := by simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE1p_H, Matrix.mul_assoc]
    have hXSq : X * X = 1 := by
      dsimp only [X]; calc _ = UAᴴ * (E1p * (UA * UAᴴ) * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUA_R, Matrix.mul_one, hE1p_Sq, Matrix.mul_one, hUA_L]
    have hXTr : X.trace = 0 := by
      dsimp only [X]; calc (UAᴴ * E1p * UA).trace = (UA * (UAᴴ * E1p)).trace := Matrix.trace_mul_comm _ _
        _ = 0 := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul, hE1p_Tr]
    -- `X + E1 * X * E1` commutes with `E1` and is traceless Hermitian, so `= 2 x1 • E1`!
    -- `X - E1 * X * E1 = z0 • Z`!
    have hz0_re : star z0 = z0 := by
      have hH := congrArg Matrix.conjTranspose hPhiE1p
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, hE1p_H, hE1_H, pauliZ_conjTranspose, Matrix.mul_assoc] at hH
      have hPhiAssoc : UAᴴ * (E1p * UA) - E1 * (UAᴴ * (E1p * (UA * E1))) = z0 • pauliZ := by
        simpa only [Matrix.mul_assoc] using hPhiE1p
      have hEq : star z0 • pauliZ = z0 • pauliZ := hH.symm.trans hPhiAssoc
      have h00 := congrFun (congrFun hEq 0) 0; simpa [pauliZ] using h00
    let s : ℝ := (z0 / 2).re
    have hsC : (2 : ℂ) * (s : ℂ) = z0 := by
      apply Complex.ext
      · simp [s]; ring
      · have hIm := congrArg Complex.im hz0_re
        simp only [Complex.star_def, Complex.conj_im] at hIm
        simp [s]; linarith
    have hsNe : s ≠ 0 := fun h0 => hz0_ne (by rw [← hsC, h0]; simp)
    let x1 : ℝ := ((X * E1).trace / 2).re
    have hXE1_re : star (X * E1).trace = (X * E1).trace := by
      calc star (X * E1).trace = (X * E1)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
        _ = (E1 * X).trace := by rw [Matrix.conjTranspose_mul, hXH, hE1_H]
        _ = (X * E1).trace := Matrix.trace_mul_comm _ _
    have hx1C : (2 : ℂ) * (x1 : ℂ) = (X * E1).trace := by
      apply Complex.ext
      · simp [x1]; ring
      · have hIm := congrArg Complex.im hXE1_re
        simp only [Complex.star_def, Complex.conj_im] at hIm
        simp [x1]; linarith
    -- Show `X + E1 * X * E1 = (2 x1) • E1` using `qmat_nonscalar_herm_involution E1`!
    have hE1NotSc : ∀ c : ℂ, E1 ≠ c • (1 : QMat) := by
      intro c hEq; have hT := hE1_Tr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq; have h1 := congrFun (congrFun hE1_Sq 0) 0; simp [hEq] at h1
    obtain ⟨_, _, _, _, _, _, hSpanE1⟩ := qmat_nonscalar_herm_involution E1 hE1_H hE1NotSc
    have hCommPlus : Commute (X + E1 * X * E1) E1 := by
      show (X + E1 * X * E1) * E1 = E1 * (X + E1 * X * E1)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
      rw [← Matrix.mul_assoc E1 E1, hE1_Sq, Matrix.one_mul, add_comm]
    obtain ⟨a0, b0, hPlus⟩ := (hSpanE1 _).mp hCommPlus
    have ha0 : a0 = 0 := by
      have hT : (X + E1 * X * E1).trace = 0 := by
        rw [Matrix.trace_add, hXTr, zero_add]
        calc (E1 * X * E1).trace = (E1 * (E1 * X)).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, hE1_Sq, Matrix.one_mul, hXTr]
      rw [hPlus, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hE1_Tr, smul_zero, add_zero] at hT
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
      linear_combination hT / 2
    have hb0 : b0 = (2 : ℂ) * (x1 : ℂ) := by
      have hT : ((X + E1 * X * E1) * E1).trace = (2 : ℂ) * (X * E1).trace := by
        rw [Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc (E1 * X) E1 E1, hE1_Sq, Matrix.mul_one,
          Matrix.trace_mul_comm E1 X]; ring
      rw [hPlus, ha0, zero_smul, zero_add, Matrix.smul_mul, hE1_Sq, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at hT
      rw [hx1C]; linear_combination hT / 2
    have hXEq : X = (x1 : ℂ) • E1 + (s : ℂ) • pauliZ := by
      have hAdd : (X + E1 * X * E1) + (X - E1 * X * E1) = (2 : ℂ) • X := by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hPlus, ha0, zero_smul, zero_add, hb0, show X - E1 * X * E1 = z0 • pauliZ from hPhiE1p, ← hsC] at hAdd
      ext i j; have h := congrFun (congrFun hAdd i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
      linear_combination -h / 2
    have hNorm1 : x1 ^ 2 + s ^ 2 = 1 := by
      have hSq := hXSq; rw [hXEq] at hSq
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, 
        hE1_Sq, pauliZ_sq, hE1_AntiZ, smul_neg] at hSq
      have h00 := congrFun (congrFun hSq 0) 0
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h00
      have hC : (x1 : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by linear_combination h00
      exact_mod_cast hC
    exact ⟨x1, s, hsNe, hNorm1, hXEq⟩
  obtain ⟨x1, s, hsNe, hx1s, hX1_eq⟩ := hX1_decomp
  -- Now prove `z0' ≠ 0` (so `E1p * pauliZ = -(pauliZ * E1p)` too!):
  -- Look at `UA * E1 * UAᴴ`: since `UAᴴ E1p UA = x1 E1 + s Z`, `Tr(E1p * (UA E1 UAᴴ)) = Tr((UAᴴ E1p UA) * E1) = 2 x1`,
  -- so `UA * E1 * UAᴴ` is NOT `±E1p` (because `|x1| < 1` since `s ≠ 0`!), hence `UA * E1 * UAᴴ` does NOT commute with `E1p`!
  -- Therefore `UA * E1 * UAᴴ - E1p * (UA * E1 * UAᴴ) * E1p ≠ 0`, so `z0' ≠ 0`!!
  have hz0'_ne : z0' ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hz0'
    have hComm : Commute (UA * E1 * UAᴴ) E1p := by
      have hEq := sub_eq_zero.mp hz0'
      show (UA * E1 * UAᴴ) * E1p = E1p * (UA * E1 * UAᴴ)
      calc (UA * E1 * UAᴴ) * E1p = (E1p * (UA * E1 * UAᴴ) * E1p) * E1p := by rw [← hEq]
        _ = E1p * (UA * E1 * UAᴴ) := by simp only [Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
    have hE1pNotSc : ∀ c : ℂ, E1p ≠ c • (1 : QMat) := by
      intro c hEq; have hT := hE1p_Tr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq; have h1 := congrFun (congrFun hE1p_Sq 0) 0; simp [hEq] at h1
    obtain ⟨_, _, _, _, _, _, hSpanE1p⟩ := qmat_nonscalar_herm_involution E1p hE1p_H hE1pNotSc
    obtain ⟨a0, b0, hEq⟩ := (hSpanE1p _).mp hComm
    have ha0 : a0 = 0 := by
      have hT : (UA * E1 * UAᴴ).trace = 0 := by
        calc (UA * E1 * UAᴴ).trace = (UAᴴ * (UA * E1)).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, hUA_L, Matrix.one_mul, hE1_Tr]
      rw [hEq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hE1p_Tr, smul_zero, add_zero] at hT
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
      linear_combination hT / 2
    rw [ha0, zero_smul, zero_add] at hEq
    have hb0 : b0 * b0 = 1 := by
      have hSq : (UA * E1 * UAᴴ) * (UA * E1 * UAᴴ) = 1 := by
        calc _ = UA * (E1 * (UAᴴ * UA) * E1) * UAᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUA_L, Matrix.mul_one, hE1_Sq, Matrix.mul_one, hUA_R]
      rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE1p_Sq] at hSq
      simpa using congrFun (congrFun hSq 0) 0
    have hTr : (UAᴴ * E1p * UA * E1).trace = 2 * b0 := by
      calc (UAᴴ * E1p * UA * E1).trace = (UAᴴ * (E1p * UA * E1)).trace := by simp only [Matrix.mul_assoc]
        _ = ((E1p * UA * E1) * UAᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (E1p * (UA * E1 * UAᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (E1p * (b0 • E1p)).trace := by rw [hEq]
        _ = 2 * b0 := by rw [Matrix.mul_smul, hE1p_Sq, Matrix.trace_smul]; simp [Matrix.trace]; ring
    have hTr2 : (UAᴴ * E1p * UA * E1).trace = 2 * (x1 : ℂ) := by
      rw [hX1_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hE1_Sq, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul]
      have hZE1 : (pauliZ * E1).trace = 0 := by
        have h : (pauliZ * E1).trace = -(pauliZ * E1).trace := by
          calc (pauliZ * E1).trace = (E1 * pauliZ).trace := Matrix.trace_mul_comm _ _
            _ = -(pauliZ * E1).trace := by rw [hE1_AntiZ, Matrix.trace_neg]
        linear_combination h / 2
      rw [hZE1, smul_zero, add_zero]; simp [Matrix.trace]; ring
    have hx1b : (x1 : ℂ) = b0 := by linear_combination (hTr2.symm.trans hTr) / 2
    have hx1sq : x1 ^ 2 = 1 := by
      have : (x1 : ℂ) ^ 2 = 1 := by rw [sq, hx1b, hb0]
      exact_mod_cast this
    have : s ^ 2 = 0 := by linarith
    exact hsNe (sq_eq_zero_iff.mp this)
  have hE1p_AntiZ : E1p * pauliZ = -(pauliZ * E1p) := by
    have hAnti : E1p * (UA * E1 * UAᴴ - E1p * (UA * E1 * UAᴴ) * E1p) =
        -((UA * E1 * UAᴴ - E1p * (UA * E1 * UAᴴ) * E1p) * E1p) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hE1p_Sq, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
    rw [hz0', Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at hAnti
    exact smul_right_injective _ hz0'_ne hAnti
  -- Define `E2p := I • (pauliZ * E1p)`! Show `UAᴴ E2p UA = ε • E2` (`ε ∈ {±1}`)!
  let E2p : QMat := Complex.I • (pauliZ * E1p)
  have hE2p_H : E2pᴴ = E2p := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1p_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1p_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2p_Sq : E2p * E2p = 1 := by
    dsimp only [E2p]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * E1p) * (pauliZ * E1p)) = -(pauliZ * (E1p * pauliZ) * E1p) := by simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliZ) * (E1p * E1p) := by rw [hE1p_AntiZ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hE1p_Sq, Matrix.one_mul]
  have hE2p_AntiE1p : E1p * E2p * E1p = -E2p := by
    dsimp only [E2p]
    calc E1p * (Complex.I • (pauliZ * E1p)) * E1p
        = Complex.I • ((E1p * pauliZ) * (E1p * E1p)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = -(Complex.I • (pauliZ * E1p)) := by rw [hE1p_AntiZ, hE1p_Sq, Matrix.mul_one, smul_neg]
  -- Helper: any traceless Hermitian `X` has exact decomposition `X = (Tr(X E1)/2) E1 + (Tr(X E2)/2) E2 + (Tr(X Z)/2) Z`!
  have hPauliBasis (X : QMat) (hXTr : X.trace = 0) :
      X = ((X * E1).trace / 2) • E1 + ((X * E2).trace / 2) • E2 + ((X * pauliZ).trace / 2) • pauliZ := by
    -- Express `X - ((X*Z).trace/2) Z` (off-diagonal!) in basis `{E1, E2}`!
    have hE1_00 : E1 0 0 = 0 ∧ E1 1 1 = 0 := by
      have h00 := congrFun (congrFun hE1_AntiZ 0) 0; have h11 := congrFun (congrFun hE1_AntiZ 1) 1
      simp only [Matrix.mul_apply, Matrix.neg_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_mul,
        zero_add, mul_neg, neg_mul, one_mul, neg_neg] at h00 h11
      exact ⟨by linear_combination h00 / 2, by linear_combination -h11 / 2⟩
    have hE1_n : E1 0 1 * E1 1 0 = 1 := by
      have h := congrFun (congrFun hE1_Sq 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hE1_00.1] using h
    have hE2_00 : E2 0 0 = 0 := by
      simp only [E2, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1_00.1, smul_eq_mul, mul_zero, zero_mul, add_zero]
    have hE2_11 : E2 1 1 = 0 := by
      simp only [E2, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1_00.2, smul_eq_mul, mul_zero, zero_mul, zero_add]
    have hE2_01 : E2 0 1 = Complex.I * E1 0 1 := by
      simp only [E2, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_mul, zero_mul, add_zero]
    have hE2_10 : E2 1 0 = -Complex.I * E1 1 0 := by
      simp only [E2, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, zero_mul, neg_mul, one_mul, zero_add,
        mul_neg]
    have hTrX : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hXTr
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1_00.1, hE1_00.2, hE2_00, hE2_11,
        hE2_01, hE2_10, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg]
    · linear_combination hTrX / 2
    · linear_combination -X 0 1 * hE1_n + (X 0 1 * E1 0 1 * E1 1 0 - X 1 0 * E1 0 1 ^ 2) / 2 * Complex.I_sq
    · linear_combination -X 1 0 * hE1_n + (X 1 0 * E1 0 1 * E1 1 0 - X 0 1 * E1 1 0 ^ 2) / 2 * Complex.I_sq
    · linear_combination hTrX / 2
  -- Show `UAᴴ * E2p * UA = ε • E2` with `ε = 1 ∨ ε = -1`!
  have hE2p_conj : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ UAᴴ * E2p * UA = (ε : ℂ) • E2 := by
    let Y := UAᴴ * E2p * UA
    have hYH : Yᴴ = Y := by simp only [Y, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE2p_H, Matrix.mul_assoc]
    have hYSq : Y * Y = 1 := by
      dsimp only [Y]; calc _ = UAᴴ * (E2p * (UA * UAᴴ) * E2p) * UA := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUA_R, Matrix.mul_one, hE2p_Sq, Matrix.mul_one, hUA_L]
    have hYTr : Y.trace = 0 := by
      have hE2pTr : E2p.trace = 0 := by
        have hT : E2p.trace = -E2p.trace := by
          calc E2p.trace = (E2p * (E1p * E1p)).trace := by rw [hE1p_Sq, Matrix.mul_one]
            _ = (E1p * E2p * E1p).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = -E2p.trace := by rw [hE2p_AntiE1p, Matrix.trace_neg]
        linear_combination hT / 2
      dsimp only [Y]; calc (UAᴴ * E2p * UA).trace = (UA * (UAᴴ * E2p)).trace := Matrix.trace_mul_comm _ _
        _ = 0 := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul, hE2pTr]
    -- Orthogonality to `E1`: from `hz0'`, `UA E1 UAᴴ - E1p (UA E1 UAᴴ) E1p = z0' Z`, so `Tr(E2p * UA E1 UAᴴ) = 0`!
    have hYE1 : (Y * E1).trace = 0 := by
      have hAnti : (E2p * (UA * E1 * UAᴴ - E1p * (UA * E1 * UAᴴ) * E1p)).trace = 2 * (E2p * (UA * E1 * UAᴴ)).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
        have h2 : (E2p * (E1p * (UA * E1 * UAᴴ) * E1p)).trace = -(E2p * (UA * E1 * UAᴴ)).trace := by
          calc (E2p * (E1p * (UA * E1 * UAᴴ) * E1p)).trace
              = (E1p * (E2p * (E1p * (UA * E1 * UAᴴ)))).trace := by
                rw [← Matrix.mul_assoc _ _ E1p, Matrix.trace_mul_comm]
            _ = ((E1p * E2p * E1p) * (UA * E1 * UAᴴ)).trace := by simp only [Matrix.mul_assoc]
            _ = -(E2p * (UA * E1 * UAᴴ)).trace := by rw [hE2p_AntiE1p, Matrix.neg_mul, Matrix.trace_neg]
        rw [h2]; ring
      have hZ0 : (E2p * (z0' • pauliZ)).trace = 0 := by
        rw [Matrix.mul_smul, Matrix.trace_smul]
        have h : (E2p * pauliZ).trace = 0 := by
          dsimp only [E2p]
          rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, hE1p_AntiZ, Matrix.mul_neg,
            ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, Matrix.trace_neg, hE1p_Tr, neg_zero, smul_zero]
        rw [h, smul_zero]
      rw [hz0'] at hAnti
      have h0 : (E2p * (UA * E1 * UAᴴ)).trace = 0 := by linear_combination -(hZ0.symm.trans hAnti) / 2
      calc (Y * E1).trace = (UAᴴ * (E2p * UA * E1)).trace := by dsimp only [Y]; simp only [Matrix.mul_assoc]
        _ = ((E2p * UA * E1) * UAᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (E2p * (UA * E1 * UAᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := h0
    -- Orthogonality to `UAᴴ E1p UA = x1 E1 + s Z`, hence orthogonality to `Z`!
    have hYZ : (Y * pauliZ).trace = 0 := by
      have h0 : (Y * (UAᴴ * E1p * UA)).trace = 0 := by
        have hE : Y * (UAᴴ * E1p * UA) = UAᴴ * (E2p * E1p) * UA := by
          dsimp only [Y]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA UAᴴ, hUA_R, Matrix.one_mul]
        rw [hE]
        calc (UAᴴ * (E2p * E1p) * UA).trace = (UA * (UAᴴ * (E2p * E1p))).trace := Matrix.trace_mul_comm _ _
          _ = (E2p * E1p).trace := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul]
          _ = (Complex.I • pauliZ).trace := by
              dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
          _ = 0 := by rw [Matrix.trace_smul, pauliZ_trace, smul_zero]
      rw [hX1_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, hYE1, smul_zero, zero_add, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hsNe)
    have hYEq := hPauliBasis Y hYTr
    simp only [hYE1, hYZ, zero_div, zero_smul, zero_add, add_zero] at hYEq
    let c : ℂ := (Y * E2).trace / 2
    have hYEq' : Y = c • E2 := hYEq
    have hcSq : c ^ 2 = 1 := by
      have h1 := hYSq; rw [hYEq', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE2_Sq] at h1
      simpa [sq] using congrFun (congrFun h1 0) 0
    rcases sq_eq_one_iff.mp hcSq with hc1 | hcm1
    · exact ⟨1, Or.inl rfl, by simpa [hc1] using hYEq'⟩
    · exact ⟨-1, Or.inr rfl, by simpa [hcm1] using hYEq'⟩
  obtain ⟨ε, hε, hE2p_eq⟩ := hE2p_conj
  -- Now evaluate `M10_of_blocks A B C D` at `O = E1p` (`= (i * s) • Z`)!
  have hM10_E1p : M10_of_blocks A B C D E1p = (Complex.I * (s : ℂ)) • pauliZ := by
    dsimp only [M10_of_blocks]
    rw [hM00_sub_M11 E1p, hM01_sub_M10 E1p]
    have hE3 : E1p * E1p * E1p = E1p := by rw [hE1p_Sq, Matrix.one_mul]
    rw [hE3, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
      smul_zero, smul_zero, sub_self, smul_zero, add_zero]
    have h1 : (1 / 2 : ℂ) • (UAᴴ * (E1p + E1p) * UA - E1 * (UAᴴ * (E1p + E1p) * UA) * E1) =
        (2 * (s : ℂ)) • pauliZ := by
      have h2 : UAᴴ * (E1p + E1p) * UA = (2 : ℂ) • (UAᴴ * E1p * UA) := by
        simp only [Matrix.mul_add, Matrix.add_mul]; ext i j; simp; ring
      rw [h2, hX1_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hE1_Sq, Matrix.mul_one, Matrix.one_mul, hE1_AntiZ, Matrix.neg_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, smul_smul]; congr 1; ring
  -- Branch on `α.re ≠ 0` vs `α.re = 0`!
  by_cases hαRe : α.re ≠ 0
  · left
    refine ⟨E1p, E2p, s, -(ε * α.re), hE1p_H, hE2p_H, hsNe,
      neg_ne_zero.mpr (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hαRe), hM10_E1p, ?_⟩
    dsimp only [M10_of_blocks]
    rw [hM00_sub_M11 E2p, hM01_sub_M10 E2p, hE2p_AntiE1p]
    have hZero : E2p + -E2p = 0 := add_neg_cancel _
    have hTwo : UAᴴ * (E2p - -E2p) * UA = (2 : ℂ) • (UAᴴ * E2p * UA) := by
      simp only [sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul]; ext i j; simp; ring
    rw [hZero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, sub_self, smul_zero, zero_add,
      hTwo, hE2p_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE2_E1, hE1_E2, smul_neg]
    have hSum : α + star α = (2 : ℂ) * (α.re : ℂ) := by
      apply Complex.ext <;> simp; ring
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-(ε : ℂ) * pauliZ i j / 2) * hSum +
      ((α + star α) * (ε : ℂ) * pauliZ i j / 2) * Complex.I_sq
  · right
    push_neg at hαRe
    have hαStar : star α = -α := by
      apply Complex.ext <;> simp [hαRe]
    have hαImSq : α.im ^ 2 = 1 := by
      have h := congrArg Complex.re hα_unit
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
        hαRe, mul_zero, zero_sub, neg_mul, neg_neg] at h
      linarith [sq α.im]
    have hαEq : α = Complex.I * (α.im : ℂ) := by
      apply Complex.ext <;> simp [hαRe]
    -- Compute `UAᴴ * pauliZ * UA = c1 • E1 + c3 • pauliZ` with `c1 ≠ 0`!
    let Z' := UAᴴ * pauliZ * UA
    have hZ'H : Z'ᴴ = Z' := by simp only [Z', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
    have hZ'Sq : Z' * Z' = 1 := by
      dsimp only [Z']; calc _ = UAᴴ * (pauliZ * (UA * UAᴴ) * pauliZ) * UA := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUA_R, Matrix.mul_one, pauliZ_sq, Matrix.mul_one, hUA_L]
    have hZ'Tr : Z'.trace = 0 := by
      dsimp only [Z']; calc (UAᴴ * pauliZ * UA).trace = (UA * (UAᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
        _ = 0 := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul, pauliZ_trace]
    have hZ'E2 : (Z' * E2).trace = 0 := by
      have h0 : (Z' * (UAᴴ * E2p * UA)).trace = 0 := by
        have hM : Z' * (UAᴴ * E2p * UA) = UAᴴ * (pauliZ * E2p) * UA := by
          dsimp only [Z']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA UAᴴ, hUA_R, Matrix.one_mul]
        rw [hM]
        calc (UAᴴ * (pauliZ * E2p) * UA).trace = (UA * (UAᴴ * (pauliZ * E2p))).trace := Matrix.trace_mul_comm _ _
          _ = (pauliZ * E2p).trace := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul]
          _ = (Complex.I • E1p).trace := by
              dsimp only [E2p]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
          _ = 0 := by rw [Matrix.trace_smul, hE1p_Tr, smul_zero]
      rw [hE2p_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by rcases hε with rfl | rfl <;> norm_num))
    have hZ'Decomp := hPauliBasis Z' hZ'Tr
    rw [hZ'E2, zero_div, zero_smul, add_zero] at hZ'Decomp
    let c1 : ℝ := ((Z' * E1).trace / 2).re
    let c3 : ℝ := ((Z' * pauliZ).trace / 2).re
    have hc1C : (c1 : ℂ) = (Z' * E1).trace / 2 := by
      have hSt : star (Z' * E1).trace = (Z' * E1).trace := by
        calc star (Z' * E1).trace = (Z' * E1)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
          _ = (E1 * Z').trace := by rw [Matrix.conjTranspose_mul, hZ'H, hE1_H]
          _ = (Z' * E1).trace := Matrix.trace_mul_comm _ _
      apply Complex.ext; rfl
      have hIm := congrArg Complex.im hSt; simp only [Complex.star_def, Complex.conj_im] at hIm
      simp [Complex.div_ofNat_im]; linarith
    have hc3C : (c3 : ℂ) = (Z' * pauliZ).trace / 2 := by
      have hSt : star (Z' * pauliZ).trace = (Z' * pauliZ).trace := by
        calc star (Z' * pauliZ).trace = (Z' * pauliZ)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
          _ = (pauliZ * Z').trace := by rw [Matrix.conjTranspose_mul, hZ'H, pauliZ_conjTranspose]
          _ = (Z' * pauliZ).trace := Matrix.trace_mul_comm _ _
      apply Complex.ext; rfl
      have hIm := congrArg Complex.im hSt; simp only [Complex.star_def, Complex.conj_im] at hIm
      simp [Complex.div_ofNat_im]; linarith
    rw [← hc1C, ← hc3C] at hZ'Decomp
    have hc1_ne : c1 ≠ 0 := by
      intro hc10
      have hZ'Z : Z' = (c3 : ℂ) • pauliZ := by simpa [hc10] using hZ'Decomp
      have hc3sq : c3 ^ 2 = 1 := by
        have h1 := hZ'Sq; rw [hZ'Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_sq] at h1
        have hC : (c3 : ℂ) ^ 2 = 1 := by simpa [sq] using congrFun (congrFun h1 0) 0
        exact_mod_cast hC
      have hOrth : (Z' * (UAᴴ * E1p * UA)).trace = 0 := by
        have hM : Z' * (UAᴴ * E1p * UA) = UAᴴ * (pauliZ * E1p) * UA := by
          dsimp only [Z']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA UAᴴ, hUA_R, Matrix.one_mul]
        rw [hM]
        calc (UAᴴ * (pauliZ * E1p) * UA).trace = (UA * (UAᴴ * (pauliZ * E1p))).trace := Matrix.trace_mul_comm _ _
          _ = (pauliZ * E1p).trace := by rw [← Matrix.mul_assoc, hUA_R, Matrix.one_mul]
          _ = 0 := by
              have h : (pauliZ * E1p).trace = -(pauliZ * E1p).trace := by
                calc (pauliZ * E1p).trace = (E1p * pauliZ).trace := Matrix.trace_mul_comm _ _
                  _ = -(pauliZ * E1p).trace := by rw [hE1p_AntiZ, Matrix.trace_neg]
              linear_combination h / 2
      rw [hZ'Z, hX1_eq, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, pauliZ_sq,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul] at hOrth
      have hZE1 : (pauliZ * E1).trace = 0 := by
        have h : (pauliZ * E1).trace = -(pauliZ * E1).trace := by
          calc (pauliZ * E1).trace = (E1 * pauliZ).trace := Matrix.trace_mul_comm _ _
            _ = -(pauliZ * E1).trace := by rw [hE1_AntiZ, Matrix.trace_neg]
        linear_combination h / 2
      rw [hZE1, smul_zero, zero_add] at hOrth
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.one_apply_eq, smul_eq_mul] at hOrth
      have hCs : (c3 : ℂ) * ((s : ℂ) * 2) = 0 := by linear_combination hOrth
      have hs0 : s = 0 := by
        have hc3ne : (c3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h0 => by rw [h0] at hc3sq; norm_num at hc3sq)
        have h2s : (s : ℂ) * 2 = 0 := (mul_eq_zero.mp hCs).resolve_left hc3ne
        exact_mod_cast (mul_eq_zero.mp h2s).resolve_right (by norm_num : (2 : ℂ) ≠ 0)
      exact hsNe hs0
    refine ⟨E1p, pauliZ, s, -(α.im * c1), hE1p_H, pauliZ_conjTranspose, hsNe,
      neg_ne_zero.mpr (mul_ne_zero (fun h0 => by rw [h0] at hαImSq; norm_num at hαImSq) hc1_ne),
      hM10_E1p, ?_⟩
    dsimp only [M10_of_blocks]
    rw [hM00_sub_M11 pauliZ, hM01_sub_M10 pauliZ]
    have hE1pZ : E1p * pauliZ * E1p = -pauliZ := by
      rw [hE1p_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
    rw [hE1pZ]
    have hZero : pauliZ + -pauliZ = 0 := add_neg_cancel _
    have hTwo : UAᴴ * (pauliZ - -pauliZ) * UA = (2 : ℂ) • Z' := by
      simp only [sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Z']; ext i j; simp; ring
    rw [hZero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, sub_self, smul_zero, zero_add,
      hTwo, hZ'Decomp, hαStar]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hE1_Sq, hE1_AntiZ, smul_neg]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [hαEq]
    push_cast
    linear_combination ((α.im : ℂ) * (c1 : ℂ) * (1 : QMat) i j) * hI2

/-- **6-LINE `dim_ℝ K(U_B) ≤ 1` KERNEL THEOREM (ZERO `ω`-DEPENDENCE!):**
For ANY non-scalar `U_B ∈ SU(2)` (`U_Bᴴ U_B = 1`, `U_B.det = 1`, `U_B ∉ ℂ • 1`) and ANY two matrices
`A1, A2 ∈ ℝ • 1 ⊕ i • {2×2 Hermitian}`, if BOTH `sliceB ctx A1 * U_B` and `sliceB ctx A2 * U_B`
are Hermitian, then `sliceB ctx A1` and `sliceB ctx A2` are `ℝ`-linearly dependent! -/
private lemma m2_kernel_dim_le_one (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (UB : QMat) (hUBL : UBᴴ * UB = 1) (hUBdet : UB.det = 1) (hUBnotSc : ∀ c : ℂ, UB ≠ c • (1 : QMat))
    (a1 a2 : ℝ) (H1 H2 : QMat) (hH1 : H1ᴴ = H1) (hH2 : H2ᴴ = H2)
    (hK1 : (sliceB ctx ((a1 : ℂ) • (1 : QMat) + Complex.I • H1) * UB)ᴴ =
      sliceB ctx ((a1 : ℂ) • (1 : QMat) + Complex.I • H1) * UB)
    (hK2 : (sliceB ctx ((a2 : ℂ) • (1 : QMat) + Complex.I • H2) * UB)ᴴ =
      sliceB ctx ((a2 : ℂ) • (1 : QMat) + Complex.I • H2) * UB) :
    ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧
      sliceB ctx ((p : ℂ) • ((a1 : ℂ) • (1 : QMat) + Complex.I • H1) +
        (q : ℂ) • ((a2 : ℂ) • (1 : QMat) + Complex.I • H2)) = 0 := by
  -- Decompose `UB = cB • 1 + (i * sB) • HB` with `cB, sB : ℝ`, `sB ≠ 0`, `HB` traceless Hermitian involution!
  have hUB_form : ∃ (cB sB : ℝ) (HB : QMat),
      sB ≠ 0 ∧ HBᴴ = HB ∧ HB * HB = 1 ∧ HB.trace = 0 ∧
      UB = (cB : ℂ) • (1 : QMat) + (Complex.I * (sB : ℂ)) • HB := by
    -- Since `UBᴴ * UB = 1` and `UB.det = 1`, `UB 1 1 = star (UB 0 0)` and `UB 1 0 = -star (UB 0 1)`!
    have hAdj : UBᴴ = Matrix.of ![![UB 1 1, -UB 0 1], ![-UB 1 0, UB 0 0]] := by
      have hMul : Matrix.of ![![UB 1 1, -UB 0 1], ![-UB 1 0, UB 0 0]] * UB = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
        · have hd : UB 0 0 * UB 1 1 - UB 0 1 * UB 1 0 = 1 := by simpa [Matrix.det_fin_two] using hUBdet
          linear_combination hd
        · ring
        · ring
        · have hd : UB 0 0 * UB 1 1 - UB 0 1 * UB 1 0 = 1 := by simpa [Matrix.det_fin_two] using hUBdet
          linear_combination hd
      calc UBᴴ = 1 * UBᴴ := (Matrix.one_mul _).symm
        _ = (Matrix.of ![![UB 1 1, -UB 0 1], ![-UB 1 0, UB 0 0]] * UB) * UBᴴ := by rw [hMul]
        _ = Matrix.of ![![UB 1 1, -UB 0 1], ![-UB 1 0, UB 0 0]] := by
            rw [Matrix.mul_assoc, mul_eq_one_comm.mp hUBL, Matrix.mul_one]
    let cB : ℝ := (UB 0 0).re
    let K : QMat := (-Complex.I) • (UB - (cB : ℂ) • (1 : QMat))
    have hKH : Kᴴ = K := by
      have h00 := congrFun (congrFun hAdj 0) 0
      have h01 := congrFun (congrFun hAdj 0) 1
      have h10 := congrFun (congrFun hAdj 1) 0
      have h11 := congrFun (congrFun hAdj 1) 1
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
      have hRe01 : (UB 1 1).re = (UB 0 0).re := by
        simpa [Complex.star_def] using (congrArg Complex.re h00).symm
      have hIm01 : (UB 1 1).im = -(UB 0 0).im := by
        simpa [Complex.star_def] using (congrArg Complex.im h00).symm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, K, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, smul_eq_mul, star_mul',
          star_neg, star_sub, Complex.star_def, map_zero, Complex.conj_I, Complex.conj_ofReal,
          h00, h01, h10, h11]
      · apply Complex.ext <;> simp [cB, hRe01, hIm01]
      · ring
      · ring
      · apply Complex.ext <;> simp [cB, hRe01, hIm01]
    have hKtr : K.trace = 0 := by
      have h00 := congrFun (congrFun hAdj 0) 0
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
      simp only [K, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
      have hSum : UB 0 0 + UB 1 1 = 2 * (cB : ℂ) := by
        rw [← h00]; apply Complex.ext <;> simp [cB]; ring
      linear_combination -Complex.I * hSum
    have hKNonSc : ∀ c : ℂ, K ≠ c • (1 : QMat) := by
      intro c hEq
      have hT := hKtr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq
      have hSub0 : UB - (cB : ℂ) • (1 : QMat) = 0 :=
        (smul_eq_zero.mp hEq).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      exact hUBnotSc (cB : ℂ) (sub_eq_zero.mp hSub0)
    obtain ⟨HB, hHBH, hHBSq, hHBtr, _, _, hSpanK⟩ := qmat_nonscalar_herm_involution K hKH hKNonSc
    -- `K` commutes with `K`, hence with `HB`, wait: `K = sB • HB` directly since `K` is traceless Hermitian!
    -- Even easier: `K * K = ((K * K).trace / 2) • 1` with `sB := √(((K * K).trace / 2).re) > 0`, and `HB = sB⁻¹ • K`!
    -- Wait: we ALREADY have `hSpanK HB`? No, `HB` is a scalar multiple of `K`! Just use `HB := (sB : ℂ)⁻¹ • K` directly!
    have hKne : K ≠ 0 := fun h0 => hKNonSc 0 (by simpa using h0)
    have hKTrPos : (0 : ℝ) < ((K * K).trace / 2).re := by
      have hTrEq : (K * K).trace = ∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (K j i) : ℂ) := by
        have : K * K = Kᴴ * K := by rw [hKH]
        rw [this]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      have hNn : 0 ≤ ((K * K).trace).re := by
        rw [hTrEq]; simp only [Complex.re_sum, Complex.ofReal_re]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      have hNe : (K * K).trace ≠ 0 := fun h0 =>
        hKne (qmat_eq_zero_of_trace_conjTranspose_mul_self K (by rwa [hKH]))
      have hIm0 : ((K * K).trace).im = 0 := by rw [hTrEq]; simp
      have hPos : 0 < ((K * K).trace).re := lt_of_le_of_ne hNn (fun hr => hNe (Complex.ext hr.symm hIm0))
      have : ((K * K).trace / 2).re = ((K * K).trace).re / 2 := by simp [Complex.div_ofNat_re]
      rw [this]; linarith
    let sB : ℝ := Real.sqrt (((K * K).trace / 2).re)
    have hsPos : 0 < sB := Real.sqrt_pos.mpr hKTrPos
    have hsNe : (sB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
    have hsSq : (sB : ℂ) ^ 2 = (K * K).trace / 2 := by
      have hTrEq : (K * K).trace = ∑ i : Qubit, ∑ j : Qubit, (Complex.normSq (K j i) : ℂ) := by
        have : K * K = Kᴴ * K := by rw [hKH]
        rw [this]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      have hIm0 : ((K * K).trace / 2).im = 0 := by rw [hTrEq]; simp [Complex.div_ofNat_im]
      apply Complex.ext
      · norm_cast; exact Real.sq_sqrt (le_of_lt hKTrPos)
      · simp [sq, hIm0]
    let HB' : QMat := (sB : ℂ)⁻¹ • K
    refine ⟨cB, sB, HB', ne_of_gt hsPos, ?_, ?_, ?_, ?_⟩
    · simp only [HB', Matrix.conjTranspose_smul, hKH, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · dsimp only [HB']; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, qmat_traceless_herm_sq K hKH hKtr,
        smul_smul, ← hsSq]
      have : (sB : ℂ)⁻¹ * (sB : ℂ)⁻¹ * (sB : ℂ) ^ 2 = 1 := by field_simp [hsNe]
      rw [this, one_smul]
    · simp only [HB', Matrix.trace_smul, hKtr, smul_zero]
    · dsimp only [HB', K]
      rw [smul_smul, smul_smul]
      have hI : Complex.I * (sB : ℂ) * (sB : ℂ)⁻¹ * -Complex.I = 1 := by
        have h1 : (sB : ℂ) * (sB : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsNe
        calc Complex.I * (sB : ℂ) * (sB : ℂ)⁻¹ * -Complex.I = -(Complex.I * Complex.I) * ((sB : ℂ) * (sB : ℂ)⁻¹) := by ring
          _ = 1 := by rw [Complex.I_mul_I, h1]; norm_num
      rw [hI, one_smul, add_sub_cancel]
  obtain ⟨cB, sB, HB, hsBne, hHBH, hHBSq, hHBtr, hUB⟩ := hUB_form
  -- Master Hermitian-part equation for ANY `Y = (a : ℂ) • ρ_B + I • S` (`Sᴴ = S`) with `(Y * UB)ᴴ = Y * UB`!
  let ρB := sliceB ctx (1 : QMat)
  have hρBH : ρBᴴ = ρB := sliceB_one_herm ctx
  have hMaster (a : ℝ) (S : QMat) (hSH : Sᴴ = S)
      (hY : (((a : ℂ) • ρB + Complex.I • S) * UB)ᴴ = ((a : ℂ) • ρB + Complex.I • S) * UB) :
      (cB : ℂ) • S + ((a * sB / 2 : ℝ) : ℂ) • (ρB * HB + HB * ρB) +
        (Complex.I * ((sB / 2 : ℝ) : ℂ)) • (S * HB - HB * S) = 0 := by
    have hDiff : ((a : ℂ) • ρB + Complex.I • S) * UB - (((a : ℂ) • ρB + Complex.I • S) * UB)ᴴ = 0 :=
      sub_eq_zero.mpr hY.symm
    rw [hUB] at hDiff
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hρBH, hSH, hHBH, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one] at hDiff
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext i j; have h0 := congrFun (congrFun hDiff i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0 ⊢
    push_cast
    linear_combination (-Complex.I / 2) * h0 +
      ((cB : ℂ) * S i j + (a : ℂ) * (sB : ℂ) / 2 * ((ρB * HB) i j + (HB * ρB) i j) +
       Complex.I * (sB : ℂ) / 2 * ((S * HB) i j - (HB * S) i j)) * hI2
  -- Case split on `cB ≠ 0` vs `cB = 0`!
  let S1 := sliceB ctx H1
  let S2 := sliceB ctx H2
  have hS1H : S1ᴴ = S1 := by rw [sliceB_conjTranspose, hH1]
  have hS2H : S2ᴴ = S2 := by rw [sliceB_conjTranspose, hH2]
  have hY1 : sliceB ctx ((a1 : ℂ) • (1 : QMat) + Complex.I • H1) = (a1 : ℂ) • ρB + Complex.I • S1 := by
    rw [sliceB_add, sliceB_smul, sliceB_smul]
  have hY2 : sliceB ctx ((a2 : ℂ) • (1 : QMat) + Complex.I • H2) = (a2 : ℂ) • ρB + Complex.I • S2 := by
    rw [sliceB_add, sliceB_smul, sliceB_smul]
  rw [hY1] at hK1; rw [hY2] at hK2
  by_cases hcB : cB ≠ 0
  · -- When `cB ≠ 0`: `a = 0 ⟹ cB * Tr(S^2) = 0 ⟹ S = 0 ⟹ Y = 0`!
    by_cases ha1 : a1 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      rw [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, hY1, ha1,
        Complex.ofReal_zero, zero_smul, zero_add]
      have hM := hMaster 0 S1 hS1H (by simpa [ha1] using hK1)
      simp only [zero_mul, zero_div, Complex.ofReal_zero, zero_smul, add_zero] at hM
      have hTr := congrArg (fun M => (S1 * M).trace) hM
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_zero] at hTr
      have hCommTr : (S1 * (S1 * HB - HB * S1)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
        have h1 : (S1 * (S1 * HB)).trace = (S1 * (HB * S1)).trace := by
          calc (S1 * (S1 * HB)).trace = ((S1 * S1) * HB).trace := by rw [Matrix.mul_assoc]
            _ = (HB * (S1 * S1)).trace := Matrix.trace_mul_comm _ _
            _ = ((HB * S1) * S1).trace := by rw [Matrix.mul_assoc]
            _ = (S1 * (HB * S1)).trace := Matrix.trace_mul_comm _ _
        rw [h1, sub_self]
      rw [hCommTr, smul_zero, add_zero, smul_eq_mul] at hTr
      have hS1Tr : (S1ᴴ * S1).trace = 0 := by
        rw [hS1H]; exact (mul_eq_zero.mp hTr).resolve_left (Complex.ofReal_ne_zero.mpr hcB)
      rw [qmat_eq_zero_of_trace_conjTranspose_mul_self S1 hS1Tr, smul_zero]
    · refine ⟨a2, -a1, Or.inr (neg_ne_zero.mpr ha1), ?_⟩
      let S := (a2 : ℂ) • S1 + (-a1 : ℂ) • S2
      have hSH : Sᴴ = S := by
        simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hS1H, hS2H,
          Complex.star_def, map_neg, Complex.conj_ofReal]
      have hComb : sliceB ctx ((a2 : ℂ) • ((a1 : ℂ) • (1 : QMat) + Complex.I • H1) +
          ((-a1 : ℝ) : ℂ) • ((a2 : ℂ) • (1 : QMat) + Complex.I • H2)) = Complex.I • S := by
        rw [sliceB_add, sliceB_smul, sliceB_smul, hY1, hY2]
        dsimp only [S]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hComb]
      have hKComb : (((0 : ℝ) : ℂ) • ρB + Complex.I • S) * UB =
          (a2 : ℂ) • (((a1 : ℂ) • ρB + Complex.I • S1) * UB) +
          ((-a1 : ℝ) : ℂ) • (((a2 : ℂ) • ρB + Complex.I • S2) * UB) := by
        simp only [Complex.ofReal_zero, zero_smul, zero_add, S, Matrix.add_mul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      have hKHerm : ((((0 : ℝ) : ℂ) • ρB + Complex.I • S) * UB)ᴴ = (((0 : ℝ) : ℂ) • ρB + Complex.I • S) * UB := by
        rw [hKComb, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hK1, hK2, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      have hM := hMaster 0 S hSH hKHerm
      simp only [zero_mul, zero_div, Complex.ofReal_zero, zero_smul, add_zero] at hM
      have hTr := congrArg (fun M => (S * M).trace) hM
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_zero] at hTr
      have hCommTr : (S * (S * HB - HB * S)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
        have h1 : (S * (S * HB)).trace = (S * (HB * S)).trace := by
          calc (S * (S * HB)).trace = ((S * S) * HB).trace := by rw [Matrix.mul_assoc]
            _ = (HB * (S * S)).trace := Matrix.trace_mul_comm _ _
            _ = ((HB * S) * S).trace := by rw [Matrix.mul_assoc]
            _ = (S * (HB * S)).trace := Matrix.trace_mul_comm _ _
        rw [h1, sub_self]
      rw [hCommTr, smul_zero, add_zero, smul_eq_mul] at hTr
      have hSTr : (Sᴴ * S).trace = 0 := by
        rw [hSH]; exact (mul_eq_zero.mp hTr).resolve_left (Complex.ofReal_ne_zero.mpr hcB)
      rw [qmat_eq_zero_of_trace_conjTranspose_mul_self S hSTr, smul_zero]
  · -- When `cB = 0`: `Tr(HB * ·)` gives `a1 = a2 = 0` and `Commute S1 HB`, `Commute S2 HB`,
    -- so `S1, S2 ∈ span{1, HB} ∩ ker(L)`, which is 1-dimensional!
    push_neg at hcB
    have hHBNonSc : ∀ c : ℂ, HB ≠ c • (1 : QMat) := by
      intro c hEq; have hT := hHBtr; rw [hEq, Matrix.trace_smul] at hT
      have hc0 : c = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at hT
        linear_combination hT / 2
      rw [hc0, zero_smul] at hEq; have h1 := congrFun (congrFun hHBSq 0) 0; simp [hEq] at h1
    obtain ⟨_, _, _, _, _, _, hSpanHB⟩ := qmat_nonscalar_herm_involution HB hHBH hHBNonSc
    have hKill (a : ℝ) (S : QMat) (hSH : Sᴴ = S) (hLS : S 0 0 + (h.lamB : ℂ) * S 1 1 = 0)
        (hY : (((a : ℂ) • ρB + Complex.I • S) * UB)ᴴ = ((a : ℂ) • ρB + Complex.I • S) * UB) :
        a = 0 ∧ ∃ β : ℝ, S = (β : ℂ) • (HB - ((HB 0 0 + (h.lamB : ℂ) * HB 1 1) / ((1 : ℂ) + (h.lamB : ℂ))) • (1 : QMat)) := by
      have hM := hMaster a S hSH hY
      rw [hcB, Complex.ofReal_zero, zero_smul, zero_add] at hM
      have hTr := congrArg (fun M => (HB * M).trace) hM
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_zero] at hTr
      have hCommTr : (HB * (S * HB - HB * S)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm HB (S * HB), Matrix.mul_assoc,
          hHBSq, Matrix.mul_one, ← Matrix.mul_assoc HB HB S, hHBSq, Matrix.one_mul, sub_self]
      have hAntiTr : (HB * (ρB * HB)).trace + (HB * (HB * ρB)).trace = 2 := by
        rw [Matrix.trace_mul_comm HB (ρB * HB), Matrix.mul_assoc, hHBSq, Matrix.mul_one,
          ← Matrix.mul_assoc HB HB ρB, hHBSq, Matrix.one_mul, sliceB_one_trace ctx]; norm_num
      rw [hCommTr, smul_zero, add_zero, hAntiTr, smul_eq_mul] at hTr
      have ha0 : a = 0 := by
        have hC : (a : ℂ) * (sB : ℂ) = 0 := by push_cast at hTr; linear_combination hTr
        exact_mod_cast (mul_eq_zero.mp hC).resolve_right (Complex.ofReal_ne_zero.mpr hsBne)
      rw [ha0, zero_mul, zero_div, Complex.ofReal_zero, zero_smul, zero_add] at hM
      have hCommS : Commute S HB := by
        have h0 : S * HB - HB * S = 0 :=
          (smul_eq_zero.mp hM).resolve_left
            (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hsBne two_ne_zero)))
        exact sub_eq_zero.mp h0
      obtain ⟨α, β, hS⟩ := (hSpanHB S).mp hCommS
      have h1lam : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + h.lamB := by linarith [h.hloB]
        exact_mod_cast ne_of_gt hpos
      have hαEq : α = -β * ((HB 0 0 + (h.lamB : ℂ) * HB 1 1) / ((1 : ℂ) + (h.lamB : ℂ))) := by
        have h00 := congrFun (congrFun hS 0) 0; have h11 := congrFun (congrFun hS 1) 1
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
        have hProd : α * ((1 : ℂ) + (h.lamB : ℂ)) + β * (HB 0 0 + (h.lamB : ℂ) * HB 1 1) = 0 := by
          linear_combination hLS - h00 - (h.lamB : ℂ) * h11
        field_simp [h1lam]; linear_combination hProd
      have hβReal : (β.re : ℂ) = β := by
        have hSadj := hSH; rw [hS, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHBH] at hSadj
        have hSub : (star α - α) • (1 : QMat) + (star β - β) • HB = 0 := by
          ext i j; have h := congrFun (congrFun hSadj i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
          linear_combination h
        have hT := congrArg (fun M => (M * HB).trace) hSub
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hHBSq, Matrix.trace_add,
          Matrix.trace_smul, hHBtr, smul_zero, zero_add, Matrix.zero_mul, Matrix.trace_zero] at hT
        simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.one_apply_eq, smul_eq_mul] at hT
        have hSt : star β = β := by linear_combination hT / 2
        apply Complex.ext; rfl
        have hIm := congrArg Complex.im hSt; simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at hIm ⊢; linarith
      refine ⟨ha0, β.re, ?_⟩
      rw [hS, hαEq, hβReal]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    obtain ⟨ha1, β1, hS1Eq⟩ := hKill a1 S1 hS1H (sliceB_mem_sliceSubspaceB ctx h H1) hK1
    obtain ⟨ha2, β2, hS2Eq⟩ := hKill a2 S2 hS2H (sliceB_mem_sliceSubspaceB ctx h H2) hK2
    by_cases hβ1 : β1 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      rw [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, hY1, ha1, hS1Eq, hβ1]; simp
    · refine ⟨β2, -β1, Or.inr (neg_ne_zero.mpr hβ1), ?_⟩
      rw [sliceB_add, sliceB_smul, sliceB_smul, hY1, hY2, ha1, ha2, hS1Eq, hS2Eq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; push_cast; ring

/-- **STAGE 3 CLOCK CONTRADICTION (`g * D` AND `g * Dᴴ` → `False`):**
Combines the Stage 2 `M10_of_blocks` observables with the `g * D` / `g * Dᴴ` Hermiticity law
and `m2_kernel_dim_le_one` to contradict `¬ClockP00 ∧ ¬ClockP01`. -/
private lemma m2_stage3_clock_contradiction (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (M10 : QMat → QMat)
    (hHermFwd : ∀ O : QMat, Oᴴ = O →
      (sliceB ctx ((ctx.LA 1)ᴴ * M10 O * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 0))ᴴ =
      sliceB ctx ((ctx.LA 1)ᴴ * M10 O * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 0))
    (hHermBwd : ∀ O : QMat, Oᴴ = O →
      (sliceB ctx (ctx.LA 1 * M10 O * (ctx.LA 0)ᴴ) * (ctx.LB 1 * (ctx.LB 0)ᴴ))ᴴ =
      sliceB ctx (ctx.LA 1 * M10 O * (ctx.LA 0)ᴴ) * (ctx.LB 1 * (ctx.LB 0)ᴴ))
    (hStage2 :
      (∃ (O1 O2 : QMat) (s r : ℝ), O1ᴴ = O1 ∧ O2ᴴ = O2 ∧ s ≠ 0 ∧ r ≠ 0 ∧
        M10 O1 = (Complex.I * (s : ℂ)) • pauliZ ∧ M10 O2 = (r : ℂ) • pauliZ) ∨
      (∃ (O1 O3 : QMat) (s r : ℝ), O1ᴴ = O1 ∧ O3ᴴ = O3 ∧ s ≠ 0 ∧ r ≠ 0 ∧
        M10 O1 = (Complex.I * (s : ℂ)) • pauliZ ∧ M10 O3 = (r : ℂ) • (1 : QMat))) :
    False := by
  have hDetSimA : ((ctx.LA 1)ᴴ * ctx.LA 0).det = 1 ∧ (ctx.LA 1 * (ctx.LA 0)ᴴ).det = 1 := by
    obtain ⟨UA, hUAL, hUAR, hSim⟩ := ctx.hLA_sim
    have hDetEq : (ctx.LA 1).det = (ctx.LA 0).det := (det_eq_of_unitary_sim _ _ UA hUAL hUAR hSim).2
    have hDetNorm : star (ctx.LA 0).det * (ctx.LA 0).det = 1 := by
      have h := congrArg Matrix.det (ctx.hLA_unit 0).1
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h; exact h
    constructor
    · rw [Matrix.det_mul, Matrix.det_conjTranspose, hDetEq, hDetNorm]
    · rw [Matrix.det_mul, Matrix.det_conjTranspose, hDetEq, mul_comm, hDetNorm]
  have hDetSimB : ((ctx.LB 1)ᴴ * ctx.LB 0).det = 1 ∧ (ctx.LB 1 * (ctx.LB 0)ᴴ).det = 1 := by
    obtain ⟨UB, hUBL, hUBR, hSim⟩ := ctx.hLB_sim
    have hDetEq : (ctx.LB 1).det = (ctx.LB 0).det := (det_eq_of_unitary_sim _ _ UB hUBL hUBR hSim).2
    have hDetNorm : star (ctx.LB 0).det * (ctx.LB 0).det = 1 := by
      have h := congrArg Matrix.det (ctx.hLB_unit 0).1
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h; exact h
    constructor
    · rw [Matrix.det_mul, Matrix.det_conjTranspose, hDetEq, hDetNorm]
    · rw [Matrix.det_mul, Matrix.det_conjTranspose, hDetEq, mul_comm, hDetNorm]
  rcases hStage2 with ⟨O1, O2, s, r, hO1H, hO2H, hsNe, hrNe, hM1, hM2⟩ |
      ⟨O1, O3, s, r, hO1H, hO3H, hsNe, hrNe, hM1, hM3⟩
  · -- Case 3A (`Re(α) ≠ 0`): BOTH `Q` and `i • Q` are Hermitian → `Q = 0` → `ClockP01`!
    let Q := sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 0)
    have hH1 : (Complex.I • Q)ᴴ = Complex.I • Q := by
      have h1 := hHermFwd O1 hO1H
      rw [hM1, Matrix.mul_smul, Matrix.smul_mul, sliceB_smul, Matrix.smul_mul] at h1
      have hS : (Complex.I * (s : ℂ)) • Q = (s : ℂ) • (Complex.I • Q) := by rw [smul_smul, mul_comm]
      rw [hS, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h1
      exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hsNe) h1
    have hH2 : Qᴴ = Q := by
      have h2 := hHermFwd O2 hO2H
      rw [hM2, Matrix.mul_smul, Matrix.smul_mul, sliceB_smul, Matrix.smul_mul,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h2
      exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hrNe) h2
    have hQ0 : Q = 0 := by
      rw [Matrix.conjTranspose_smul, hH2, Complex.star_def, Complex.conj_I, neg_smul] at hH1
      have h2Q : (2 * Complex.I) • Q = 0 := by
        ext i j; have h := congrFun (congrFun hH1 i) j
        simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
        linear_combination -h
      exact (smul_eq_zero.mp h2Q).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hSlice0 : sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) = 0 := by
      have hUBU : ((ctx.LB 1)ᴴ * ctx.LB 0) * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ = 1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (ctx.LB 1)ᴴ * ctx.LB 0 * ((ctx.LB 0)ᴴ * ctx.LB 1)
            = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
      calc sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0)
          = Q * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ := by symm; dsimp only [Q]; rw [Matrix.mul_assoc, hUBU, Matrix.mul_one]
        _ = 0 := by rw [hQ0, Matrix.zero_mul]
    obtain ⟨w, hw⟩ := (sliceB_eq_zero_iff ctx h _).mp hSlice0
    apply hR01 (star w)
    have hAdj := congrArg Matrix.conjTranspose hw
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      pauliZ_conjTranspose, Matrix.mul_assoc] at hAdj
    simpa only [Matrix.mul_assoc] using hAdj
  · -- Case 3B (`Re(α) = 0`): apply `m2_kernel_dim_le_one` at BOTH `g * D` and `g * Dᴴ`!
    -- Helper: any `W ∈ SU(2)` decomposes as `(a : ℂ) • 1 + I • H` with `Hᴴ = H`!
    have hSU2 (W : QMat) (hWL : Wᴴ * W = 1) (hWdet : W.det = 1) :
        ∃ (a : ℝ) (H : QMat), Hᴴ = H ∧ W = (a : ℂ) • (1 : QMat) + Complex.I • H := by
      have hAdj : Wᴴ = Matrix.of ![![W 1 1, -W 0 1], ![-W 1 0, W 0 0]] := by
        have hMul : Matrix.of ![![W 1 1, -W 0 1], ![-W 1 0, W 0 0]] * W = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
          · have hd : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 1 := by simpa [Matrix.det_fin_two] using hWdet
            linear_combination hd
          · ring
          · ring
          · have hd : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 1 := by simpa [Matrix.det_fin_two] using hWdet
            linear_combination hd
        calc Wᴴ = (Matrix.of ![![W 1 1, -W 0 1], ![-W 1 0, W 0 0]] * W) * Wᴴ := by rw [hMul, Matrix.one_mul]
          _ = Matrix.of ![![W 1 1, -W 0 1], ![-W 1 0, W 0 0]] := by
              rw [Matrix.mul_assoc, mul_eq_one_comm.mp hWL, Matrix.mul_one]
      let a : ℝ := (W 0 0).re
      let H : QMat := (-Complex.I) • (W - (a : ℂ) • (1 : QMat))
      refine ⟨a, H, ?_, ?_⟩
      · have h00 := congrFun (congrFun hAdj 0) 0; have h01 := congrFun (congrFun hAdj 0) 1
        have h10 := congrFun (congrFun hAdj 1) 0; have h11 := congrFun (congrFun hAdj 1) 1
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
        have hRe01 : (W 1 1).re = (W 0 0).re := by
          simpa [Complex.star_def] using (congrArg Complex.re h00).symm
        have hIm01 : (W 1 1).im = -(W 0 0).im := by
          simpa [Complex.star_def] using (congrArg Complex.im h00).symm
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, H, Matrix.conjTranspose_apply, Matrix.smul_apply,
            Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, smul_eq_mul, star_mul',
            star_neg, star_sub, Complex.star_def, map_zero, Complex.conj_I, Complex.conj_ofReal,
            h00, h01, h10, h11]
        · apply Complex.ext <;> simp [a, hRe01, hIm01]
        · ring
        · ring
        · apply Complex.ext <;> simp [a, hRe01, hIm01]
      · dsimp only [H]; rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
          one_smul, add_sub_cancel]
    -- Apply `m2_kernel_dim_le_one` to `k = 1` (`g * D`) and `k = -1` (`g * Dᴴ`)!
    have hDir (L0 L1 R0 R1 : QMat)
        (hL0L : L0ᴴ * L0 = 1) (hL0R : L0 * L0ᴴ = 1) (hL1L : L1ᴴ * L1 = 1) (hL1R : L1 * L1ᴴ = 1)
        (hR0L : R0ᴴ * R0 = 1) (hR0R : R0 * R0ᴴ = 1) (hR1L : R1ᴴ * R1 = 1) (hR1R : R1 * R1ᴴ = 1)
        (hDetL : (L1ᴴ * L0).det = 1) (hDetR : (R1ᴴ * R0).det = 1)
        (hRNotSc : ∀ c : ℂ, R1ᴴ * R0 ≠ c • (1 : QMat))
        (hH1 : (sliceB ctx (L1ᴴ * M10 O1 * L0) * (R1ᴴ * R0))ᴴ = sliceB ctx (L1ᴴ * M10 O1 * L0) * (R1ᴴ * R0))
        (hH3 : (sliceB ctx (L1ᴴ * M10 O3 * L0) * (R1ᴴ * R0))ᴴ = sliceB ctx (L1ᴴ * M10 O3 * L0) * (R1ᴴ * R0)) :
        ∃ (p q : ℝ) (w : ℂ), (p ≠ 0 ∨ q ≠ 0) ∧
          L1ᴴ * ((p : ℂ) • (1 : QMat) + (Complex.I * (q : ℂ)) • pauliZ) * L0 = w • pauliZ := by
      let A1 := L1ᴴ * L0
      let A2 := Complex.I • (L1ᴴ * pauliZ * L0)
      have hA1U : A1ᴴ * A1 = 1 := by
        dsimp only [A1]
        calc (L1ᴴ * L0)ᴴ * (L1ᴴ * L0) = L0ᴴ * (L1 * L1ᴴ) * L0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hL1R, Matrix.mul_one, hL0L]
      have hA2U : A2ᴴ * A2 = 1 := by
        dsimp only [A2]
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show star Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_smul]
        calc (L1ᴴ * pauliZ * L0)ᴴ * (L1ᴴ * pauliZ * L0)
            = L0ᴴ * pauliZ * (L1 * L1ᴴ) * pauliZ * L0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hL1R, Matrix.mul_one, Matrix.mul_assoc L0ᴴ pauliZ pauliZ, pauliZ_sq, Matrix.mul_one, hL0L]
      have hA2det : A2.det = 1 := by
        dsimp only [A2]
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
        have hZdet : pauliZ.det = -1 := by simp [pauliZ, Matrix.det_fin_two]
        have hLdet : L1ᴴ.det * L0.det = 1 := by rwa [← Matrix.det_mul]
        calc Complex.I ^ 2 * (L1ᴴ.det * pauliZ.det * L0.det)
            = (Complex.I * Complex.I) * pauliZ.det * (L1ᴴ.det * L0.det) := by ring
          _ = 1 := by rw [Complex.I_mul_I, hZdet, hLdet]; norm_num
      have hUBU : (R1ᴴ * R0)ᴴ * (R1ᴴ * R0) = 1 := by
        calc (R1ᴴ * R0)ᴴ * (R1ᴴ * R0) = R0ᴴ * (R1 * R1ᴴ) * R0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hR1R, Matrix.mul_one, hR0L]
      obtain ⟨a1, H1, hH1H, hA1_eq⟩ := hSU2 A1 hA1U hDetL
      obtain ⟨a2, H2, hH2H, hA2_eq⟩ := hSU2 A2 hA2U hA2det
      have hK1 : (sliceB ctx A1 * (R1ᴴ * R0))ᴴ = sliceB ctx A1 * (R1ᴴ * R0) := by
        rw [hM3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sliceB_smul, Matrix.smul_mul,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at hH3
        exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hrNe) hH3
      have hK2 : (sliceB ctx A2 * (R1ᴴ * R0))ᴴ = sliceB ctx A2 * (R1ᴴ * R0) := by
        rw [hM1, Matrix.mul_smul, Matrix.smul_mul, sliceB_smul, Matrix.smul_mul] at hH1
        have hS : (Complex.I * (s : ℂ)) • (sliceB ctx (L1ᴴ * pauliZ * L0) * (R1ᴴ * R0)) =
            (s : ℂ) • (sliceB ctx A2 * (R1ᴴ * R0)) := by
          dsimp only [A2]; rw [sliceB_smul, Matrix.smul_mul, smul_smul, mul_comm]
        rw [hS, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at hH1
        exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hsNe) hH1
      obtain ⟨p, q, hpq, hZero⟩ := m2_kernel_dim_le_one ctx h (R1ᴴ * R0) hUBU hDetR hRNotSc
        a1 a2 H1 H2 hH1H hH2H (hA1_eq ▸ hK1) (hA2_eq ▸ hK2)
      rw [← hA1_eq, ← hA2_eq] at hZero
      obtain ⟨w, hw⟩ := (sliceB_eq_zero_iff ctx h _).mp hZero
      refine ⟨p, q, w, hpq, ?_⟩
      simpa only [A1, A2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_smul, mul_comm (q : ℂ) Complex.I] using hw
    have hUB1NotSc : ∀ c : ℂ, (ctx.LB 1)ᴴ * ctx.LB 0 ≠ c • (1 : QMat) := by
      intro c hEq; apply ctx.hTO_not_prop.2 c
      calc ctx.LB 0 = ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0) := by rw [← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul]
        _ = c • ctx.LB 1 := by rw [hEq, Matrix.mul_smul, Matrix.mul_one]
    have hUB2NotSc : ∀ c : ℂ, ctx.LB 1 * (ctx.LB 0)ᴴ ≠ c • (1 : QMat) := by
      intro c hEq; apply ctx.hTO_not_prop.2 (star c)
      calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 0)ᴴ)ᴴ * ctx.LB 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
              (ctx.hLB_unit 1).1, Matrix.mul_one]
        _ = star c • ctx.LB 1 := by rw [hEq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]
    obtain ⟨p1, q1, w1, hpq1, hFwd⟩ := hDir (ctx.LA 0) (ctx.LA 1) (ctx.LB 0) (ctx.LB 1)
      (ctx.hLA_unit 0).1 (ctx.hLA_unit 0).2 (ctx.hLA_unit 1).1 (ctx.hLA_unit 1).2
      (ctx.hLB_unit 0).1 (ctx.hLB_unit 0).2 (ctx.hLB_unit 1).1 (ctx.hLB_unit 1).2
      hDetSimA.1 hDetSimB.1 hUB1NotSc (hHermFwd O1 hO1H) (hHermFwd O3 hO3H)
    obtain ⟨p2, q2, w2, hpq2, hBwd⟩ := hDir (ctx.LA 0)ᴴ (ctx.LA 1)ᴴ (ctx.LB 0)ᴴ (ctx.LB 1)ᴴ
      (by simpa using (ctx.hLA_unit 0).2) (by simpa using (ctx.hLA_unit 0).1)
      (by simpa using (ctx.hLA_unit 1).2) (by simpa using (ctx.hLA_unit 1).1)
      (by simpa using (ctx.hLB_unit 0).2) (by simpa using (ctx.hLB_unit 0).1)
      (by simpa using (ctx.hLB_unit 1).2) (by simpa using (ctx.hLB_unit 1).1)
      (by simpa using hDetSimA.2) (by simpa using hDetSimB.2)
      (by simpa using hUB2NotSc) (by simpa using hHermBwd O1 hO1H) (by simpa using hHermBwd O3 hO3H)
    simp only [Matrix.conjTranspose_conjTranspose] at hBwd
    -- If `p1 = 0`, `hFwd` immediately gives `ClockP01`!
    by_cases hp1 : p1 = 0
    · have hq1 : q1 ≠ 0 := hpq1.resolve_left (not_not.mpr hp1)
      rw [hp1, Complex.ofReal_zero, zero_smul, zero_add, Matrix.mul_smul, Matrix.smul_mul] at hFwd
      have hDiv : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = (w1 / (Complex.I * (q1 : ℂ))) • pauliZ := by
        have hne : Complex.I * (q1 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hq1)
        calc (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0
            = (Complex.I * (q1 : ℂ))⁻¹ • ((Complex.I * (q1 : ℂ)) • ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0)) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (w1 / (Complex.I * (q1 : ℂ))) • pauliZ := by
              rw [hFwd, smul_smul, div_eq_inv_mul]
      apply hR01 (star (w1 / (Complex.I * (q1 : ℂ))))
      have hAdj := congrArg Matrix.conjTranspose hDiv
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
        pauliZ_conjTranspose, Matrix.mul_assoc] at hAdj
      simpa only [Matrix.mul_assoc] using hAdj
    · -- `p1 ≠ 0`: eliminate `LA 1` between `hFwd` and `hBwd` to force `(LA 0)ᴴ * pauliZ * LA 0` diagonal (`ClockP00`)!
      let D1 := (p1 : ℂ) • (1 : QMat) + (Complex.I * (q1 : ℂ)) • pauliZ
      let D2 := (p2 : ℂ) • (1 : QMat) + (Complex.I * (q2 : ℂ)) • pauliZ
      have hD1H : D1ᴴ * D1 = ((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, D1, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
            smul_eq_mul, star_add, star_mul', Complex.star_def, map_one, map_zero, map_neg,
            Complex.conj_I, Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg]
        · push_cast; linear_combination -(q1 : ℂ) ^ 2 * Complex.I_mul_I
        · push_cast; linear_combination -(q1 : ℂ) ^ 2 * Complex.I_mul_I
      have hD2H : D2 * D2ᴴ = ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, D2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
            smul_eq_mul, star_add, star_mul', Complex.star_def, map_one, map_zero, map_neg,
            Complex.conj_I, Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg]
        · push_cast; linear_combination -(q2 : ℂ) ^ 2 * Complex.I_mul_I
        · push_cast; linear_combination -(q2 : ℂ) ^ 2 * Complex.I_mul_I
      have hw1Ne : w1 ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hFwd
        have h1 : D1 = 0 := by
          calc D1 = ctx.LA 1 * ((ctx.LA 1)ᴴ * D1 * ctx.LA 0) * (ctx.LA 0)ᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ,
                  (ctx.hLA_unit 1).2, Matrix.one_mul, (ctx.hLA_unit 0).2, Matrix.mul_one]
            _ = 0 := by rw [hFwd, Matrix.mul_zero, Matrix.zero_mul]
        have h2 := congrFun (congrFun hD1H 0) 0; rw [h1, Matrix.mul_zero] at h2
        simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
        have hR : p1 ^ 2 + q1 ^ 2 = 0 := by exact_mod_cast h2.symm
        have : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg q1]
        exact hp1 this
      have hn2Pos : (0 : ℝ) < p2 ^ 2 + q2 ^ 2 := by
        rcases hpq2 with h | h <;> nlinarith [sq_nonneg p2, sq_nonneg q2, sq_pos_of_ne_zero h]
      have hn2Ne : ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn2Pos)
      -- From `hFwd`: `D1 * LA 0 * pauliZ = w1 • LA 1`.
      have hLA1_1 : D1 * ctx.LA 0 * pauliZ = w1 • ctx.LA 1 := by
        calc D1 * ctx.LA 0 * pauliZ = ctx.LA 1 * ((ctx.LA 1)ᴴ * D1 * ctx.LA 0) * pauliZ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ,
                (ctx.hLA_unit 1).2, Matrix.one_mul]
          _ = w1 • ctx.LA 1 := by rw [hFwd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
      -- From `hBwd`: `((p2^2+q2^2) : ℂ) • LA 1 = w2 • (pauliZ * LA 0 * D2ᴴ)`.
      have hLA1_2 : ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) • ctx.LA 1 = w2 • (pauliZ * ctx.LA 0 * D2ᴴ) := by
        calc ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) • ctx.LA 1
            = ctx.LA 1 * (D2 * D2ᴴ) := by rw [hD2H, Matrix.mul_smul, Matrix.mul_one]
          _ = (ctx.LA 1 * D2 * (ctx.LA 0)ᴴ) * ctx.LA 0 * D2ᴴ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0),
                (ctx.hLA_unit 0).1, Matrix.one_mul]
          _ = w2 • (pauliZ * ctx.LA 0 * D2ᴴ) := by rw [hBwd, Matrix.smul_mul, Matrix.smul_mul]
      -- Combine: `(LA 0)ᴴ * (pauliZ * D1) * LA 0 = ((w1 * w2) / (p2^2 + q2^2)) • (D2ᴴ * pauliZ)`!
      have hDiagConj : ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) • ((ctx.LA 0)ᴴ * (pauliZ * D1) * ctx.LA 0) =
          (w1 * w2) • (D2ᴴ * pauliZ) := by
        have hEq : ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) • (D1 * ctx.LA 0 * pauliZ) =
            (w1 * w2) • (pauliZ * ctx.LA 0 * D2ᴴ) := by
          rw [hLA1_1, smul_comm, hLA1_2, smul_smul]
        have h1 := congrArg (fun M => (ctx.LA 0)ᴴ * pauliZ * M * pauliZ) hEq
        simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
        have hL : (ctx.LA 0)ᴴ * pauliZ * (D1 * ctx.LA 0 * pauliZ) * pauliZ =
            (ctx.LA 0)ᴴ * (pauliZ * D1) * ctx.LA 0 := by
          simp only [Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
        have hR : (ctx.LA 0)ᴴ * pauliZ * (pauliZ * ctx.LA 0 * D2ᴴ) * pauliZ = D2ᴴ * pauliZ := by
          calc (ctx.LA 0)ᴴ * pauliZ * (pauliZ * ctx.LA 0 * D2ᴴ) * pauliZ
              = (ctx.LA 0)ᴴ * ((pauliZ * pauliZ) * ctx.LA 0) * D2ᴴ * pauliZ := by simp only [Matrix.mul_assoc]
            _ = D2ᴴ * pauliZ := by
                rw [pauliZ_sq, Matrix.one_mul, (ctx.hLA_unit 0).1, Matrix.one_mul]
        rw [hL, hR] at h1; exact h1
      -- Expand `pauliZ * D1 = (p1 : ℂ) • pauliZ + (Complex.I * q1) • 1`!
      have hZD1 : (ctx.LA 0)ᴴ * (pauliZ * D1) * ctx.LA 0 =
          (p1 : ℂ) • ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) + (Complex.I * (q1 : ℂ)) • (1 : QMat) := by
        dsimp only [D1]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          pauliZ_sq, (ctx.hLA_unit 0).1]
      rw [hZD1] at hDiagConj
      have hOff0 : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 1 = 0 ∧ ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 1 0 = 0 := by
        have h01 := congrFun (congrFun hDiagConj 0) 1
        have h10 := congrFun (congrFun hDiagConj 1) 0
        have hD2Z_01 : (D2ᴴ * pauliZ) 0 1 = 0 := by simp [D2, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        have hD2Z_10 : (D2ᴴ * pauliZ) 1 0 = 0 := by simp [D2, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0), smul_eq_mul, mul_zero, add_zero,
          hD2Z_01, hD2Z_10] at h01 h10
        have hCoeff : ((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) * (p1 : ℂ) ≠ 0 :=
          mul_ne_zero hn2Ne (Complex.ofReal_ne_zero.mpr hp1)
        exact ⟨(mul_eq_zero.mp (by linear_combination h01 : (((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) * (p1 : ℂ)) *
            ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 1 = 0)).resolve_left hCoeff,
          (mul_eq_zero.mp (by linear_combination h10 : (((p2 ^ 2 + q2 ^ 2 : ℝ) : ℂ) * (p1 : ℂ)) *
            ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 1 0 = 0)).resolve_left hCoeff⟩
      have hTr0 : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0).trace = 0 := by
        calc ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0).trace = (ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ)).trace :=
              Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, pauliZ_trace]
      have h11 : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 1 1 = -((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 0 := by
        have : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 0 + ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using hTr0
        linear_combination this
      apply hR00 (((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 0)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, hOff0.1, hOff0.2, h11] <;>
        simp [pauliZ]

omit [DecidableEq B] [Nonempty B] in
/-- Any rank-1 Hermitian projection `P` (`Pᴴ = P`, `P * P = P`, `P.trace = 1`) on `Bus B`
factors as `P = rayOuter w w` for a unit vector `w : Bus B → ℂ`. -/
private lemma m2_rank1_proj_ray (P : CMatrix (Bus B) (Bus B))
    (hPH : P.IsHermitian) (hPI : P * P = P) (hPT : P.trace = 1) :
    ∃ w : Bus B → ℂ, (∑ m : Bus B, star (w m) * w m = 1) ∧ P = rayOuter w w := by
  have hDiagNonneg (m : Bus B) : (P m m).im = 0 ∧ 0 ≤ (P m m).re := by
    have hEq : P m m = ∑ k : Bus B, (Complex.normSq (P k m) : ℂ) := by
      have h1 := congrFun (congrFun hPI m) m
      rw [Matrix.mul_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : P m k = star (P k m) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPH.eq m) k).symm
      rw [hmk, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    rw [hEq]
    exact ⟨by simp, by simpa using Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (P k m)⟩
  have hExPos : ∃ m0 : Bus B, 0 < (P m0 m0).re := by
    by_contra hAll; push_neg at hAll
    have h0 : ∀ m : Bus B, (P m m).re = 0 := fun m => le_antisymm (hAll m) (hDiagNonneg m).2
    have hTrRe := congrArg Complex.re hPT
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, h0, Finset.sum_const_zero,
      Complex.one_re] at hTrRe
    norm_num at hTrRe
  obtain ⟨m0, hm0Pos⟩ := hExPos
  let r : ℝ := Real.sqrt (P m0 m0).re
  have hrPos : 0 < r := Real.sqrt_pos.mpr hm0Pos
  have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
  have hrSq : (r : ℂ) ^ 2 = P m0 m0 := by
    apply Complex.ext
    · norm_cast; exact Real.sq_sqrt (le_of_lt hm0Pos)
    · simp [sq, (hDiagNonneg m0).1]
  let w : Bus B → ℂ := fun m => P m m0 / (r : ℂ)
  have hwNorm : ∑ m : Bus B, star (w m) * w m = 1 := by
    have hSum : (∑ m : Bus B, star (w m) * w m) = P m0 m0 / (r : ℂ) ^ 2 := by
      calc (∑ m : Bus B, star (P m m0 / (r : ℂ)) * (P m m0 / (r : ℂ)))
          = (∑ m : Bus B, P m0 m * P m m0) / (r : ℂ) ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hH : star (P m m0) = P m0 m := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPH.eq m0) m
            rw [star_div₀, hH, Complex.star_def, Complex.conj_ofReal]; ring
        _ = (P * P) m0 m0 / (r : ℂ) ^ 2 := by simp only [Matrix.mul_apply]
        _ = P m0 m0 / (r : ℂ) ^ 2 := by rw [hPI]
    rw [hSum, ← hrSq, div_self (pow_ne_zero 2 hrNe)]
  have hRayH : (rayOuter w w)ᴴ = rayOuter w w := by
    ext i j; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hRayMulP : rayOuter w w * P = rayOuter w w := by
    ext i j
    simp only [Matrix.mul_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, w]
    have hPull : (∑ k : Bus B, (P i m0 / (r : ℂ)) * star (P k m0 / (r : ℂ)) * P k j) =
        (P i m0 / (r : ℂ) ^ 2) * ∑ k : Bus B, P m0 k * P k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hH : star (P k m0) = P m0 k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPH.eq m0) k
      rw [star_div₀, hH, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hPull, ← Matrix.mul_apply, hPI]
    have hH2 : star (P j m0) = P m0 j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPH.eq m0) j
    rw [star_div₀, hH2, Complex.star_def, Complex.conj_ofReal]; ring
  have hPMulRay : P * rayOuter w w = rayOuter w w := by
    calc P * rayOuter w w = (rayOuter w w * P)ᴴ := by rw [Matrix.conjTranspose_mul, hPH.eq, hRayH]
      _ = rayOuter w w := by rw [hRayMulP, hRayH]
  have hRaySq : rayOuter w w * rayOuter w w = rayOuter w w := by
    ext i j
    simp only [Matrix.mul_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
    have hPull : (∑ k : Bus B, w i * star (w k) * (w k * star (w j))) =
        (∑ k : Bus B, star (w k) * w k) * (w i * star (w j)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hPull, hwNorm, one_mul]
  have hRayTr : (rayOuter w w).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [← hwNorm]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  let D := P - rayOuter w w
  have hDH : Dᴴ = D := by simp only [D, Matrix.conjTranspose_sub, hPH.eq, hRayH]
  have hDSq : D * D = D := by
    calc D * D = P * P - P * rayOuter w w - rayOuter w w * P + rayOuter w w * rayOuter w w := by
          simp only [D, Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
      _ = D := by rw [hPI, hPMulRay, hRayMulP, hRaySq]; simp only [D]; ext i j; simp
  have hDTr : (Dᴴ * D).trace = 0 := by rw [hDH, hDSq]; simp only [D, Matrix.trace_sub, hPT, hRayTr, sub_self]
  have hD0 : D = 0 := by
    have hSum0 : (∑ i : Bus B, ∑ j : Bus B, Complex.normSq (D j i)) = 0 := by
      have hRe := congrArg Complex.re hDTr
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.zero_re, Complex.re_sum] at hRe
      have hTerm (i j : Bus B) : (star (D j i) * D j i).re = Complex.normSq (D j i) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      simpa only [hTerm] using hRe
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hSum0 j (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Complex.normSq_nonneg _).mp h1 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp h2
  exact ⟨w, hwNorm, (sub_eq_zero.mp hD0)⟩

omit [Nonempty B] in
/-- If `g` maps `onSite (rayOuter w w)` to `onSite (rayOuter y y)` (unit vectors `w, y`), then
`onSite (rayOuter w w) * (gᴴ * (O ⊗ 1) * g) * onSite (rayOuter w w) = (Uᴴ * O * U) ⊗ₖ rayOuter w w`
for a fixed `O`-independent `2×2` matrix `U`! -/
private lemma m2_rank1_block_factor (g : SiteGate B) (w y : Bus B → ℂ)
    (hw : ∑ m : Bus B, star (w m) * w m = 1) (hy : ∑ m : Bus B, star (y m) * y m = 1)
    (hMap : g * onSite (rayOuter w w) = onSite (rayOuter y y) * g) :
    ∃ U : QMat, ∀ O : QMat,
      onSite (rayOuter w w) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite (rayOuter w w) =
      (Uᴴ * O * U) ⊗ₖ rayOuter w w := by
  let U : QMat := Matrix.of fun a b => ∑ m : Bus B, ∑ n : Bus B, star (y m) * g (a, m) (b, n) * w n
  refine ⟨U, fun O => ?_⟩
  have hGW (a b : Qubit) (m n : Bus B) :
      (g * onSite (rayOuter w w)) (a, m) (b, n) = (U a b) * (y m * star (w n)) := by
    have hRayH : (rayOuter y y)ᴴ = rayOuter y y := by
      ext i j; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hEq : g * onSite (rayOuter w w) = onSite (rayOuter y y) * g * onSite (rayOuter w w) := by
      have hSq : onSite (rayOuter w w) * onSite (rayOuter w w) = onSite (rayOuter w w) := by
        have hW : rayOuter w w * rayOuter w w = rayOuter w w := by
          ext i j; simp only [Matrix.mul_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
          have hP : (∑ k : Bus B, w i * star (w k) * (w k * star (w j))) =
              (∑ k : Bus B, star (w k) * w k) * (w i * star (w j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hP, hw, one_mul]
        simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW]
      calc g * onSite (rayOuter w w) = (g * onSite (rayOuter w w)) * onSite (rayOuter w w) := by
            rw [Matrix.mul_assoc, hSq]
        _ = onSite (rayOuter y y) * g * onSite (rayOuter w w) := by rw [hMap]
    rw [hEq, Matrix.mul_apply, Fintype.sum_prod_type]
    have hR (q : Qubit) (k : Bus B) :
        onSite (rayOuter w w) (q, k) (b, n) = if q = b then w k * star (w n) else 0 := by
      by_cases hq : q = b <;> simp [onSite, rayOuter, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hq]
    have hL (p : Qubit) (j : Bus B) :
        onSite (rayOuter y y) (a, m) (p, j) = if a = p then y m * star (y j) else 0 := by
      by_cases hp : a = p <;> simp [onSite, rayOuter, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hp]
    simp_rw [hR]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hMid (k : Bus B) :
          (onSite (rayOuter y y) * g) (a, m) (b, k) =
          y m * ∑ j : Bus B, star (y j) * g (a, j) (b, k) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [hL]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · intro p _ hp; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hp]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hMid]
      simp only [U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by simp [hq]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hWH : (onSite (rayOuter w w))ᴴ = onSite (rayOuter w w) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    by_cases ha : a1 = a2 <;> simp [onSite, rayOuter, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, ha, Ne.symm, mul_comm]
  have hRewrite : onSite (rayOuter w w) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite (rayOuter w w) =
      (g * onSite (rayOuter w w))ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * onSite (rayOuter w w)) := by
    rw [Matrix.conjTranspose_mul, hWH]; simp only [Matrix.mul_assoc]
  rw [hRewrite]
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hIn (q : Qubit) (k : Bus B) :
      ((g * onSite (rayOuter w w))ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, m1) (q, k) =
      (∑ p : Qubit, star (U p a1) * O p q) * (w m1 * star (y k)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hK (p : Qubit) :
        (∑ j : Bus B, star ((g * onSite (rayOuter w w)) (p, j) (a1, m1)) *
          (O p q * if j = k then 1 else 0)) =
        star ((g * onSite (rayOuter w w)) (p, k) (a1, m1)) * O p q := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hK, hGW]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by simp only [star_mul', star_star]; ring
  simp_rw [hIn, hGW]
  simp only [Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hPull :
      (∑ q : Qubit, ∑ k : Bus B,
        (∑ p : Qubit, star (U p a1) * O p q) * (w m1 * star (y k)) * (U q a2 * (y k * star (w m2)))) =
      (∑ k : Bus B, star (y k) * y k) *
      ((∑ q : Qubit, (∑ p : Qubit, star (U p a1) * O p q) * U q a2) * (w m1 * star (w m2))) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hPull, hy, one_mul]

/-- Unified `hAnn` equation for `W = localLiftA g * sharedTemporalOp LA_R LB_R ∈ ctx.G` on
`Xanti = h.H u v • E_{u, v} - h.H v u • E_{v, u}` (`u.1 = 0`, `v.1 = 1`): covers `g`, `gᴴ`, `g * D`, `g * Dᴴ`! -/
private lemma m2_hAnn_g_DR_Xanti
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (u v : Bus B) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (LA_R LB_R : Qubit → QMat)
    (hWmem : localLiftA g * sharedTemporalOp (B := B) LA_R LB_R ∈ ctx.G)
    (OA : QMat) :
    h.H u v • (LB_R 0 *
        sliceB ctx ((LA_R 1)ᴴ * siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u * LA_R 0) *
        (LB_R 1)ᴴ) =
    h.H v u • (LB_R 1 *
        sliceB ctx ((LA_R 0)ᴴ * siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v * LA_R 1) *
        (LB_R 0)ᴴ) := by
  have huv_ne : u ≠ v := fun hEq => by
    have : (0 : Qubit) = 1 := by rw [← hu0, hEq, hv1]
    exact absurd this (by decide)
  let Xanti : CMatrix (Bus B) (Bus B) :=
    h.H u v • Matrix.single u v (1 : ℂ) - h.H v u • Matrix.single v u (1 : ℂ)
  have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xanti := by
    rw [h.kernel]
    refine ⟨?_, ?_⟩
    · intro k
      simp only [Xanti, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (u = k ∧ v = k) := fun ⟨a, b⟩ => huv_ne (a.trans b.symm)
      have h2 : ¬ (v = k ∧ u = k) := fun ⟨a, b⟩ => huv_ne (b.trans a.symm)
      simp [h1, h2]
    · simp only [Xanti, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, op_smul_eq_smul, smul_eq_mul]
      ring
  let DR : Gate (Bus B) := sharedTemporalOp (B := B) LA_R LB_R
  let W : Gate (Bus B) := localLiftA g * DR
  -- Evaluate `((OA ⊗ₖ OB) * partialTraceRight (W * (ω ⊗ₖ single x y 1) * Wᴴ)).trace` for any `x, y : Bus B`!
  have hEvalSingle (x y : Bus B) (OB : QMat) :
      ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ)).trace =
      ((LB_R x.1 * sliceB ctx ((LA_R y.1)ᴴ *
          siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) y x * LA_R x.1) * (LB_R y.1)ᴴ) * OB).trace := by
    let ωxy : Matter := (LA_R x.1 ⊗ₖ LB_R x.1) * ctx.ω.matrix * (LA_R y.1 ⊗ₖ LB_R y.1)ᴴ
    have hDR : DR * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * DRᴴ =
        ωxy ⊗ₖ Matrix.single x y (1 : ℂ) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
      · simp only [Matrix.conjTranspose_apply, DR, sharedTemporalOp_entry, ↓reduceIte]
        have hL (q : Path) :
            (DR * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))) (p1, m1) (q, m2) =
            if m1 = x ∧ m2 = y then ((LA_R x.1 ⊗ₖ LB_R x.1) * ctx.ω.matrix) p1 q else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
          · by_cases h1 : m1 = x ∧ m2 = y
            · rcases h1 with ⟨rfl, rfl⟩
              simp [DR, sharedTemporalOp_entry, Matrix.kroneckerMap_apply, Matrix.mul_apply]
            · simp only [h1, ↓reduceIte]
              have h1' : ¬ (x = m1 ∧ y = m2) := fun ⟨a1, a2⟩ => h1 ⟨a1.symm, a2.symm⟩
              refine Finset.sum_eq_zero fun r _ => by
                simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, if_neg h1', mul_zero]
          · intro m _ hm; refine Finset.sum_eq_zero fun r _ => by simp [DR, sharedTemporalOp_entry, Ne.symm hm]
          · intro hm; exact (hm (Finset.mem_univ m1)).elim
        simp only [DR] at hL
        simp_rw [hL]
        by_cases h1 : m1 = x ∧ m2 = y
        · rcases h1 with ⟨rfl, rfl⟩
          simp [ωxy, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        · have h1' : ¬ (x = m1 ∧ y = m2) := fun ⟨a1, a2⟩ => h1 ⟨a1.symm, a2.symm⟩
          simp [h1, h1', Matrix.kroneckerMap_apply]
      · intro m _ hm; refine Finset.sum_eq_zero fun q _ => by simp [Matrix.conjTranspose_apply, DR, sharedTemporalOp_entry, Ne.symm hm]
      · intro hm; exact (hm (Finset.mem_univ m2)).elim
    have hW : W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ =
        localLiftA g * (ωxy ⊗ₖ Matrix.single x y (1 : ℂ)) * (localLiftA g)ᴴ := by
      dsimp only [W]; rw [Matrix.conjTranspose_mul]
      calc localLiftA g * DR * (ctx.ω.matrix ⊗ₖ Matrix.single x y 1) * (DRᴴ * (localLiftA g)ᴴ)
          = localLiftA g * (DR * (ctx.ω.matrix ⊗ₖ Matrix.single x y 1) * DRᴴ) * (localLiftA g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDR]
    rw [hW, trace_mul_partialTraceRight]
    have hCyc : (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (localLiftA g * (ωxy ⊗ₖ Matrix.single x y (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
        (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          (ωxy ⊗ₖ Matrix.single x y (1 : ℂ))).trace := by
      calc _ = ((localLiftA g)ᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (localLiftA g * (ωxy ⊗ₖ Matrix.single x y 1)))).trace := by
            rw [← Matrix.mul_assoc _ _ (localLiftA g)ᴴ, Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hCyc]
    have hEntry (a1 b1 a2 b2 : Qubit) :
        ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g)
          ((a1, b1), y) ((a2, b2), x) =
        siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) y x a1 a2 * OB b1 b2 := by
      have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
          localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
          if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
        by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      have hR :
          (∑ q : Qubit, ∑ r : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), y) ((q, r), m) *
              (if r = b2 then g (q, m) (a2, x) else 0)) =
          ∑ q : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), y) ((q, b2), m) *
              g (q, m) (a2, x) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single b2]
        · simp
        · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by simp [hr]
        · intro hr; exact (hr (Finset.mem_univ b2)).elim
      rw [hR]
      have hL (q : Qubit) (m : Bus B) :
          ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), y) ((q, b2), m) =
          (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, y) (q, m) * OB b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA]
        rw [Finset.sum_comm, Finset.sum_eq_single b1]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by
            simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ↓reduceIte]; ring
        · intro r _ hr; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => by simp [hr]
        · intro hr; exact (hr (Finset.mem_univ b1)).elim
      simp_rw [hL]
      change _ = (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, y) (a2, x) * OB b1 b2
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hBus :
        (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          (ωxy ⊗ₖ Matrix.single x y (1 : ℂ))).trace =
        ((siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) y x ⊗ₖ OB) * ωxy).trace := by
      conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
      have hB :
          (∑ p : Path, ∑ m : Bus B,
            (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
              (ωxy ⊗ₖ Matrix.single x y (1 : ℂ))) (p, m) (p, m)) =
          ∑ p : Path, ∑ q : Path,
            ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) (p, y) (q, x) *
              ωxy q p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply]
          · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
          · intro hn; exact (hn (Finset.mem_univ x)).elim
        · intro m _ hm; rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by simp [Matrix.kroneckerMap_apply, Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ y)).elim
      rw [hB]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, hEntry]
    rw [hBus]
    let M := siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) y x
    calc ((M ⊗ₖ OB) * ωxy).trace
        = ((LA_R y.1 ⊗ₖ LB_R y.1)ᴴ * ((M ⊗ₖ OB) * ((LA_R x.1 ⊗ₖ LB_R x.1) * ctx.ω.matrix))).trace := by
          dsimp only [ωxy]; rw [← Matrix.mul_assoc _ _ (LA_R y.1 ⊗ₖ LB_R y.1)ᴴ, Matrix.trace_mul_comm]
      _ = (((LA_R y.1 ⊗ₖ LB_R y.1)ᴴ * (M ⊗ₖ OB) * (LA_R x.1 ⊗ₖ LB_R x.1)) * ctx.ω.matrix).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((((LA_R y.1)ᴴ * M * LA_R x.1) ⊗ₖ ((LB_R y.1)ᴴ * OB * LB_R x.1)) * ctx.ω.matrix).trace := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (((LB_R y.1)ᴴ * OB * LB_R x.1) * sliceB ctx ((LA_R y.1)ᴴ * M * LA_R x.1)).trace := by
          rw [Matrix.trace_mul_comm, trace_tensor_slice, ← trace_mul_sliceB]
      _ = ((LB_R x.1 * sliceB ctx ((LA_R y.1)ᴴ * M * LA_R x.1) * (LB_R y.1)ᴴ) * OB).trace := by
          calc (((LB_R y.1)ᴴ * OB * LB_R x.1) * sliceB ctx ((LA_R y.1)ᴴ * M * LA_R x.1)).trace
              = ((LB_R x.1 * sliceB ctx ((LA_R y.1)ᴴ * M * LA_R x.1)) * ((LB_R y.1)ᴴ * OB)).trace := by
                rw [Matrix.mul_assoc ((LB_R y.1)ᴴ * OB), Matrix.trace_mul_comm]
            _ = _ := by simp only [Matrix.mul_assoc]
  -- Now apply `ctx.hAnn W hWmem Xanti hXKer`!
  have hAnn0 : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 := (ctx.hAnn W hWmem Xanti hXKer).1
  have hDiffTr (OB : QMat) :
      ((h.H u v • (LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u * LA_R 0) * (LB_R 1)ᴴ) -
        h.H v u • (LB_R 1 * sliceB ctx ((LA_R 0)ᴴ * siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v * LA_R 1) * (LB_R 0)ᴴ)) * OB).trace = 0 := by
    have h0 : ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace = 0 := by
      rw [hAnn0, Matrix.mul_zero, Matrix.trace_zero]
    have hLin : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) =
        h.H u v • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) -
        h.H v u • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * Wᴴ) := by
      dsimp only [Xanti]
      rw [kronecker_sub, Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; simp only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hLin, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, hEvalSingle u v OB, hEvalSingle v u OB, hu0, hv1] at h0
    simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul] using h0
  apply sub_eq_zero.mp
  ext i j
  have hT := hDiffTr (Matrix.single j i (1 : ℂ))
  simpa [Matrix.trace_mul_single] using hT

/-- **MICRO-CASE M2 COMPLETE CLOSURE (`hSymAll` UNCONDITIONALLY FOR `edgeCount = 1` CROSS-ORDER IN `C1`!):**
Eliminates the `hSymAll` side premise of `eq_tilted_regime1_edge1_crossOrder_ppt_of_sym` across
ALL finite bus dimensions `|B| ≥ 1` and ALL admitted Alice gates `g ∈ ctx.G`! -/
private theorem eq_tilted_c1_edge1_crossOrder_sym
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) :
    ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  -- Reduce WLOG to `u.1 = 0 ∧ v.1 = 1`!
  suffices hMain : ∀ (g : SiteGate B) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 → u.1 = 0 → v.1 = 1 →
      ∀ O : QMat,
        h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
        h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v by
    intro g O u v hg huv
    have hne : u.1 ≠ v.1 := hAllCross u v huv
    rcases qubit_eq_zero_or_one u.1 with hu0 | hu1
    · have hv1 : v.1 = 1 := (qubit_eq_zero_or_one v.1).resolve_left (by rw [← hu0]; exact hne.symm)
      exact hMain g u v hg huv hu0 hv1 O
    · have hv0 : v.1 = 0 := (qubit_eq_zero_or_one v.1).resolve_right (by rw [← hu1]; exact hne.symm)
      have hvu : h.H v u ≠ 0 := by
        have := congrFun (congrFun h.hermitian v) u
        simp only [Matrix.conjTranspose_apply] at this
        rw [← this]; exact star_ne_zero.mpr huv
      exact (hMain g v u hg hvu hv0 hu1 O).symm
  intro g u v hg huv hu0 hv1
  have huv_ne : u ≠ v := fun hEq => by
    have : (0 : Qubit) = 1 := by rw [← hu0, hEq, hv1]
    exact absurd this (by decide)
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  -- Uniqueness of the edge `{u, v}` from `h.edgeCount = 1`:
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    obtain ⟨u0, v0, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  -- Stage 1: Apply `eq_tilted_subset_comm_gives_strictB2L_proj` on `S := {u, v}`!
  let S : Finset (Bus B) := {u, v}
  have hCutS : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0 := by
    intro O m1 m2 hCut
    have hne : m1 ≠ m2 := by
      rintro rfl
      rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hOff : h.H m1 m2 = 0 := by
      by_contra hnz
      rcases hOnly m1 m2 hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hCut with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp [S] at *
    exact hZeroAll g hg O m1 m2 hne hOff
  obtain ⟨Q, dQ, tQ, hQH, hQI, hQT, hQMap, hQForm⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h g hg S hCutS
  have hScard : S.card = 2 := Finset.card_pair huv_ne
  rw [hScard] at hQT
  have hQOut (x : Bus B) (hx : x ∉ S) :
      (∀ y : Bus B, y ≠ x → Q x y = 0 ∧ Q y x = 0) ∧ (dQ x = 0 ∨ dQ x = 1) := by
    have hOff (y : Bus B) (hyx : y ≠ x) : h.H x y = 0 ∧ h.H y x = 0 := by
      constructor
      · by_contra hnz
        rcases hOnly x y hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hx (by simp [S])
      · by_contra hnz
        rcases hOnly y x hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hx (by simp [S])
    have hQ0 (y : Bus B) (hyx : y ≠ x) : Q x y = 0 ∧ Q y x = 0 := by
      constructor
      · rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hyx.symm, Matrix.smul_apply, (hOff y hyx).1]; simp
      · rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hyx, Matrix.smul_apply, (hOff y hyx).2]; simp
    refine ⟨hQ0, ?_⟩
    have hSq := congrFun (congrFun hQI x) x
    rw [Matrix.mul_apply, Finset.sum_eq_single x] at hSq
    · have hQxx : Q x x = (dQ x : ℂ) := by
        rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
      rw [hQxx] at hSq
      have hR : dQ x * dQ x = dQ x := by exact_mod_cast hSq
      have hFac : dQ x * (dQ x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hFac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · intro y _ hyx; rw [(hQ0 y hyx).1, zero_mul]
    · intro hx'; exact (hx' (Finset.mem_univ x)).elim
  -- Case split: either some singleton `x ∉ S` has `dQ x = 1` (Stage 1A → immediate `hSymAll`!),
  -- OR every `x ∉ S` has `dQ x = 0` (Stage 1B → `Q = mediatorSupportProj S`, 4×4 unitary on `{u, v}`!).
  by_cases hExOut : ∃ x : Bus B, x ∉ S ∧ dQ x = 1
  · -- Stage 1A: `siteSupport {x} ≤ onSite Q`, so `gᴴ * siteSupport {x} * g = onSite R_x` (`R_x ∈ StrictB2L(h.H)`, rank 1)!
    obtain ⟨x, hxOut, hdx1⟩ := hExOut
    have hCutX : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ ({x} : Finset (Bus B)) ∧ m2 ∉ ({x} : Finset (Bus B)) ∨
         m1 ∉ ({x} : Finset (Bus B)) ∧ m2 ∈ ({x} : Finset (Bus B))) →
        siteBlock (gᴴᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) m1 m2 = 0 := by
      intro O m1 m2 hCut
      have hne : m1 ≠ m2 := by
        rintro rfl
        rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 h1
        · exact h1 h2
      have hOff : h.H m1 m2 = 0 := by
        by_contra hnz
        rcases hCut with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hx1 : m1 = x := Finset.mem_singleton.mp h1
          subst hx1
          rcases hOnly m1 m2 hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [S] at hxOut
        · have hx2 : m2 = x := Finset.mem_singleton.mp h2
          subst hx2
          rcases hOnly m1 m2 hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [S] at hxOut
      exact hZeroAll gᴴ hgH O m1 m2 hne hOff
    obtain ⟨R0, dR0, tR0, hR0H, hR0I, hR0T, hR0Map, hR0Form⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gᴴ hgH ({x} : Finset (Bus B)) hCutX
    simp only [Finset.card_singleton, Nat.cast_one, Matrix.conjTranspose_conjTranspose] at hR0T hR0Map
    -- Note `siteSupport {x} = onSite (Matrix.single x x 1)`!
    let Q0 : CMatrix (Bus B) (Bus B) := Matrix.single x x (1 : ℂ)
    have hSupX : siteSupport ({x} : Finset (Bus B)) = onSite Q0 := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases h1 : m1 = x <;> by_cases h2 : m2 = x
      · subst ha h1 h2; simp [siteSupport, onSite, mediatorSupportProj, Q0]
      · subst ha h1; simp [siteSupport, onSite, mediatorSupportProj, Q0, Ne.symm h2]
      · subst ha h2; simp [siteSupport, onSite, mediatorSupportProj, Q0, Ne.symm h1, h1]
      · subst ha; simp [siteSupport, onSite, mediatorSupportProj, Q0, Matrix.diagonal_apply, Ne.symm h1, h1, Ne.symm h2]
      · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
      · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
      · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
      · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
    have hQ0MulQ : Q0 * Q = Q0 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · by_cases hi : i = x
        · subst hi
          by_cases hj : j = i
          · subst hj
            have hQii : Q j j = 1 := by
              rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero,
                smul_zero, add_zero, hdx1]; norm_num
            simp [Q0, hQii]
          · simp [Q0, (hQOut i hxOut).1 j hj, Ne.symm hj]
        · simp [Q0, Ne.symm hi]
      · intro k _ hk; simp [Q0, Ne.symm hk]
      · intro hx'; exact (hx' (Finset.mem_univ x)).elim
    have hQ0H_eq : Q0ᴴ = Q0 := by
      ext i j; by_cases h1 : i = x <;> by_cases h2 : j = x
      · subst h1 h2; simp [Q0]
      · subst h1; simp [Q0, Ne.symm h2]
      · subst h2; simp [Q0, Ne.symm h1]
      · simp [Q0, Ne.symm h1, Ne.symm h2]
    have hQMulQ0 : Q * Q0 = Q0 := by
      calc Q * Q0 = (Q0 * Q)ᴴ := by rw [Matrix.conjTranspose_mul, hQH.eq, hQ0H_eq]
        _ = Q0 := by rw [hQ0MulQ, hQ0H_eq]
    -- Hence `R0 * mediatorSupportProj S = R0` and `mediatorSupportProj S * R0 = R0`!
    let PS : CMatrix (Bus B) (Bus B) := mediatorSupportProj S
    have hPS_on : onSite PS = siteSupport S := rfl
    have hR0MulPS : R0 * PS = R0 := by
      apply kron_one_left_injective
      change onSite (R0 * PS) = onSite R0
      rw [show onSite (R0 * PS) = onSite R0 * onSite PS by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]]
      rw [← hR0Map, hSupX, hPS_on]
      calc (gᴴ * onSite Q0 * g) * siteSupport S
          = gᴴ * (onSite Q0 * ((g * siteSupport S) * (gᴴ * g))) := by
            rw [hgU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = gᴴ * (onSite Q0 * (g * siteSupport S * gᴴ)) * g := by simp only [Matrix.mul_assoc]
        _ = gᴴ * (onSite Q0 * onSite Q) * g := by rw [hQMap]
        _ = gᴴ * onSite (Q0 * Q) * g := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = gᴴ * onSite Q0 * g := by rw [hQ0MulQ]
    have hPS_H : PSᴴ = PS := by
      ext i j; by_cases h1 : i = j <;> by_cases h2 : i ∈ S <;>
        simp [PS, mediatorSupportProj, h1, Ne.symm]
    have hPS_Sq : PS * PS = PS := by
      ext i j; simp only [Matrix.mul_apply, PS, mediatorSupportProj, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> by_cases hi : i ∈ S <;> simp [hij, hi]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hPS_Tr : PS.trace = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, PS, mediatorSupportProj, Matrix.diagonal_apply_eq]
      rw [Finset.sum_boole]
      have : Finset.univ.filter (fun z : Bus B => z ∈ S) = S := by ext z; simp
      rw [this, hScard]; norm_num
    have hPSMulR0 : PS * R0 = R0 := by
      calc PS * R0 = (R0 * PS)ᴴ := by rw [Matrix.conjTranspose_mul, hR0H.eq, hPS_H]
        _ = R0 := by rw [hR0MulPS, hR0H.eq]
    let R1 : CMatrix (Bus B) (Bus B) := PS - R0
    let Q1 : CMatrix (Bus B) (Bus B) := Q - Q0
    have hR1H : R1.IsHermitian := by show (PS - R0)ᴴ = PS - R0; rw [Matrix.conjTranspose_sub, hPS_H, hR0H.eq]
    have hR1I : R1 * R1 = R1 := by
      calc R1 * R1 = PS * PS - PS * R0 - R0 * PS + R0 * R0 := by simp only [R1, Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
        _ = R1 := by rw [hPS_Sq, hPSMulR0, hR0MulPS, hR0I]; simp only [R1]; ext i j; simp
    have hR1T : R1.trace = 1 := by simp only [R1, Matrix.trace_sub, hPS_Tr, hR0T]; norm_num
    have hQ0H : Q0.IsHermitian := hQ0H_eq
    have hQ0I : Q0 * Q0 = Q0 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · by_cases h1 : i = x <;> by_cases h2 : j = x
        · subst h1 h2; simp [Q0]
        · subst h1; simp [Q0, Ne.symm h2]
        · subst h2; simp [Q0, Ne.symm h1]
        · simp [Q0, Ne.symm h1, Ne.symm h2]
      · intro k _ hk; simp [Q0, Ne.symm hk]
      · intro hx'; exact (hx' (Finset.mem_univ x)).elim
    have hQ0T : Q0.trace = 1 := by simp [Q0, Matrix.trace]
    have hQ1H : Q1.IsHermitian := by show (Q - Q0)ᴴ = Q - Q0; rw [Matrix.conjTranspose_sub, hQH.eq, hQ0H.eq]
    have hQ1I : Q1 * Q1 = Q1 := by
      calc Q1 * Q1 = Q * Q - Q * Q0 - Q0 * Q + Q0 * Q0 := by simp only [Q1, Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
        _ = Q1 := by rw [hQI, hQMulQ0, hQ0MulQ, hQ0I]; simp only [Q1]; ext i j; simp
    have hQ1T : Q1.trace = 1 := by simp only [Q1, Matrix.trace_sub, hQT, hQ0T]; norm_num
    have hR0MapFwd : g * onSite R0 = onSite Q0 * g := by
      calc g * onSite R0 = g * (gᴴ * onSite Q0 * g) := by rw [← hR0Map, hSupX]
        _ = (g * gᴴ) * onSite Q0 * g := by simp only [Matrix.mul_assoc]
        _ = onSite Q0 * g := by rw [hgR, Matrix.one_mul]
    have hR1MapFwd : g * onSite R1 = onSite Q1 * g := by
      have hSMap : g * onSite PS = onSite Q * g := by
        calc g * onSite PS = (g * siteSupport S * gᴴ) * g := by rw [Matrix.mul_assoc, hgU, Matrix.mul_one]
          _ = onSite Q * g := by rw [hQMap]
      simp only [R1, Q1, onSite, kronecker_sub, Matrix.mul_sub, Matrix.sub_mul]
      rw [show (1 : QMat) ⊗ₖ PS = onSite PS from rfl, show (1 : QMat) ⊗ₖ R0 = onSite R0 from rfl,
        show (1 : QMat) ⊗ₖ Q = onSite Q from rfl, show (1 : QMat) ⊗ₖ Q0 = onSite Q0 from rfl,
        hSMap, hR0MapFwd]
    -- Factor both rank-1 blocks via `m2_rank1_proj_ray` + `m2_rank1_block_factor`!
    obtain ⟨w0, hw0, hR0Ray⟩ := m2_rank1_proj_ray R0 hR0H hR0I hR0T
    obtain ⟨y0, hy0, hQ0Ray⟩ := m2_rank1_proj_ray Q0 hQ0H hQ0I hQ0T
    obtain ⟨w1, hw1, hR1Ray⟩ := m2_rank1_proj_ray R1 hR1H hR1I hR1T
    obtain ⟨y1, hy1, hQ1Ray⟩ := m2_rank1_proj_ray Q1 hQ1H hQ1I hQ1T
    obtain ⟨U0, hU0⟩ := m2_rank1_block_factor g w0 y0 hw0 hy0 (by rw [← hR0Ray, ← hQ0Ray]; exact hR0MapFwd)
    obtain ⟨U1, hU1⟩ := m2_rank1_block_factor g w1 y1 hw1 hy1 (by rw [← hR1Ray, ← hQ1Ray]; exact hR1MapFwd)
    intro O
    have hOnSiteH (M : CMatrix (Bus B) (Bus B)) (hM : Mᴴ = M) : (onSite M)ᴴ = onSite M := by
      simp [onSite, Matrix.conjTranspose_kronecker, hM]
    -- Cross terms `onSite R0 * (gᴴ (O ⊗ 1) g) * onSite R1 = 0` because `Q0 * Q1 = 0`!
    have hCross01 : onSite R0 * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R1 = 0 := by
      have hQ01 : Q0 * Q1 = 0 := by simp only [Q1, Matrix.mul_sub, hQ0MulQ, hQ0I, sub_self]
      calc onSite R0 * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R1
          = (g * onSite R0)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * onSite R1) := by
            rw [Matrix.conjTranspose_mul, hOnSiteH R0 hR0H.eq]; simp only [Matrix.mul_assoc]
        _ = (onSite Q0 * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (onSite Q1 * g) := by
            rw [hR0MapFwd, hR1MapFwd]
        _ = gᴴ * (onSite Q0 * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q1) * g := by
            rw [Matrix.conjTranspose_mul, hOnSiteH Q0 hQ0H.eq]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hMid : onSite Q0 * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q1 = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQ01, Matrix.kronecker_zero]
            rw [hMid, Matrix.mul_zero, Matrix.zero_mul]
    have hCross10 : onSite R1 * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R0 = 0 := by
      have hQ10 : Q1 * Q0 = 0 := by simp only [Q1, Matrix.sub_mul, hQMulQ0, hQ0I, sub_self]
      calc onSite R1 * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R0
          = (g * onSite R1)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * onSite R0) := by
            rw [Matrix.conjTranspose_mul, hOnSiteH R1 hR1H.eq]; simp only [Matrix.mul_assoc]
        _ = (onSite Q1 * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (onSite Q0 * g) := by
            rw [hR0MapFwd, hR1MapFwd]
        _ = gᴴ * (onSite Q1 * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q0) * g := by
            rw [Matrix.conjTranspose_mul, hOnSiteH Q1 hQ1H.eq]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hMid : onSite Q1 * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q0 = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQ10, Matrix.kronecker_zero]
            rw [hMid, Matrix.mul_zero, Matrix.zero_mul]
    have hDecomp : onSite PS * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite PS =
        (U0ᴴ * O * U0) ⊗ₖ R0 + (U1ᴴ * O * U1) ⊗ₖ R1 := by
      have hSum : onSite PS = onSite R0 + onSite R1 := by
        simp only [R1, onSite, kronecker_sub, add_sub_cancel]
      rw [hSum]
      simp only [Matrix.add_mul, Matrix.mul_add, hCross01, hCross10, add_zero, zero_add]
      rw [hR0Ray, hR1Ray, hU0 O, hU1 O]
    -- Extract `(v, u)` and `(u, v)` blocks!
    have hBlk (m1 m2 : Bus B) (h1 : m1 ∈ S) (h2 : m2 ∈ S) :
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 =
        R0 m1 m2 • (U0ᴴ * O * U0) + R1 m1 m2 • (U1ᴴ * O * U1) := by
      ext q1 q2
      have hE := congrFun (congrFun hDecomp (q1, m1)) (q2, m2)
      have hLHS : (onSite PS * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite PS) (q1, m1) (q2, m2) =
          siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 q1 q2 := by
        have hP (x1 x2 : Qubit × Bus B) :
            onSite PS x1 x2 = if x1.1 = x2.1 ∧ x1.2 = x2.2 ∧ x1.2 ∈ S then 1 else 0 := by
          rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hs : b1 ∈ S <;>
            simp [onSite, PS, mediatorSupportProj, ha, hb, hs]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q2]
        · rw [Finset.sum_eq_single m2]
          · rw [hP]; simp only [h2, and_self, ↓reduceIte, mul_one]
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q1]
            · rw [Finset.sum_eq_single m1]
              · rw [hP]; simp [h1, siteBlock]
              · intro k _ hk; rw [hP]; simp [Ne.symm hk]
              · intro hk; exact (hk (Finset.mem_univ m1)).elim
            · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by rw [hP]; simp [Ne.symm hq]
            · intro hq; exact (hq (Finset.mem_univ q1)).elim
          · intro k _ hk; rw [hP]; simp [hk]
          · intro hk; exact (hk (Finset.mem_univ m2)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by rw [hP]; simp [hq]
        · intro hq; exact (hq (Finset.mem_univ q2)).elim
      rw [hLHS] at hE
      simpa [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hE
    have hR0vu : R0 v u = (tR0 : ℂ) * h.H v u := by
      rw [hR0Form, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv_ne.symm, zero_add, Matrix.smul_apply, smul_eq_mul]
    have hR0uv : R0 u v = (tR0 : ℂ) * h.H u v := by
      rw [hR0Form, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv_ne, zero_add, Matrix.smul_apply, smul_eq_mul]
    have hR1vu : R1 v u = -((tR0 : ℂ) * h.H v u) := by
      simp [R1, PS, mediatorSupportProj, huv_ne.symm, hR0vu]
    have hR1uv : R1 u v = -((tR0 : ℂ) * h.H u v) := by
      simp [R1, PS, mediatorSupportProj, huv_ne, hR0uv]
    rw [hBlk v u (by simp [S]) (by simp [S]), hBlk u v (by simp [S]) (by simp [S]),
      hR0vu, hR1vu, hR0uv, hR1uv]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · -- Stage 1B: `∀ x ∉ S, dQ x = 0`, so `Q = mediatorSupportProj S` (`g` restricts to a `4×4` unitary on `{u, v}`!)
    push_neg at hExOut
    have hQeqPS : Q = mediatorSupportProj S := by
      let PS := mediatorSupportProj S
      have hPS_H : PSᴴ = PS := by
        ext i j; by_cases h1 : i = j <;> by_cases h2 : i ∈ S <;> simp [PS, mediatorSupportProj, h1, Ne.symm]
      have hPS_Sq : PS * PS = PS := by
        ext i j; simp only [Matrix.mul_apply, PS, mediatorSupportProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> by_cases hi : i ∈ S <;> simp [hij, hi]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hPS_Tr : PS.trace = 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, PS, mediatorSupportProj, Matrix.diagonal_apply_eq]
        rw [Finset.sum_boole]
        have : Finset.univ.filter (fun z : Bus B => z ∈ S) = S := by ext z; simp
        rw [this, hScard]; norm_num
      have hQOut0 (x : Bus B) (hx : x ∉ S) (y : Bus B) : Q x y = 0 ∧ Q y x = 0 := by
        by_cases hyx : y = x
        · subst hyx
          have hdx0 : dQ y = 0 := ((hQOut y hx).2).resolve_right (hExOut y hx)
          have hQyy : Q y y = 0 := by
            rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero,
              smul_zero, add_zero, hdx0]; simp
          exact ⟨hQyy, hQyy⟩
        · exact (hQOut x hx).1 y hyx
      have hPSQ : PS * Q = Q := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases hi : i ∈ S
          · simp [PS, mediatorSupportProj, hi]
          · simp [PS, mediatorSupportProj, hi, (hQOut0 i hi j).1]
        · intro k _ hk; simp [PS, mediatorSupportProj, Ne.symm hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hQPS : Q * PS = Q := by
        calc Q * PS = (PS * Q)ᴴ := by rw [Matrix.conjTranspose_mul, hQH.eq, hPS_H]
          _ = Q := by rw [hPSQ, hQH.eq]
      let D := PS - Q
      have hDH : Dᴴ = D := by simp only [D, Matrix.conjTranspose_sub, hPS_H, hQH.eq]
      have hDSq : D * D = D := by
        calc D * D = PS * PS - PS * Q - Q * PS + Q * Q := by simp only [D, Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
          _ = D := by rw [hPS_Sq, hPSQ, hQPS, hQI]; simp only [D]; ext i j; simp
      have hDTr : (Dᴴ * D).trace = 0 := by rw [hDH, hDSq]; simp only [D, Matrix.trace_sub, hPS_Tr, hQT, Nat.cast_ofNat, sub_self]
      have hD0 : D = 0 := by
        have hSum0 : (∑ i : Bus B, ∑ j : Bus B, Complex.normSq (D j i)) = 0 := by
          have hRe := congrArg Complex.re hDTr
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.zero_re, Complex.re_sum] at hRe
          have hTerm (i j : Bus B) : (star (D j i) * D j i).re = Complex.normSq (D j i) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
          simpa only [hTerm] using hRe
        ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hSum0 j (Finset.mem_univ j)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          Complex.normSq_nonneg _).mp h1 i (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp h2
      exact (sub_eq_zero.mp hD0).symm
    -- Now `g * siteSupport S * gᴴ = siteSupport S`, so `g` is block-diagonal between `S` and `Sᶜ`!
    have hCommS : g * siteSupport S = siteSupport S * g := by
      calc g * siteSupport S = (g * siteSupport S * gᴴ) * g := by rw [Matrix.mul_assoc, hgU, Matrix.mul_one]
        _ = siteSupport S * g := by rw [hQMap, hQeqPS]
    have hBlockZero (a1 a2 : Qubit) (m1 m2 : Bus B) (hCross : (m1 ∈ S ∧ m2 ∉ S) ∨ (m1 ∉ S ∧ m2 ∈ S)) :
        g (a1, m1) (a2, m2) = 0 := by
      have hE := congrFun (congrFun hCommS (a1, m1)) (a2, m2)
      have hSup (x1 x2 : Qubit × Bus B) :
          siteSupport S x1 x2 = if x1.1 = x2.1 ∧ x1.2 = x2.2 ∧ x1.2 ∈ S then 1 else 0 := by
        rcases x1 with ⟨p1, k1⟩; rcases x2 with ⟨p2, k2⟩
        by_cases hp : p1 = p2 <;> by_cases hk : k1 = k2 <;> by_cases hs : k1 ∈ S <;>
          simp [siteSupport, mediatorSupportProj, hp, hk, hs]
      have hLHS : (g * siteSupport S) (a1, m1) (a2, m2) = if m2 ∈ S then g (a1, m1) (a2, m2) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single m2]
          · rw [hSup]; by_cases h2 : m2 ∈ S <;> simp [h2]
          · intro k _ hk; rw [hSup]; simp [hk]
          · intro hk; exact (hk (Finset.mem_univ m2)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [hq]
        · intro hq; exact (hq (Finset.mem_univ a2)).elim
      have hRHS : (siteSupport S * g) (a1, m1) (a2, m2) = if m1 ∈ S then g (a1, m1) (a2, m2) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]
          · rw [hSup]; by_cases h1 : m1 ∈ S <;> simp [h1]
          · intro k _ hk; rw [hSup]; simp [Ne.symm hk]
          · intro hk; exact (hk (Finset.mem_univ m1)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [Ne.symm hq]
        · intro hq; exact (hq (Finset.mem_univ a1)).elim
      rw [hLHS, hRHS] at hE
      rcases hCross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hE
      · exact hE.symm
      · exact hE
    -- Now suppose for contradiction `¬hSymAll` on `(u, v)`!
    by_contra hNotSym; push_neg at hNotSym
    obtain ⟨O₀, hO₀Ne⟩ := hNotSym
    -- Extract the gauge-fixed `4×4` unitary blocks `G00, G01, G10, G11` on `{u, v}` with unit phase `φ = H u v / ‖H u v‖`!
    let rH : ℝ := ‖h.H u v‖
    have hrHPos : 0 < rH := norm_pos_iff.mpr huv
    have hrHNe : (rH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrHPos)
    let φ : ℂ := h.H u v / (rH : ℂ)
    have hφUnit : star φ * φ = 1 := by
      have hNorm : (starRingEnd ℂ) (h.H u v) * h.H u v = (rH : ℂ) ^ 2 := by
        rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast Complex.normSq_eq_norm_sq (h.H u v)
      simp only [φ, Complex.star_def, map_div₀, Complex.conj_ofReal]
      calc (starRingEnd ℂ) (h.H u v) / (rH : ℂ) * (h.H u v / (rH : ℂ))
          = ((starRingEnd ℂ) (h.H u v) * h.H u v) / (rH : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hNorm, div_self (pow_ne_zero 2 hrHNe)]
    have hHuv_eq : h.H u v = (rH : ℂ) * φ := by dsimp only [φ]; field_simp [hrHNe]
    have hHvu_eq : h.H v u = (rH : ℂ) * star φ := by
      have hH : h.H v u = star (h.H u v) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian v) u).symm
      rw [hH, hHuv_eq, star_mul', Complex.star_def, Complex.conj_ofReal]
    let G00 : QMat := siteBlock g u u
    let G01 : QMat := star φ • siteBlock g u v
    let G10 : QMat := φ • siteBlock g v u
    let G11 : QMat := siteBlock g v v
    -- Verify `[[G00, G01], [G10, G11]]` is a `4×4` unitary!
    have hSumS (f : Bus B → ℂ) (hf : ∀ m ∉ S, f m = 0) : ∑ m : Bus B, f m = f u + f v := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_pair huv_ne
      · intro m _ hm; exact hf m hm
    have hG_L1 : G00ᴴ * G00 + G10ᴴ * G10 = 1 := by
      ext a1 a2
      have h := congrFun (congrFun hgU (a1, u)) (a2, u)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, u) (q, m) * g (q, m) (a2, u)) =
          gᴴ (a1, u) (q, u) * g (q, u) (a2, u) + gᴴ (a1, u) (q, v) * g (q, v) (a2, u) :=
        hSumS _ fun m hm => by rw [hBlockZero q a2 m u (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
      simp_rw [hS] at h
      simp only [G00, G10, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two] at h ⊢
      have hφ2 : star φ * φ = 1 := hφUnit
      simp only [star_mul'] at h ⊢
      linear_combination h + (star (g (0, v) (a1, u)) * g (0, v) (a2, u) +
        star (g (1, v) (a1, u)) * g (1, v) (a2, u)) * hφ2
    have hG_L2 : G01ᴴ * G01 + G11ᴴ * G11 = 1 := by
      ext a1 a2
      have h := congrFun (congrFun hgU (a1, v)) (a2, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, v) (q, m) * g (q, m) (a2, v)) =
          gᴴ (a1, v) (q, u) * g (q, u) (a2, v) + gᴴ (a1, v) (q, v) * g (q, v) (a2, v) :=
        hSumS _ fun m hm => by rw [hBlockZero q a2 m v (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
      simp_rw [hS] at h
      simp only [G01, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two] at h ⊢
      have hφ2 : star φ * φ = 1 := hφUnit
      simp only [star_mul', star_star] at h ⊢
      linear_combination h + (star (g (0, u) (a1, v)) * g (0, u) (a2, v) +
        star (g (1, u) (a1, v)) * g (1, u) (a2, v)) * hφ2
    have hG_L12 : G00ᴴ * G01 + G10ᴴ * G11 = 0 := by
      ext a1 a2
      have h := congrFun (congrFun hgU (a1, u)) (a2, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, u) (q, m) * g (q, m) (a2, v)) =
          gᴴ (a1, u) (q, u) * g (q, u) (a2, v) + gᴴ (a1, u) (q, v) * g (q, v) (a2, v) :=
        hSumS _ fun m hm => by rw [hBlockZero q a2 m v (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
      simp_rw [hS] at h
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        Prod.mk.injEq, huv_ne, and_false, ↓reduceIte, Finset.sum_add_distrib, star_mul'] at h ⊢
      linear_combination star φ * h
    have hG_R1 : G00 * G00ᴴ + G01 * G01ᴴ = 1 := by
      ext a1 a2
      have h := congrFun (congrFun hgR (a1, u)) (a2, u)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, g (a1, u) (q, m) * gᴴ (q, m) (a2, u)) =
          g (a1, u) (q, u) * gᴴ (q, u) (a2, u) + g (a1, u) (q, v) * gᴴ (q, v) (a2, u) :=
        hSumS _ fun m hm => by rw [hBlockZero a1 q u m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
      simp_rw [hS] at h
      simp only [G00, G01, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two,
        Finset.sum_add_distrib, star_mul', star_star] at h ⊢
      have hφ2 : star φ * φ = 1 := hφUnit
      linear_combination h + (g (a1, u) (0, v) * star (g (a2, u) (0, v)) +
        g (a1, u) (1, v) * star (g (a2, u) (1, v))) * hφ2
    have hG_R2 : G10 * G10ᴴ + G11 * G11ᴴ = 1 := by
      ext a1 a2
      have h := congrFun (congrFun hgR (a1, v)) (a2, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, g (a1, v) (q, m) * gᴴ (q, m) (a2, v)) =
          g (a1, v) (q, u) * gᴴ (q, u) (a2, v) + g (a1, v) (q, v) * gᴴ (q, v) (a2, v) :=
        hSumS _ fun m hm => by rw [hBlockZero a1 q v m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
      simp_rw [hS] at h
      simp only [G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two,
        Finset.sum_add_distrib, star_mul'] at h ⊢
      have hφ2 : star φ * φ = 1 := hφUnit
      linear_combination h + (g (a1, v) (0, u) * star (g (a2, v) (0, u)) +
        g (a1, v) (1, u) * star (g (a2, v) (1, u))) * hφ2
    have hG_R12 : G00 * G10ᴴ + G01 * G11ᴴ = 0 := by
      ext a1 a2
      have h := congrFun (congrFun hgR (a1, u)) (a2, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      have hS (q : Qubit) : (∑ m : Bus B, g (a1, u) (q, m) * gᴴ (q, m) (a2, v)) =
          g (a1, u) (q, u) * gᴴ (q, u) (a2, v) + g (a1, u) (q, v) * gᴴ (q, v) (a2, v) :=
        hSumS _ fun m hm => by rw [hBlockZero a1 q u m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
      simp_rw [hS] at h
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        Prod.mk.injEq, huv_ne, and_false, ↓reduceIte, Finset.sum_add_distrib, star_mul'] at h ⊢
      linear_combination star φ * h
    -- Express `φ • siteBlock (gᴴ (O ⊗ 1) g) v u` and `star φ • siteBlock (gᴴ (O ⊗ 1) g) u v` in terms of `G00, G01, G10, G11`!
    have hB10 (O : QMat) :
        φ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
        G01ᴴ * O * G00 + G11ᴴ * O * G10 := by
      ext a1 a2
      rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS (q : Qubit) :
          (∑ m : Bus B, (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, m) * g (q, m) (a2, u)) =
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, u) * g (q, u) (a2, u) +
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, v) * g (q, v) (a2, u) :=
        hSumS _ fun m hm => by rw [hBlockZero q a2 m u (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
      have hL (q : Qubit) (m : Bus B) :
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, m) =
          ∑ p : Qubit, star (g (p, m) (a1, v)) * O p q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hS, hL]
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star]; ring
    have hB01 (O : QMat) :
        star φ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v =
        G00ᴴ * O * G01 + G10ᴴ * O * G11 := by
      ext a1 a2
      rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS (q : Qubit) :
          (∑ m : Bus B, (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, m) * g (q, m) (a2, v)) =
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, u) * g (q, u) (a2, v) +
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, v) * g (q, v) (a2, v) :=
        hSumS _ fun m hm => by rw [hBlockZero q a2 m v (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
      have hL (q : Qubit) (m : Bus B) :
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, m) =
          ∑ p : Qubit, star (g (p, m) (a1, u)) * O p q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hS, hL]
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul']; ring
    have hB10' (O : QMat) :
        φ • siteBlock (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) v u =
        G10 * O * G00ᴴ + G11 * O * G01ᴴ := by
      ext a1 a2
      rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS (q : Qubit) :
          (∑ m : Bus B, (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, m) * gᴴ (q, m) (a2, u)) =
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, u) * gᴴ (q, u) (a2, u) +
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, v) * gᴴ (q, v) (a2, u) :=
        hSumS _ fun m hm => by
          have h0 : gᴴ (q, m) (a2, u) = 0 := by
            simp only [Matrix.conjTranspose_apply, hBlockZero a2 q u m (Or.inl ⟨by simp [S], hm⟩), star_zero]
          rw [h0, mul_zero]
      have hL (q : Qubit) (m : Bus B) :
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, v) (q, m) =
          ∑ p : Qubit, g (a1, v) (p, m) * O p q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hS, hL]
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star]; ring
    have hB01' (O : QMat) :
        star φ • siteBlock (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) u v =
        G00 * O * G10ᴴ + G01 * O * G11ᴴ := by
      ext a1 a2
      rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS (q : Qubit) :
          (∑ m : Bus B, (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, m) * gᴴ (q, m) (a2, v)) =
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, u) * gᴴ (q, u) (a2, v) +
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, v) * gᴴ (q, v) (a2, v) :=
        hSumS _ fun m hm => by
          have h0 : gᴴ (q, m) (a2, v) = 0 := by
            simp only [Matrix.conjTranspose_apply, hBlockZero a2 q v m (Or.inl ⟨by simp [S], hm⟩), star_zero]
          rw [h0, mul_zero]
      have hL (q : Qubit) (m : Bus B) :
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, u) (q, m) =
          ∑ p : Qubit, g (a1, u) (p, m) * O p q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hS, hL]
      simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul']; ring
    -- Pass to the `Y_M`-eigenbasis blocks `A, B, C, D` of `g̃ = (1 ⊗ HYᴴ) g₀ (1 ⊗ HY)`!
    let A : QMat := (1 / 2 : ℂ) • (G00 + G11 + Complex.I • G01 - Complex.I • G10)
    let B' : QMat := (1 / 2 : ℂ) • (G00 - G11 - Complex.I • G01 - Complex.I • G10)
    let C : QMat := (1 / 2 : ℂ) • (G00 - G11 + Complex.I • G01 + Complex.I • G10)
    let D : QMat := (1 / 2 : ℂ) • (G00 + G11 - Complex.I • G01 + Complex.I • G10)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    -- Unitarity of `[[A, B'], [C, D]]`:
    have hU_L1 : Aᴴ * A + Cᴴ * C = 1 := by
      have hSum : Aᴴ * A + Cᴴ * C = (1 / 2 : ℂ) • ((G00ᴴ * G00 + G10ᴴ * G10) + (G01ᴴ * G01 + G11ᴴ * G11) +
          Complex.I • (G00ᴴ * G01 + G10ᴴ * G11) - Complex.I • (G00ᴴ * G01 + G10ᴴ * G11)ᴴ) := by
        dsimp only [A, C]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((G01ᴴ * G01) i j + (G10ᴴ * G10) i j) / 2 * hI2
      simp only [hSum, hG_L1, hG_L2, hG_L12, Matrix.conjTranspose_zero, smul_zero, add_zero, sub_zero]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hU_L2 : B'ᴴ * B' + Dᴴ * D = 1 := by
      have hSum : B'ᴴ * B' + Dᴴ * D = (1 / 2 : ℂ) • ((G00ᴴ * G00 + G10ᴴ * G10) + (G01ᴴ * G01 + G11ᴴ * G11) -
          Complex.I • (G00ᴴ * G01 + G10ᴴ * G11) + Complex.I • (G00ᴴ * G01 + G10ᴴ * G11)ᴴ) := by
        dsimp only [B', D]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((G01ᴴ * G01) i j + (G10ᴴ * G10) i j) / 2 * hI2
      simp only [hSum, hG_L1, hG_L2, hG_L12, Matrix.conjTranspose_zero, smul_zero, sub_zero, add_zero]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hU_L12 : Aᴴ * B' + Cᴴ * D = 0 := by
      have hSum : Aᴴ * B' + Cᴴ * D = (1 / 2 : ℂ) • ((G00ᴴ * G00 + G10ᴴ * G10) - (G01ᴴ * G01 + G11ᴴ * G11) -
          Complex.I • (G00ᴴ * G01 + G10ᴴ * G11) - Complex.I • (G00ᴴ * G01 + G10ᴴ * G11)ᴴ) := by
        dsimp only [A, B', C, D]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination ((G01ᴴ * G01) i j - (G10ᴴ * G10) i j) / 2 * hI2
      simp only [hSum, hG_L1, hG_L2, hG_L12, Matrix.conjTranspose_zero, sub_self, smul_zero]
    have hU_R1 : A * Aᴴ + B' * B'ᴴ = 1 := by
      have hSum : A * Aᴴ + B' * B'ᴴ = (1 / 2 : ℂ) • ((G00 * G00ᴴ + G01 * G01ᴴ) + (G10 * G10ᴴ + G11 * G11ᴴ) +
          Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ) - Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ)ᴴ) := by
        dsimp only [A, B']
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((G01 * G01ᴴ) i j + (G10 * G10ᴴ) i j) / 2 * hI2
      simp only [hSum, hG_R1, hG_R2, hG_R12, Matrix.conjTranspose_zero, smul_zero, add_zero, sub_zero]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hU_R2 : C * Cᴴ + D * Dᴴ = 1 := by
      have hSum : C * Cᴴ + D * Dᴴ = (1 / 2 : ℂ) • ((G00 * G00ᴴ + G01 * G01ᴴ) + (G10 * G10ᴴ + G11 * G11ᴴ) -
          Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ) + Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ)ᴴ) := by
        dsimp only [C, D]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((G01 * G01ᴴ) i j + (G10 * G10ᴴ) i j) / 2 * hI2
      simp only [hSum, hG_R1, hG_R2, hG_R12, Matrix.conjTranspose_zero, smul_zero, sub_zero, add_zero]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hU_R12 : A * Cᴴ + B' * Dᴴ = 0 := by
      have hSum : A * Cᴴ + B' * Dᴴ = (1 / 2 : ℂ) • ((G00 * G00ᴴ + G01 * G01ᴴ) - (G10 * G10ᴴ + G11 * G11ᴴ) -
          Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ) - Complex.I • (G00 * G10ᴴ + G01 * G11ᴴ)ᴴ) := by
        dsimp only [A, B', C, D]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_I, star_div₀, star_one, star_ofNat]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination ((G10 * G10ᴴ) i j - (G01 * G01ᴴ) i j) / 2 * hI2
      simp only [hSum, hG_R1, hG_R2, hG_R12, Matrix.conjTranspose_zero, sub_self, smul_zero]
    -- Exact algebraic identities linking `A, B', C, D` to `B10, B01, B10', B01'`!
    have hLinkA1 (O : QMat) :
        (Aᴴ * O * A + Cᴴ * O * C) - (B'ᴴ * O * B' + Dᴴ * O * D) =
        (-Complex.I) • ((G01ᴴ * O * G00 + G11ᴴ * O * G10) - (G00ᴴ * O * G01 + G10ᴴ * O * G11)) := by
      dsimp only [A, B', C, D]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, star_div₀, star_one, star_ofNat]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hLinkA2 (O : QMat) :
        (A * O * Aᴴ + B' * O * B'ᴴ) - (C * O * Cᴴ + D * O * Dᴴ) =
        Complex.I • ((G00 * O * G10ᴴ + G01 * O * G11ᴴ) - (G10 * O * G00ᴴ + G11 * O * G01ᴴ)) := by
      dsimp only [A, B', C, D]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, star_div₀, star_one, star_ofNat]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hLinkM10 (O : QMat) : M10_of_blocks A B' C D O = G01ᴴ * O * G00 + G11ᴴ * O * G10 := by
      dsimp only [M10_of_blocks, A, B', C, D]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, star_div₀, star_one, star_ofNat]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((G01ᴴ * O * G00) i j + (G11ᴴ * O * G10) i j) * hI2
    -- Verify `(A1)`, `(A2)`, `¬hSymAll`, `hHermFwd`, `hHermBwd` from `m2_hAnn_g_DR_Xanti`!
    have hOneOp : sharedTemporalOp (B := B) (fun _ => (1 : QMat)) (fun _ => (1 : QMat)) = 1 :=
      sharedTemporalOp_one_eq
    have hA1 : ∀ O : QMat, ∃ z : ℂ, (Aᴴ * O * A + Cᴴ * O * C) - (B'ᴴ * O * B' + Dᴴ * O * D) = z • pauliZ := by
      intro O
      have hEq := m2_hAnn_g_DR_Xanti ctx h g u v hu0 hv1 (fun _ => 1) (fun _ => 1)
        (by simpa [hOneOp] using hg) O
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at hEq
      have hZ0 : sliceB ctx ((G01ᴴ * O * G00 + G11ᴴ * O * G10) - (G00ᴴ * O * G01 + G10ᴴ * O * G11)) = 0 := by
        rw [← hB10 O, ← hB01 O, sliceB_sub, sliceB_smul, sliceB_smul]
        rw [hHuv_eq, hHvu_eq, mul_smul, mul_smul] at hEq
        exact sub_eq_zero.mpr (smul_right_injective _ hrHNe hEq)
      obtain ⟨z, hz⟩ := (sliceB_eq_zero_iff ctx h _).mp hZ0
      refine ⟨-Complex.I * z, ?_⟩
      rw [hLinkA1 O, hz, smul_smul]
    have hA2 : ∀ O : QMat, ∃ z : ℂ, (A * O * Aᴴ + B' * O * B'ᴴ) - (C * O * Cᴴ + D * O * Dᴴ) = z • pauliZ := by
      intro O
      have hEq := m2_hAnn_g_DR_Xanti ctx h gᴴ u v hu0 hv1 (fun _ => 1) (fun _ => 1)
        (by simpa [hOneOp] using hgH) O
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose] at hEq
      have hZ0 : sliceB ctx ((G10 * O * G00ᴴ + G11 * O * G01ᴴ) - (G00 * O * G10ᴴ + G01 * O * G11ᴴ)) = 0 := by
        rw [← hB10' O, ← hB01' O, sliceB_sub, sliceB_smul, sliceB_smul]
        rw [hHuv_eq, hHvu_eq, mul_smul, mul_smul] at hEq
        exact sub_eq_zero.mpr (smul_right_injective _ hrHNe hEq)
      obtain ⟨z, hz⟩ := (sliceB_eq_zero_iff ctx h _).mp hZ0
      refine ⟨-Complex.I * z, ?_⟩
      rw [hLinkA2 O]
      have hNeg : (G00 * O * G10ᴴ + G01 * O * G11ᴴ) - (G10 * O * G00ᴴ + G11 * O * G01ᴴ) = -(z • pauliZ) := by
        rw [← hz]; ext i j; simp
      rw [hNeg, smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hNe : ∃ O₀ : QMat, (Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (B'ᴴ * O₀ * B' + Dᴴ * O₀ * D) ≠ 0 := by
      refine ⟨O₀, fun h0 => hO₀Ne ?_⟩
      rw [hLinkA1 O₀] at h0
      have hDiff0 : (G01ᴴ * O₀ * G00 + G11ᴴ * O₀ * G10) - (G00ᴴ * O₀ * G01 + G10ᴴ * O₀ * G11) = 0 :=
        (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      rw [← hB10 O₀, ← hB01 O₀] at hDiff0
      have hEq := sub_eq_zero.mp hDiff0
      rw [hHuv_eq, hHvu_eq, mul_smul, mul_smul, hEq]
    have hStage2 := m2_Y_basis_blocks_structure A B' C D hU_L1 hU_L2 hU_L12 hU_R1 hU_R2 hU_R12 hA1 hA2 hNe
    have hHermFrom (LA_R LB_R : Qubit → QMat)
        (hLB0L : (LB_R 0)ᴴ * LB_R 0 = 1) (hLB0R : LB_R 0 * (LB_R 0)ᴴ = 1)
        (hWmem : localLiftA g * sharedTemporalOp (B := B) LA_R LB_R ∈ ctx.G)
        (O : QMat) (hOH : Oᴴ = O) :
        (sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * ((LB_R 1)ᴴ * LB_R 0))ᴴ =
        sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * ((LB_R 1)ᴴ * LB_R 0) := by
      have hEq := m2_hAnn_g_DR_Xanti ctx h g u v hu0 hv1 LA_R LB_R hWmem O
      rw [hHuv_eq, hHvu_eq, mul_smul, mul_smul] at hEq
      have hEq' := smul_right_injective _ hrHNe hEq
      have hAdjBlk : (φ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u)ᴴ =
          star φ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v := by
        rw [hB10 O, hB01 O]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hOH, Matrix.mul_assoc]
      have hL : LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * (LB_R 1)ᴴ =
          (LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * (LB_R 1)ᴴ)ᴴ := by
        rw [hLinkM10 O, ← hB10 O]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, sliceB_conjTranspose]
        rw [hAdjBlk]
        simp only [Matrix.mul_smul, Matrix.smul_mul, sliceB_smul, Matrix.mul_assoc]
        simpa only [Matrix.mul_assoc] using hEq'
      have hConj := congrArg (fun M => (LB_R 0)ᴴ * M * LB_R 0) hL
      dsimp only at hConj
      have hLHS : (LB_R 0)ᴴ * (LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * (LB_R 1)ᴴ) * LB_R 0 =
          sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * ((LB_R 1)ᴴ * LB_R 0) := by
        calc _ = ((LB_R 0)ᴴ * LB_R 0) * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * ((LB_R 1)ᴴ * LB_R 0) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hLB0L, Matrix.one_mul]
      have hRHS : (LB_R 0)ᴴ * (LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * (LB_R 1)ᴴ)ᴴ * LB_R 0 =
          (sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * ((LB_R 1)ᴴ * LB_R 0))ᴴ := by
        calc _ = ((LB_R 0)ᴴ * (LB_R 0 * sliceB ctx ((LA_R 1)ᴴ * M10_of_blocks A B' C D O * LA_R 0) * (LB_R 1)ᴴ) * LB_R 0)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = _ := by rw [hLHS]
      rw [hLHS, hRHS] at hConj; exact hConj.symm
    have hD_mem : sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G := ctx.hD_mem
    have hDH_mem : sharedTemporalOp (B := B) (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ) ∈ ctx.G := by
      rw [← sharedTemporalOp_conjTranspose_eq]; exact ctx.hG_adj _ hD_mem
    have hHermFwd : ∀ O : QMat, Oᴴ = O →
        (sliceB ctx ((ctx.LA 1)ᴴ * M10_of_blocks A B' C D O * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 0))ᴴ =
        sliceB ctx ((ctx.LA 1)ᴴ * M10_of_blocks A B' C D O * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 0) :=
      hHermFrom ctx.LA ctx.LB (ctx.hLB_unit 0).1 (ctx.hLB_unit 0).2 (ctx.hG_mul _ hg _ hD_mem)
    have hHermBwd : ∀ O : QMat, Oᴴ = O →
        (sliceB ctx (ctx.LA 1 * M10_of_blocks A B' C D O * (ctx.LA 0)ᴴ) * (ctx.LB 1 * (ctx.LB 0)ᴴ))ᴴ =
        sliceB ctx (ctx.LA 1 * M10_of_blocks A B' C D O * (ctx.LA 0)ᴴ) * (ctx.LB 1 * (ctx.LB 0)ᴴ) := by
      intro O hOH
      simpa only [Matrix.conjTranspose_conjTranspose] using
        hHermFrom (fun c => (ctx.LA c)ᴴ) (fun c => (ctx.LB c)ᴴ)
          (by simpa using (ctx.hLB_unit 0).2) (by simpa using (ctx.hLB_unit 0).1)
          (ctx.hG_mul _ hg _ hDH_mem) O hOH
    exact m2_stage3_clock_contradiction ctx h hR00 hR01 (M10_of_blocks A B' C D) hHermFwd hHermBwd hStage2

end Section3M2CrossOrderSym

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

/-! ## Section 4: Whole-Cell `C1_REGIME3_GENERIC` Return & Frozen 4-Cell Partition Shrink (4 → 3 Open Cells) -/

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open private unique_edge_data from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

/-- **WHOLE-CELL `C1_REGIME3_GENERIC` UNCONDITIONAL CLOSURE (ZERO UNPAID CALLBACKS):**
Discharges 100% of `EqTiltedCell_C1_REGIME3_GENERIC ctx h` (`1 ≤ h.edgeCount ≤ 16 ∧ ¬ClockP00 ∧
¬ClockP11 ∧ ¬ClockP01`) directly at the exact `hC1` parameter type of frozen
`SixBirdsQGGR.Verdict.eq_tilted_4cell_partition`. -/
theorem eq_tilted_cell1_close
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
      EqTiltedCell_C1_REGIME3_GENERIC ctx h →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters _temporalLetters h hLayout hω hWmem _hTmem hWT _hTD hCirc hOut hC1
  rcases hC1 with ⟨hPos, _hLe16, hNotP00, hNotP11, hNotP01⟩
  have hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hNotP00 ⟨w, hw⟩
  have hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP11 ⟨w, hw⟩
  have hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP01 ⟨w, hw⟩
  have hZeroAll : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
      localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  have hEdgeClock : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    intro i j _ w hw
    have hi01 : i.1 = 0 ∨ i.1 = 1 := qubit_eq_zero_or_one i.1
    have hj01 : j.1 = 0 ∨ j.1 = 1 := qubit_eq_zero_or_one j.1
    rcases hi01 with hi | hi <;> rcases hj01 with hj | hj
    · rw [hi, hj] at hw; exact hR00 w hw
    · rw [hi, hj] at hw; exact hR01 w hw
    · rw [hi, hj] at hw
      have hAdj := congrArg Matrix.conjTranspose hw
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.mul_assoc] at hAdj
      exact hR01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
    · rw [hi, hj] at hw; exact hR11 w hw
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  by_cases hGe3 : 3 ≤ h.edgeCount
  · exact (false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWmem hWT
      (K * ctx.ω.matrix) f hCompare hGe3 hZeroAll hEdgeClock).elim
  · by_cases hTwo : h.edgeCount = 2
    · by_cases hExCross : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 ≠ v.1
      · exact (false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock ctx h wordLetters
          hWmem hWT (K * ctx.ω.matrix) f hCompare hTwo hExCross hZeroAll hEdgeClock).elim
      · push_neg at hExCross
        exact (false_of_eq_tilted_c1_edge2_all_sameOrder ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hCompare hTwo hExCross hR00 hR11 hZeroAll).elim
    · have hOne : h.edgeCount = 1 := by omega
      by_cases hAllSame : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = j.1
      · exact (false_of_eq_tilted_regime1_edge1_sameOrder ctx h wordLetters hWmem hWT
          hOne hAllSame hR00 hR11 hR01).elim
      · have hAllCross : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 ≠ j.1 := by
          push_neg at hAllSame
          obtain ⟨u0, v0, h0, hne0⟩ := hAllSame
          obtain ⟨a, b, _, _, _, hOnly⟩ := unique_edge_data h hOne
          rcases hOnly u0 v0 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne0
            · exact hne0.symm
          · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne0.symm
            · exact hne0
        have hSymAll := eq_tilted_c1_edge1_crossOrder_sym ctx h hOne hAllCross hR00 hR11 hR01
        apply not_gie_of_ppt_return m
        rw [← hOut]
        exact eq_tilted_regime1_edge1_crossOrder_ppt_of_sym ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hCompare hOne hAllCross hR00 hR11 hR01 hSymAll
          _ (m.point.mediator.reindex e).positive

/-- **FROZEN 4-CELL PARTITION SHRUNK FROM 4 TO 3 OPEN CELLS (`C1_REGIME3_GENERIC` PAID!):**
Plugs `eq_tilted_cell1_close` directly into frozen `SixBirdsQGGR.Verdict.eq_tilted_4cell_partition`,
leaving only `{C2_REGIME2, C3_REGIME4, C4_REGIME3_ADV}` open. -/
theorem eq_tilted_3cells_remaining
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
        EqTiltedCell_C2_REGIME2 ctx h →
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
        EqTiltedCell_C3_REGIME4 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4 : ∀ (rest : ℕ) (hrest : 0 < rest),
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
        EqTiltedCell_C4_REGIME3_ADV ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  eq_tilted_4cell_partition kappa m hBase hShadow hBg hEqTilted
    (eq_tilted_cell1_close kappa m hBase hShadow hBg) hC2 hC3 hC4

end SixBirdsQGGR.Verdict
