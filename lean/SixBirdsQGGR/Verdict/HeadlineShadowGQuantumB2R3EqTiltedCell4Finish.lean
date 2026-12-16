import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeRegime4CellPartition

/-!
# Whole-Cell `C4A_REGIME3_ADV_EDGE1` Closure & Frozen 4-Cell Partition Shrink (`EQ_TILTED_EDGE_REGIME_4CELL_V2`)

Strictly additive child module importing compiled `HeadlineShadowGQuantumB2R3EqTiltedCell4Close`
and frozen `HeadlineShadowGQuantumB2R3EqTiltedEdgeRegime4CellPartition` with ZERO edits to any
frozen upstream file and ZERO extra axioms.

- **Section 1:** `C4A` `ZeroOffPhaseA` (via `c4_zeroCrossOff_of_no_two_sameOrder_edges`),
  4-line `SU(2)` Cayley-Hamilton commutant lemma, full-rank `ρ_B = sliceB ctx 1` invertibility,
  and unified `hAnn` evaluators on `Xanti` for `W = D * localLiftA g` and `W = (localLiftA g)ᴴ * D * localLiftA g`.
- **Section 2:** Pure `4×4` unitary `Y_M`-eigenbasis parameterization (`m2_Y_basis_param`) and
  `C4_REGIME3_ADV` M2 Stage 3 classification (`b_im = 0`, `c = 0`, `a_im = 0`, `mx = 0`, and
  all 6 exact `Br2` Clifford SWAP identities).
- **Section 3:** Universal `Br2` single-edge support-locking for every Alice/Bob letter in
  `wordLetters`, closing non-symmetric `edgeCount = 1` cross-order to `False` via
  `cross_order_terminal_contradiction`.
- **Section 4:** Zero-callback whole-cell return `SixBirdsQGGR.Verdict.eq_tilted_cell4a_close`
  and frozen 4-cell partition shrink `SixBirdsQGGR.Verdict.eq_tilted_v2_3cells_remaining` (`4 → 3`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Finish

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private siteSupport siteBlock trace_tensor_slice kron_one_left_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private unique_edge_data cross_order_terminal_contradiction from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private siteGate_comm_qubit_eq_onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open private eq_tilted_subset_comm_gives_strictB2L_proj kronecker_sub from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private sliceB sliceB_add sliceB_sub sliceB_smul sliceB_conjTranspose trace_mul_sliceB
  sliceB_eq_zero_iff sliceB_mem_sliceSubspaceB sliceB_one_herm sliceB_one_trace
  pauliZ_sq pauliZ_trace pauliZ_conjTranspose sharedTemporalOp_one_eq
  qmat_eq_zero_of_trace_conjTranspose_mul_self qmat_nonscalar_herm_involution
  qmat_herm_diag qmat_unitary_diag qmat_conj_diff_not_in_span_Z
  M10_of_blocks m2_rank1_proj_ray m2_rank1_block_factor m2_hAnn_g_DR_Xanti from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open private c4_zeroCrossOff_of_no_two_sameOrder_edges c4_LA1_eq_w_Z_LA0_Z
  c4_commute_two_sliceB_imp_scalar c4_UB_not_scalar c4_UB_det_one qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)
private abbrev rayOuter {B : Type} (w y : Bus B → ℂ) : CMatrix (Bus B) (Bus B) := Matrix.vecMulVec w (star y)
private abbrev busObs {B : Type} [DecidableEq B] (M : CMatrix (Bus B) (Bus B)) : Gate (Bus B) := (1 : Matter) ⊗ₖ M

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: `C4A` `ZeroOffPhaseA`, `SU(2)` Commutant Lemma, `ρ_B` Invertibility & `hAnn` Evaluators -/

section Section1Foundations

/-- On `C4A_REGIME3_ADV_EDGE1` (`h.edgeCount = 1`), `ZeroOffPhaseA` holds unconditionally for EVERY
admitted Alice gate `g ∈ ctx.G` (immediately from `c4_zeroCrossOff_of_no_two_sameOrder_edges`). -/
lemma c4a_zeroOffPhaseA (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx) :
    ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g := by
  have hNoPair : ¬ ∃ (u₁ v₁ u₂ v₂ : Bus B),
      u₁ ≠ v₁ ∧ h.H u₁ v₁ ≠ 0 ∧ u₁.1 = v₁.1 ∧
      u₂ ≠ v₂ ∧ h.H u₂ v₂ ≠ 0 ∧ u₂.1 = v₂.1 ∧ u₁.1 ≠ u₂.1 := by
    rintro ⟨u₁, v₁, u₂, v₂, _, h1, ho1, _, h2, ho2, hne⟩
    obtain ⟨_, a, b, _, _, hOnly⟩ := unique_edge_data h hOne
    rcases hOnly u₁ v₁ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hOnly u₂ v₂ h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne ho1
    · exact hne ho2.symm
    · exact hne rfl
  intro g hg
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  have hCross := c4_zeroCrossOff_of_no_two_sameOrder_edges ctx h hNotP00 hNotP11 hP01 hNoPair g hg hgL hgR
  have hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hNotP00 ⟨w, hw⟩
  have hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP11 ⟨w, hw⟩
  exact eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg
    (fun O i j hij hHij => hCross O i j (fun hEq => hij (congrArg Prod.fst hEq)) hHij)

/-- **4-Line `SU(2)` Cayley-Hamilton Commutant Lemma:**
For any `U ∈ SU(2)` (`Uᴴ * U = 1`, `U.det = 1`) and any `S : QMat`,
`[U, U * S + S * Uᴴ] = 2 • U * [U, S]`; hence `Commute U (U * S + S * Uᴴ) → Commute U S`! -/
private lemma su2_commute_of_commute_add_conj (U S : QMat)
    (hUL : Uᴴ * U = 1) (hDet : U.det = 1)
    (hComm : Commute U (U * S + S * Uᴴ)) :
    Commute U S := by
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hAdj : Uᴴ = Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]] := by
    have hMul : Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]] * U = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
      · have hd : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by simpa [Matrix.det_fin_two] using hDet
        linear_combination hd
      · ring
      · ring
      · have hd : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by simpa [Matrix.det_fin_two] using hDet
        linear_combination hd
    calc Uᴴ = (Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]] * U) * Uᴴ := by rw [hMul, Matrix.one_mul]
      _ = Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]] := by rw [Matrix.mul_assoc, hUR, Matrix.mul_one]
  let t : ℂ := U 0 0 + U 1 1
  have hUadd : U + Uᴴ = t • (1 : QMat) := by
    rw [hAdj]; ext i j; fin_cases i <;> fin_cases j
    · simp [t, Matrix.add_apply, Matrix.smul_apply]
    · simp [t, Matrix.add_apply, Matrix.smul_apply]
    · simp [t, Matrix.add_apply, Matrix.smul_apply]
    · simp [t, Matrix.add_apply, Matrix.smul_apply]; ring
  have hUH_eq : Uᴴ = t • (1 : QMat) - U := eq_sub_of_add_eq' hUadd
  have hUsq : U * U = t • U - 1 := by
    calc U * U = U * (t • (1 : QMat) - Uᴴ) := by rw [hUH_eq, sub_sub_cancel]
      _ = t • U - 1 := by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hUR]
  have hId : (2 : ℂ) • (U * (U * S - S * U)) =
      U * (U * S + S * Uᴴ) - (U * S + S * Uᴴ) * U := by
    have hL : (2 : ℂ) • (U * (U * S - S * U)) =
        (2 * t) • (U * S) - (2 : ℂ) • S - (2 : ℂ) • (U * (S * U)) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc U U S, hUsq, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hR : U * (U * S + S * Uᴴ) - (U * S + S * Uᴴ) * U =
        (2 * t) • (U * S) - (2 : ℂ) • S - (2 : ℂ) • (U * (S * U)) := by
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc U U S, hUsq, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc S Uᴴ U, hUL, Matrix.mul_one,
        hUH_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub,
        Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hL, hR]
  have hZero : (2 : ℂ) • (U * (U * S - S * U)) = 0 := by
    rw [hId, hComm.eq, sub_self]
  have hProd0 : U * (U * S - S * U) = 0 :=
    (smul_eq_zero.mp hZero).resolve_left (by norm_num)
  have hSub0 : U * S - S * U = 0 := by
    calc U * S - S * U = (Uᴴ * U) * (U * S - S * U) := by rw [hUL, Matrix.one_mul]
      _ = Uᴴ * (U * (U * S - S * U)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hProd0, Matrix.mul_zero]
  exact sub_eq_zero.mp hSub0

/-- **`ρ_B = sliceB ctx 1` IS FULL-RANK (INVERTIBLE) ON ANY `EquatorialTiltedMatchingContext`:**
Because `ctx.ω.positive` is PSD and `Im(sliceB)` is 3-dimensional (`sliceB(M) = 0 ↔ M ∈ ℂ • Z`),
no nonzero `2×2` matrix `M` can satisfy `sliceB ctx 1 * M = 0`. -/
private lemma c4_rhoB_left_cancel (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (M : QMat) (hZero : sliceB ctx 1 * M = 0) : M = 0 := by
  let ωs : Matter := ctx.swap.ω.matrix
  have hPSD (x : Path → ℂ) : 0 ≤ star x ⬝ᵥ (ωs *ᵥ x) := by
    have h1 := ctx.swap.ω.positive.2 (Finsupp.equivFunOnFinite.symm x)
    have hEq :
        ((Finsupp.equivFunOnFinite.symm x).sum fun i xi =>
          (Finsupp.equivFunOnFinite.symm x).sum fun j xj => (starRingEnd ℂ) xi * ωs i j * xj) =
        star x ⬝ᵥ (ωs *ᵥ x) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (starRingEnd ℂ) (x i) * ωs i j * x j = star (x i) * (ωs i j * x j)
      simp only [Complex.star_def]; ring
    simpa [ωs, hEq] using h1
  have hHerm : ωsᴴ = ωs := ctx.swap.ω.positive.1.eq
  -- Show every column `v` of `M` satisfies `ρ_B *ᵥ v = 0 → v = 0`!
  have hVec (v : Qubit → ℂ) (hv : (sliceB ctx 1) *ᵥ v = 0) : v = 0 := by
    let w : Qubit → Path → ℂ := fun a p => if p.2 = a then v p.1 else 0
    have hQuad (a : Qubit) : 0 ≤ (star (w a) ⬝ᵥ (ωs *ᵥ w a)).re := (Complex.le_def.mp (hPSD (w a))).1
    have hSumQuad : (∑ a : Qubit, star (w a) ⬝ᵥ (ωs *ᵥ w a)) =
        star v ⬝ᵥ ((sliceB ctx 1) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, sliceB, sliceA_r3,
        Fintype.sum_prod_type]
      have hL (a : Qubit) :
          (∑ b1 : Qubit, ∑ c1 : Qubit, star (w a (b1, c1)) *
            ∑ b2 : Qubit, ∑ c2 : Qubit, ωs (b1, c1) (b2, c2) * w a (b2, c2)) =
          ∑ b1 : Qubit, ∑ b2 : Qubit, star (v b1) * (ωs (b1, a) (b2, a) * v b2) := by
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single a]
          · simp [w]
          · intro c2 _ hc2; simp [w, hc2]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · intro c1 _ hc1; simp [w, hc1]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hL]
      have hR :
          (∑ b1 : Qubit, star (v b1) *
            ∑ b2 : Qubit, (∑ a1 : Qubit, ∑ a2 : Qubit,
              ωs (b1, a1) (b2, a2) * (1 : QMat) a2 a1) * v b2) =
          ∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a : Qubit,
            star (v b1) * (ωs (b1, a) (b2, a) * v b2) := by
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        have hIn : (∑ a1 : Qubit, ∑ a2 : Qubit, ωs (b1, a1) (b2, a2) * (1 : QMat) a2 a1) =
            ∑ a : Qubit, ωs (b1, a) (b2, a) := by
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_eq_single a1]
          · simp
          · intro a2 _ ha2; simp [ha2]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        rw [hIn, Finset.sum_mul, Finset.mul_sum]
      change ∑ a : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit, star (v b1) * (ωs (b1, a) (b2, a) * v b2) =
        ∑ b1 : Qubit, star (v b1) *
          ∑ b2 : Qubit, (∑ a1 : Qubit, ∑ a2 : Qubit, ωs (b1, a1) (b2, a2) * (1 : QMat) a2 a1) * v b2
      rw [hR, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
    rw [hv, dotProduct_zero] at hSumQuad
    have hEach0 (a : Qubit) : star (w a) ⬝ᵥ (ωs *ᵥ w a) = 0 := by
      have hRe0 : (∑ a : Qubit, (star (w a) ⬝ᵥ (ωs *ᵥ w a)).re) = 0 := by
        have := congrArg Complex.re hSumQuad; simpa using this
      have hReA : (star (w a) ⬝ᵥ (ωs *ᵥ w a)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hQuad x).mp hRe0 a (Finset.mem_univ a)
      have hImA : (star (w a) ⬝ᵥ (ωs *ᵥ w a)).im = 0 := (Complex.le_def.mp (hPSD (w a))).2.symm
      exact Complex.ext hReA hImA
    have hOmW (a : Qubit) : ωs *ᵥ w a = 0 := by
      ext p
      by_contra hp
      let u : Path → ℂ := fun q => if q = p then 1 else 0
      let z : ℂ := star u ⬝ᵥ (ωs *ᵥ w a)
      have hzEq : z = (ωs *ᵥ w a) p := by simp [z, u, dotProduct]
      have hzNe : z ≠ 0 := by rwa [hzEq]
      have hConj : star (w a) ⬝ᵥ (ωs *ᵥ u) = star z := by
        have h1 : star (star u ⬝ᵥ (ωs *ᵥ w a)) = star (w a) ⬝ᵥ (ωsᴴ *ᵥ u) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hHerm] at h1; exact h1.symm
      let d : ℝ := (star u ⬝ᵥ (ωs *ᵥ u)).re
      let r : ℝ := -(1 : ℝ) / (d + 1)
      have hdNN : 0 ≤ d := (Complex.le_def.mp (hPSD u)).1
      let t : ℂ := (r : ℂ) * z
      let x : Path → ℂ := fun q => w a q + t * u q
      have hXpos : 0 ≤ (star x ⬝ᵥ (ωs *ᵥ x)).re := (Complex.le_def.mp (hPSD x)).1
      have hExp : star x ⬝ᵥ (ωs *ᵥ x) =
          star t * z + t * star z + (star t * t) * (star u ⬝ᵥ (ωs *ᵥ u)) := by
        have h1 : ωs *ᵥ x = ωs *ᵥ w a + t • (ωs *ᵥ u) := by
          ext q; simp only [x, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have h2 : star x ⬝ᵥ (ωs *ᵥ w a + t • (ωs *ᵥ u)) =
            star (w a) ⬝ᵥ (ωs *ᵥ w a) + t * (star (w a) ⬝ᵥ (ωs *ᵥ u)) +
            star t * (star u ⬝ᵥ (ωs *ᵥ w a)) +
            (star t * t) * (star u ⬝ᵥ (ωs *ᵥ u)) := by
          simp only [x, dotProduct, Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
            star_add, star_mul', add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          have hSwap : (∑ k : Path, star (w a k) * (t * (ωs *ᵥ u) k)) =
              ∑ k : Path, t * (star (w a k) * (ωs *ᵥ u) k) :=
            Finset.sum_congr rfl fun k _ => by ring
          have hSwap2 : (∑ k : Path, star t * star (u k) * (t * (ωs *ᵥ u) k)) =
              ∑ k : Path, star t * t * (star (u k) * (ωs *ᵥ u) k) :=
            Finset.sum_congr rfl fun k _ => by ring
          have hSwap3 : (∑ k : Path, star t * star (u k) * (ωs *ᵥ w a) k) =
              ∑ k : Path, star t * (star (u k) * (ωs *ᵥ w a) k) :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [hSwap, hSwap2, hSwap3]; ring
        rw [h2, hEach0 a, zero_add, hConj]; ring
      have hReVal : (star x ⬝ᵥ (ωs *ᵥ x)).re =
          2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d := by
        rw [hExp]
        have hUim : (star u ⬝ᵥ (ωs *ᵥ u)).im = 0 := (Complex.le_def.mp (hPSD u)).2.symm
        have htz : star t * z = (r : ℂ) * (Complex.normSq z : ℂ) := by
          simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self]
        have htz2 : t * star z = (r : ℂ) * (Complex.normSq z : ℂ) := by
          simp only [t, mul_assoc, Complex.star_def, Complex.mul_conj]
        have htt : star t * t = ((r ^ 2 * Complex.normSq z : ℝ) : ℂ) := by
          simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
          have : (r : ℂ) * (starRingEnd ℂ) z * ((r : ℂ) * z) =
              ((r : ℂ) * (r : ℂ)) * ((starRingEnd ℂ) z * z) := by ring
          rw [this, ← Complex.normSq_eq_conj_mul_self]; push_cast; ring
        rw [htz, htz2, htt]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          hUim, mul_zero, sub_zero]
        change r * Complex.normSq z + r * Complex.normSq z + r ^ 2 * Complex.normSq z * d = _
        ring
      rw [hReVal] at hXpos
      have hNz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hzNe
      have hD1 : 0 < d + 1 := by linarith
      have hNeg : 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d < 0 := by
        have hF : 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d =
            -(Complex.normSq z) * (d + 2) / (d + 1) ^ 2 := by
          dsimp only [r]; field_simp [ne_of_gt hD1]; ring
        rw [hF]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hSliceV (O : QMat) : sliceB ctx O *ᵥ v = 0 := by
      ext b1
      simp only [Matrix.mulVec, dotProduct, sliceB, sliceA_r3, Pi.zero_apply]
      have hRew :
          (∑ b2 : Qubit, (∑ a1 : Qubit, ∑ a2 : Qubit, ωs (b1, a1) (b2, a2) * O a2 a1) * v b2) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, O a2 a1 * (ωs *ᵥ w a2) (b1, a1) := by
        have hIn (a1 a2 : Qubit) :
            (ωs *ᵥ w a2) (b1, a1) = ∑ b2 : Qubit, ωs (b1, a1) (b2, a2) * v b2 := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single a2]
          · simp [w]
          · intro c2 _ hc2; simp [w, hc2]
          · intro ha; exact (ha (Finset.mem_univ a2)).elim
        simp_rw [hIn, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
      change (∑ b2 : Qubit, (∑ a1 : Qubit, ∑ a2 : Qubit, ωs (b1, a1) (b2, a2) * O a2 a1) * v b2) = 0
      rw [hRew]
      exact Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by rw [hOmW a2]; simp
    obtain ⟨O01, hO01⟩ : ∃ O : QMat, sliceB ctx O = Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
      have hMem : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := by
        rw [h.sliceB]; simp
      exact hMem
    obtain ⟨O10, hO10⟩ : ∃ O : QMat, sliceB ctx O = Matrix.single (1 : Qubit) 0 (1 : ℂ) := by
      have hMem : Matrix.single (1 : Qubit) 0 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := by
        rw [h.sliceB]; simp
      exact hMem
    have hv1 : v 1 = 0 := by
      have h0 := congrFun (hSliceV O01) 0
      rw [hO01] at h0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv0 : v 0 = 0 := by
      have h1 := congrFun (hSliceV O10) 1
      rw [hO10] at h1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext q; fin_cases q
    · exact hv0
    · exact hv1
  ext i j
  have hCol : (sliceB ctx 1) *ᵥ (fun k => M k j) = 0 := by
    ext r; have h := congrFun (congrFun hZero r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
  exact congrFun (hVec (fun k => M k j) hCol) i

/-- **Unified `hAnn` Evaluator on `Xanti` for `W = D * localLiftA g` when `g` preserves `S = {u, v}`:**
In the `φ`-gauge (`h.H u v = rH * φ`), `W = D * localLiftA g ∈ ctx.G` forces:
`sliceB(G01ᴴ A0 G00 - G00ᴴ A0 G01) + UB * sliceB(G11ᴴ A1 G10 - G10ᴴ A1 G11) * UBᴴ = 0`,
where `A0 = (LA 0)ᴴ OA LA 0`, `A1 = (LA 1)ᴴ OA LA 1`, and `UB = (LB 0)ᴴ * LB 1`. -/
private lemma c4_hAnn_D_mul_g_Xanti (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (hBlockZero : ∀ (a1 a2 : Qubit) (m1 m2 : Bus B),
      ((m1 ∈ ({u, v} : Finset (Bus B)) ∧ m2 ∉ ({u, v} : Finset (Bus B))) ∨
       (m1 ∉ ({u, v} : Finset (Bus B)) ∧ m2 ∈ ({u, v} : Finset (Bus B)))) →
      g (a1, m1) (a2, m2) = 0)
    (OA : QMat) :
    let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
    let G00 : QMat := siteBlock g u u
    let G01 : QMat := star φ • siteBlock g u v
    let G10 : QMat := φ • siteBlock g v u
    let G11 : QMat := siteBlock g v v
    let A0 : QMat := (ctx.LA 0)ᴴ * OA * ctx.LA 0
    let A1 : QMat := (ctx.LA 1)ᴴ * OA * ctx.LA 1
    let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
    sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) +
      UB * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * UBᴴ = 0 := by
  intro φ G00 G01 G10 G11 A0 A1 UB
  let S : Finset (Bus B) := {u, v}
  have huv_ne : u ≠ v := fun hEq => by
    have : (0 : Qubit) = 1 := by rw [← hu0, hEq, hv1]
    exact absurd this (by decide)
  let rH : ℝ := ‖h.H u v‖
  have hrHPos : 0 < rH := norm_pos_iff.mpr huv
  have hrHNe : (rH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrHPos)
  have hHuv_eq : h.H u v = (rH : ℂ) * φ := by dsimp only [φ, rH]; field_simp [hrHNe]
  have hHvu_eq : h.H v u = (rH : ℂ) * star φ := by
    have hH : h.H v u = star (h.H u v) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian v) u).symm
    rw [hH, hHuv_eq, star_mul', Complex.star_def, Complex.conj_ofReal]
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
        Matrix.trace_mul_single, op_smul_eq_smul, smul_eq_mul]; ring
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := D * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ ctx.hD_mem _ hg
  have hAnn0 : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 := (ctx.hAnn W hWmem Xanti hXKer).1
  -- Evaluate `((OA ⊗ₖ OB) * partialTraceRight (W * (ω ⊗ₖ single x y 1) * Wᴴ)).trace` for `x, y ∈ S`!
  have hSumS (f : Bus B → ℂ) (hf : ∀ m ∉ S, f m = 0) : ∑ m : Bus B, f m = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro m _ hm; exact hf m hm
  have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
      localLiftA g ((q1, r1), m1) ((q2, r2), m2) = if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
    by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
  have hEvalSingle (x y : Bus B) (hx : x ∈ S) (hy : y ∈ S) (OB : QMat) :
      ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ)).trace =
      ((ctx.LB 0 * sliceB ctx ((siteBlock g u y)ᴴ * A0 * siteBlock g u x) * (ctx.LB 0)ᴴ +
        ctx.LB 1 * sliceB ctx ((siteBlock g v y)ᴴ * A1 * siteBlock g v x) * (ctx.LB 1)ᴴ) * OB).trace := by
    rw [trace_mul_partialTraceRight]
    have hCyc : (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ)).trace =
        ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))).trace := by
      calc _ = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y 1)))).trace := by
            rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hCyc]
    -- Compute `Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ 1) * D` at `((q1, r1), k1), ((q2, r2), k2)`:
    have hDConj (q1 r1 q2 r2 : Qubit) (k1 k2 : Bus B) :
        (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) ((q1, r1), k1) ((q2, r2), k2) =
        if k1 = k2 then
          ((ctx.LA k1.1)ᴴ * OA * ctx.LA k1.1) q1 q2 * ((ctx.LB k1.1)ᴴ * OB * ctx.LB k1.1) r1 r2
        else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k2]
      · have hMid (p : Path) :
            (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((q1, r1), k1) (p, k2) =
            if k1 = k2 then ((ctx.LA k1.1 ⊗ₖ ctx.LB k1.1)ᴴ * (OA ⊗ₖ OB)) (q1, r1) p else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
          · by_cases hk : k1 = k2
            · subst hk
              simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry, Matrix.kroneckerMap_apply,
                Matrix.mul_apply]
            · simp only [hk, ↓reduceIte]
              exact Finset.sum_eq_zero fun s _ => by simp [Matrix.kroneckerMap_apply, hk]
          · intro m _ hm; exact Finset.sum_eq_zero fun s _ => by
              simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry, hm]
          · intro hm; exact (hm (Finset.mem_univ k1)).elim
        simp_rw [hMid]
        simp only [D, sharedTemporalOp_entry, ↓reduceIte]
        by_cases hk : k1 = k2
        · subst hk; simp only [↓reduceIte]
          change (((ctx.LA k1.1 ⊗ₖ ctx.LB k1.1)ᴴ * (OA ⊗ₖ OB)) * (ctx.LA k1.1 ⊗ₖ ctx.LB k1.1)) (q1, r1) (q2, r2) = _
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp [Matrix.kroneckerMap_apply]
        · simp [hk]
      · intro m _ hm; exact Finset.sum_eq_zero fun p _ => by simp [D, sharedTemporalOp_entry, hm]
      · intro hm; exact (hm (Finset.mem_univ k2)).elim
    -- Now compute `(Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ 1) * W) ((a1, b1), y) ((a2, b2), x)`:
    have hWEntry (a1 b1 a2 b2 : Qubit) :
        (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) ((a1, b1), y) ((a2, b2), x) =
        ((siteBlock g u y)ᴴ * A0 * siteBlock g u x) a1 a2 * ((ctx.LB 0)ᴴ * OB * ctx.LB 0) b1 b2 +
        ((siteBlock g v y)ᴴ * A1 * siteBlock g v x) a1 a2 * ((ctx.LB 1)ᴴ * OB * ctx.LB 1) b1 b2 := by
      have hAssoc : Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W =
          (localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftA g := by
        dsimp only [W]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      have hR :
          (∑ q : Qubit, ∑ r : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
              ((a1, b1), y) ((q, r), m) * (if r = b2 then g (q, m) (a2, x) else 0)) =
          ∑ m : Bus B, ∑ q : Qubit,
            ((localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
              ((a1, b1), y) ((q, b2), m) * g (q, m) (a2, x) := by
        rw [Finset.sum_comm]
        have h1 : ∀ q : Qubit,
            (∑ r : Qubit, ∑ m : Bus B,
              ((localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
                ((a1, b1), y) ((q, r), m) * (if r = b2 then g (q, m) (a2, x) else 0)) =
            ∑ m : Bus B,
              ((localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
                ((a1, b1), y) ((q, b2), m) * g (q, m) (a2, x) := fun q => by
          rw [Finset.sum_eq_single b2]
          · simp
          · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by simp [hr]
          · intro hb; exact (hb (Finset.mem_univ b2)).elim
        rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]
      rw [hR]
      have hL (m : Bus B) (q : Qubit) :
          ((localLiftA g)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
            ((a1, b1), y) ((q, b2), m) =
          (∑ p : Qubit, star (g (p, m) (a1, y)) * ((ctx.LA m.1)ᴴ * OA * ctx.LA m.1) p q) *
            ((ctx.LB m.1)ᴴ * OB * ctx.LB m.1) b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA, hDConj]
        rw [Finset.sum_comm, Finset.sum_eq_single b1]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; ring
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        · intro r _ hr; exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by simp [hr]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      simp_rw [hL]
      rw [hSumS _ (fun m hm => Finset.sum_eq_zero fun q _ => by
        rw [hBlockZero q a2 m x (Or.inr ⟨hm, hx⟩), mul_zero])]
      have hTerm (k : Bus B) :
          (∑ q : Qubit, (∑ p : Qubit, star (g (p, k) (a1, y)) * ((ctx.LA k.1)ᴴ * OA * ctx.LA k.1) p q) *
            ((ctx.LB k.1)ᴴ * OB * ctx.LB k.1) b1 b2 * g (q, k) (a2, x)) =
          ((siteBlock g k y)ᴴ * ((ctx.LA k.1)ᴴ * OA * ctx.LA k.1) * siteBlock g k x) a1 a2 *
            ((ctx.LB k.1)ᴴ * OB * ctx.LB k.1) b1 b2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      rw [hTerm u, hTerm v, hu0, hv1]
    -- Collapse the trace over `Whole (Bus B)` to `Path`!
    have hBus :
        ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))).trace =
        ((((siteBlock g u y)ᴴ * A0 * siteBlock g u x) ⊗ₖ ((ctx.LB 0)ᴴ * OB * ctx.LB 0) +
          ((siteBlock g v y)ᴴ * A1 * siteBlock g v x) ⊗ₖ ((ctx.LB 1)ᴴ * OB * ctx.LB 1)) *
          ctx.ω.matrix).trace := by
      conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
      have hB :
          (∑ p : Path, ∑ m : Bus B,
            ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
              (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))) (p, m) (p, m)) =
          ∑ p : Path, ∑ q : Path,
            (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) (p, y) (q, x) *
              ctx.ω.matrix q p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply]
          · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
          · intro hn; exact (hn (Finset.mem_univ x)).elim
        · intro m _ hm; rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ y)).elim
      rw [hB]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.add_apply, Matrix.kroneckerMap_apply, hWEntry]
    rw [hBus, Matrix.add_mul, Matrix.trace_add]
    have hTrTerm (MA LB : QMat) :
        ((MA ⊗ₖ (LBᴴ * OB * LB)) * ctx.ω.matrix).trace = ((LB * sliceB ctx MA * LBᴴ) * OB).trace := by
      rw [Matrix.trace_mul_comm, trace_tensor_slice, ← trace_mul_sliceB]
      calc ((LBᴴ * OB * LB) * sliceB ctx MA).trace
          = ((LB * sliceB ctx MA) * (LBᴴ * OB)).trace := by
            rw [Matrix.mul_assoc (LBᴴ * OB), Matrix.trace_mul_comm]
        _ = ((LB * sliceB ctx MA * LBᴴ) * OB).trace := by simp only [Matrix.mul_assoc]
    rw [hTrTerm _ (ctx.LB 0), hTrTerm _ (ctx.LB 1), Matrix.add_mul, Matrix.trace_add]
  -- Combine `hAnn0` with `hEvalSingle u v` and `hEvalSingle v u` for arbitrary `OB`!
  have hDiffTr (OB : QMat) :
      ((ctx.LB 0 * sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) * (ctx.LB 0)ᴴ +
        ctx.LB 1 * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * (ctx.LB 1)ᴴ) * OB).trace = 0 := by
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
      Matrix.trace_smul, hEvalSingle u v (by simp [S]) (by simp [S]) OB,
      hEvalSingle v u (by simp [S]) (by simp [S]) OB, hHuv_eq, hHvu_eq] at h0
    have hGauge0 : φ • ((siteBlock g u v)ᴴ * A0 * siteBlock g u u) -
        star φ • ((siteBlock g u u)ᴴ * A0 * siteBlock g u v) = G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01 := by
      simp only [G00, G01, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul]
    have hGauge1 : φ • ((siteBlock g v v)ᴴ * A1 * siteBlock g v u) -
        star φ • ((siteBlock g v u)ᴴ * A1 * siteBlock g v v) = G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11 := by
      simp only [G10, G11, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    have hPull :
        (rH : ℂ) * ((ctx.LB 0 * sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) * (ctx.LB 0)ᴴ +
          ctx.LB 1 * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * (ctx.LB 1)ᴴ) * OB).trace = 0 := by
      rw [← hGauge0, ← hGauge1]
      simp only [sliceB_sub, sliceB_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul] at h0 ⊢
      linear_combination h0
    exact (mul_eq_zero.mp hPull).resolve_left hrHNe
  have hZeroMat :
      ctx.LB 0 * sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) * (ctx.LB 0)ᴴ +
      ctx.LB 1 * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * (ctx.LB 1)ᴴ = 0 := by
    ext i j; simpa [Matrix.trace_mul_single] using hDiffTr (Matrix.single j i (1 : ℂ))
  have hConj := congrArg (fun M => (ctx.LB 0)ᴴ * M * ctx.LB 0) hZeroMat
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at hConj
  have hT0 : (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) * (ctx.LB 0)ᴴ) * ctx.LB 0 =
      sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) := by
    calc _ = ((ctx.LB 0)ᴴ * ctx.LB 0) * sliceB ctx (G01ᴴ * A0 * G00 - G00ᴴ * A0 * G01) * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
  have hT1 : (ctx.LB 0)ᴴ * (ctx.LB 1 * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * (ctx.LB 1)ᴴ) * ctx.LB 0 =
      UB * sliceB ctx (G11ᴴ * A1 * G10 - G10ᴴ * A1 * G11) * UBᴴ := by
    dsimp only [UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [hT0, hT1] at hConj; exact hConj

/-- **Unified `hAnn` Evaluator on `Xanti` for `W = (localLiftA g)ᴴ * D * localLiftA g` when `g` preserves `S = {u, v}`:**
In the `φ`-gauge, `W ∈ ctx.G` forces:
`sliceB M00 + UB * sliceB M11 * UBᴴ + UB * sliceB M01 + sliceB M10 * UBᴴ = 0`! -/
private lemma c4_hAnn_gH_mul_D_mul_g_Xanti (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (hBlockZero : ∀ (a1 a2 : Qubit) (m1 m2 : Bus B),
      ((m1 ∈ ({u, v} : Finset (Bus B)) ∧ m2 ∉ ({u, v} : Finset (Bus B))) ∨
       (m1 ∉ ({u, v} : Finset (Bus B)) ∧ m2 ∈ ({u, v} : Finset (Bus B)))) →
      g (a1, m1) (a2, m2) = 0)
    (OA : QMat) :
    let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
    let G00 : QMat := siteBlock g u u
    let G01 : QMat := star φ • siteBlock g u v
    let G10 : QMat := φ • siteBlock g v u
    let G11 : QMat := siteBlock g v v
    let N00 : QMat := G00 * OA * G00ᴴ + G01 * OA * G01ᴴ
    let N01 : QMat := G00 * OA * G10ᴴ + G01 * OA * G11ᴴ
    let N10 : QMat := G10 * OA * G00ᴴ + G11 * OA * G01ᴴ
    let N11 : QMat := G10 * OA * G10ᴴ + G11 * OA * G11ᴴ
    let P00 : QMat := (ctx.LA 0)ᴴ * N00 * ctx.LA 0
    let P01 : QMat := (ctx.LA 0)ᴴ * N01 * ctx.LA 1
    let P10 : QMat := (ctx.LA 1)ᴴ * N10 * ctx.LA 0
    let P11 : QMat := (ctx.LA 1)ᴴ * N11 * ctx.LA 1
    let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
    sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) +
      UB * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * UBᴴ +
      UB * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) +
      sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * UBᴴ = 0 := by
  intro φ G00 G01 G10 G11 N00 N01 N10 N11 P00 P01 P10 P11 UB
  let S : Finset (Bus B) := {u, v}
  have huv_ne : u ≠ v := fun hEq => by
    have : (0 : Qubit) = 1 := by rw [← hu0, hEq, hv1]
    exact absurd this (by decide)
  let rH : ℝ := ‖h.H u v‖
  have hrHPos : 0 < rH := norm_pos_iff.mpr huv
  have hrHNe : (rH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrHPos)
  have hφUnit : star φ * φ = 1 := by
    have hNorm : (starRingEnd ℂ) (h.H u v) * h.H u v = (rH : ℂ) ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast Complex.normSq_eq_norm_sq (h.H u v)
    simp only [φ, Complex.star_def, map_div₀, Complex.conj_ofReal]
    calc (starRingEnd ℂ) (h.H u v) / (rH : ℂ) * (h.H u v / (rH : ℂ))
        = ((starRingEnd ℂ) (h.H u v) * h.H u v) / (rH : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hNorm, div_self (pow_ne_zero 2 hrHNe)]
  have hHuv_eq : h.H u v = (rH : ℂ) * φ := by dsimp only [φ, rH]; field_simp [hrHNe]
  have hHvu_eq : h.H v u = (rH : ℂ) * star φ := by
    have hH : h.H v u = star (h.H u v) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian v) u).symm
    rw [hH, hHuv_eq, star_mul', Complex.star_def, Complex.conj_ofReal]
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
        Matrix.trace_mul_single, op_smul_eq_smul, smul_eq_mul]; ring
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := (localLiftA g)ᴴ * D * localLiftA g
  have hWmem : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem) _ hg
  have hAnn0 : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 := (ctx.hAnn W hWmem Xanti hXKer).1
  have hSumS (f : Bus B → ℂ) (hf : ∀ m ∉ S, f m = 0) : ∑ m : Bus B, f m = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro m _ hm; exact hf m hm
  have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
      localLiftA g ((q1, r1), m1) ((q2, r2), m2) = if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
    by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
  -- Blocks of `g * (OA ⊗ₖ 1) * gᴴ` on `S`:
  let Qmat (k1 k2 : Bus B) : QMat := siteBlock (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) k1 k2
  have hQ00 : Qmat u u = N00 := by
    ext p q
    change (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (p, u) (q, u) = N00 p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (a : Qubit) (m : Bus B) :
        (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, u) (a, m) =
        ∑ r : Qubit, g (p, u) (r, m) * OA r a := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hIn]
    have hS (a : Qubit) : (∑ m : Bus B, (∑ r : Qubit, g (p, u) (r, m) * OA r a) * gᴴ (a, m) (q, u)) =
        (∑ r : Qubit, g (p, u) (r, u) * OA r a) * gᴴ (a, u) (q, u) +
        (∑ r : Qubit, g (p, u) (r, v) * OA r a) * gᴴ (a, v) (q, u) :=
      hSumS _ fun m hm => by
        rw [Finset.sum_eq_zero fun r _ => by rw [hBlockZero p r u m (Or.inl ⟨by simp, hm⟩), zero_mul], zero_mul]
    simp_rw [hS]
    simp only [N00, G00, G01, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star]
    linear_combination -((g (p, u) (0, v) * OA 0 0 + g (p, u) (1, v) * OA 1 0) * star (g (q, u) (0, v)) +
      (g (p, u) (0, v) * OA 0 1 + g (p, u) (1, v) * OA 1 1) * star (g (q, u) (1, v))) * hφUnit
  have hQ11 : Qmat v v = N11 := by
    ext p q
    change (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (p, v) (q, v) = N11 p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (a : Qubit) (m : Bus B) :
        (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, v) (a, m) =
        ∑ r : Qubit, g (p, v) (r, m) * OA r a := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hIn]
    have hS (a : Qubit) : (∑ m : Bus B, (∑ r : Qubit, g (p, v) (r, m) * OA r a) * gᴴ (a, m) (q, v)) =
        (∑ r : Qubit, g (p, v) (r, u) * OA r a) * gᴴ (a, u) (q, v) +
        (∑ r : Qubit, g (p, v) (r, v) * OA r a) * gᴴ (a, v) (q, v) :=
      hSumS _ fun m hm => by
        rw [Finset.sum_eq_zero fun r _ => by rw [hBlockZero p r v m (Or.inl ⟨by simp, hm⟩), zero_mul], zero_mul]
    simp_rw [hS]
    simp only [N11, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul']
    linear_combination -((g (p, v) (0, u) * OA 0 0 + g (p, v) (1, u) * OA 1 0) * star (g (q, v) (0, u)) +
      (g (p, v) (0, u) * OA 0 1 + g (p, v) (1, u) * OA 1 1) * star (g (q, v) (1, u))) * hφUnit
  have hQ01 : Qmat u v = φ • N01 := by
    ext p q
    change (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (p, u) (q, v) = (φ • N01) p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (a : Qubit) (m : Bus B) :
        (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, u) (a, m) =
        ∑ r : Qubit, g (p, u) (r, m) * OA r a := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hIn]
    have hS (a : Qubit) : (∑ m : Bus B, (∑ r : Qubit, g (p, u) (r, m) * OA r a) * gᴴ (a, m) (q, v)) =
        (∑ r : Qubit, g (p, u) (r, u) * OA r a) * gᴴ (a, u) (q, v) +
        (∑ r : Qubit, g (p, u) (r, v) * OA r a) * gᴴ (a, v) (q, v) :=
      hSumS _ fun m hm => by
        rw [Finset.sum_eq_zero fun r _ => by rw [hBlockZero p r u m (Or.inl ⟨by simp, hm⟩), zero_mul], zero_mul]
    simp_rw [hS]
    simp only [N01, G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul']
    linear_combination -((g (p, u) (0, u) * OA 0 0 + g (p, u) (1, u) * OA 1 0) * star (g (q, v) (0, u)) +
      (g (p, u) (0, u) * OA 0 1 + g (p, u) (1, u) * OA 1 1) * star (g (q, v) (1, u)) +
      (g (p, u) (0, v) * OA 0 0 + g (p, u) (1, v) * OA 1 0) * star (g (q, v) (0, v)) +
      (g (p, u) (0, v) * OA 0 1 + g (p, u) (1, v) * OA 1 1) * star (g (q, v) (1, v))) * hφUnit
  have hQ10 : Qmat v u = star φ • N10 := by
    ext p q
    change (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (p, v) (q, u) = (star φ • N10) p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (a : Qubit) (m : Bus B) :
        (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, v) (a, m) =
        ∑ r : Qubit, g (p, v) (r, m) * OA r a := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hIn]
    have hS (a : Qubit) : (∑ m : Bus B, (∑ r : Qubit, g (p, v) (r, m) * OA r a) * gᴴ (a, m) (q, u)) =
        (∑ r : Qubit, g (p, v) (r, u) * OA r a) * gᴴ (a, u) (q, u) +
        (∑ r : Qubit, g (p, v) (r, v) * OA r a) * gᴴ (a, v) (q, u) :=
      hSumS _ fun m hm => by
        rw [Finset.sum_eq_zero fun r _ => by rw [hBlockZero p r v m (Or.inl ⟨by simp, hm⟩), zero_mul], zero_mul]
    simp_rw [hS]
    simp only [N10, G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star]
    linear_combination -((g (p, v) (0, u) * OA 0 0 + g (p, v) (1, u) * OA 1 0) * star (g (q, u) (0, u)) +
      (g (p, v) (0, u) * OA 0 1 + g (p, v) (1, u) * OA 1 1) * star (g (q, u) (1, u)) +
      (g (p, v) (0, v) * OA 0 0 + g (p, v) (1, v) * OA 1 0) * star (g (q, u) (0, v)) +
      (g (p, v) (0, v) * OA 0 1 + g (p, v) (1, v) * OA 1 1) * star (g (q, u) (1, v))) * hφUnit
  -- Compute `(localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ 1) * (localLiftA g)ᴴ)` entry:
  have hGConj (OB : QMat) (q1 r1 q2 r2 : Qubit) (k1 k2 : Bus B) :
      (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
        ((q1, r1), k1) ((q2, r2), k2) = Qmat k1 k2 q1 q2 * OB r1 r2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply, hLA]
    have hR :
        (∑ p : Qubit, ∑ r : Qubit, ∑ m : Bus B,
          (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((q1, r1), k1) ((p, r), m) *
            star (if r2 = r then g (q2, k2) (p, m) else 0)) =
        ∑ p : Qubit, ∑ m : Bus B,
          (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((q1, r1), k1) ((p, r2), m) *
            star (g (q2, k2) (p, m)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single r2]
      · simp
      · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hr]
      · intro hr; exact (hr (Finset.mem_univ r2)).elim
    rw [hR]
    have hL (p : Qubit) (m : Bus B) :
        (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((q1, r1), k1) ((p, r2), m) =
        (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (p, m) * OB r1 r2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      rw [Finset.sum_comm, Finset.sum_eq_single r1]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => by
          simp only [Matrix.kroneckerMap_apply, ↓reduceIte]; ring
      · intro r _ hr; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun n _ => by simp [Ne.symm hr]
      · intro hr; exact (hr (Finset.mem_univ r1)).elim
    simp_rw [hL]
    change _ = (g * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (q1, k1) (q2, k2) * OB r1 r2
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by simp [Matrix.conjTranspose_apply]; ring
  -- Evaluate `((OA ⊗ₖ OB) * partialTraceRight (W * (ω ⊗ₖ single x y 1) * Wᴴ)).trace` for `x, y ∈ S`!
  have hEvalSingle (x y : Bus B) (hx : x ∈ S) (hy : y ∈ S) (OB : QMat) :
      ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ)).trace =
      ((ctx.LB 0 * sliceB ctx ((siteBlock g u y)ᴴ * P00 * siteBlock g u x) * (ctx.LB 0)ᴴ +
        ctx.LB 1 * sliceB ctx ((siteBlock g v y)ᴴ * P11 * siteBlock g v x) * (ctx.LB 1)ᴴ +
        φ • (ctx.LB 1 * sliceB ctx ((siteBlock g u y)ᴴ * P01 * siteBlock g v x) * (ctx.LB 0)ᴴ) +
        star φ • (ctx.LB 0 * sliceB ctx ((siteBlock g v y)ᴴ * P10 * siteBlock g u x) * (ctx.LB 1)ᴴ)) * OB).trace := by
    rw [trace_mul_partialTraceRight]
    have hCyc : (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ)) * Wᴴ)).trace =
        ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))).trace := by
      calc _ = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ctx.ω.matrix ⊗ₖ Matrix.single x y 1)))).trace := by
            rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hCyc]
    let Mmid : Gate (Bus B) := Dᴴ * (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ) * D
    have hMmid (q1 r1 q2 r2 : Qubit) (k1 k2 : Bus B) :
        Mmid ((q1, r1), k1) ((q2, r2), k2) =
        ((ctx.LA k1.1)ᴴ * Qmat k1 k2 * ctx.LA k2.1) q1 q2 * ((ctx.LB k1.1)ᴴ * OB * ctx.LB k2.1) r1 r2 := by
      dsimp only [Mmid]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k2]
      · have hL (p : Path) :
            (Dᴴ * (localLiftA g * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ))
              ((q1, r1), k1) (p, k2) =
            ((ctx.LA k1.1 ⊗ₖ ctx.LB k1.1)ᴴ * (Qmat k1 k2 ⊗ₖ OB)) (q1, r1) p := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
          · simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry, hGConj OB, Matrix.mul_apply,
              Matrix.kroneckerMap_apply]
          · intro m _ hm; exact Finset.sum_eq_zero fun s _ => by
              simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry, hm]
          · intro hm; exact (hm (Finset.mem_univ k1)).elim
        simp_rw [hL]
        simp only [D, sharedTemporalOp_entry, ↓reduceIte]
        change (((ctx.LA k1.1 ⊗ₖ ctx.LB k1.1)ᴴ * (Qmat k1 k2 ⊗ₖ OB)) * (ctx.LA k2.1 ⊗ₖ ctx.LB k2.1)) (q1, r1) (q2, r2) = _
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp [Matrix.kroneckerMap_apply]
      · intro m _ hm; exact Finset.sum_eq_zero fun p _ => by simp [D, sharedTemporalOp_entry, hm]
      · intro hm; exact (hm (Finset.mem_univ k2)).elim
    have hWEntry (a1 b1 a2 b2 : Qubit) :
        (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) ((a1, b1), y) ((a2, b2), x) =
        ((siteBlock g u y)ᴴ * P00 * siteBlock g u x) a1 a2 * ((ctx.LB 0)ᴴ * OB * ctx.LB 0) b1 b2 +
        ((siteBlock g v y)ᴴ * P11 * siteBlock g v x) a1 a2 * ((ctx.LB 1)ᴴ * OB * ctx.LB 1) b1 b2 +
        φ * (((siteBlock g u y)ᴴ * P01 * siteBlock g v x) a1 a2 * ((ctx.LB 0)ᴴ * OB * ctx.LB 1) b1 b2) +
        star φ * (((siteBlock g v y)ᴴ * P10 * siteBlock g u x) a1 a2 * ((ctx.LB 1)ᴴ * OB * ctx.LB 0) b1 b2) := by
      have hAssoc : Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W =
          (localLiftA g)ᴴ * Mmid * localLiftA g := by
        dsimp only [W, Mmid]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      have hR :
          (∑ q : Qubit, ∑ r : Qubit, ∑ m2 : Bus B,
            ((localLiftA g)ᴴ * Mmid) ((a1, b1), y) ((q, r), m2) *
              (if r = b2 then g (q, m2) (a2, x) else 0)) =
          ∑ m2 : Bus B, ∑ q : Qubit,
            ((localLiftA g)ᴴ * Mmid) ((a1, b1), y) ((q, b2), m2) * g (q, m2) (a2, x) := by
        have h1 : ∀ q : Qubit,
            (∑ r : Qubit, ∑ m2 : Bus B,
              ((localLiftA g)ᴴ * Mmid) ((a1, b1), y) ((q, r), m2) *
                (if r = b2 then g (q, m2) (a2, x) else 0)) =
            ∑ m2 : Bus B,
              ((localLiftA g)ᴴ * Mmid) ((a1, b1), y) ((q, b2), m2) * g (q, m2) (a2, x) := fun q => by
          rw [Finset.sum_eq_single b2]
          · simp
          · intro r _ hr; exact Finset.sum_eq_zero fun m2 _ => by simp [hr]
          · intro hb; exact (hb (Finset.mem_univ b2)).elim
        simp_rw [h1]; rw [Finset.sum_comm]
      rw [hR]
      have hL (m2 : Bus B) (q : Qubit) :
          ((localLiftA g)ᴴ * Mmid) ((a1, b1), y) ((q, b2), m2) =
          ∑ m1 : Bus B, (∑ p : Qubit, star (g (p, m1) (a1, y)) *
            ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) p q) *
            ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA, hMmid]
        rw [Finset.sum_comm, Finset.sum_eq_single b1]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by simp only [↓reduceIte]; ring
        · intro r _ hr; exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m1 _ => by simp [hr]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      simp_rw [hL]
      have hTerm (m1 m2 : Bus B) :
          (∑ q : Qubit, (∑ p : Qubit, star (g (p, m1) (a1, y)) *
            ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) p q) *
            ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 * g (q, m2) (a2, x)) =
          ((siteBlock g m1 y)ᴴ * ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) * siteBlock g m2 x) a1 a2 *
            ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      have hPull (m2 : Bus B) :
          (∑ q : Qubit, (∑ m1 : Bus B, (∑ p : Qubit, star (g (p, m1) (a1, y)) *
            ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) p q) *
            ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2) * g (q, m2) (a2, x)) =
          ∑ m1 : Bus B,
            ((siteBlock g m1 y)ᴴ * ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) * siteBlock g m2 x) a1 a2 *
              ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 := by
        calc _ = ∑ q : Qubit, ∑ m1 : Bus B,
              (∑ p : Qubit, star (g (p, m1) (a1, y)) *
                ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) p q) *
                ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 * g (q, m2) (a2, x) := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
          _ = ∑ m1 : Bus B, ∑ q : Qubit,
              (∑ p : Qubit, star (g (p, m1) (a1, y)) *
                ((ctx.LA m1.1)ᴴ * Qmat m1 m2 * ctx.LA m2.1) p q) *
                ((ctx.LB m1.1)ᴴ * OB * ctx.LB m2.1) b1 b2 * g (q, m2) (a2, x) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun m1 _ => hTerm m1 m2
      simp_rw [hPull]
      rw [hSumS _ (fun m2 hm2 => Finset.sum_eq_zero fun m1 _ => by
        have h0 : siteBlock g m2 x = 0 := by ext i j; exact hBlockZero i j m2 x (Or.inr ⟨hm2, hx⟩)
        simp [h0])]
      rw [hSumS _ (fun m1 hm1 => by
        have h0 : siteBlock g m1 y = 0 := by ext i j; exact hBlockZero i j m1 y (Or.inr ⟨hm1, hy⟩)
        simp [h0])]
      rw [hSumS _ (fun m1 hm1 => by
        have h0 : siteBlock g m1 y = 0 := by ext i j; exact hBlockZero i j m1 y (Or.inr ⟨hm1, hy⟩)
        simp [h0])]
      rw [hu0, hv1, hQ00, hQ11, hQ01, hQ10]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, P00, P01, P10, P11]
      ring
    have hBus :
        ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))).trace =
        ((((siteBlock g u y)ᴴ * P00 * siteBlock g u x) ⊗ₖ ((ctx.LB 0)ᴴ * OB * ctx.LB 0) +
          ((siteBlock g v y)ᴴ * P11 * siteBlock g v x) ⊗ₖ ((ctx.LB 1)ᴴ * OB * ctx.LB 1) +
          φ • (((siteBlock g u y)ᴴ * P01 * siteBlock g v x) ⊗ₖ ((ctx.LB 0)ᴴ * OB * ctx.LB 1)) +
          star φ • (((siteBlock g v y)ᴴ * P10 * siteBlock g u x) ⊗ₖ ((ctx.LB 1)ᴴ * OB * ctx.LB 0))) *
          ctx.ω.matrix).trace := by
      conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
      have hB :
          (∑ p : Path, ∑ m : Bus B,
            ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
              (ctx.ω.matrix ⊗ₖ Matrix.single x y (1 : ℂ))) (p, m) (p, m)) =
          ∑ p : Path, ∑ q : Path,
            (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) (p, y) (q, x) *
              ctx.ω.matrix q p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply]
          · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
          · intro hn; exact (hn (Finset.mem_univ x)).elim
        · intro m _ hm; rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ y)).elim
      rw [hB]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, hWEntry]
    rw [hBus]
    have hTrTerm (MA LB1 LB2 : QMat) :
        ((MA ⊗ₖ (LB1ᴴ * OB * LB2)) * ctx.ω.matrix).trace = ((LB2 * sliceB ctx MA * LB1ᴴ) * OB).trace := by
      rw [Matrix.trace_mul_comm, trace_tensor_slice, ← trace_mul_sliceB]
      calc ((LB1ᴴ * OB * LB2) * sliceB ctx MA).trace
          = ((LB2 * sliceB ctx MA) * (LB1ᴴ * OB)).trace := by
            rw [Matrix.mul_assoc (LB1ᴴ * OB), Matrix.trace_mul_comm]
        _ = ((LB2 * sliceB ctx MA * LB1ᴴ) * OB).trace := by simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      hTrTerm _ (ctx.LB 0) (ctx.LB 0), hTrTerm _ (ctx.LB 1) (ctx.LB 1),
      hTrTerm _ (ctx.LB 0) (ctx.LB 1), hTrTerm _ (ctx.LB 1) (ctx.LB 0)]
  -- Combine `hAnn0` with `hEvalSingle u v` and `hEvalSingle v u` for arbitrary `OB`!
  have hDiffTr (OB : QMat) :
      ((ctx.LB 0 * sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) * (ctx.LB 0)ᴴ +
        ctx.LB 1 * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * (ctx.LB 1)ᴴ +
        ctx.LB 1 * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) * (ctx.LB 0)ᴴ +
        ctx.LB 0 * sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * (ctx.LB 1)ᴴ) * OB).trace = 0 := by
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
      Matrix.trace_smul, hEvalSingle u v (by simp [S]) (by simp [S]) OB,
      hEvalSingle v u (by simp [S]) (by simp [S]) OB, hHuv_eq, hHvu_eq] at h0
    have hG00_e : φ • ((siteBlock g u v)ᴴ * P00 * siteBlock g u u) -
        star φ • ((siteBlock g u u)ᴴ * P00 * siteBlock g u v) = G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01 := by
      simp only [G00, G01, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul]
    have hG11_e : φ • ((siteBlock g v v)ᴴ * P11 * siteBlock g v u) -
        star φ • ((siteBlock g v u)ᴴ * P11 * siteBlock g v v) = G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11 := by
      simp only [G10, G11, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    have hG01_e : (φ * φ) • ((siteBlock g u v)ᴴ * P01 * siteBlock g v u) -
        (star φ * φ) • ((siteBlock g u u)ᴴ * P01 * siteBlock g v v) = G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11 := by
      simp only [G00, G01, G10, G11, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hφUnit, one_smul]
    have hG10_e : (φ * star φ) • ((siteBlock g v v)ᴴ * P10 * siteBlock g u u) -
        (star φ * star φ) • ((siteBlock g v u)ᴴ * P10 * siteBlock g u v) = G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01 := by
      simp only [G00, G01, G10, G11, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, show φ * star φ = 1 by rw [mul_comm]; exact hφUnit, one_smul]
    have hPull :
        (rH : ℂ) * ((ctx.LB 0 * sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) * (ctx.LB 0)ᴴ +
          ctx.LB 1 * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * (ctx.LB 1)ᴴ +
          ctx.LB 1 * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) * (ctx.LB 0)ᴴ +
          ctx.LB 0 * sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * (ctx.LB 1)ᴴ) * OB).trace = 0 := by
      rw [← hG00_e, ← hG11_e, ← hG01_e, ← hG10_e]
      simp only [sliceB_sub, sliceB_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul] at h0 ⊢
      linear_combination h0
    exact (mul_eq_zero.mp hPull).resolve_left hrHNe
  have hZeroMat :
      ctx.LB 0 * sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) * (ctx.LB 0)ᴴ +
      ctx.LB 1 * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * (ctx.LB 1)ᴴ +
      ctx.LB 1 * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) * (ctx.LB 0)ᴴ +
      ctx.LB 0 * sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * (ctx.LB 1)ᴴ = 0 := by
    ext i j; simpa [Matrix.trace_mul_single] using hDiffTr (Matrix.single j i (1 : ℂ))
  have hConj := congrArg (fun M => (ctx.LB 0)ᴴ * M * ctx.LB 0) hZeroMat
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at hConj
  have hT0 : (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) * (ctx.LB 0)ᴴ) * ctx.LB 0 =
      sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) := by
    calc _ = ((ctx.LB 0)ᴴ * ctx.LB 0) * sliceB ctx (G01ᴴ * P00 * G00 - G00ᴴ * P00 * G01) * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
  have hT1 : (ctx.LB 0)ᴴ * (ctx.LB 1 * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * (ctx.LB 1)ᴴ) * ctx.LB 0 =
      UB * sliceB ctx (G11ᴴ * P11 * G10 - G10ᴴ * P11 * G11) * UBᴴ := by
    dsimp only [UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  have hT2 : (ctx.LB 0)ᴴ * (ctx.LB 1 * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) * (ctx.LB 0)ᴴ) * ctx.LB 0 =
      UB * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) := by
    calc _ = ((ctx.LB 0)ᴴ * ctx.LB 1) * sliceB ctx (G01ᴴ * P01 * G10 - G00ᴴ * P01 * G11) * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(ctx.hLB_unit 0).1, Matrix.mul_one]
  have hT3 : (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * (ctx.LB 1)ᴴ) * ctx.LB 0 =
      sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * UBᴴ := by
    dsimp only [UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = ((ctx.LB 0)ᴴ * ctx.LB 0) * sliceB ctx (G11ᴴ * P10 * G00 - G10ᴴ * P10 * G01) * ((ctx.LB 1)ᴴ * ctx.LB 0) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul]
  rw [hT0, hT1, hT2, hT3] at hConj; exact hConj

end Section1Foundations

/-! ## Section 2: `Y_M`-Eigenbasis Parameterization (`m2_Y_basis_param`) -/

section Section2M2Param

/-- Pure `2×2`-block unitary parameterization in the `Y_M`-eigenbasis (absorbing `ε = -1` into
`(E1p, β, x1, s)` so `UAᴴ * E2p * UA = +E2`). -/
private lemma m2_Y_basis_param (A B C D : QMat)
    (hU_L1 : Aᴴ * A + Cᴴ * C = 1) (hU_L2 : Bᴴ * B + Dᴴ * D = 1)
    (hU_L12 : Aᴴ * B + Cᴴ * D = 0)
    (hU_R1 : A * Aᴴ + B * Bᴴ = 1) (hU_R2 : C * Cᴴ + D * Dᴴ = 1)
    (_hU_R12 : A * Cᴴ + B * Dᴴ = 0)
    (hA1 : ∀ O : QMat, ∃ z : ℂ, (Aᴴ * O * A + Cᴴ * O * C) - (Bᴴ * O * B + Dᴴ * O * D) = z • pauliZ)
    (hA2 : ∀ O : QMat, ∃ z : ℂ, (A * O * Aᴴ + B * O * Bᴴ) - (C * O * Cᴴ + D * O * Dᴴ) = z • pauliZ)
    (hNe : ∃ O₀ : QMat, (Aᴴ * O₀ * A + Cᴴ * O₀ * C) - (Bᴴ * O₀ * B + Dᴴ * O₀ * D) ≠ 0) :
    ∃ (UA E1 E1p : QMat) (α β : ℂ) (cR x1 s : ℝ),
      UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
      E1ᴴ = E1 ∧ E1 * E1 = 1 ∧ E1.trace = 0 ∧ E1 * pauliZ = -(pauliZ * E1) ∧
      E1pᴴ = E1p ∧ E1p * E1p = 1 ∧ E1p.trace = 0 ∧ E1p * pauliZ = -(pauliZ * E1p) ∧
      star α * α = 1 ∧ star β * β = 1 ∧
      (cR : ℂ) * (cR : ℂ) = 1 / 2 ∧
      s ≠ 0 ∧ x1 ^ 2 + s ^ 2 = 1 ∧
      UAᴴ * E1p * UA = (x1 : ℂ) • E1 + (s : ℂ) • pauliZ ∧
      UAᴴ * (Complex.I • (pauliZ * E1p)) * UA = Complex.I • (pauliZ * E1) ∧
      A = (cR : ℂ) • UA ∧
      B = ((cR : ℂ) * α) • (UA * E1) ∧
      C = ((cR : ℂ) * β) • (E1p * UA) ∧
      D = -((cR : ℂ) * α * β) • (E1p * UA * E1) := by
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
  have hcRsR : cR = sR := by dsimp only [cR, sR]; rw [hl0_half.1]; norm_num
  have hB_clean : B = ((cR : ℂ) * α) • (UA * E1) := by
    rw [hB_eq, hUB_Q, hQ_eq, ← hcRsR, Matrix.mul_smul, smul_smul]
  have hC_clean : C = ((cR : ℂ) * β) • (E1p * UA) := by
    rw [hC_eq, hUC_P, hP_eq, ← hcRsR, Matrix.smul_mul, smul_smul]
  have hD_clean : D = -((cR : ℂ) * α * β) • (E1p * UA * E1) := by
    rw [hD_eq, hUD_PQ, hP_eq, hQ_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul, neg_smul]
    congr 1; ring
  rcases hε with rfl | rfl
  · refine ⟨UA, E1, E1p, α, β, cR, x1, s, hUA_L, hUA_R,
      hE1_H, hE1_Sq, hE1_Tr, hE1_AntiZ, hE1p_H, hE1p_Sq, hE1p_Tr, hE1p_AntiZ,
      hα_unit, hβ_unit, hc2, hsNe, hx1s, hX1_eq, ?_, hA_eq, hB_clean, hC_clean, hD_clean⟩
    simpa [E2, E2p] using hE2p_eq
  · refine ⟨UA, E1, -E1p, α, -β, cR, -x1, -s, hUA_L, hUA_R,
      hE1_H, hE1_Sq, hE1_Tr, hE1_AntiZ, ?_, ?_, ?_, ?_,
      hα_unit, ?_, hc2, neg_ne_zero.mpr hsNe, by linarith, ?_, ?_, hA_eq, hB_clean, ?_, ?_⟩
    · rw [Matrix.conjTranspose_neg, hE1p_H]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hE1p_Sq]
    · rw [Matrix.trace_neg, hE1p_Tr, neg_zero]
    · rw [Matrix.neg_mul, Matrix.mul_neg, hE1p_AntiZ]
    · simpa [star_neg, neg_mul, mul_neg, neg_neg] using hβ_unit
    · rw [Matrix.mul_neg, Matrix.neg_mul, hX1_eq]; push_cast; ext i j; simp; ring
    · have h1 : Complex.I • (pauliZ * (-E1p)) = -E2p := by
        simp only [E2p, Matrix.mul_neg, smul_neg]
      rw [h1, Matrix.mul_neg, Matrix.neg_mul, hE2p_eq]; simp [E2]
    · rw [hC_clean, Matrix.neg_mul, smul_neg, mul_neg, neg_smul, neg_neg]
    · rw [hD_clean, Matrix.neg_mul, Matrix.neg_mul, smul_neg, mul_neg, neg_smul, neg_neg]

end Section2M2Param

/-! ## Section 3A: `C4_REGIME3_ADV` M2 Stage 3 (`b_im = 0`, `x1 = 0`, `a_im = 0`, Exact 24 `Br2` Identities) -/

section Section3AM2Stage3C4

/-- Given ANY `g ∈ ctx.G` preserving `S = {u, v}` (`u.1 = 0, v.1 = 1`) whose `φ`-gauge `Y_M`-blocks
`A, B', C, D` have `m2_Y_basis_param` factorization `(UA, E1, E1p, α, β, cR, x1, s)`,
`D * G` and `Gᴴ * D * G` on `Xanti` force `β.im = 0`, `x1 = 0`, and `Tr((LA 0)ᴴ Z LA 0 * E1p) = 0`! -/
private lemma m2_c4_blocks_bim_zero_and_c_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hNotP00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (hBlockZero : ∀ (a1 a2 : Qubit) (m1 m2 : Bus B),
      ((m1 ∈ ({u, v} : Finset (Bus B)) ∧ m2 ∉ ({u, v} : Finset (Bus B))) ∨
       (m1 ∉ ({u, v} : Finset (Bus B)) ∧ m2 ∈ ({u, v} : Finset (Bus B)))) →
      g (a1, m1) (a2, m2) = 0)
    (UA E1 E1p : QMat) (α β : ℂ) (cR x1 s : ℝ)
    (hUA_L : UAᴴ * UA = 1) (hUA_R : UA * UAᴴ = 1)
    (hE1_H : E1ᴴ = E1) (hE1_Sq : E1 * E1 = 1) (hE1_Tr : E1.trace = 0) (hE1_AntiZ : E1 * pauliZ = -(pauliZ * E1))
    (hE1p_H : E1pᴴ = E1p) (hE1p_Sq : E1p * E1p = 1) (hE1p_Tr : E1p.trace = 0) (hE1p_AntiZ : E1p * pauliZ = -(pauliZ * E1p))
    (hα_unit : star α * α = 1) (hβ_unit : star β * β = 1)
    (hc2 : (cR : ℂ) * (cR : ℂ) = 1 / 2)
    (hsNe : s ≠ 0) (_hx1s : x1 ^ 2 + s ^ 2 = 1)
    (hX1_eq : UAᴴ * E1p * UA = (x1 : ℂ) • E1 + (s : ℂ) • pauliZ)
    (hE2p_eq : UAᴴ * (Complex.I • (pauliZ * E1p)) * UA = Complex.I • (pauliZ * E1))
    (hG00 : siteBlock g u u = (1 / 2 : ℂ) • ((cR : ℂ) • UA + ((cR : ℂ) * α) • (UA * E1) +
      ((cR : ℂ) * β) • (E1p * UA) + -((cR : ℂ) * α * β) • (E1p * UA * E1)))
    (hG01 : (star (h.H u v / (‖h.H u v‖ : ℂ))) • siteBlock g u v =
      (-Complex.I / 2 : ℂ) • ((cR : ℂ) • UA - ((cR : ℂ) * α) • (UA * E1) +
      ((cR : ℂ) * β) • (E1p * UA) - -((cR : ℂ) * α * β) • (E1p * UA * E1)))
    (hG10 : (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u =
      (Complex.I / 2 : ℂ) • ((cR : ℂ) • UA + ((cR : ℂ) * α) • (UA * E1) -
      ((cR : ℂ) * β) • (E1p * UA) - -((cR : ℂ) * α * β) • (E1p * UA * E1)))
    (hG11 : siteBlock g v v = (1 / 2 : ℂ) • ((cR : ℂ) • UA - ((cR : ℂ) * α) • (UA * E1) -
      ((cR : ℂ) * β) • (E1p * UA) + -((cR : ℂ) * α * β) • (E1p * UA * E1))) :
    β.im = 0 ∧ x1 = 0 ∧ (((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * E1p).trace = 0 := by
  let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
  let G00 : QMat := siteBlock g u u
  let G01 : QMat := star φ • siteBlock g u v
  let G10 : QMat := φ • siteBlock g v u
  let G11 : QMat := siteBlock g v v
  let E2 : QMat := Complex.I • (pauliZ * E1)
  let E2p : QMat := Complex.I • (pauliZ * E1p)
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB_L : UBᴴ * UB = 1 := by
    dsimp only [UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 1)ᴴ * ctx.LB 0 * ((ctx.LB 0)ᴴ * ctx.LB 1)
        = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hUB_R : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB_L
  have hUB_det : UB.det = 1 := c4_UB_det_one ctx
  have hUB_ns : ∀ c : ℂ, UB ≠ c • (1 : QMat) := c4_UB_not_scalar ctx
  -- Basic Pauli identities for `(E1, E2, Z)` and `(E1p, E2p, Z)`:
  have hE2_H : E2ᴴ = E2 := by
    dsimp only [E2]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2_Sq : E2 * E2 = 1 := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * E1) * (pauliZ * E1)) = -(pauliZ * (E1 * pauliZ) * E1) := by simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliZ) * (E1 * E1) := by rw [hE1_AntiZ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hE1_Sq, Matrix.one_mul]
  have hE2_E1 : E2 * E1 = Complex.I • pauliZ := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
  have hE1_E2 : E1 * E2 = -(Complex.I • pauliZ) := by
    dsimp only [E2]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE1_AntiZ, Matrix.neg_mul,
      Matrix.mul_assoc, hE1_Sq, Matrix.mul_one, smul_neg]
  have hE2_Z : E2 * pauliZ = -(Complex.I • E1) := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_AntiZ, Matrix.mul_neg,
      ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hZ_E2 : pauliZ * E2 = Complex.I • E1 := by
    dsimp only [E2]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hE1_Z : E1 * pauliZ = Complex.I • E2 := by
    dsimp only [E2]; rw [hE1_AntiZ, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hZ_E1 : pauliZ * E1 = -(Complex.I • E2) := by
    dsimp only [E2]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hE2p_H : E2pᴴ = E2p := by
    dsimp only [E2p]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1p_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1p_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2p_Sq : E2p * E2p = 1 := by
    dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * E1p) * (pauliZ * E1p)) = -(pauliZ * (E1p * pauliZ) * E1p) := by simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliZ) * (E1p * E1p) := by rw [hE1p_AntiZ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hE1p_Sq, Matrix.one_mul]
  have hE2p_E1p : E2p * E1p = Complex.I • pauliZ := by
    dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
  have hE1p_E2p : E1p * E2p = -(Complex.I • pauliZ) := by
    dsimp only [E2p]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE1p_AntiZ, Matrix.neg_mul,
      Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one, smul_neg]
  have hE2p_Z : E2p * pauliZ = -(Complex.I • E1p) := by
    dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_AntiZ, Matrix.mul_neg,
      ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hZ_E2p : pauliZ * E2p = Complex.I • E1p := by
    dsimp only [E2p]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hE1p_Z : E1p * pauliZ = Complex.I • E2p := by
    dsimp only [E2p]; rw [hE1p_AntiZ, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hZ_E1p : pauliZ * E1p = -(Complex.I • E2p) := by
    dsimp only [E2p]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hE2p_Tr : E2p.trace = 0 := by
    have hT : E2p.trace = -E2p.trace := by
      calc E2p.trace = (E2p * (E1p * E1p)).trace := by rw [hE1p_Sq, Matrix.mul_one]
        _ = (E1p * E2p * E1p).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = -(E2p * E1p * E1p).trace := by rw [hE1p_E2p, ← hE2p_E1p, Matrix.neg_mul, Matrix.trace_neg]
        _ = -E2p.trace := by rw [Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
    linear_combination hT / 2
  have hUA_Z : UAᴴ * pauliZ * UA = (-s : ℂ) • E1 + (x1 : ℂ) • pauliZ := by
    have hZeq : pauliZ = (-Complex.I) • (E2p * E1p) := by
      rw [hE2p_E1p, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc UAᴴ * pauliZ * UA
        = (-Complex.I) • ((UAᴴ * E2p * UA) * (UAᴴ * E1p * UA)) := by
          conv_lhs => rw [hZeq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UA UAᴴ, hUA_R, Matrix.one_mul]
      _ = (-Complex.I) • (E2 * ((x1 : ℂ) • E1 + (s : ℂ) • pauliZ)) := by rw [hE2p_eq, hX1_eq]
      _ = (-s : ℂ) • E1 + (x1 : ℂ) • pauliZ := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hE2_E1, hE2_Z]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
          linear_combination ((s : ℂ) * E1 i j - (x1 : ℂ) * pauliZ i j) * Complex.I_mul_I
  have hUA_E1 : UA * E1 * UAᴴ = (x1 : ℂ) • E1p + (-s : ℂ) • pauliZ := by
    have h1 : UA * (UAᴴ * E1p * UA) * UAᴴ = E1p := by
      calc _ = (UA * UAᴴ) * E1p * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
        _ = E1p := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
    have h2 : UA * (UAᴴ * pauliZ * UA) * UAᴴ = pauliZ := by
      calc _ = (UA * UAᴴ) * pauliZ * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
    rw [hX1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul] at h1
    rw [hUA_Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul] at h2
    have hN : (x1 : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast _hx1s
    ext i j
    have e1 := congrFun (congrFun h1 i) j
    have e2 := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination (x1 : ℂ) * e1 - (s : ℂ) * e2 - (UA * E1 * UAᴴ) i j * hN
  have hUA_E2 : UA * E2 * UAᴴ = E2p := by
    calc UA * E2 * UAᴴ = UA * (UAᴴ * E2p * UA) * UAᴴ := by rw [hE2p_eq]
      _ = (UA * UAᴴ) * E2p * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
      _ = E2p := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
  -- Pauli basis expansion for any traceless `X : QMat` in `(E1p, E2p, Z)`:
  have hPauliP (X : QMat) (hXTr : X.trace = 0) :
      X = ((X * E1p).trace / 2) • E1p + ((X * E2p).trace / 2) • E2p + ((X * pauliZ).trace / 2) • pauliZ := by
    have hE1p_00 : E1p 0 0 = 0 ∧ E1p 1 1 = 0 := by
      have h00 := congrFun (congrFun hE1p_AntiZ 0) 0; have h11 := congrFun (congrFun hE1p_AntiZ 1) 1
      simp only [Matrix.mul_apply, Matrix.neg_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_mul,
        zero_add, mul_neg, neg_mul, one_mul, neg_neg] at h00 h11
      exact ⟨by linear_combination h00 / 2, by linear_combination -h11 / 2⟩
    have hE1p_n : E1p 0 1 * E1p 1 0 = 1 := by
      have h := congrFun (congrFun hE1p_Sq 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hE1p_00.1] using h
    have hE2p_00 : E2p 0 0 = 0 := by
      simp only [E2p, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1p_00.1, smul_eq_mul, mul_zero, zero_mul, add_zero]
    have hE2p_11 : E2p 1 1 = 0 := by
      simp only [E2p, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1p_00.2, smul_eq_mul, mul_zero, zero_mul, zero_add]
    have hE2p_01 : E2p 0 1 = Complex.I * E1p 0 1 := by
      simp only [E2p, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_mul, zero_mul, add_zero]
    have hE2p_10 : E2p 1 0 = -Complex.I * E1p 1 0 := by
      simp only [E2p, pauliZ, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, zero_mul, neg_mul, one_mul, zero_add,
        mul_neg]
    have hTrX : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hXTr
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hE1p_00.1, hE1p_00.2, hE2p_00, hE2p_11,
        hE2p_01, hE2p_10, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg]
    · linear_combination hTrX / 2
    · linear_combination -X 0 1 * hE1p_n + (X 0 1 * E1p 0 1 * E1p 1 0 - X 1 0 * E1p 0 1 ^ 2) / 2 * Complex.I_sq
    · linear_combination -X 1 0 * hE1p_n + (X 1 0 * E1p 0 1 * E1p 1 0 - X 0 1 * E1p 1 0 ^ 2) / 2 * Complex.I_sq
    · linear_combination hTrX / 2
  -- Factor `G00, G01, G10, G11` via `Up = A+C, Vp = B'+D, Um = A-C, Vm = B'-D`!
  let Up : QMat := (cR : ℂ) • (((1 : QMat) + β • E1p) * UA)
  let Vp : QMat := ((cR : ℂ) * α) • (((1 : QMat) - β • E1p) * UA * E1)
  let Um : QMat := (cR : ℂ) • (((1 : QMat) - β • E1p) * UA)
  let Vm : QMat := ((cR : ℂ) * α) • (((1 : QMat) + β • E1p) * UA * E1)
  have hG00_uv : G00 = (1 / 2 : ℂ) • (Up + Vp) := by
    change siteBlock g u u = _; rw [hG00]
    simp only [Up, Vp, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, 
      smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG01_uv : G01 = (-Complex.I / 2 : ℂ) • (Up - Vp) := by
    change star φ • siteBlock g u v = _; rw [hG01]
    simp only [Up, Vp, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, 
      smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG10_uv : G10 = (Complex.I / 2 : ℂ) • (Um + Vm) := by
    change φ • siteBlock g v u = _; rw [hG10]
    simp only [Um, Vm, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, 
      smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG11_uv : G11 = (1 / 2 : ℂ) • (Um - Vm) := by
    change siteBlock g v v = _; rw [hG11]
    simp only [Um, Vm, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, 
      smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hE2p_eq' : UAᴴ * E2p * UA = E2 := hE2p_eq
  have hE2_Tr : E2.trace = 0 := by
    have hT : E2.trace = -E2.trace := by
      calc E2.trace = (E2 * (E1 * E1)).trace := by rw [hE1_Sq, Matrix.mul_one]
        _ = (E1 * E2 * E1).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = -(E2 * E1 * E1).trace := by rw [hE1_E2, ← hE2_E1, Matrix.neg_mul, Matrix.trace_neg]
        _ = -E2.trace := by rw [Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
    linear_combination hT / 2
  have hZE1pZ : pauliZ * E1p * pauliZ = -E1p := by
    rw [Matrix.mul_assoc, hE1p_AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hZE2pZ : pauliZ * E2p * pauliZ = -E2p := by
    calc pauliZ * E2p * pauliZ = pauliZ * (E2p * pauliZ) := by rw [Matrix.mul_assoc]
      _ = pauliZ * -(Complex.I • E1p) := by rw [hE2p_Z]
      _ = -(Complex.I • (pauliZ * E1p)) := by rw [Matrix.mul_neg, Matrix.mul_smul]
      _ = -E2p := rfl
  have hZ3 : pauliZ * pauliZ * pauliZ = pauliZ := by rw [pauliZ_sq, Matrix.one_mul]
  have hE3 : E1 * E1 * E1 = E1 := by rw [hE1_Sq, Matrix.one_mul]
  have hE1p3 : E1p * E1p * E1p = E1p := by rw [hE1p_Sq, Matrix.one_mul]
  have hE1_Z_E1 : E1 * pauliZ * E1 = -pauliZ := by
    rw [hE1_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
  have hE1_E2_E1 : E1 * E2 * E1 = -E2 := by
    rw [hE1_E2, Matrix.neg_mul, Matrix.smul_mul]
  have hE1p_Z_E1p : E1p * pauliZ * E1p = -pauliZ := by
    rw [hE1p_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
  have hE1p_E2p_E1p : E1p * E2p * E1p = -E2p := by
    rw [hE1p_E2p, Matrix.neg_mul, Matrix.smul_mul]
  have hSliceB_neg (M : QMat) : sliceB ctx (-M) = -sliceB ctx M := by
    simpa using sliceB_smul ctx (-1) M
  have hZ0 : sliceB ctx pauliZ = 0 := (sliceB_eq_zero_iff ctx h pauliZ).mpr ⟨1, by simp⟩
  -- Master bilinear identities for `Δ_0, Δ_1, Δ_01, Δ_10`!
  have hΔ0 (P : QMat) : G01ᴴ * P * G00 - G00ᴴ * P * G01 =
      (Complex.I / 2 : ℂ) • (Upᴴ * P * Up - Vpᴴ * P * Vp) := by
    rw [hG00_uv, hG01_uv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hΔ1 (P : QMat) : G11ᴴ * P * G10 - G10ᴴ * P * G11 =
      (Complex.I / 2 : ℂ) • (Umᴴ * P * Um - Vmᴴ * P * Vm) := by
    rw [hG10_uv, hG11_uv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hΔ01 (P : QMat) : G01ᴴ * P * G10 - G00ᴴ * P * G11 =
      (-1 / 2 : ℂ) • (Upᴴ * P * Um - Vpᴴ * P * Vm) := by
    rw [hG00_uv, hG01_uv, hG10_uv, hG11_uv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((Upᴴ * P * Um) i j - (Vpᴴ * P * Vm) i j + (Upᴴ * P * Vm) i j - (Vpᴴ * P * Um) i j) / 4 * Complex.I_mul_I
  have hΔ10 (P : QMat) : G11ᴴ * P * G00 - G10ᴴ * P * G01 =
      (1 / 2 : ℂ) • (Umᴴ * P * Up - Vmᴴ * P * Vp) := by
    rw [hG00_uv, hG01_uv, hG10_uv, hG11_uv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Umᴴ * P * Up) i j - (Vmᴴ * P * Vp) i j - (Umᴴ * P * Vp) i j + (Vmᴴ * P * Up) i j) / 4 * Complex.I_mul_I
  -- Helper evaluating `((1 + σ1 β E1p) UA)ᴴ P ((1 + σ2 β E1p) UA)` and `V`-version (`E1 (...) E1`):
  have hUV (σ1 σ2 : ℂ) (P : QMat) :
      ((cR : ℂ) • (((1 : QMat) + (σ1 * β) • E1p) * UA))ᴴ * P *
      ((cR : ℂ) • (((1 : QMat) + (σ2 * β) • E1p) * UA)) =
      (1 / 2 : ℂ) • (UAᴴ * (P + (star σ1 * σ2) • (E1p * P * E1p) +
        (star σ1 * star β) • (E1p * P) + (σ2 * β) • (P * E1p)) * UA) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      hE1p_H, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, map_mul,
      Matrix.mul_assoc]
    have hβ2 : (starRingEnd ℂ) β * β = 1 := hβ_unit
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      ((UAᴴ * (P * UA)) i j +
        (starRingEnd ℂ) σ1 * σ2 * (UAᴴ * (E1p * (P * (E1p * UA)))) i j +
        (starRingEnd ℂ) σ1 * (starRingEnd ℂ) β * (UAᴴ * (E1p * (P * UA))) i j +
        σ2 * β * (UAᴴ * (P * (E1p * UA))) i j) * hc2 +
      ((cR : ℂ) * (cR : ℂ) * (starRingEnd ℂ) σ1 * σ2 * (UAᴴ * (E1p * (P * (E1p * UA)))) i j) * hβ2
  have hVV (σ1 σ2 : ℂ) (P : QMat) :
      (((cR : ℂ) * α) • (((1 : QMat) + (σ1 * β) • E1p) * UA * E1))ᴴ * P *
      (((cR : ℂ) * α) • (((1 : QMat) + (σ2 * β) • E1p) * UA * E1)) =
      (1 / 2 : ℂ) • (E1 * (UAᴴ * (P + (star σ1 * σ2) • (E1p * P * E1p) +
        (star σ1 * star β) • (E1p * P) + (σ2 * β) • (P * E1p)) * UA) * E1) := by
    let X1 : QMat := (cR : ℂ) • (((1 : QMat) + (σ1 * β) • E1p) * UA)
    let X2 : QMat := (cR : ℂ) • (((1 : QMat) + (σ2 * β) • E1p) * UA)
    have h1 : (((cR : ℂ) * α) • (((1 : QMat) + (σ1 * β) • E1p) * UA * E1)) = α • (X1 * E1) := by
      dsimp only [X1]; simp only [Matrix.smul_mul, smul_smul]; congr 1; ring
    have h2 : (((cR : ℂ) * α) • (((1 : QMat) + (σ2 * β) • E1p) * UA * E1)) = α • (X2 * E1) := by
      dsimp only [X2]; simp only [Matrix.smul_mul, smul_smul]; congr 1; ring
    rw [h1, h2]
    have hStep : (α • (X1 * E1))ᴴ * P * (α • (X2 * E1)) =
        (star α * α) • (E1 * (X1ᴴ * P * X2) * E1) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; simp only [Matrix.mul_assoc]
    rw [hStep, hα_unit, one_smul, hUV σ1 σ2 P, Matrix.mul_smul, Matrix.smul_mul]
  have hUp_eq : Up = (cR : ℂ) • (((1 : QMat) + ((1 : ℂ) * β) • E1p) * UA) := by simp [Up]
  have hUm_eq : Um = (cR : ℂ) • (((1 : QMat) + ((-1 : ℂ) * β) • E1p) * UA) := by
    simp only [Um, neg_one_mul, neg_smul, sub_eq_add_neg]
  have hVp_eq : Vp = ((cR : ℂ) * α) • (((1 : QMat) + ((-1 : ℂ) * β) • E1p) * UA * E1) := by
    simp only [Vp, neg_one_mul, neg_smul, sub_eq_add_neg]
  have hVm_eq : Vm = ((cR : ℂ) * α) • (((1 : QMat) + ((1 : ℂ) * β) • E1p) * UA * E1) := by simp [Vm]
  have hβSum : star β + β = (2 : ℂ) * (β.re : ℂ) := by apply Complex.ext <;> simp; ring
  have hβDiff : star β - β = (-2 : ℂ) * Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp; ring
  -- Evaluate `Δ_0` and `Δ_1` on `{1, E1p, E2p, Z}`!
  have hΔ0_I : G01ᴴ * (1 : QMat) * G00 - G00ᴴ * (1 : QMat) * G01 = (Complex.I * (β.re : ℂ) * (x1 : ℂ)) • E1 := by
    rw [hΔ0, hUp_eq, hVp_eq, hUV 1 1 1, hVV (-1) (-1) 1]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul, hE1p_Sq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUA_L, hE1_Sq, hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (Complex.I * (x1 : ℂ) * E1 i j / 2) * hβSum
  have hΔ1_I : G11ᴴ * (1 : QMat) * G10 - G10ᴴ * (1 : QMat) * G11 = (-(Complex.I * (β.re : ℂ) * (x1 : ℂ))) • E1 := by
    rw [hΔ1, hUm_eq, hVm_eq, hUV (-1) (-1) 1, hVV 1 1 1]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul, hE1p_Sq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUA_L, hE1_Sq, hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(Complex.I * (x1 : ℂ) * E1 i j / 2) * hβSum
  have hΔ0_E1p : G01ᴴ * E1p * G00 - G00ᴴ * E1p * G01 = (Complex.I * (β.re : ℂ)) • (1 : QMat) + (Complex.I * (s : ℂ)) • pauliZ := by
    rw [hΔ0, hUp_eq, hVp_eq, hUV 1 1 E1p, hVV (-1) (-1) E1p]
    rw [hE1p3, hE1p_Sq]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUA_L, hE1_Sq,
      hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (Complex.I * (1 : QMat) i j / 2) * hβSum
  have hΔ1_E1p : G11ᴴ * E1p * G10 - G10ᴴ * E1p * G11 = (-(Complex.I * (β.re : ℂ))) • (1 : QMat) + (Complex.I * (s : ℂ)) • pauliZ := by
    rw [hΔ1, hUm_eq, hVm_eq, hUV (-1) (-1) E1p, hVV 1 1 E1p]
    rw [hE1p3, hE1p_Sq]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUA_L, hE1_Sq,
      hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(Complex.I * (1 : QMat) i j / 2) * hβSum
  have hΔ0_E2p : G01ᴴ * E2p * G00 - G00ᴴ * E2p * G01 = (Complex.I * (β.im : ℂ) * (s : ℂ)) • E1 := by
    rw [hΔ0, hUp_eq, hVp_eq, hUV 1 1 E2p, hVV (-1) (-1) E2p]
    rw [hE1p_E2p_E1p, hE1p_E2p, hE2p_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hUA_Z, hE1_Z_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hβ : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    have hβs : star β = (β.re : ℂ) - Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    rw [hβs, hβ]; ring_nf; simp [Complex.I_sq]; ring
  have hΔ1_E2p : G11ᴴ * E2p * G10 - G10ᴴ * E2p * G11 = (-(Complex.I * (β.im : ℂ) * (s : ℂ))) • E1 := by
    rw [hΔ1, hUm_eq, hVm_eq, hUV (-1) (-1) E2p, hVV 1 1 E2p]
    rw [hE1p_E2p_E1p, hE1p_E2p, hE2p_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      hUA_Z, hE1_Z_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hβ : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    have hβs : star β = (β.re : ℂ) - Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    rw [hβs, hβ]; ring_nf; simp [Complex.I_sq]; ring
  have hΔ0_Z : G01ᴴ * pauliZ * G00 - G00ᴴ * pauliZ * G01 = 0 := by
    rw [hΔ0, hUp_eq, hVp_eq, hUV 1 1 pauliZ, hVV (-1) (-1) pauliZ]
    rw [hE1p_Z_E1p, hE1p_Z, hZ_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hE2p_eq', hE1_E2_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]; ring
  have hΔ1_Z : G11ᴴ * pauliZ * G10 - G10ᴴ * pauliZ * G11 = 0 := by
    rw [hΔ1, hUm_eq, hVm_eq, hUV (-1) (-1) pauliZ, hVV 1 1 pauliZ]
    rw [hE1p_Z_E1p, hE1p_Z, hZ_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, neg_neg, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hE2p_eq', hE1_E2_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]; ring
  -- Evaluate `Δ_01` and `Δ_10` on `{1, E2p, Z}`:
  have hΔ01_I : G01ᴴ * (1 : QMat) * G10 - G00ᴴ * (1 : QMat) * G11 = (Complex.I * (β.im : ℂ) * (x1 : ℂ)) • E1 := by
    rw [hΔ01, hUp_eq, hUm_eq, hVp_eq, hVm_eq, hUV 1 (-1) 1, hVV (-1) 1 1]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul, hE1p_Sq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hUA_L, hE1_Sq, hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((x1 : ℂ) * E1 i j / 2) * hβDiff
  have hΔ10_I : G11ᴴ * (1 : QMat) * G00 - G10ᴴ * (1 : QMat) * G01 = (Complex.I * (β.im : ℂ) * (x1 : ℂ)) • E1 := by
    rw [hΔ10, hUm_eq, hUp_eq, hVm_eq, hVp_eq, hUV (-1) 1 1, hVV 1 (-1) 1]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul, hE1p_Sq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hUA_L, hE1_Sq, hX1_eq, hE1_Z_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((x1 : ℂ) * E1 i j / 2) * hβDiff
  have hΔ01_Z : G01ᴴ * pauliZ * G10 - G00ᴴ * pauliZ * G11 = (-x1 : ℂ) • pauliZ := by
    rw [hΔ01, hUp_eq, hUm_eq, hVp_eq, hVm_eq, hUV 1 (-1) pauliZ, hVV (-1) 1 pauliZ]
    rw [hE1p_Z_E1p, hE1p_Z, hZ_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hUA_Z, hE2p_eq', hE1_Z_E1, hE1_E2_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hΔ10_Z : G11ᴴ * pauliZ * G00 - G10ᴴ * pauliZ * G01 = (x1 : ℂ) • pauliZ := by
    rw [hΔ10, hUm_eq, hUp_eq, hVm_eq, hVp_eq, hUV (-1) 1 pauliZ, hVV 1 (-1) pauliZ]
    rw [hE1p_Z_E1p, hE1p_Z, hZ_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hUA_Z, hE2p_eq', hE1_Z_E1, hE1_E2_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hΔ01_E2p : G01ᴴ * E2p * G10 - G00ᴴ * E2p * G11 = (-(Complex.I * (β.re : ℂ) * (s : ℂ))) • E1 - E2 := by
    rw [hΔ01, hUp_eq, hUm_eq, hVp_eq, hVm_eq, hUV 1 (-1) E2p, hVV (-1) 1 E2p]
    rw [hE1p_E2p_E1p, hE1p_E2p, hE2p_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, 
      hUA_Z, hE2p_eq', hE1_Z_E1, hE1_E2_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hβ : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    have hβs : star β = (β.re : ℂ) - Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    rw [hβs, hβ]; ring_nf; simp [Complex.I_sq]; ring
  have hΔ10_E2p : G11ᴴ * E2p * G00 - G10ᴴ * E2p * G01 = (-(Complex.I * (β.re : ℂ) * (s : ℂ))) • E1 + E2 := by
    rw [hΔ10, hUm_eq, hUp_eq, hVm_eq, hVp_eq, hUV (-1) 1 E2p, hVV 1 (-1) E2p]
    rw [hE1p_E2p_E1p, hE1p_E2p, hE2p_E1p]
    simp only [star_one, star_neg, mul_one, neg_mul, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      hUA_Z, hE2p_eq', hE1_Z_E1, hE1_E2_E1, hE3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hβ : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    have hβs : star β = (β.re : ℂ) - Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp
    rw [hβs, hβ]; ring_nf; simp [Complex.I_sq]; ring
  -- Helper linking `Vp = α • (Um * E1)` and `Vm = α • (Up * E1)`:
  have hVp_Um : Vp = α • (Um * E1) := by
    rw [hVp_eq, hUm_eq]; simp only [Matrix.smul_mul, smul_smul]; congr 1; ring
  have hVm_Up : Vm = α • (Up * E1) := by
    rw [hVm_eq, hUp_eq]; simp only [Matrix.smul_mul, smul_smul]; congr 1; ring
  have hα_mul_star : α * star α = 1 := by rw [mul_comm]; exact hα_unit
  -- Evaluate `N_ij(E2)`:
  have hN_E2 :
      (G00 * E2 * G00ᴴ + G01 * E2 * G01ᴴ = (β.im : ℂ) • pauliZ) ∧
      (G10 * E2 * G10ᴴ + G11 * E2 * G11ᴴ = (-β.im : ℂ) • pauliZ) ∧
      (G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ = (-β.re : ℂ) • pauliZ) ∧
      (G10 * E2 * G00ᴴ + G11 * E2 * G01ᴴ = (-β.re : ℂ) • pauliZ) := by
    have hU_E2_U (σ1 σ2 : ℂ) :
        ((cR : ℂ) • (((1 : QMat) + (σ1 * β) • E1p) * UA)) * E2 *
        ((cR : ℂ) • (((1 : QMat) + (σ2 * β) • E1p) * UA))ᴴ =
        (1 / 2 : ℂ) • ((1 - σ1 * star σ2) • E2p +
          (Complex.I * (star σ2 * star β - σ1 * β)) • pauliZ) := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
        hE1p_H, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, map_mul,
        Matrix.mul_assoc]
      have h1 : UA * (E2 * UAᴴ) = E2p := by simpa [Matrix.mul_assoc] using hUA_E2
      have h2 : UA * (E2 * (UAᴴ * E1p)) = E2p * E1p := by
        calc _ = (UA * E2 * UAᴴ) * E1p := by simp only [Matrix.mul_assoc]
          _ = E2p * E1p := by rw [hUA_E2]
      have h4 : E1p * (E2p * E1p) = -E2p := by rw [← Matrix.mul_assoc, hE1p_E2p_E1p]
      rw [h1, h2, h4, hE2p_E1p, hE1p_E2p]
      have hβ2 : β * (starRingEnd ℂ) β = 1 := by rw [mul_comm]; exact hβ_unit
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination
        ((1 - σ1 * (starRingEnd ℂ) σ2) * E2p i j +
          Complex.I * ((starRingEnd ℂ) σ2 * (starRingEnd ℂ) β - σ1 * β) * pauliZ i j) * hc2 -
        ((cR : ℂ) * (cR : ℂ) * σ1 * (starRingEnd ℂ) σ2 * E2p i j) * hβ2
    have hUpE2Up : Up * E2 * Upᴴ = (β.im : ℂ) • pauliZ := by
      rw [hUp_eq, hU_E2_U 1 1]; simp only [star_one, mul_one, one_mul, sub_self, zero_smul, zero_add]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (Complex.I * pauliZ i j / 2) * hβDiff - ((β.im : ℂ) * pauliZ i j) * Complex.I_mul_I
    have hUmE2Um : Um * E2 * Umᴴ = (-β.im : ℂ) • pauliZ := by
      rw [hUm_eq, hU_E2_U (-1) (-1)]; simp only [star_neg, star_one, neg_mul, neg_neg, one_mul, sub_self, zero_smul, zero_add]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination -(Complex.I * pauliZ i j / 2) * hβDiff + ((β.im : ℂ) * pauliZ i j) * Complex.I_mul_I
    have hVpE2Vp : Vp * E2 * Vpᴴ = (β.im : ℂ) • pauliZ := by
      rw [hVp_Um, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hStep : (α * star α) • (Um * E1 * E2 * (E1 * Umᴴ)) = -(Um * E2 * Umᴴ) := by
        rw [hα_mul_star, one_smul]
        calc Um * E1 * E2 * (E1 * Umᴴ) = Um * (E1 * E2 * E1) * Umᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Um * E2 * Umᴴ) := by rw [hE1_E2_E1, Matrix.mul_neg, Matrix.neg_mul]
      rw [hStep, hUmE2Um]; simp
    have hVmE2Vm : Vm * E2 * Vmᴴ = (-β.im : ℂ) • pauliZ := by
      rw [hVm_Up, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hStep : (α * star α) • (Up * E1 * E2 * (E1 * Upᴴ)) = -(Up * E2 * Upᴴ) := by
        rw [hα_mul_star, one_smul]
        calc Up * E1 * E2 * (E1 * Upᴴ) = Up * (E1 * E2 * E1) * Upᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Up * E2 * Upᴴ) := by rw [hE1_E2_E1, Matrix.mul_neg, Matrix.neg_mul]
      rw [hStep, hUpE2Up]; simp
    have hUpE2Um : Up * E2 * Umᴴ = E2p + (-Complex.I * (β.re : ℂ)) • pauliZ := by
      rw [hUp_eq, hUm_eq, hU_E2_U 1 (-1)]; simp only [star_neg, star_one, mul_neg, neg_mul, one_mul, mul_one]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(Complex.I * pauliZ i j / 2) * hβSum
    have hVpE2Vm : Vp * E2 * Vmᴴ = -E2p + (-Complex.I * (β.re : ℂ)) • pauliZ := by
      rw [hVp_Um, hVm_Up, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hStep : (α * star α) • (Um * E1 * E2 * (E1 * Upᴴ)) = -(Up * E2 * Umᴴ)ᴴ := by
        rw [hα_mul_star, one_smul]
        calc Um * E1 * E2 * (E1 * Upᴴ) = Um * (E1 * E2 * E1) * Upᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Um * E2 * Upᴴ) := by rw [hE1_E2_E1, Matrix.mul_neg, Matrix.neg_mul]
          _ = -(Up * E2 * Umᴴ)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                hE2_H, Matrix.mul_assoc]
      rw [hStep, hUpE2Um, Matrix.conjTranspose_add, hE2p_H, Matrix.conjTranspose_smul, pauliZ_conjTranspose,
        star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hB00 : G00 * E2 * G00ᴴ + G01 * E2 * G01ᴴ = (1 / 2 : ℂ) • (Up * E2 * Upᴴ + Vp * E2 * Vpᴴ) := by
      rw [hG00_uv, hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((Up * E2 * Upᴴ) i j + (Vp * E2 * Vpᴴ) i j - (Up * E2 * Vpᴴ) i j - (Vp * E2 * Upᴴ) i j) / 4 * Complex.I_mul_I
    have hB11 : G10 * E2 * G10ᴴ + G11 * E2 * G11ᴴ = (1 / 2 : ℂ) • (Um * E2 * Umᴴ + Vm * E2 * Vmᴴ) := by
      rw [hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((Um * E2 * Umᴴ) i j + (Vm * E2 * Vmᴴ) i j + (Um * E2 * Vmᴴ) i j + (Vm * E2 * Umᴴ) i j) / 4 * Complex.I_mul_I
    have hB01 : G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ = (-Complex.I / 2 : ℂ) • (Up * E2 * Umᴴ + Vp * E2 * Vmᴴ) := by
      rw [hG00_uv, hG01_uv, hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_sub, star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hB10 : G10 * E2 * G00ᴴ + G11 * E2 * G01ᴴ = (G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE2_H, Matrix.mul_assoc]
    have hB01_val : G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ = (-β.re : ℂ) • pauliZ := by
      rw [hB01, hUpE2Um, hVpE2Vm]; ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((β.re : ℂ) * pauliZ i j) * Complex.I_mul_I
    refine ⟨?_, ?_, hB01_val, ?_⟩
    · rw [hB00, hUpE2Up, hVpE2Vp]; ext i j; simp; ring
    · rw [hB11, hUmE2Um, hVmE2Vm]; ext i j; simp; ring
    · rw [hB10, hB01_val, Matrix.conjTranspose_smul, pauliZ_conjTranspose, star_neg, Complex.star_def, Complex.conj_ofReal]
  -- Clock decomposition of `(LA 0)ᴴ Z LA 0` and `(LA 1)ᴴ Z LA 1`:
  obtain ⟨w, hw1, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hwSq : w * w = 1 := by rcases hw1 with rfl | rfl <;> norm_num
  have hwStar : star w = w := by rcases hw1 with rfl | rfl <;> simp
  have hLA1H : (ctx.LA 1)ᴴ = w • (pauliZ * (ctx.LA 0)ᴴ * pauliZ) := by
    rw [hLA1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      pauliZ_conjTranspose, hwStar, Matrix.mul_assoc]
  let A0Z : QMat := (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0
  have hA0Z_H : A0Zᴴ = A0Z := by
    dsimp only [A0Z]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
  have hA0Z_Tr : A0Z.trace = 0 := by
    dsimp only [A0Z]; calc ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0).trace = (ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, pauliZ_trace]
  let mx : ℝ := ((A0Z * E1p).trace / 2).re
  let my : ℝ := ((A0Z * E2p).trace / 2).re
  let mz : ℝ := ((A0Z * pauliZ).trace / 2).re
  have hRealTr (P : QMat) (hPH : Pᴴ = P) : (((A0Z * P).trace / 2).re : ℂ) = (A0Z * P).trace / 2 := by
    have hSt : star (A0Z * P).trace = (A0Z * P).trace := by
      calc star (A0Z * P).trace = (A0Z * P)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
        _ = (P * A0Z).trace := by rw [Matrix.conjTranspose_mul, hA0Z_H, hPH]
        _ = (A0Z * P).trace := Matrix.trace_mul_comm _ _
    apply Complex.ext; rfl
    have hIm := congrArg Complex.im hSt; simp only [Complex.star_def, Complex.conj_im] at hIm
    simp [Complex.div_ofNat_im]; linarith
  have hA0Z_eq : A0Z = (mx : ℂ) • E1p + (my : ℂ) • E2p + (mz : ℂ) • pauliZ := by
    have h := hPauliP A0Z hA0Z_Tr
    rw [← hRealTr E1p hE1p_H, ← hRealTr E2p hE2p_H, ← hRealTr pauliZ pauliZ_conjTranspose] at h
    exact h
  have hmxmy_ne : mx ≠ 0 ∨ my ≠ 0 := by
    by_contra h0; push_neg at h0
    apply hNotP00; refine ⟨(mz : ℂ), ?_⟩
    change A0Z = (mz : ℂ) • pauliZ
    rw [hA0Z_eq, h0.1, h0.2]; simp
  have hA1Z_eq : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = (-mx : ℂ) • E1p + (-my : ℂ) • E2p + (mz : ℂ) • pauliZ := by
    calc (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1
        = (w * w) • (pauliZ * (ctx.LA 0)ᴴ * (pauliZ * pauliZ * pauliZ) * ctx.LA 0 * pauliZ) := by
          rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = pauliZ * A0Z * pauliZ := by rw [hwSq, one_smul, hZ3]; dsimp only [A0Z]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hA0Z_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZE1pZ, hZE2pZ, hZ3]
          ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  -- Helper: linear expansion of `Δ_0` and `Δ_1` on `c1 E1p + c2 E2p + c3 Z` after `sliceB`!
  have hSlice_Δ0_lin (c1 c2 c3 : ℂ) :
      sliceB ctx (G01ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G00 -
        G00ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G01) =
      (Complex.I * c1 * (β.re : ℂ)) • sliceB ctx 1 + (Complex.I * c2 * (β.im : ℂ) * (s : ℂ)) • sliceB ctx E1 := by
    have hExp :
        G01ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G00 -
        G00ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G01 =
        c1 • (G01ᴴ * E1p * G00 - G00ᴴ * E1p * G01) +
        c2 • (G01ᴴ * E2p * G00 - G00ᴴ * E2p * G01) +
        c3 • (G01ᴴ * pauliZ * G00 - G00ᴴ * pauliZ * G01) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hExp, hΔ0_E1p, hΔ0_E2p, hΔ0_Z, smul_zero, add_zero]
    simp only [sliceB_add, sliceB_smul, hZ0, smul_zero, add_zero, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSlice_Δ1_lin (c1 c2 c3 : ℂ) :
      sliceB ctx (G11ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G10 -
        G10ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G11) =
      (-(Complex.I * c1 * (β.re : ℂ))) • sliceB ctx 1 + (-(Complex.I * c2 * (β.im : ℂ) * (s : ℂ))) • sliceB ctx E1 := by
    have hExp :
        G11ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G10 -
        G10ᴴ * (c1 • E1p + c2 • E2p + c3 • pauliZ) * G11 =
        c1 • (G11ᴴ * E1p * G10 - G10ᴴ * E1p * G11) +
        c2 • (G11ᴴ * E2p * G10 - G10ᴴ * E2p * G11) +
        c3 • (G11ᴴ * pauliZ * G10 - G10ᴴ * pauliZ * G11) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hExp, hΔ1_E1p, hΔ1_E2p, hΔ1_Z, smul_zero, add_zero]
    simp only [sliceB_add, sliceB_smul, hZ0, smul_zero, add_zero, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  -- Linear independence helper: `sliceB ctx M1, sliceB ctx M2` are independent for any pair from `{1, E1, E2}`!
  have hIndep_E1_E2 : ∀ a b : ℂ, a • sliceB ctx E1 + b • sliceB ctx E2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    rw [← sliceB_smul, ← sliceB_smul, ← sliceB_add] at hab
    obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h _).mp hab
    have hTr1 : ((a • E1 + b • E2) * E1).trace = 2 * a := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hE1_Sq, hE2_E1, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, pauliZ_trace, smul_zero, smul_zero, add_zero]
      simp [Matrix.trace]; ring
    have hTr1' : ((c • pauliZ) * E1).trace = 0 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, hZ_E1, Matrix.trace_neg, Matrix.trace_smul, hE2_Tr,
        smul_zero, neg_zero, smul_zero]
    have ha0 : a = 0 := by rw [hc] at hTr1; linear_combination -(hTr1'.symm.trans hTr1) / 2
    have hTr2 : ((a • E1 + b • E2) * E2).trace = 2 * b := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hE1_E2, hE2_Sq, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_smul, pauliZ_trace,
        smul_zero, neg_zero, smul_zero, zero_add]
      simp [Matrix.trace]; ring
    have hTr2' : ((c • pauliZ) * E2).trace = 0 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, hZ_E2, Matrix.trace_smul, hE1_Tr, smul_zero, smul_zero]
    have hb0 : b = 0 := by rw [hc] at hTr2; linear_combination -(hTr2'.symm.trans hTr2) / 2
    exact ⟨ha0, hb0⟩
  have hIndep_1_E1 : ∀ a b : ℂ, a • sliceB ctx 1 + b • sliceB ctx E1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    rw [← sliceB_smul, ← sliceB_smul, ← sliceB_add] at hab
    obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h _).mp hab
    have hT0 : (a • (1 : QMat) + b • E1).trace = 2 * a := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hE1_Tr, smul_zero, add_zero]
      simp [Matrix.trace]; ring
    have ha0 : a = 0 := by
      rw [hc, Matrix.trace_smul, pauliZ_trace, smul_zero] at hT0; linear_combination -hT0 / 2
    have hT1 : ((a • (1 : QMat) + b • E1) * E1).trace = 2 * b := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hE1_Sq, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, hE1_Tr, smul_zero, zero_add]
      simp [Matrix.trace]; ring
    have hT1' : ((c • pauliZ) * E1).trace = 0 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, hZ_E1, Matrix.trace_neg, Matrix.trace_smul, hE2_Tr,
        smul_zero, neg_zero, smul_zero]
    have hb0 : b = 0 := by rw [hc] at hT1; linear_combination -(hT1'.symm.trans hT1) / 2
    exact ⟨ha0, hb0⟩
  -- **STEP 1:** `D * G` on `Xanti` at `OA = Z` gives `SZ + UB * SZ * UBᴴ = 0`!
  let SZ : QMat := (Complex.I * (mx : ℂ) * (β.re : ℂ)) • sliceB ctx 1 +
    (Complex.I * (my : ℂ) * (β.im : ℂ) * (s : ℂ)) • sliceB ctx E1
  have hSZ_add : SZ + UB * SZ * UBᴴ = 0 := by
    have hDG := c4_hAnn_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero pauliZ
    change sliceB ctx (G01ᴴ * A0Z * G00 - G00ᴴ * A0Z * G01) +
      UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) * G10 -
        G10ᴴ * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) * G11) * UBᴴ = 0 at hDG
    rw [hA0Z_eq, hA1Z_eq, hSlice_Δ0_lin, hSlice_Δ1_lin] at hDG
    have hNeg : (-(Complex.I * (-mx : ℂ) * (β.re : ℂ))) • sliceB ctx 1 +
        (-(Complex.I * (-my : ℂ) * (β.im : ℂ) * (s : ℂ))) • sliceB ctx E1 = SZ := by
      dsimp only [SZ]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hNeg] at hDG; exact hDG
  -- **STEP 2:** Prove `β.im = 0`!
  have hβIm0 : β.im = 0 := by
    by_contra hβimNe
    have hGDG_E2 := c4_hAnn_gH_mul_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero E2
    dsimp only at hGDG_E2
    change sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * (G00 * E2 * G00ᴴ + G01 * E2 * G01ᴴ) * ctx.LA 0) * G00 -
        G00ᴴ * ((ctx.LA 0)ᴴ * (G00 * E2 * G00ᴴ + G01 * E2 * G01ᴴ) * ctx.LA 0) * G01) +
      UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * (G10 * E2 * G10ᴴ + G11 * E2 * G11ᴴ) * ctx.LA 1) * G10 -
        G10ᴴ * ((ctx.LA 1)ᴴ * (G10 * E2 * G10ᴴ + G11 * E2 * G11ᴴ) * ctx.LA 1) * G11) * UBᴴ +
      UB * sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * (G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ) * ctx.LA 1) * G10 -
        G00ᴴ * ((ctx.LA 0)ᴴ * (G00 * E2 * G10ᴴ + G01 * E2 * G11ᴴ) * ctx.LA 1) * G11) +
      sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * (G10 * E2 * G00ᴴ + G11 * E2 * G01ᴴ) * ctx.LA 0) * G00 -
        G10ᴴ * ((ctx.LA 1)ᴴ * (G10 * E2 * G00ᴴ + G11 * E2 * G01ᴴ) * ctx.LA 0) * G01) * UBᴴ = 0 at hGDG_E2
    rw [hN_E2.1, hN_E2.2.1, hN_E2.2.2.1, hN_E2.2.2.2] at hGDG_E2
    have hLA01Z : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ := by
      rw [hLA1]; simp only [Matrix.mul_smul]
      calc w • ((ctx.LA 0)ᴴ * pauliZ * (pauliZ * ctx.LA 0 * pauliZ))
          = w • (((ctx.LA 0)ᴴ * (pauliZ * pauliZ) * ctx.LA 0) * pauliZ) := by simp only [Matrix.mul_assoc]
        _ = w • pauliZ := by rw [pauliZ_sq, Matrix.mul_one, (ctx.hLA_unit 0).1, Matrix.one_mul]
    have hLA10Z : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ := by
      have h := congrArg Matrix.conjTranspose hLA01Z
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
        pauliZ_conjTranspose, hwStar, Matrix.mul_assoc] using h
    have hT01 : sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * ((-β.re : ℂ) • pauliZ) * ctx.LA 1) * G10 -
        G00ᴴ * ((ctx.LA 0)ᴴ * ((-β.re : ℂ) • pauliZ) * ctx.LA 1) * G11) = 0 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hLA01Z, hΔ01_Z, sliceB_smul, hZ0, smul_zero]
    have hT10 : sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * ((-β.re : ℂ) • pauliZ) * ctx.LA 0) * G00 -
        G10ᴴ * ((ctx.LA 1)ᴴ * ((-β.re : ℂ) • pauliZ) * ctx.LA 0) * G01) = 0 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hLA10Z, hΔ10_Z, sliceB_smul, hZ0, smul_zero]
    rw [hT01, hT10, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero] at hGDG_E2
    have hT00 : sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * ((β.im : ℂ) • pauliZ) * ctx.LA 0) * G00 -
        G00ᴴ * ((ctx.LA 0)ᴴ * ((β.im : ℂ) • pauliZ) * ctx.LA 0) * G01) = (β.im : ℂ) • SZ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, sliceB_smul]
      change (β.im : ℂ) • sliceB ctx (G01ᴴ * A0Z * G00 - G00ᴴ * A0Z * G01) = (β.im : ℂ) • SZ
      rw [hA0Z_eq, hSlice_Δ0_lin]
    have hT11 : sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * ((-β.im : ℂ) • pauliZ) * ctx.LA 1) * G10 -
        G10ᴴ * ((ctx.LA 1)ᴴ * ((-β.im : ℂ) • pauliZ) * ctx.LA 1) * G11) = (-β.im : ℂ) • SZ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, sliceB_smul, hA1Z_eq, hSlice_Δ1_lin]
      congr 1; dsimp only [SZ]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hT00, hT11, Matrix.mul_smul, Matrix.smul_mul] at hGDG_E2
    have hSZ_sub : SZ - UB * SZ * UBᴴ = 0 := by
      have hFac : (β.im : ℂ) • (SZ - UB * SZ * UBᴴ) = 0 := by
        ext i j; have e := congrFun (congrFun hGDG_E2 i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e ⊢
        linear_combination e
      exact (smul_eq_zero.mp hFac).resolve_left (Complex.ofReal_ne_zero.mpr hβimNe)
    have hSZ0 : SZ = 0 := by
      ext i j; have e1 := congrFun (congrFun hSZ_add i) j; have e2 := congrFun (congrFun hSZ_sub i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination (e1 + e2) / 2
    obtain ⟨hC1, hC2⟩ := hIndep_1_E1 _ _ hSZ0
    have hmy0 : my = 0 := by
      have h1 : (my : ℂ) = 0 := by
        have hP : (Complex.I * (β.im : ℂ) * (s : ℂ)) * (my : ℂ) = 0 := by linear_combination hC2
        exact (mul_eq_zero.mp hP).resolve_left (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβimNe)) (Complex.ofReal_ne_zero.mpr hsNe))
      exact_mod_cast h1
    have hmxNe : mx ≠ 0 := hmxmy_ne.resolve_right (not_not.mpr hmy0)
    have hβRe0 : β.re = 0 := by
      have h1 : (β.re : ℂ) = 0 := by
        have hP : (Complex.I * (mx : ℂ)) * (β.re : ℂ) = 0 := by linear_combination hC1
        exact (mul_eq_zero.mp hP).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hmxNe))
      exact_mod_cast h1
    have hβImSq : β.im ^ 2 = 1 := by
      have h1 := congrArg Complex.re hβ_unit
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
        hβRe0, mul_zero, zero_sub, neg_mul, neg_neg] at h1
      linarith [sq β.im]
    -- `D * G` at `OA := LA 0 * E2p * (LA 0)ᴴ` gives `Commute UB (sliceB ctx E1)`!
    let OA_E2p : QMat := ctx.LA 0 * E2p * (ctx.LA 0)ᴴ
    have hOA_E2p_A0 : (ctx.LA 0)ᴴ * OA_E2p * ctx.LA 0 = E2p := by
      dsimp only [OA_E2p]
      calc (ctx.LA 0)ᴴ * (ctx.LA 0 * E2p * (ctx.LA 0)ᴴ) * ctx.LA 0
          = ((ctx.LA 0)ᴴ * ctx.LA 0) * E2p * ((ctx.LA 0)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = E2p := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
    have hOA_E2p_antiZ : pauliZ * OA_E2p * pauliZ = -OA_E2p := by
      have hTrZ : (OA_E2p * pauliZ).trace = 0 := by
        have hE1pE2p_tr : (E1p * E2p).trace = 0 := by rw [hE1p_E2p, Matrix.trace_neg, Matrix.trace_smul, pauliZ_trace, smul_zero, neg_zero]
        have hZE2p_tr : (pauliZ * E2p).trace = 0 := by rw [hZ_E2p, Matrix.trace_smul, hE1p_Tr, smul_zero]
        calc (OA_E2p * pauliZ).trace = (ctx.LA 0 * E2p * ((ctx.LA 0)ᴴ * pauliZ)).trace := by simp only [OA_E2p, Matrix.mul_assoc]
          _ = (((ctx.LA 0)ᴴ * pauliZ) * (ctx.LA 0 * E2p)).trace := Matrix.trace_mul_comm _ _
          _ = (A0Z * E2p).trace := by dsimp only [A0Z]; simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [hA0Z_eq, hmy0]; simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_mul,
                Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, hE1pE2p_tr, hZE2p_tr, smul_zero]
      have hTr0 : OA_E2p.trace = 0 := by
        dsimp only [OA_E2p]; calc (ctx.LA 0 * E2p * (ctx.LA 0)ᴴ).trace = ((ctx.LA 0)ᴴ * (ctx.LA 0 * E2p)).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.one_mul, hE2p_Tr]
      have hDiag : OA_E2p 0 0 = 0 ∧ OA_E2p 1 1 = 0 := by
        have h1 : OA_E2p 0 0 + OA_E2p 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr0
        have h2 : OA_E2p 0 0 - OA_E2p 1 1 = 0 := by
          have := hTrZ; simp [Matrix.trace, Matrix.mul_apply, pauliZ, Fin.sum_univ_two] at this; linear_combination this
        exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hDiag.1, hDiag.2]
    have hOA_E2p_A1 : (ctx.LA 1)ᴴ * OA_E2p * ctx.LA 1 = E2p := by
      calc (ctx.LA 1)ᴴ * OA_E2p * ctx.LA 1
          = (w * w) • (pauliZ * ((ctx.LA 0)ᴴ * (pauliZ * OA_E2p * pauliZ) * ctx.LA 0) * pauliZ) := by
            rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = -(pauliZ * E2p * pauliZ) := by
            rw [hwSq, one_smul, hOA_E2p_antiZ, Matrix.mul_neg, Matrix.neg_mul, hOA_E2p_A0, Matrix.mul_neg, Matrix.neg_mul]
        _ = E2p := by rw [hZE2pZ, neg_neg]
    have hCommE1 : Commute UB (sliceB ctx E1) := by
      have hDG2 := c4_hAnn_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero OA_E2p
      change sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * OA_E2p * ctx.LA 0) * G00 - G00ᴴ * ((ctx.LA 0)ᴴ * OA_E2p * ctx.LA 0) * G01) +
        UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * OA_E2p * ctx.LA 1) * G10 - G10ᴴ * ((ctx.LA 1)ᴴ * OA_E2p * ctx.LA 1) * G11) * UBᴴ = 0 at hDG2
      rw [hOA_E2p_A0, hOA_E2p_A1, hΔ0_E2p, hΔ1_E2p, sliceB_smul, sliceB_smul, Matrix.mul_smul, Matrix.smul_mul] at hDG2
      have hFac : (Complex.I * (β.im : ℂ) * (s : ℂ)) • (sliceB ctx E1 - UB * sliceB ctx E1 * UBᴴ) = 0 := by
        ext i j; have e := congrFun (congrFun hDG2 i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e ⊢
        linear_combination e
      have hSub0 : sliceB ctx E1 - UB * sliceB ctx E1 * UBᴴ = 0 :=
        (smul_eq_zero.mp hFac).resolve_left (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβimNe)) (Complex.ofReal_ne_zero.mpr hsNe))
      have hEq := sub_eq_zero.mp hSub0
      show UB * sliceB ctx E1 = sliceB ctx E1 * UB
      calc UB * sliceB ctx E1 = (UB * sliceB ctx E1 * UBᴴ) * UB := by
            rw [Matrix.mul_assoc (UB * sliceB ctx E1) UBᴴ UB, hUB_L, Matrix.mul_one]
        _ = sliceB ctx E1 * UB := by rw [← hEq]
    -- `Gᴴ * D * G` at `OA = Z` (with `β.re = 0`) forces `Commute UB (UB * sliceB E2 + sliceB E2 * UBᴴ)`!
    have hN_Z_bre0 :
        (G00 * pauliZ * G00ᴴ + G01 * pauliZ * G01ᴴ = (-β.im * x1 : ℂ) • E2p) ∧
        (G10 * pauliZ * G10ᴴ + G11 * pauliZ * G11ᴴ = (β.im * x1 : ℂ) • E2p) ∧
        (G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ = (β.im * s : ℂ) • (1 : QMat)) ∧
        (G10 * pauliZ * G00ᴴ + G11 * pauliZ * G01ᴴ = (β.im * s : ℂ) • (1 : QMat)) := by
      let bi : ℝ := β.im
      have hβEq : β = Complex.I * (bi : ℂ) := by apply Complex.ext <;> simp [bi, hβRe0]
      have hβSt : (starRingEnd ℂ) β = -(Complex.I * (bi : ℂ)) := by apply Complex.ext <;> simp [bi, hβRe0]
      have hUA_ZZ : UA * pauliZ * UAᴴ = (s : ℂ) • E1p + (x1 : ℂ) • pauliZ := by
        have h1 : UA * (UAᴴ * E1p * UA) * UAᴴ = E1p := by
          calc _ = (UA * UAᴴ) * E1p * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
            _ = E1p := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
        have h2 : UA * (UAᴴ * pauliZ * UA) * UAᴴ = pauliZ := by
          calc _ = (UA * UAᴴ) * pauliZ * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
            _ = pauliZ := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
        rw [hX1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h1
        rw [hUA_Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h2
        have hN : (x1 : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast _hx1s
        ext i j; have e1 := congrFun (congrFun h1 i) j; have e2 := congrFun (congrFun h2 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
        linear_combination (s : ℂ) * e1 + (x1 : ℂ) * e2 - (UA * pauliZ * UAᴴ) i j * hN
      have hU_Z_U (σ1 σ2 : ℂ) :
          ((cR : ℂ) • (((1 : QMat) + (σ1 * β) • E1p) * UA)) * pauliZ *
          ((cR : ℂ) • (((1 : QMat) + (σ2 * β) • E1p) * UA))ᴴ =
          (1 / 2 : ℂ) • (((s : ℂ) * (1 + σ1 * star σ2)) • E1p + ((x1 : ℂ) * (1 - σ1 * star σ2)) • pauliZ +
            ((s : ℂ) * (σ1 * β + star σ2 * star β)) • (1 : QMat) +
            (Complex.I * (x1 : ℂ) * (σ1 * β - star σ2 * star β)) • E2p) := by
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
          hE1p_H, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, map_mul,
          Matrix.mul_assoc]
        have h1 : UA * (pauliZ * UAᴴ) = (s : ℂ) • E1p + (x1 : ℂ) • pauliZ := by
          simpa [Matrix.mul_assoc] using hUA_ZZ
        have h2 : UA * (pauliZ * (UAᴴ * E1p)) = ((s : ℂ) • E1p + (x1 : ℂ) • pauliZ) * E1p := by
          calc _ = (UA * pauliZ * UAᴴ) * E1p := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hUA_ZZ]
        rw [h1, h2]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
        rw [hE1p3, hE1p_Z_E1p, hE1p_Sq, hE1p_Z, hZ_E1p]
        have hβ2 : β * (starRingEnd ℂ) β = 1 := by rw [mul_comm]; exact hβ_unit
        ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination
          (((s : ℂ) * (1 + σ1 * (starRingEnd ℂ) σ2) * E1p i j +
            (x1 : ℂ) * (1 - σ1 * (starRingEnd ℂ) σ2) * pauliZ i j +
            (s : ℂ) * (σ1 * β + (starRingEnd ℂ) σ2 * (starRingEnd ℂ) β) * (1 : QMat) i j +
            Complex.I * (x1 : ℂ) * (σ1 * β - (starRingEnd ℂ) σ2 * (starRingEnd ℂ) β) * E2p i j)) * hc2 +
          ((cR : ℂ) * (cR : ℂ) * σ1 * (starRingEnd ℂ) σ2 * ((s : ℂ) * E1p i j - (x1 : ℂ) * pauliZ i j)) * hβ2
      have hB00Z : G00 * pauliZ * G00ᴴ + G01 * pauliZ * G01ᴴ = (1 / 2 : ℂ) • (Up * pauliZ * Upᴴ + Vp * pauliZ * Vpᴴ) := by
        rw [hG00_uv, hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((Up * pauliZ * Upᴴ) i j + (Vp * pauliZ * Vpᴴ) i j - (Up * pauliZ * Vpᴴ) i j - (Vp * pauliZ * Upᴴ) i j) / 4 * Complex.I_mul_I
      have hB11Z : G10 * pauliZ * G10ᴴ + G11 * pauliZ * G11ᴴ = (1 / 2 : ℂ) • (Um * pauliZ * Umᴴ + Vm * pauliZ * Vmᴴ) := by
        rw [hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((Um * pauliZ * Umᴴ) i j + (Vm * pauliZ * Vmᴴ) i j + (Um * pauliZ * Vmᴴ) i j + (Vm * pauliZ * Umᴴ) i j) / 4 * Complex.I_mul_I
      have hB01Z : G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ = (-Complex.I / 2 : ℂ) • (Up * pauliZ * Umᴴ + Vp * pauliZ * Vmᴴ) := by
        rw [hG00_uv, hG01_uv, hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_sub, star_div₀, Complex.star_def, Complex.conj_I, star_one, star_ofNat,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hB10Z : G10 * pauliZ * G00ᴴ + G11 * pauliZ * G01ᴴ = (G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
      have hVpZVp : Vp * pauliZ * Vpᴴ = -(Um * pauliZ * Umᴴ) := by
        rw [hVp_Um, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hα_mul_star, one_smul]
        calc Um * E1 * pauliZ * (E1 * Umᴴ) = Um * (E1 * pauliZ * E1) * Umᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Um * pauliZ * Umᴴ) := by rw [hE1_Z_E1, Matrix.mul_neg, Matrix.neg_mul]
      have hVmZVm : Vm * pauliZ * Vmᴴ = -(Up * pauliZ * Upᴴ) := by
        rw [hVm_Up, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hα_mul_star, one_smul]
        calc Up * E1 * pauliZ * (E1 * Upᴴ) = Up * (E1 * pauliZ * E1) * Upᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Up * pauliZ * Upᴴ) := by rw [hE1_Z_E1, Matrix.mul_neg, Matrix.neg_mul]
      have hVpZVm : Vp * pauliZ * Vmᴴ = -(Um * pauliZ * Upᴴ) := by
        rw [hVp_Um, hVm_Up, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hα_mul_star, one_smul]
        calc Um * E1 * pauliZ * (E1 * Upᴴ) = Um * (E1 * pauliZ * E1) * Upᴴ := by simp only [Matrix.mul_assoc]
          _ = -(Um * pauliZ * Upᴴ) := by rw [hE1_Z_E1, Matrix.mul_neg, Matrix.neg_mul]
      have hB01Z_val : G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ = ((bi : ℂ) * (s : ℂ)) • (1 : QMat) := by
        rw [hB01Z, hVpZVm, hUp_eq, hUm_eq, hU_Z_U 1 (-1), hU_Z_U (-1) 1]
        have hS1 : star (1 : ℂ) = 1 := star_one _
        have hSm1 : star (-1 : ℂ) = -1 := by simp
        simp only [Complex.star_def] at hS1 hSm1 ⊢
        rw [hS1, hSm1, hβSt, hβEq]
        ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((bi : ℂ) * (s : ℂ) * (1 : QMat) i j) * Complex.I_mul_I
      refine ⟨?_, ?_, hB01Z_val, ?_⟩
      · rw [hB00Z, hVpZVp, hUp_eq, hUm_eq, hU_Z_U 1 1, hU_Z_U (-1) (-1)]
        have hS1 : star (1 : ℂ) = 1 := star_one _
        have hSm1 : star (-1 : ℂ) = -1 := by simp
        simp only [Complex.star_def] at hS1 hSm1 ⊢
        conv_lhs => rw [hS1, hSm1, hβSt, hβEq]
        ext i j; simp only [bi, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination ((β.im : ℂ) * (x1 : ℂ) * E2p i j) * Complex.I_mul_I
      · rw [hB11Z, hVmZVm, hUp_eq, hUm_eq, hU_Z_U 1 1, hU_Z_U (-1) (-1)]
        have hS1 : star (1 : ℂ) = 1 := star_one _
        have hSm1 : star (-1 : ℂ) = -1 := by simp
        simp only [Complex.star_def] at hS1 hSm1 ⊢
        conv_lhs => rw [hS1, hSm1, hβSt, hβEq]
        ext i j; simp only [bi, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -((β.im : ℂ) * (x1 : ℂ) * E2p i j) * Complex.I_mul_I
      · rw [hB10Z, hB01Z_val, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    -- Plug `hN_Z_bre0` into `c4_hAnn_gH_mul_D_mul_g_Xanti` at `OA = Z`!
    have hGDG_Z := c4_hAnn_gH_mul_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero pauliZ
    dsimp only at hGDG_Z
    change sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * (G00 * pauliZ * G00ᴴ + G01 * pauliZ * G01ᴴ) * ctx.LA 0) * G00 -
        G00ᴴ * ((ctx.LA 0)ᴴ * (G00 * pauliZ * G00ᴴ + G01 * pauliZ * G01ᴴ) * ctx.LA 0) * G01) +
      UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * (G10 * pauliZ * G10ᴴ + G11 * pauliZ * G11ᴴ) * ctx.LA 1) * G10 -
        G10ᴴ * ((ctx.LA 1)ᴴ * (G10 * pauliZ * G10ᴴ + G11 * pauliZ * G11ᴴ) * ctx.LA 1) * G11) * UBᴴ +
      UB * sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * (G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ) * ctx.LA 1) * G10 -
        G00ᴴ * ((ctx.LA 0)ᴴ * (G00 * pauliZ * G10ᴴ + G01 * pauliZ * G11ᴴ) * ctx.LA 1) * G11) +
      sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * (G10 * pauliZ * G00ᴴ + G11 * pauliZ * G01ᴴ) * ctx.LA 0) * G00 -
        G10ᴴ * ((ctx.LA 1)ᴴ * (G10 * pauliZ * G00ᴴ + G11 * pauliZ * G01ᴴ) * ctx.LA 0) * G01) * UBᴴ = 0 at hGDG_Z
    rw [hN_Z_bre0.1, hN_Z_bre0.2.1, hN_Z_bre0.2.2.1, hN_Z_bre0.2.2.2] at hGDG_Z
    let B0 : QMat := (ctx.LA 0)ᴴ * E2p * ctx.LA 0
    have hB0Tr : B0.trace = 0 := by
      dsimp only [B0]; calc ((ctx.LA 0)ᴴ * E2p * ctx.LA 0).trace = (ctx.LA 0 * ((ctx.LA 0)ᴴ * E2p)).trace := Matrix.trace_mul_comm _ _
        _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, hE2p_Tr]
    let y1 : ℂ := (B0 * E1p).trace / 2
    let y2 : ℂ := (B0 * E2p).trace / 2
    let y3 : ℂ := (B0 * pauliZ).trace / 2
    have hB0Eq : B0 = y1 • E1p + y2 • E2p + y3 • pauliZ := hPauliP B0 hB0Tr
    have hB1Eq : (ctx.LA 1)ᴴ * E2p * ctx.LA 1 = y1 • E1p + y2 • E2p + (-y3) • pauliZ := by
      calc (ctx.LA 1)ᴴ * E2p * ctx.LA 1
          = (w * w) • (pauliZ * ((ctx.LA 0)ᴴ * (pauliZ * E2p * pauliZ) * ctx.LA 0) * pauliZ) := by
            rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = -(pauliZ * B0 * pauliZ) := by
            rw [hwSq, one_smul, hZE2pZ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
        _ = _ := by
            rw [hB0Eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              hZE1pZ, hZE2pZ, hZ3]
            ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hLA01 : (ctx.LA 0)ᴴ * ctx.LA 1 = (w * (mz : ℂ)) • (1 : QMat) + (w * Complex.I * (mx : ℂ)) • E2p := by
      rw [hLA1]; simp only [Matrix.mul_smul]
      calc w • ((ctx.LA 0)ᴴ * (pauliZ * ctx.LA 0 * pauliZ))
          = w • (A0Z * pauliZ) := by dsimp only [A0Z]; simp only [Matrix.mul_assoc]
        _ = w • (((mx : ℂ) • E1p + (mz : ℂ) • pauliZ) * pauliZ) := by rw [hA0Z_eq, hmy0]; simp
        _ = _ := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hE1p_Z, pauliZ_sq]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hLA10 : (ctx.LA 1)ᴴ * ctx.LA 0 = (w * (mz : ℂ)) • (1 : QMat) + (-(w * Complex.I * (mx : ℂ))) • E2p := by
      have h := congrArg Matrix.conjTranspose hLA01
      have hL : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ = (ctx.LA 1)ᴴ * ctx.LA 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hL] at h; rw [h]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hE2p_H,
        star_mul', hwStar, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hβIm2C : (β.im : ℂ) * (β.im : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hβImSq : β.im * β.im = 1)
    have hZ00 : sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * ((-β.im * x1 : ℂ) • E2p) * ctx.LA 0) * G00 -
        G00ᴴ * ((ctx.LA 0)ᴴ * ((-β.im * x1 : ℂ) • E2p) * ctx.LA 0) * G01) =
        (-(Complex.I * (x1 : ℂ) * (s : ℂ) * y2)) • sliceB ctx E1 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, sliceB_smul]
      change (-β.im * x1 : ℂ) • sliceB ctx (G01ᴴ * B0 * G00 - G00ᴴ * B0 * G01) = _
      rw [hB0Eq, hSlice_Δ0_lin, hβRe0]; simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_add, smul_smul]
      congr 1; linear_combination -(Complex.I * (x1 : ℂ) * (s : ℂ) * y2) * hβIm2C
    have hZ11 : sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * ((β.im * x1 : ℂ) • E2p) * ctx.LA 1) * G10 -
        G10ᴴ * ((ctx.LA 1)ᴴ * ((β.im * x1 : ℂ) • E2p) * ctx.LA 1) * G11) =
        (-(Complex.I * (x1 : ℂ) * (s : ℂ) * y2)) • sliceB ctx E1 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, sliceB_smul, hB1Eq, hSlice_Δ1_lin, hβRe0]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, zero_add, smul_smul]
      congr 1; linear_combination -(Complex.I * (x1 : ℂ) * (s : ℂ) * y2) * hβIm2C
    have hZ01 : sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * ((β.im * s : ℂ) • (1 : QMat)) * ctx.LA 1) * G10 -
        G00ᴴ * ((ctx.LA 0)ᴴ * ((β.im * s : ℂ) • (1 : QMat)) * ctx.LA 1) * G11) =
        (Complex.I * w * (s : ℂ) * (x1 : ℂ) * (mz : ℂ)) • sliceB ctx E1 +
        (-(Complex.I * w * (s : ℂ) * (β.im : ℂ) * (mx : ℂ))) • sliceB ctx E2 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← smul_sub, sliceB_smul, hLA01]
      have hSplit :
          G01ᴴ * ((w * (mz : ℂ)) • (1 : QMat) + (w * Complex.I * (mx : ℂ)) • E2p) * G10 -
          G00ᴴ * ((w * (mz : ℂ)) • (1 : QMat) + (w * Complex.I * (mx : ℂ)) • E2p) * G11 =
          (w * (mz : ℂ)) • (G01ᴴ * (1 : QMat) * G10 - G00ᴴ * (1 : QMat) * G11) +
          (w * Complex.I * (mx : ℂ)) • (G01ᴴ * E2p * G10 - G00ᴴ * E2p * G11) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hSplit, hΔ01_I, hΔ01_E2p, hβRe0]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, zero_smul, zero_sub, smul_neg,
        sliceB_add, hSliceB_neg, sliceB_smul, smul_add, smul_neg, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (Complex.I * w * (s : ℂ) * (x1 : ℂ) * (mz : ℂ) * sliceB ctx E1 i j) * hβIm2C
    have hZ10 : sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * ((β.im * s : ℂ) • (1 : QMat)) * ctx.LA 0) * G00 -
        G10ᴴ * ((ctx.LA 1)ᴴ * ((β.im * s : ℂ) • (1 : QMat)) * ctx.LA 0) * G01) =
        (Complex.I * w * (s : ℂ) * (x1 : ℂ) * (mz : ℂ)) • sliceB ctx E1 +
        (-(Complex.I * w * (s : ℂ) * (β.im : ℂ) * (mx : ℂ))) • sliceB ctx E2 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← smul_sub, sliceB_smul, hLA10]
      have hSplit :
          G11ᴴ * ((w * (mz : ℂ)) • (1 : QMat) + (-(w * Complex.I * (mx : ℂ))) • E2p) * G00 -
          G10ᴴ * ((w * (mz : ℂ)) • (1 : QMat) + (-(w * Complex.I * (mx : ℂ))) • E2p) * G01 =
          (w * (mz : ℂ)) • (G11ᴴ * (1 : QMat) * G00 - G10ᴴ * (1 : QMat) * G01) +
          (-(w * Complex.I * (mx : ℂ))) • (G11ᴴ * E2p * G00 - G10ᴴ * E2p * G01) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hSplit, hΔ10_I, hΔ10_E2p, hβRe0]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, zero_smul, zero_add,
        sliceB_add, sliceB_smul, smul_add, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (Complex.I * w * (s : ℂ) * (x1 : ℂ) * (mz : ℂ) * sliceB ctx E1 i j) * hβIm2C
    rw [hZ00, hZ11, hZ01, hZ10] at hGDG_Z
    let k1 : ℂ := -(Complex.I * (x1 : ℂ) * (s : ℂ) * y2)
    let k2 : ℂ := Complex.I * w * (s : ℂ) * (x1 : ℂ) * (mz : ℂ)
    let k3 : ℂ := Complex.I * w * (s : ℂ) * (β.im : ℂ) * (mx : ℂ)
    have hk3Ne : k3 ≠ 0 := by
      have hwNe : w ≠ 0 := by rcases hw1 with rfl | rfl <;> norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hwNe)
        (Complex.ofReal_ne_zero.mpr hsNe)) (Complex.ofReal_ne_zero.mpr hβimNe)) (Complex.ofReal_ne_zero.mpr hmxNe)
    have hExpr : k3 • (UB * sliceB ctx E2 + sliceB ctx E2 * UBᴴ) =
        (2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1) := by
      have hConjE1 : UB * sliceB ctx E1 * UBᴴ = sliceB ctx E1 := by
        rw [hCommE1.eq, Matrix.mul_assoc, hUB_R, Matrix.mul_one]
      have hCommH : sliceB ctx E1 * UBᴴ = UBᴴ * sliceB ctx E1 := by
        calc sliceB ctx E1 * UBᴴ = (UBᴴ * UB) * sliceB ctx E1 * UBᴴ := by rw [hUB_L, Matrix.one_mul]
          _ = UBᴴ * (UB * sliceB ctx E1 * UBᴴ) := by simp only [Matrix.mul_assoc]
          _ = UBᴴ * sliceB ctx E1 := by rw [hConjE1]
      have hEq := hGDG_Z
      change k1 • sliceB ctx E1 + UB * (k1 • sliceB ctx E1) * UBᴴ +
        UB * (k2 • sliceB ctx E1 + (-k3) • sliceB ctx E2) +
        (k2 • sliceB ctx E1 + (-k3) • sliceB ctx E2) * UBᴴ = 0 at hEq
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hConjE1, hCommH] at hEq
      simp only [Matrix.add_mul]
      ext i j; have e := congrFun (congrFun hEq i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e ⊢
      linear_combination -e
    have hCommRHS : Commute UB ((2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1)) := by
      show UB * ((2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1)) =
        ((2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1)) * UB
      have hUadd : UB * (UB + UBᴴ) = (UB + UBᴴ) * UB := by
        rw [Matrix.mul_add, Matrix.add_mul, hUB_R, hUB_L]
      have hT : UB * ((UB + UBᴴ) * sliceB ctx E1) = (UB + UBᴴ) * sliceB ctx E1 * UB := by
        calc UB * ((UB + UBᴴ) * sliceB ctx E1) = (UB * (UB + UBᴴ)) * sliceB ctx E1 := (Matrix.mul_assoc _ _ _).symm
          _ = ((UB + UBᴴ) * UB) * sliceB ctx E1 := by rw [hUadd]
          _ = (UB + UBᴴ) * (UB * sliceB ctx E1) := Matrix.mul_assoc _ _ _
          _ = (UB + UBᴴ) * (sliceB ctx E1 * UB) := by rw [hCommE1.eq]
          _ = (UB + UBᴴ) * sliceB ctx E1 * UB := (Matrix.mul_assoc _ _ _).symm
      calc UB * ((2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1))
          = (2 * k1) • (UB * sliceB ctx E1) + k2 • (UB * ((UB + UBᴴ) * sliceB ctx E1)) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
        _ = (2 * k1) • (sliceB ctx E1 * UB) + k2 • ((UB + UBᴴ) * sliceB ctx E1 * UB) := by
            rw [hCommE1.eq, hT]
        _ = ((2 * k1) • sliceB ctx E1 + k2 • ((UB + UBᴴ) * sliceB ctx E1)) * UB := by
            symm; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hCommAdd : Commute UB (UB * sliceB ctx E2 + sliceB ctx E2 * UBᴴ) := by
      have h1 : UB * (k3 • (UB * sliceB ctx E2 + sliceB ctx E2 * UBᴴ)) =
          (k3 • (UB * sliceB ctx E2 + sliceB ctx E2 * UBᴴ)) * UB := by
        rw [hExpr]; exact hCommRHS.eq
      rw [Matrix.mul_smul, Matrix.smul_mul] at h1
      exact smul_right_injective _ hk3Ne h1
    have hCommE2 : Commute UB (sliceB ctx E2) := su2_commute_of_commute_add_conj UB (sliceB ctx E2) hUB_L hUB_det hCommAdd
    obtain ⟨c, hc⟩ := c4_commute_two_sliceB_imp_scalar ctx h UB (sliceB ctx E1) (sliceB ctx E2)
      ((h.sliceB _).mpr (sliceB_mem_sliceSubspaceB ctx h E1))
      ((h.sliceB _).mpr (sliceB_mem_sliceSubspaceB ctx h E2))
      hIndep_E1_E2 hCommE1 hCommE2
    exact hUB_ns c hc
  -- **STEP 3:** Now `β.im = 0` (`β.re = ±1`), prove `mx = 0` and `x1 = 0`!
  have hβReSq : β.re ^ 2 = 1 := by
    have h1 := congrArg Complex.re hβ_unit
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      hβIm0, mul_zero, sub_zero] at h1
    linarith [sq β.re]
  have hβReNe : β.re ≠ 0 := fun h0 => by rw [h0] at hβReSq; norm_num at hβReSq
  have hmx0 : mx = 0 := by
    have hSZ_eq : SZ = (Complex.I * (mx : ℂ) * (β.re : ℂ)) • sliceB ctx 1 := by
      dsimp only [SZ]; rw [hβIm0]; simp
    have hTr := congrArg Matrix.trace hSZ_add
    rw [hSZ_eq, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_zero] at hTr
    have hTrConj : (UB * sliceB ctx 1 * UBᴴ).trace = (sliceB ctx 1).trace := by
      calc (UB * sliceB ctx 1 * UBᴴ).trace = (UBᴴ * (UB * sliceB ctx 1)).trace := Matrix.trace_mul_comm _ _
        _ = (sliceB ctx 1).trace := by rw [← Matrix.mul_assoc, hUB_L, Matrix.one_mul]
    rw [hTrConj, sliceB_one_trace ctx, smul_eq_mul, mul_one] at hTr
    have hP : (2 * Complex.I * (β.re : ℂ)) * (mx : ℂ) = 0 := by linear_combination hTr
    have hmxC : (mx : ℂ) = 0 :=
      (mul_eq_zero.mp hP).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hβReNe))
    exact_mod_cast hmxC
  have hTrE1p0 : (A0Z * E1p).trace = 0 := by
    have h := hRealTr E1p hE1p_H
    rw [show ((A0Z * E1p).trace / 2).re = mx from rfl, hmx0] at h
    simp only [Complex.ofReal_zero] at h; linear_combination -2 * h
  have hComm1 : Commute UB (sliceB ctx 1) := by
    let OA_E1p : QMat := ctx.LA 0 * E1p * (ctx.LA 0)ᴴ
    have hA0 : (ctx.LA 0)ᴴ * OA_E1p * ctx.LA 0 = E1p := by
      dsimp only [OA_E1p]
      calc (ctx.LA 0)ᴴ * (ctx.LA 0 * E1p * (ctx.LA 0)ᴴ) * ctx.LA 0
          = ((ctx.LA 0)ᴴ * ctx.LA 0) * E1p * ((ctx.LA 0)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = E1p := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
    have hAntiZ : pauliZ * OA_E1p * pauliZ = -OA_E1p := by
      have hTrZ : (OA_E1p * pauliZ).trace = 0 := by
        calc (OA_E1p * pauliZ).trace = (ctx.LA 0 * E1p * ((ctx.LA 0)ᴴ * pauliZ)).trace := by simp only [OA_E1p, Matrix.mul_assoc]
          _ = (((ctx.LA 0)ᴴ * pauliZ) * (ctx.LA 0 * E1p)).trace := Matrix.trace_mul_comm _ _
          _ = (A0Z * E1p).trace := by dsimp only [A0Z]; simp only [Matrix.mul_assoc]
          _ = 0 := hTrE1p0
      have hTr0 : OA_E1p.trace = 0 := by
        dsimp only [OA_E1p]; calc (ctx.LA 0 * E1p * (ctx.LA 0)ᴴ).trace = ((ctx.LA 0)ᴴ * (ctx.LA 0 * E1p)).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.one_mul, hE1p_Tr]
      have hDiag : OA_E1p 0 0 = 0 ∧ OA_E1p 1 1 = 0 := by
        have h1 : OA_E1p 0 0 + OA_E1p 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr0
        have h2 : OA_E1p 0 0 - OA_E1p 1 1 = 0 := by
          have := hTrZ; simp [Matrix.trace, Matrix.mul_apply, pauliZ, Fin.sum_univ_two] at this; linear_combination this
        exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hDiag.1, hDiag.2]
    have hA1 : (ctx.LA 1)ᴴ * OA_E1p * ctx.LA 1 = E1p := by
      calc (ctx.LA 1)ᴴ * OA_E1p * ctx.LA 1
          = (w * w) • (pauliZ * ((ctx.LA 0)ᴴ * (pauliZ * OA_E1p * pauliZ) * ctx.LA 0) * pauliZ) := by
            rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = -(pauliZ * E1p * pauliZ) := by
            rw [hwSq, one_smul, hAntiZ, Matrix.mul_neg, Matrix.neg_mul, hA0, Matrix.mul_neg, Matrix.neg_mul]
        _ = E1p := by rw [hZE1pZ, neg_neg]
    have hDG1 := c4_hAnn_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero OA_E1p
    change sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * OA_E1p * ctx.LA 0) * G00 - G00ᴴ * ((ctx.LA 0)ᴴ * OA_E1p * ctx.LA 0) * G01) +
      UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * OA_E1p * ctx.LA 1) * G10 - G10ᴴ * ((ctx.LA 1)ᴴ * OA_E1p * ctx.LA 1) * G11) * UBᴴ = 0 at hDG1
    rw [hA0, hA1, hΔ0_E1p, hΔ1_E1p] at hDG1
    simp only [sliceB_add, sliceB_smul, hZ0, smul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul] at hDG1
    have hFac : (Complex.I * (β.re : ℂ)) • (sliceB ctx 1 - UB * sliceB ctx 1 * UBᴴ) = 0 := by
      ext i j; have e := congrFun (congrFun hDG1 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e ⊢
      linear_combination e
    have hSub0 : sliceB ctx 1 - UB * sliceB ctx 1 * UBᴴ = 0 :=
      (smul_eq_zero.mp hFac).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβReNe))
    have hEq := sub_eq_zero.mp hSub0
    show UB * sliceB ctx 1 = sliceB ctx 1 * UB
    calc UB * sliceB ctx 1 = (UB * sliceB ctx 1 * UBᴴ) * UB := by
          rw [Matrix.mul_assoc (UB * sliceB ctx 1) UBᴴ UB, hUB_L, Matrix.mul_one]
      _ = sliceB ctx 1 * UB := by rw [← hEq]
  have hx10 : x1 = 0 := by
    by_contra hx1Ne
    have hDGI := c4_hAnn_D_mul_g_Xanti ctx h g hg u v huv hu0 hv1 hBlockZero (1 : QMat)
    change sliceB ctx (G01ᴴ * ((ctx.LA 0)ᴴ * (1 : QMat) * ctx.LA 0) * G00 - G00ᴴ * ((ctx.LA 0)ᴴ * (1 : QMat) * ctx.LA 0) * G01) +
      UB * sliceB ctx (G11ᴴ * ((ctx.LA 1)ᴴ * (1 : QMat) * ctx.LA 1) * G10 - G10ᴴ * ((ctx.LA 1)ᴴ * (1 : QMat) * ctx.LA 1) * G11) * UBᴴ = 0 at hDGI
    have hLA0I : (ctx.LA 0)ᴴ * (1 : QMat) * ctx.LA 0 = 1 := by rw [Matrix.mul_one, (ctx.hLA_unit 0).1]
    have hLA1I : (ctx.LA 1)ᴴ * (1 : QMat) * ctx.LA 1 = 1 := by rw [Matrix.mul_one, (ctx.hLA_unit 1).1]
    rw [hLA0I, hLA1I, hΔ0_I, hΔ1_I, sliceB_smul, sliceB_smul, Matrix.mul_smul, Matrix.smul_mul] at hDGI
    have hFac : (Complex.I * (β.re : ℂ) * (x1 : ℂ)) • (sliceB ctx E1 - UB * sliceB ctx E1 * UBᴴ) = 0 := by
      ext i j; have e := congrFun (congrFun hDGI i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e ⊢
      linear_combination e
    have hSub0 : sliceB ctx E1 - UB * sliceB ctx E1 * UBᴴ = 0 :=
      (smul_eq_zero.mp hFac).resolve_left (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβReNe)) (Complex.ofReal_ne_zero.mpr hx1Ne))
    have hCommE1 : Commute UB (sliceB ctx E1) := by
      have hEq := sub_eq_zero.mp hSub0
      show UB * sliceB ctx E1 = sliceB ctx E1 * UB
      calc UB * sliceB ctx E1 = (UB * sliceB ctx E1 * UBᴴ) * UB := by
            rw [Matrix.mul_assoc (UB * sliceB ctx E1) UBᴴ UB, hUB_L, Matrix.mul_one]
        _ = sliceB ctx E1 * UB := by rw [← hEq]
    obtain ⟨c, hc⟩ := c4_commute_two_sliceB_imp_scalar ctx h UB (sliceB ctx 1) (sliceB ctx E1)
      ((h.sliceB _).mpr (sliceB_mem_sliceSubspaceB ctx h 1))
      ((h.sliceB _).mpr (sliceB_mem_sliceSubspaceB ctx h E1))
      hIndep_1_E1 hComm1 hCommE1
    exact hUB_ns c hc
  exact ⟨hβIm0, hx10, hTrE1p0⟩

end Section3AM2Stage3C4

/-! ## Section 3B: `C4A` Stage 1 + Dual Stage 3 → Full `Br2` Clifford Package -/

section Section3BBr2Package

private structure Br2Data (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (u v : Bus B) where
  hBlockZero : ∀ (a1 a2 : Qubit) (m1 m2 : Bus B),
    ((m1 ∈ ({u, v} : Finset (Bus B)) ∧ m2 ∉ ({u, v} : Finset (Bus B))) ∨
     (m1 ∉ ({u, v} : Finset (Bus B)) ∧ m2 ∈ ({u, v} : Finset (Bus B)))) →
    g (a1, m1) (a2, m2) = 0
  E1p : QMat
  E2p : QMat
  OA_E : QMat
  aR : ℝ
  bR : ℝ
  s : ℝ
  my : ℝ
  mz : ℝ
  haRSq : aR ^ 2 = 1
  hbRSq : bR ^ 2 = 1
  hsSq : s ^ 2 = 1
  hmyNe : my ≠ 0
  hE1p_H : E1pᴴ = E1p
  hE2p_H : E2pᴴ = E2p
  hA0Z : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = (my : ℂ) • E2p + (mz : ℂ) • pauliZ
  hA1Z : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = (-(my : ℂ)) • E2p + (mz : ℂ) • pauliZ
  hA0E : (ctx.LA 0)ᴴ * OA_E * ctx.LA 0 = E1p
  hA1E : (ctx.LA 1)ᴴ * OA_E * ctx.LA 1 = E1p
  h00_E1p_01 : (siteBlock g u u)ᴴ * E1p * (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v) =
    (-Complex.I / 2 : ℂ) • ((bR : ℂ) • (1 : QMat) + (s : ℂ) • pauliZ)
  h10_E1p_11 : ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u)ᴴ * E1p * siteBlock g v v =
    (Complex.I / 2 : ℂ) • ((bR : ℂ) • (1 : QMat) - (s : ℂ) • pauliZ)
  h00_E1p_00 : (siteBlock g u u)ᴴ * E1p * siteBlock g u u = 0
  h10_E1p_10 : ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u)ᴴ * E1p *
    ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u) = 0
  h01_E1p_01 : (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v)ᴴ * E1p *
    (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v) = 0
  h11_E1p_11 : (siteBlock g v v)ᴴ * E1p * siteBlock g v v = 0
  h00_E2p_01 : (siteBlock g u u)ᴴ * E2p * (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v) =
    (-(aR : ℂ) / 2) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ)
  h10_E2p_11 : ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u)ᴴ * E2p * siteBlock g v v =
    ((aR : ℂ) / 2) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) - pauliZ)
  h00_Z_sum : (siteBlock g u u)ᴴ * pauliZ * siteBlock g u u +
    ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u)ᴴ * pauliZ *
    ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u) = (-(aR : ℂ) * (s : ℂ)) • (1 : QMat)
  h01_Z_sum : (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v)ᴴ * pauliZ *
    (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v) +
    (siteBlock g v v)ᴴ * pauliZ * siteBlock g v v = ((aR : ℂ) * (s : ℂ)) • (1 : QMat)
  h00_Z_01 : (siteBlock g u u)ᴴ * pauliZ * (star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g u v) = 0
  h10_Z_11 : ((h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u)ᴴ * pauliZ * siteBlock g v v = 0

/-- Stage 1 block-preservation for any non-symmetric `g ∈ ctx.G` on `edgeCount = 1`! -/
private lemma c4a_edge1_nonsym_preserves_edge
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1) (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : h.H u v ≠ 0)
    (hNotSym : ∃ O₀ : QMat,
      h.H u v • siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u ≠
      h.H v u • siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    g * siteSupport ({u, v} : Finset (Bus B)) = siteSupport ({u, v} : Finset (Bus B)) * g := by
  have huv_ne : u ≠ v := fun hEq => huv (hEq ▸ h.diagonal_zero u)
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hZeroAll := c4a_zeroOffPhaseA ctx h hOne hNotP00 hNotP11 hP01
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    obtain ⟨u0, v0, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  let S : Finset (Bus B) := {u, v}
  have hCutS : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0 := by
    intro O m1 m2 hCut
    have hne : m1 ≠ m2 := by
      rintro rfl; rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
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
  have hNoOut : ∀ x : Bus B, x ∉ S → dQ x ≠ 1 := by
    intro x hxOut hdx1
    have hCutX : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ ({x} : Finset (Bus B)) ∧ m2 ∉ ({x} : Finset (Bus B)) ∨
         m1 ∉ ({x} : Finset (Bus B)) ∧ m2 ∈ ({x} : Finset (Bus B))) →
        siteBlock (gᴴᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) m1 m2 = 0 := by
      intro O m1 m2 hCut
      have hne : m1 ≠ m2 := by
        rintro rfl; rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single x]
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
    obtain ⟨w0, hw0, hR0Ray⟩ := m2_rank1_proj_ray R0 hR0H hR0I hR0T
    obtain ⟨y0, hy0, hQ0Ray⟩ := m2_rank1_proj_ray Q0 hQ0H hQ0I hQ0T
    obtain ⟨w1, hw1, hR1Ray⟩ := m2_rank1_proj_ray R1 hR1H hR1I hR1T
    obtain ⟨y1, hy1, hQ1Ray⟩ := m2_rank1_proj_ray Q1 hQ1H hQ1I hQ1T
    obtain ⟨U0, hU0⟩ := m2_rank1_block_factor g w0 y0 hw0 hy0 (by rw [← hR0Ray, ← hQ0Ray]; exact hR0MapFwd)
    obtain ⟨U1, hU1⟩ := m2_rank1_block_factor g w1 y1 hw1 hy1 (by rw [← hR1Ray, ← hQ1Ray]; exact hR1MapFwd)
    obtain ⟨O₀, hO₀Ne⟩ := hNotSym
    apply hO₀Ne
    have hOnSiteH (M : CMatrix (Bus B) (Bus B)) (hM : Mᴴ = M) : (onSite M)ᴴ = onSite M := by
      simp [onSite, Matrix.conjTranspose_kronecker, hM]
    have hCross01 : onSite R0 * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R1 = 0 := by
      have hQ01 : Q0 * Q1 = 0 := by simp only [Q1, Matrix.mul_sub, hQ0MulQ, hQ0I, sub_self]
      calc onSite R0 * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R1
          = (g * onSite R0)ᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * onSite R1) := by
            rw [Matrix.conjTranspose_mul, hOnSiteH R0 hR0H.eq]; simp only [Matrix.mul_assoc]
        _ = (onSite Q0 * g)ᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (onSite Q1 * g) := by
            rw [hR0MapFwd, hR1MapFwd]
        _ = gᴴ * (onSite Q0 * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q1) * g := by
            rw [Matrix.conjTranspose_mul, hOnSiteH Q0 hQ0H.eq]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hMid : onSite Q0 * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q1 = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQ01, Matrix.kronecker_zero]
            rw [hMid, Matrix.mul_zero, Matrix.zero_mul]
    have hCross10 : onSite R1 * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R0 = 0 := by
      have hQ10 : Q1 * Q0 = 0 := by simp only [Q1, Matrix.sub_mul, hQMulQ0, hQ0I, sub_self]
      calc onSite R1 * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite R0
          = (g * onSite R1)ᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * onSite R0) := by
            rw [Matrix.conjTranspose_mul, hOnSiteH R1 hR1H.eq]; simp only [Matrix.mul_assoc]
        _ = (onSite Q1 * g)ᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (onSite Q0 * g) := by
            rw [hR0MapFwd, hR1MapFwd]
        _ = gᴴ * (onSite Q1 * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q0) * g := by
            rw [Matrix.conjTranspose_mul, hOnSiteH Q1 hQ1H.eq]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hMid : onSite Q1 * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * onSite Q0 = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQ10, Matrix.kronecker_zero]
            rw [hMid, Matrix.mul_zero, Matrix.zero_mul]
    have hDecomp : onSite PS * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite PS =
        (U0ᴴ * O₀ * U0) ⊗ₖ R0 + (U1ᴴ * O₀ * U1) ⊗ₖ R1 := by
      have hSum : onSite PS = onSite R0 + onSite R1 := by simp only [R1, onSite, kronecker_sub, add_sub_cancel]
      rw [hSum]; simp only [Matrix.add_mul, Matrix.mul_add, hCross01, hCross10, add_zero, zero_add]
      rw [hR0Ray, hR1Ray, hU0 O₀, hU1 O₀]
    have hBlk (m1 m2 : Bus B) (h1 : m1 ∈ S) (h2 : m2 ∈ S) :
        siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 =
        R0 m1 m2 • (U0ᴴ * O₀ * U0) + R1 m1 m2 • (U1ᴴ * O₀ * U1) := by
      ext q1 q2
      have hE := congrFun (congrFun hDecomp (q1, m1)) (q2, m2)
      have hLHS : (onSite PS * (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite PS) (q1, m1) (q2, m2) =
          siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 q1 q2 := by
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
    have hR1vu : R1 v u = -((tR0 : ℂ) * h.H v u) := by simp [R1, PS, mediatorSupportProj, huv_ne.symm, hR0vu]
    have hR1uv : R1 u v = -((tR0 : ℂ) * h.H u v) := by simp [R1, PS, mediatorSupportProj, huv_ne, hR0uv]
    rw [hBlk v u (by simp [S]) (by simp [S]), hBlk u v (by simp [S]) (by simp [S]), hR0vu, hR1vu, hR0uv, hR1uv]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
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
        have hdx0 : dQ y = 0 := ((hQOut y hx).2).resolve_right (hNoOut y hx)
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
  calc g * siteSupport S = (g * siteSupport S * gᴴ) * g := by rw [Matrix.mul_assoc, hgU, Matrix.mul_one]
    _ = siteSupport S * g := by rw [hQMap, hQeqPS]

/-- Full `C4A` Stage 1 + Stage 2 + Dual Stage 3 extraction: any non-symmetric `g ∈ ctx.G` on the
unique cross-order edge `{u, v}` (`u.1 = 0, v.1 = 1`) yields a complete `Br2Data` package! -/
private lemma c4a_edge1_nonsym_br2_data
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1) (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (hNotSym : ∃ O₀ : QMat,
      h.H u v • siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u ≠
      h.H v u • siteBlock (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    Nonempty (Br2Data ctx h g u v) := by
  have huv_ne : u ≠ v := fun hEq => huv (hEq ▸ h.diagonal_zero u)
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  let S : Finset (Bus B) := {u, v}
  have hCommS : g * siteSupport S = siteSupport S * g :=
    c4a_edge1_nonsym_preserves_edge ctx h hOne hNotP00 hNotP11 hP01 g hg u v huv hNotSym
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
  obtain ⟨O₀, hO₀Ne⟩ := hNotSym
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
  have hSumS (f : Bus B → ℂ) (hf : ∀ m ∉ S, f m = 0) : ∑ m : Bus B, f m = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro m _ hm; exact hf m hm
  have hG_L1 : G00ᴴ * G00 + G10ᴴ * G10 = 1 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgU (a1, u)) (a2, u)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, u) (q, m) * g (q, m) (a2, u)) =
        gᴴ (a1, u) (q, u) * g (q, u) (a2, u) + gᴴ (a1, u) (q, v) * g (q, v) (a2, u) :=
      hSumS _ fun m hm => by rw [hBlockZero q a2 m u (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
    simp_rw [hS] at h1
    simp only [G00, G10, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two, star_mul'] at h1 ⊢
    linear_combination h1 + (star (g (0, v) (a1, u)) * g (0, v) (a2, u) +
      star (g (1, v) (a1, u)) * g (1, v) (a2, u)) * hφUnit
  have hG_L2 : G01ᴴ * G01 + G11ᴴ * G11 = 1 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgU (a1, v)) (a2, v)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, v) (q, m) * g (q, m) (a2, v)) =
        gᴴ (a1, v) (q, u) * g (q, u) (a2, v) + gᴴ (a1, v) (q, v) * g (q, v) (a2, v) :=
      hSumS _ fun m hm => by rw [hBlockZero q a2 m v (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
    simp_rw [hS] at h1
    simp only [G01, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star] at h1 ⊢
    linear_combination h1 + (star (g (0, u) (a1, v)) * g (0, u) (a2, v) +
      star (g (1, u) (a1, v)) * g (1, u) (a2, v)) * hφUnit
  have hG_L12 : G00ᴴ * G01 + G10ᴴ * G11 = 0 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgU (a1, u)) (a2, v)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, gᴴ (a1, u) (q, m) * g (q, m) (a2, v)) =
        gᴴ (a1, u) (q, u) * g (q, u) (a2, v) + gᴴ (a1, u) (q, v) * g (q, v) (a2, v) :=
      hSumS _ fun m hm => by rw [hBlockZero q a2 m v (Or.inr ⟨hm, by simp [S]⟩), mul_zero]
    simp_rw [hS] at h1
    simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
      Prod.mk.injEq, huv_ne, and_false, ↓reduceIte, star_mul'] at h1 ⊢
    linear_combination star φ * h1
  have hG_R1 : G00 * G00ᴴ + G01 * G01ᴴ = 1 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgR (a1, u)) (a2, u)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, g (a1, u) (q, m) * gᴴ (q, m) (a2, u)) =
        g (a1, u) (q, u) * gᴴ (q, u) (a2, u) + g (a1, u) (q, v) * gᴴ (q, v) (a2, u) :=
      hSumS _ fun m hm => by rw [hBlockZero a1 q u m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
    simp_rw [hS] at h1
    simp only [G00, G01, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two, star_mul', star_star] at h1 ⊢
    linear_combination h1 + (g (a1, u) (0, v) * star (g (a2, u) (0, v)) +
      g (a1, u) (1, v) * star (g (a2, u) (1, v))) * hφUnit
  have hG_R2 : G10 * G10ᴴ + G11 * G11ᴴ = 1 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgR (a1, v)) (a2, v)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, g (a1, v) (q, m) * gᴴ (q, m) (a2, v)) =
        g (a1, v) (q, u) * gᴴ (q, u) (a2, v) + g (a1, v) (q, v) * gᴴ (q, v) (a2, v) :=
      hSumS _ fun m hm => by rw [hBlockZero a1 q v m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
    simp_rw [hS] at h1
    simp only [G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, smul_eq_mul, Fin.sum_univ_two, star_mul'] at h1 ⊢
    linear_combination h1 + (g (a1, v) (0, u) * star (g (a2, v) (0, u)) +
      g (a1, v) (1, u) * star (g (a2, v) (1, u))) * hφUnit
  have hG_R12 : G00 * G10ᴴ + G01 * G11ᴴ = 0 := by
    ext a1 a2
    have h1 := congrFun (congrFun hgR (a1, u)) (a2, v)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hS (q : Qubit) : (∑ m : Bus B, g (a1, u) (q, m) * gᴴ (q, m) (a2, v)) =
        g (a1, u) (q, u) * gᴴ (q, u) (a2, v) + g (a1, u) (q, v) * gᴴ (q, v) (a2, v) :=
      hSumS _ fun m hm => by rw [hBlockZero a1 q u m (Or.inl ⟨by simp [S], hm⟩), zero_mul]
    simp_rw [hS] at h1
    simp only [G00, G01, G10, G11, siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
      Prod.mk.injEq, huv_ne, and_false, ↓reduceIte, star_mul'] at h1 ⊢
    linear_combination star φ * h1
  have hB10 (O : QMat) :
      φ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      G01ᴴ * O * G00 + G11ᴴ * O * G10 := by
    ext a1 a2; rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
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
    ext a1 a2; rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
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
    ext a1 a2; rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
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
    ext a1 a2; rw [Matrix.smul_apply, siteBlock, Matrix.mul_apply, Fintype.sum_prod_type]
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
  let A : QMat := (1 / 2 : ℂ) • (G00 + G11 + Complex.I • G01 - Complex.I • G10)
  let B' : QMat := (1 / 2 : ℂ) • (G00 - G11 - Complex.I • G01 - Complex.I • G10)
  let C : QMat := (1 / 2 : ℂ) • (G00 - G11 + Complex.I • G01 + Complex.I • G10)
  let D : QMat := (1 / 2 : ℂ) • (G00 + G11 - Complex.I • G01 + Complex.I • G10)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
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
  have hNe : ∃ O : QMat, (Aᴴ * O * A + Cᴴ * O * C) - (B'ᴴ * O * B' + Dᴴ * O * D) ≠ 0 := by
    refine ⟨O₀, fun h0 => hO₀Ne ?_⟩
    rw [hLinkA1 O₀] at h0
    have hDiff0 : (G01ᴴ * O₀ * G00 + G11ᴴ * O₀ * G10) - (G00ᴴ * O₀ * G01 + G10ᴴ * O₀ * G11) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [← hB10 O₀, ← hB01 O₀] at hDiff0
    have hEq := sub_eq_zero.mp hDiff0
    rw [hHuv_eq, hHvu_eq, mul_smul, mul_smul, hEq]
  obtain ⟨UA, E1, E1p, α, β, cR, x1, s, hUA_L, hUA_R,
    hE1_H, hE1_Sq, hE1_Tr, hE1_AntiZ, hE1p_H, hE1p_Sq, hE1p_Tr, hE1p_AntiZ,
    hα_unit, hβ_unit, hc2, hsNe, hx1s, hX1_eq, hE2p_eq, hA_eq, hB_eq, hC_eq, hD_eq⟩ :=
    m2_Y_basis_param A B' C D hU_L1 hU_L2 hU_L12 hU_R1 hU_R2 hU_R12 hA1 hA2 hNe
  have hG00_eq : G00 = (1 / 2 : ℂ) • (A + B' + C + D) := by
    dsimp only [A, B', C, D]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG01_eq : G01 = (-Complex.I / 2 : ℂ) • (A - B' + C - D) := by
    dsimp only [A, B', C, D]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination G01 i j * hI2
  have hG10_eq : G10 = (Complex.I / 2 : ℂ) • (A + B' - C - D) := by
    dsimp only [A, B', C, D]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination G10 i j * hI2
  have hG11_eq : G11 = (1 / 2 : ℂ) • (A - B' - C + D) := by
    dsimp only [A, B', C, D]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG00_p : siteBlock g u u = (1 / 2 : ℂ) • ((cR : ℂ) • UA + ((cR : ℂ) * α) • (UA * E1) +
      ((cR : ℂ) * β) • (E1p * UA) + -((cR : ℂ) * α * β) • (E1p * UA * E1)) := by
    change G00 = _; rw [hG00_eq, hA_eq, hB_eq, hC_eq, hD_eq]
  have hG01_p : (star (h.H u v / (‖h.H u v‖ : ℂ))) • siteBlock g u v =
      (-Complex.I / 2 : ℂ) • ((cR : ℂ) • UA - ((cR : ℂ) * α) • (UA * E1) +
      ((cR : ℂ) * β) • (E1p * UA) - -((cR : ℂ) * α * β) • (E1p * UA * E1)) := by
    change G01 = _; rw [hG01_eq, hA_eq, hB_eq, hC_eq, hD_eq]
  have hG10_p : (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock g v u =
      (Complex.I / 2 : ℂ) • ((cR : ℂ) • UA + ((cR : ℂ) * α) • (UA * E1) -
      ((cR : ℂ) * β) • (E1p * UA) - -((cR : ℂ) * α * β) • (E1p * UA * E1)) := by
    change G10 = _; rw [hG10_eq, hA_eq, hB_eq, hC_eq, hD_eq]
  have hG11_p : siteBlock g v v = (1 / 2 : ℂ) • ((cR : ℂ) • UA - ((cR : ℂ) * α) • (UA * E1) -
      ((cR : ℂ) * β) • (E1p * UA) + -((cR : ℂ) * α * β) • (E1p * UA * E1)) := by
    change G11 = _; rw [hG11_eq, hA_eq, hB_eq, hC_eq, hD_eq]
  -- Apply Stage 3 to `g`: yields `β.im = 0`, `x1 = 0`, `Tr(A0Z * E1p) = 0`!
  obtain ⟨hβIm0, hx10, hTrE1p0⟩ :=
    m2_c4_blocks_bim_zero_and_c_zero ctx h hNotP00 hP01 g hg u v huv hu0 hv1 hBlockZero
      UA E1 E1p α β cR x1 s hUA_L hUA_R hE1_H hE1_Sq hE1_Tr hE1_AntiZ hE1p_H hE1p_Sq hE1p_Tr hE1p_AntiZ
      hα_unit hβ_unit hc2 hsNe hx1s hX1_eq hE2p_eq hG00_p hG01_p hG10_p hG11_p
  -- Apply Stage 3 to `gᴴ` via exact adjoint symmetry: yields `α.im = 0`!
  have hαIm0 : α.im = 0 := by
    have hBZ_H : ∀ (a1 a2 : Qubit) (m1 m2 : Bus B),
        ((m1 ∈ S ∧ m2 ∉ S) ∨ (m1 ∉ S ∧ m2 ∈ S)) → gᴴ (a1, m1) (a2, m2) = 0 := by
      intro a1 a2 m1 m2 hCr
      simp only [Matrix.conjTranspose_apply, hBlockZero a2 a1 m2 m1 (hCr.symm.imp And.symm And.symm), star_zero]
    have hUA_E1_adj : UAᴴᴴ * E1 * UAᴴ = (x1 : ℂ) • E1p + (-s : ℂ) • pauliZ := by
      rw [Matrix.conjTranspose_conjTranspose]
      have h1 : UA * (UAᴴ * E1p * UA) * UAᴴ = E1p := by
        calc _ = (UA * UAᴴ) * E1p * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
          _ = E1p := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
      have hZ_conj : UAᴴ * pauliZ * UA = (-s : ℂ) • E1 + (x1 : ℂ) • pauliZ := by
        have hE1_Z : E1 * pauliZ = Complex.I • (Complex.I • (pauliZ * E1)) := by
          rw [hE1_AntiZ, smul_smul, Complex.I_mul_I, neg_one_smul]
        have hE2_E1 : (Complex.I • (pauliZ * E1)) * E1 = Complex.I • pauliZ := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
        have hE2_Z : (Complex.I • (pauliZ * E1)) * pauliZ = -(Complex.I • E1) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
        have hE2p_E1p : (Complex.I • (pauliZ * E1p)) * E1p = Complex.I • pauliZ := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
        have hProd : UAᴴ * (Complex.I • pauliZ) * UA = (UAᴴ * (Complex.I • (pauliZ * E1p)) * UA) * (UAᴴ * E1p * UA) := by
          calc UAᴴ * (Complex.I • pauliZ) * UA = UAᴴ * ((Complex.I • (pauliZ * E1p)) * E1p) * UA := by rw [hE2p_E1p]
            _ = UAᴴ * (Complex.I • (pauliZ * E1p)) * (UA * UAᴴ) * E1p * UA := by
                rw [hUA_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hE2p_eq, hX1_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
          hE2_E1, hE2_Z, Matrix.smul_mul] at hProd
        ext i j; have e := congrFun (congrFun hProd i) j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
        apply mul_left_cancel₀ Complex.I_ne_zero; linear_combination e
      have h2 : UA * (UAᴴ * pauliZ * UA) * UAᴴ = pauliZ := by
        calc _ = (UA * UAᴴ) * pauliZ * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
          _ = pauliZ := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
      rw [hX1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h1
      rw [hZ_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h2
      have hN : (x1 : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hx1s
      ext i j; have e1 := congrFun (congrFun h1 i) j; have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
      linear_combination (x1 : ℂ) * e1 - (s : ℂ) * e2 - (UA * E1 * UAᴴ) i j * hN
    have hUA_E2_adj : UAᴴᴴ * (Complex.I • (pauliZ * E1)) * UAᴴ = Complex.I • (pauliZ * E1p) := by
      rw [Matrix.conjTranspose_conjTranspose, ← hE2p_eq]
      calc UA * (UAᴴ * (Complex.I • (pauliZ * E1p)) * UA) * UAᴴ
          = (UA * UAᴴ) * (Complex.I • (pauliZ * E1p)) * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUA_R, Matrix.one_mul, Matrix.mul_one]
    have hG00H : siteBlock gᴴ u u = G00ᴴ := by ext a b; rfl
    have hG01H : star φ • siteBlock gᴴ u v = G10ᴴ := by
      ext a b; simp [G10, siteBlock, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    have hG10H : φ • siteBlock gᴴ v u = G01ᴴ := by
      ext a b; simp [G01, siteBlock, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    have hG11H : siteBlock gᴴ v v = G11ᴴ := by ext a b; rfl
    have hStarC : star (cR : ℂ) = (cR : ℂ) := by simp
    have hStarA : Aᴴ = (cR : ℂ) • UAᴴ := by rw [hA_eq, Matrix.conjTranspose_smul, hStarC]
    have hStarB : B'ᴴ = ((cR : ℂ) * star α) • (E1 * UAᴴ) := by
      rw [hB_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, star_mul', hStarC]
    have hStarC' : Cᴴ = ((cR : ℂ) * star β) • (UAᴴ * E1p) := by
      rw [hC_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1p_H, star_mul', hStarC]
    have hStarD : Dᴴ = -((cR : ℂ) * star β * star α) • (E1 * UAᴴ * E1p) := by
      rw [hD_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hE1_H, hE1p_H, star_neg, star_mul', star_mul', hStarC]
      simp only [Matrix.mul_assoc, neg_smul]; congr 1; ring
    have h00' : siteBlock gᴴ u u = (1 / 2 : ℂ) • ((cR : ℂ) • UAᴴ + ((cR : ℂ) * star β) • (UAᴴ * E1p) +
        ((cR : ℂ) * star α) • (E1 * UAᴴ) + -((cR : ℂ) * star β * star α) • (E1 * UAᴴ * E1p)) := by
      rw [hG00H, hG00_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        Matrix.conjTranspose_add, hStarA, hStarB, hStarC', hStarD]
      have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [hHalf]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h01' : star (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock gᴴ u v =
        (-Complex.I / 2 : ℂ) • ((cR : ℂ) • UAᴴ - ((cR : ℂ) * star β) • (UAᴴ * E1p) +
        ((cR : ℂ) * star α) • (E1 * UAᴴ) - -((cR : ℂ) * star β * star α) • (E1 * UAᴴ * E1p)) := by
      change star φ • siteBlock gᴴ u v = _
      rw [hG01H, hG10_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_add, hStarA, hStarB, hStarC', hStarD]
      have hHalfI : star (Complex.I / 2 : ℂ) = -Complex.I / 2 := by simp [star_div₀]
      rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h10' : (h.H u v / (‖h.H u v‖ : ℂ)) • siteBlock gᴴ v u =
        (Complex.I / 2 : ℂ) • ((cR : ℂ) • UAᴴ + ((cR : ℂ) * star β) • (UAᴴ * E1p) -
        ((cR : ℂ) * star α) • (E1 * UAᴴ) - -((cR : ℂ) * star β * star α) • (E1 * UAᴴ * E1p)) := by
      change φ • siteBlock gᴴ v u = _
      rw [hG10H, hG01_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
        Matrix.conjTranspose_sub, hStarA, hStarB, hStarC', hStarD]
      have hHalfI : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp [star_div₀]
      rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h11' : siteBlock gᴴ v v = (1 / 2 : ℂ) • ((cR : ℂ) • UAᴴ - ((cR : ℂ) * star β) • (UAᴴ * E1p) -
        ((cR : ℂ) * star α) • (E1 * UAᴴ) + -((cR : ℂ) * star β * star α) • (E1 * UAᴴ * E1p)) := by
      rw [hG11H, hG11_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_sub, hStarA, hStarB, hStarC', hStarD]
      have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [hHalf]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hStarβU : star (star β) * star β = 1 := by rw [star_star, mul_comm]; exact hβ_unit
    have hStarαU : star (star α) * star α = 1 := by rw [star_star, mul_comm]; exact hα_unit
    have hRes := m2_c4_blocks_bim_zero_and_c_zero ctx h hNotP00 hP01 gᴴ hgH u v huv hu0 hv1 hBZ_H
      UAᴴ E1p E1 (star β) (star α) cR x1 (-s)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hUA_R)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hUA_L)
      hE1p_H hE1p_Sq hE1p_Tr hE1p_AntiZ hE1_H hE1_Sq hE1_Tr hE1_AntiZ
      hStarβU hStarαU hc2 (neg_ne_zero.mpr hsNe) (by linarith)
      (by simpa [Complex.ofReal_neg] using hUA_E1_adj) hUA_E2_adj h00' h01' h10' h11'
    have hIm := hRes.1
    simp only [Complex.star_def, Complex.conj_im, neg_eq_zero] at hIm
    exact hIm
  -- Now `α = aR ∈ {±1}`, `β = bR ∈ {±1}`, `x1 = 0`, `s ∈ {±1}`, `Tr(A0Z * E1p) = 0`!
  let aR : ℝ := α.re
  let bR : ℝ := β.re
  have hαEq : α = (aR : ℂ) := by apply Complex.ext <;> simp [aR, hαIm0]
  have hβEq : β = (bR : ℂ) := by apply Complex.ext <;> simp [bR, hβIm0]
  have haRSq : aR ^ 2 = 1 := by
    have h1 := congrArg Complex.re hα_unit
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      hαIm0, mul_zero, sub_zero] at h1
    dsimp only [aR]; nlinarith
  have hbRSq : bR ^ 2 = 1 := by
    have h1 := congrArg Complex.re hβ_unit
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      hβIm0, mul_zero, sub_zero] at h1
    dsimp only [bR]; nlinarith
  have hsSq : s ^ 2 = 1 := by nlinarith [hx1s, hx10]
  have haRC : (aR : ℂ) * (aR : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using haRSq : aR * aR = 1)
  have hbRC : (bR : ℂ) * (bR : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hbRSq : bR * bR = 1)
  have hsC : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hsSq : s * s = 1)
  let E2 : QMat := Complex.I • (pauliZ * E1)
  let E2p : QMat := Complex.I • (pauliZ * E1p)
  have hE2_H : E2ᴴ = E2 := by
    dsimp only [E2]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2p_H : E2pᴴ = E2p := by
    dsimp only [E2p]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1p_H, pauliZ_conjTranspose,
      Complex.star_def, Complex.conj_I, hE1p_AntiZ, smul_neg, neg_smul, neg_neg]
  have hE2p_Sq : E2p * E2p = 1 := by
    dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -((pauliZ * E1p) * (pauliZ * E1p)) = -(pauliZ * (E1p * pauliZ) * E1p) := by simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliZ) * (E1p * E1p) := by rw [hE1p_AntiZ]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, hE1p_Sq, Matrix.one_mul]
  have hE2p_Tr : E2p.trace = 0 := by
    dsimp only [E2p]; rw [Matrix.trace_smul]
    have h0 : (pauliZ * E1p).trace = 0 := by
      have h1 : (pauliZ * E1p).trace = (E1p * pauliZ).trace := Matrix.trace_mul_comm _ _
      rw [hE1p_AntiZ, Matrix.trace_neg] at h1; linear_combination h1 / 2
    rw [h0, smul_zero]
  have hE2_E1 : E2 * E1 = Complex.I • pauliZ := by dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
  have hE2_Z : E2 * pauliZ = -(Complex.I • E1) := by
    dsimp only [E2]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1_AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hE2p_E1p : E2p * E1p = Complex.I • pauliZ := by dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
  have hE1p_E2p : E1p * E2p = -(Complex.I • pauliZ) := by
    dsimp only [E2p]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE1p_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one, smul_neg]
  have hE2p_Z : E2p * pauliZ = -(Complex.I • E1p) := by
    dsimp only [E2p]; rw [Matrix.smul_mul, Matrix.mul_assoc, hE1p_AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul, smul_neg]
  have hZ_E2p : pauliZ * E2p = Complex.I • E1p := by dsimp only [E2p]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hE1p_Z : E1p * pauliZ = Complex.I • E2p := by dsimp only [E2p]; rw [hE1p_AntiZ, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hZ_E1p : pauliZ * E1p = -(Complex.I • E2p) := by dsimp only [E2p]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hZE1pZ : pauliZ * E1p * pauliZ = -E1p := by
    rw [Matrix.mul_assoc, hE1p_AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hZE2pZ : pauliZ * E2p * pauliZ = -E2p := by
    rw [hZ_E2p, Matrix.smul_mul, hE1p_Z, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hZ3 : pauliZ * pauliZ * pauliZ = pauliZ := by rw [pauliZ_sq, Matrix.one_mul]
  have hE1p3 : E1p * E1p * E1p = E1p := by rw [hE1p_Sq, Matrix.one_mul]
  have hE1p_Z_E1p : E1p * pauliZ * E1p = -pauliZ := by
    rw [hE1p_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1p_Sq, Matrix.mul_one]
  have hE1p_E2p_E1p : E1p * E2p * E1p = -E2p := by
    rw [hE1p_E2p, Matrix.neg_mul, Matrix.smul_mul, hZ_E1p, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hE1_Z_E1 : E1 * pauliZ * E1 = -pauliZ := by
    rw [hE1_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one]
  have hE1_E2_E1 : E1 * E2 * E1 = -E2 := by
    have hE1_E2 : E1 * E2 = -(Complex.I • pauliZ) := by
      dsimp only [E2]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE1_AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hE1_Sq, Matrix.mul_one, smul_neg]
    have hZ_E1 : pauliZ * E1 = -(Complex.I • E2) := by dsimp only [E2]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [hE1_E2, Matrix.neg_mul, Matrix.smul_mul, hZ_E1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hUA_E1p : UAᴴ * E1p * UA = (s : ℂ) • pauliZ := by
    rw [hX1_eq, hx10]; simp only [Complex.ofReal_zero, zero_smul, zero_add]
  have hUA_Z : UAᴴ * pauliZ * UA = (-(s : ℂ)) • E1 := by
    have hProd : UAᴴ * (Complex.I • pauliZ) * UA = (UAᴴ * E2p * UA) * (UAᴴ * E1p * UA) := by
      calc UAᴴ * (Complex.I • pauliZ) * UA = UAᴴ * (E2p * E1p) * UA := by rw [hE2p_E1p]
        _ = UAᴴ * E2p * (UA * UAᴴ) * E1p * UA := by rw [hUA_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [show UAᴴ * E2p * UA = E2 from hE2p_eq, hUA_E1p, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, hE2_Z] at hProd
    ext i j; have e := congrFun (congrFun hProd i) j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
    apply mul_left_cancel₀ Complex.I_ne_zero; linear_combination e
  -- Clock operators `A0Z`, `A1Z`, `OA_E`:
  let A0Z : QMat := (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0
  have hA0Z_H : A0Zᴴ = A0Z := by
    dsimp only [A0Z]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
  have hA0Z_Tr : A0Z.trace = 0 := by
    dsimp only [A0Z]; calc ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0).trace = (ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, pauliZ_trace]
  have hPauliP (X : QMat) (hX : X.trace = 0) :
      X = ((X * E1p).trace / 2) • E1p + ((X * E2p).trace / 2) • E2p + ((X * pauliZ).trace / 2) • pauliZ := by
    let R := X - (((X * E1p).trace / 2) • E1p + ((X * E2p).trace / 2) • E2p + ((X * pauliZ).trace / 2) • pauliZ)
    have hR0 : R.trace = 0 := by
      simp only [R, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, hX, hE1p_Tr, hE2p_Tr, pauliZ_trace, smul_zero, add_zero, sub_self]
    have hRZ : (R * pauliZ).trace = 0 := by
      simp only [R, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        hE1p_Z, hE2p_Z, pauliZ_sq, hE2p_Tr, hE1p_Tr, Matrix.trace_neg, smul_zero, neg_zero, zero_add]
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      rw [hT1, smul_eq_mul]; ring
    have hR1 : (R * E1p).trace = 0 := by
      simp only [R, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        hE1p_Sq, hE2p_E1p, hZ_E1p, pauliZ_trace, hE2p_Tr, Matrix.trace_neg, smul_zero, neg_zero, add_zero]
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      rw [hT1, smul_eq_mul]; ring
    have hR2 : (R * E2p).trace = 0 := by
      simp only [R, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        hE1p_E2p, hE2p_Sq, hZ_E2p, pauliZ_trace, hE1p_Tr, Matrix.trace_neg, smul_zero, neg_zero, add_zero, zero_add]
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      rw [hT1, smul_eq_mul]; ring
    have hRd : R 0 0 = 0 ∧ R 1 1 = 0 := by
      have h1 : R 0 0 + R 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hR0
      have h2 : R 0 0 - R 1 1 = 0 := by
        have := hRZ; simp [Matrix.trace, Matrix.mul_apply, pauliZ, Fin.sum_univ_two] at this; linear_combination this
      exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
    have hE1p_d : E1p 0 0 = 0 ∧ E1p 1 1 = 0 := by
      have h1 := congrFun (congrFun hE1p_AntiZ 0) 0; have h2 := congrFun (congrFun hE1p_AntiZ 1) 1
      simp [Matrix.mul_apply, pauliZ, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1 h2
      exact ⟨by linear_combination h1 / 2, by linear_combination -h2 / 2⟩
    have hE1p_01_ne : E1p 0 1 ≠ 0 := by
      intro h0
      have h10 : E1p 1 0 = 0 := by
        have := congrFun (congrFun hE1p_H 1) 0; simp [Matrix.conjTranspose_apply, h0] at this; exact this.symm
      have hSq0 := congrFun (congrFun hE1p_Sq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hE1p_d.1, h0, h10] at hSq0
    have hE1p_10_ne : E1p 1 0 ≠ 0 := by
      have := congrFun (congrFun hE1p_H 1) 0; simp only [Matrix.conjTranspose_apply] at this
      rw [← this]; exact star_ne_zero.mpr hE1p_01_ne
    have hO1 : R 0 1 * E1p 1 0 + R 1 0 * E1p 0 1 = 0 := by
      have := hR1; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hRd.1, hRd.2] at this; exact this
    have hO2 : R 0 1 * E1p 1 0 - R 1 0 * E1p 0 1 = 0 := by
      have := hR2; simp [E2p, Matrix.trace, Matrix.mul_apply, pauliZ, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hRd.1, hRd.2] at this
      have h' : Complex.I * (R 1 0 * E1p 0 1 - R 0 1 * E1p 1 0) = 0 := by linear_combination this
      have := (mul_eq_zero.mp h').resolve_left Complex.I_ne_zero; linear_combination -this
    have hR01 : R 0 1 = 0 := (mul_eq_zero.mp (by linear_combination (hO1 + hO2) / 2 : R 0 1 * E1p 1 0 = 0)).resolve_right hE1p_10_ne
    have hR10 : R 1 0 = 0 := (mul_eq_zero.mp (by linear_combination (hO1 - hO2) / 2 : R 1 0 * E1p 0 1 = 0)).resolve_right hE1p_01_ne
    have hRzero : R = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hRd.1, hRd.2, hR01, hR10]
    exact sub_eq_zero.mp hRzero
  have hRealTr (P : QMat) (hPH : Pᴴ = P) : (((A0Z * P).trace / 2).re : ℂ) = (A0Z * P).trace / 2 := by
    have hConj : star (A0Z * P).trace = (A0Z * P).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPH, hA0Z_H]; exact Matrix.trace_mul_comm _ _
    have hIm : (A0Z * P).trace.im = 0 := by
      have := congrArg Complex.im hConj; simp at this; linarith
    apply Complex.ext <;> simp [hIm]
  let my : ℝ := ((A0Z * E2p).trace / 2).re
  let mz : ℝ := ((A0Z * pauliZ).trace / 2).re
  have hA0Z_eq : A0Z = (my : ℂ) • E2p + (mz : ℂ) • pauliZ := by
    have h1 := hPauliP A0Z hA0Z_Tr
    rw [hTrE1p0, zero_div, zero_smul, zero_add, ← hRealTr E2p hE2p_H, ← hRealTr pauliZ pauliZ_conjTranspose] at h1
    exact h1
  have hmyNe : my ≠ 0 := by
    intro h0; apply hNotP00; refine ⟨(mz : ℂ), ?_⟩
    simpa [A0Z, h0] using hA0Z_eq
  obtain ⟨w, hwPm, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hwSq : w * w = 1 := by rcases hwPm with rfl | rfl <;> norm_num
  have hwStar : star w = w := by rcases hwPm with rfl | rfl <;> simp
  have hLA1H : (ctx.LA 1)ᴴ = w • (pauliZ * (ctx.LA 0)ᴴ * pauliZ) := by
    rw [hLA1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      pauliZ_conjTranspose, hwStar, Matrix.mul_assoc]
  have hA1Z_eq : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = (-(my : ℂ)) • E2p + (mz : ℂ) • pauliZ := by
    calc (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1
        = (w * w) • (pauliZ * ((ctx.LA 0)ᴴ * (pauliZ * pauliZ * pauliZ) * ctx.LA 0) * pauliZ) := by
          rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = pauliZ * A0Z * pauliZ := by rw [hwSq, one_smul, hZ3]
      _ = (-(my : ℂ)) • E2p + (mz : ℂ) • pauliZ := by
          rw [hA0Z_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            hZE2pZ, hZ3, smul_neg, neg_smul]
  let OA_E : QMat := ctx.LA 0 * E1p * (ctx.LA 0)ᴴ
  have hA0E : (ctx.LA 0)ᴴ * OA_E * ctx.LA 0 = E1p := by
    dsimp only [OA_E]
    calc (ctx.LA 0)ᴴ * (ctx.LA 0 * E1p * (ctx.LA 0)ᴴ) * ctx.LA 0
        = ((ctx.LA 0)ᴴ * ctx.LA 0) * E1p * ((ctx.LA 0)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
      _ = E1p := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
  have hA1E : (ctx.LA 1)ᴴ * OA_E * ctx.LA 1 = E1p := by
    have hAntiZ : pauliZ * OA_E * pauliZ = -OA_E := by
      have hTrZ : (OA_E * pauliZ).trace = 0 := by
        calc (OA_E * pauliZ).trace = (ctx.LA 0 * E1p * ((ctx.LA 0)ᴴ * pauliZ)).trace := by simp only [OA_E, Matrix.mul_assoc]
          _ = (((ctx.LA 0)ᴴ * pauliZ) * (ctx.LA 0 * E1p)).trace := Matrix.trace_mul_comm _ _
          _ = (A0Z * E1p).trace := by dsimp only [A0Z]; simp only [Matrix.mul_assoc]
          _ = 0 := hTrE1p0
      have hTr0 : OA_E.trace = 0 := by
        dsimp only [OA_E]; calc (ctx.LA 0 * E1p * (ctx.LA 0)ᴴ).trace = ((ctx.LA 0)ᴴ * (ctx.LA 0 * E1p)).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.one_mul, hE1p_Tr]
      have hDiag : OA_E 0 0 = 0 ∧ OA_E 1 1 = 0 := by
        have h1 : OA_E 0 0 + OA_E 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr0
        have h2 : OA_E 0 0 - OA_E 1 1 = 0 := by
          have := hTrZ; simp [Matrix.trace, Matrix.mul_apply, pauliZ, Fin.sum_univ_two] at this; linear_combination this
        exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hDiag.1, hDiag.2]
    calc (ctx.LA 1)ᴴ * OA_E * ctx.LA 1
        = (w * w) • (pauliZ * ((ctx.LA 0)ᴴ * (pauliZ * OA_E * pauliZ) * ctx.LA 0) * pauliZ) := by
          rw [hLA1H, hLA1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = -(pauliZ * E1p * pauliZ) := by
          rw [hwSq, one_smul, hAntiZ, Matrix.mul_neg, Matrix.neg_mul, hA0E, Matrix.mul_neg, Matrix.neg_mul]
      _ = E1p := by rw [hZE1pZ, neg_neg]
  -- Compute the exact 12 `Br2` single-block identities from `Up, Vp, Um, Vm`!
  let Up : QMat := (cR : ℂ) • (UA + (bR : ℂ) • (E1p * UA))
  let Vp : QMat := (cR : ℂ) • ((aR : ℂ) • (UA * E1) + (-(aR : ℂ) * (bR : ℂ)) • (E1p * UA * E1))
  let Um : QMat := (cR : ℂ) • (UA + (-(bR : ℂ)) • (E1p * UA))
  let Vm : QMat := (cR : ℂ) • ((aR : ℂ) • (UA * E1) + ((aR : ℂ) * (bR : ℂ)) • (E1p * UA * E1))
  have hG00_uv : G00 = (1 / 2 : ℂ) • (Up + Vp) := by
    change siteBlock g u u = _; rw [hG00_p, hαEq, hβEq]
    dsimp only [Up, Vp]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG01_uv : G01 = (-Complex.I / 2 : ℂ) • (Up - Vp) := by
    change star φ • siteBlock g u v = _; rw [hG01_p, hαEq, hβEq]
    dsimp only [Up, Vp]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG10_uv : G10 = (Complex.I / 2 : ℂ) • (Um + Vm) := by
    change φ • siteBlock g v u = _; rw [hG10_p, hαEq, hβEq]
    dsimp only [Um, Vm]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG11_uv : G11 = (1 / 2 : ℂ) • (Um - Vm) := by
    change siteBlock g v v = _; rw [hG11_p, hαEq, hβEq]
    dsimp only [Um, Vm]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVp_eq : Vp = (aR : ℂ) • (Um * E1) := by
    dsimp only [Vp, Um]; simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVm_eq : Vm = (aR : ℂ) • (Up * E1) := by
    dsimp only [Vm, Up]; simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hUp_f : Up = (cR : ℂ) • (((1 : QMat) + (bR : ℂ) • E1p) * UA) := by
    dsimp only [Up]; simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hUm_f : Um = (cR : ℂ) • (((1 : QMat) + (-(bR : ℂ)) • E1p) * UA) := by
    dsimp only [Um]; simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hStarC : star (cR : ℂ) = (cR : ℂ) := by simp
  -- Core `Up/Um` sandwich formulas for `P ∈ {E1p, E2p, pauliZ}`!
  have hU_E1p (σ1 σ2 : ℂ) (hσ1 : star σ1 = σ1) :
      ((cR : ℂ) • (((1 : QMat) + σ1 • E1p) * UA))ᴴ * E1p * ((cR : ℂ) • (((1 : QMat) + σ2 • E1p) * UA)) =
      (1 / 2 : ℂ) • ((σ1 + σ2) • (1 : QMat) + ((1 + σ1 * σ2) * (s : ℂ)) • pauliZ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      hE1p_H, hStarC, hσ1, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, ← Matrix.mul_assoc]
    have h1 : UAᴴ * E1p * E1p * UA = 1 := by
      calc UAᴴ * E1p * E1p * UA = UAᴴ * (E1p * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hE1p_Sq, Matrix.mul_one, hUA_L]
    have h2 : UAᴴ * E1p * E1p * E1p * UA = (s : ℂ) • pauliZ := by
      calc UAᴴ * E1p * E1p * E1p * UA = UAᴴ * (E1p * E1p * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • pauliZ := by rw [hE1p3, hUA_E1p]
    rw [h2, h1, hUA_E1p]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((σ1 + σ2) * (1 : QMat) i j + (1 + σ1 * σ2) * (s : ℂ) * pauliZ i j) * hc2
  have hU_E2p (σ1 σ2 : ℂ) (hσ1 : star σ1 = σ1) :
      ((cR : ℂ) • (((1 : QMat) + σ1 • E1p) * UA))ᴴ * E2p * ((cR : ℂ) • (((1 : QMat) + σ2 • E1p) * UA)) =
      (1 / 2 : ℂ) • ((1 - σ1 * σ2) • E2 + (Complex.I * (σ1 - σ2) * (s : ℂ)) • E1) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      hE1p_H, hStarC, hσ1, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, ← Matrix.mul_assoc]
    have h1 : UAᴴ * E2p * UA = E2 := hE2p_eq
    have h2 : UAᴴ * E1p * E2p * UA = (Complex.I * (s : ℂ)) • E1 := by
      calc UAᴴ * E1p * E2p * UA = UAᴴ * (E1p * E2p) * UA := by simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • (UAᴴ * pauliZ * UA) := by rw [hE1p_E2p, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
        _ = _ := by rw [hUA_Z, smul_smul]; congr 1; ring
    have h3 : UAᴴ * E2p * E1p * UA = (-(Complex.I * (s : ℂ))) • E1 := by
      calc UAᴴ * E2p * E1p * UA = UAᴴ * (E2p * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = Complex.I • (UAᴴ * pauliZ * UA) := by rw [hE2p_E1p, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [hUA_Z, smul_smul]; congr 1; ring
    have h4 : UAᴴ * E1p * E2p * E1p * UA = -E2 := by
      calc UAᴴ * E1p * E2p * E1p * UA = UAᴴ * (E1p * E2p * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = -E2 := by rw [hE1p_E2p_E1p, Matrix.mul_neg, Matrix.neg_mul, h1]
    rw [h4, h3, h2, h1]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((1 - σ1 * σ2) * E2 i j + Complex.I * (σ1 - σ2) * (s : ℂ) * E1 i j) * hc2
  have hU_Z (σ1 σ2 : ℂ) (hσ1 : star σ1 = σ1) :
      ((cR : ℂ) • (((1 : QMat) + σ1 • E1p) * UA))ᴴ * pauliZ * ((cR : ℂ) • (((1 : QMat) + σ2 • E1p) * UA)) =
      (1 / 2 : ℂ) • (((σ1 * σ2 - 1) * (s : ℂ)) • E1 + (Complex.I * (σ1 - σ2)) • E2) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      hE1p_H, hStarC, hσ1, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, ← Matrix.mul_assoc]
    have h1 : UAᴴ * pauliZ * UA = (-(s : ℂ)) • E1 := hUA_Z
    have h2 : UAᴴ * E1p * pauliZ * UA = Complex.I • E2 := by
      calc UAᴴ * E1p * pauliZ * UA = UAᴴ * (E1p * pauliZ) * UA := by simp only [Matrix.mul_assoc]
        _ = Complex.I • E2 := by rw [hE1p_Z, Matrix.mul_smul, Matrix.smul_mul, show UAᴴ * E2p * UA = E2 from hE2p_eq]
    have h3 : UAᴴ * pauliZ * E1p * UA = (-Complex.I) • E2 := by
      calc UAᴴ * pauliZ * E1p * UA = UAᴴ * (pauliZ * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • E2 := by rw [hZ_E1p, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul, show UAᴴ * E2p * UA = E2 from hE2p_eq]
    have h4 : UAᴴ * E1p * pauliZ * E1p * UA = (s : ℂ) • E1 := by
      calc UAᴴ * E1p * pauliZ * E1p * UA = UAᴴ * (E1p * pauliZ * E1p) * UA := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • E1 := by rw [hE1p_Z_E1p, Matrix.mul_neg, Matrix.neg_mul, h1, neg_smul, neg_neg]
    rw [h4, h3, h2, h1]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (((σ1 * σ2 - 1) * (s : ℂ)) * E1 i j + Complex.I * (σ1 - σ2) * E2 i j) * hc2
  have hbSt : star (bR : ℂ) = (bR : ℂ) := by simp
  have hmbSt : star (-(bR : ℂ)) = -(bR : ℂ) := by simp
  have h1s : (1 : ℂ) * (1 : ℂ) = 1 := one_mul 1
  -- Evaluate the 12 exact `Br2` blocks!
  have hUp_E1p_Up : Upᴴ * E1p * Up = (bR : ℂ) • (1 : QMat) + (s : ℂ) • pauliZ := by
    rw [hUp_f, hU_E1p _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (s : ℂ) * pauliZ i j / 2 * hbRC
  have hUm_E1p_Um : Umᴴ * E1p * Um = (-(bR : ℂ)) • (1 : QMat) + (s : ℂ) • pauliZ := by
    rw [hUm_f, hU_E1p _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (s : ℂ) * pauliZ i j / 2 * hbRC
  have hUp_E1p_Um : Upᴴ * E1p * Um = 0 := by
    rw [hUp_f, hUm_f, hU_E1p _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -(s : ℂ) * pauliZ i j / 2 * hbRC
  have hUm_E1p_Up : Umᴴ * E1p * Up = 0 := by
    rw [hUm_f, hUp_f, hU_E1p _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -(s : ℂ) * pauliZ i j / 2 * hbRC
  have hVp_E1p_Vp : Vpᴴ * E1p * Vp = (-(bR : ℂ)) • (1 : QMat) - (s : ℂ) • pauliZ := by
    rw [hVp_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, show star (aR : ℂ) = (aR : ℂ) by simp, haRC, one_smul]
    calc E1 * Umᴴ * E1p * (Um * E1) = E1 * (Umᴴ * E1p * Um) * E1 := by simp only [Matrix.mul_assoc]
      _ = E1 * ((-(bR : ℂ)) • (1 : QMat) + (s : ℂ) • pauliZ) * E1 := by rw [hUm_E1p_Um]
      _ = _ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hE1_Sq, hE1_Z_E1]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVm_E1p_Vm : Vmᴴ * E1p * Vm = (bR : ℂ) • (1 : QMat) - (s : ℂ) • pauliZ := by
    rw [hVm_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE1_H, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, show star (aR : ℂ) = (aR : ℂ) by simp, haRC, one_smul]
    calc E1 * Upᴴ * E1p * (Up * E1) = E1 * (Upᴴ * E1p * Up) * E1 := by simp only [Matrix.mul_assoc]
      _ = E1 * ((bR : ℂ) • (1 : QMat) + (s : ℂ) • pauliZ) * E1 := by rw [hUp_E1p_Up]
      _ = _ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hE1_Sq, hE1_Z_E1]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hUp_E1p_Vp : Upᴴ * E1p * Vp = 0 := by
    rw [hVp_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUp_E1p_Um, Matrix.zero_mul, smul_zero]
  have hVp_E1p_Up : Vpᴴ * E1p * Up = 0 := by
    rw [hVp_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ E1p Up, hUm_E1p_Up, Matrix.mul_zero, smul_zero]
  have hUm_E1p_Vm : Umᴴ * E1p * Vm = 0 := by
    rw [hVm_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUm_E1p_Up, Matrix.zero_mul, smul_zero]
  have hVm_E1p_Um : Vmᴴ * E1p * Um = 0 := by
    rw [hVm_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Upᴴ E1p Um, hUp_E1p_Um, Matrix.mul_zero, smul_zero]
  have h00_E1p_00 : G00ᴴ * E1p * G00 = 0 := by
    rw [hG00_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_E1p_Up, hVp_E1p_Vp, hUp_E1p_Vp, hVp_E1p_Up]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h01_E1p_01 : G01ᴴ * E1p * G01 = 0 := by
    rw [hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_E1p_Up, hVp_E1p_Vp, hUp_E1p_Vp, hVp_E1p_Up]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h10_E1p_10 : G10ᴴ * E1p * G10 = 0 := by
    rw [hG10_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_E1p_Um, hVm_E1p_Vm, hUm_E1p_Vm, hVm_E1p_Um]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h11_E1p_11 : G11ᴴ * E1p * G11 = 0 := by
    rw [hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_E1p_Um, hVm_E1p_Vm, hUm_E1p_Vm, hVm_E1p_Um]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h00_E1p_01 : G00ᴴ * E1p * G01 = (-Complex.I / 2 : ℂ) • ((bR : ℂ) • (1 : QMat) + (s : ℂ) • pauliZ) := by
    rw [hG00_uv, hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_E1p_Up, hVp_E1p_Vp, hUp_E1p_Vp, hVp_E1p_Up]
    have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hHalf]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h10_E1p_11 : G10ᴴ * E1p * G11 = (Complex.I / 2 : ℂ) • ((bR : ℂ) • (1 : QMat) - (s : ℂ) • pauliZ) := by
    rw [hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_E1p_Um, hVm_E1p_Vm, hUm_E1p_Vm, hVm_E1p_Um]
    have hHalfI : star (Complex.I / 2 : ℂ) = -Complex.I / 2 := by simp [star_div₀]
    rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  -- `E2p` off-diagonal blocks:
  have hUp_E2p_Up : Upᴴ * E2p * Up = 0 := by
    rw [hUp_f, hU_E2p _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -E2 i j / 2 * hbRC
  have hUm_E2p_Um : Umᴴ * E2p * Um = 0 := by
    rw [hUm_f, hU_E2p _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -E2 i j / 2 * hbRC
  have hUp_E2p_Um : Upᴴ * E2p * Um = E2 + (Complex.I * (bR : ℂ) * (s : ℂ)) • E1 := by
    rw [hUp_f, hUm_f, hU_E2p _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination E2 i j / 2 * hbRC
  have hUm_E2p_Up : Umᴴ * E2p * Up = E2 + (-(Complex.I * (bR : ℂ) * (s : ℂ))) • E1 := by
    rw [hUm_f, hUp_f, hU_E2p _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination E2 i j / 2 * hbRC
  have hVp_E2p_Vp : Vpᴴ * E2p * Vp = 0 := by
    rw [hVp_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc _ = ((aR : ℂ) * star (aR : ℂ)) • (E1ᴴ * (Umᴴ * E2p * Um) * E1) := by simp only [smul_smul, Matrix.mul_assoc]
      _ = 0 := by rw [hUm_E2p_Um, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hVm_E2p_Vm : Vmᴴ * E2p * Vm = 0 := by
    rw [hVm_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc _ = ((aR : ℂ) * star (aR : ℂ)) • (E1ᴴ * (Upᴴ * E2p * Up) * E1) := by simp only [smul_smul, Matrix.mul_assoc]
      _ = 0 := by rw [hUp_E2p_Up, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hUp_E2p_Vp : Upᴴ * E2p * Vp = (Complex.I * (aR : ℂ)) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ) := by
    rw [hVp_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUp_E2p_Um, Matrix.add_mul, hE2_E1, Matrix.smul_mul, hE1_Sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVp_E2p_Up : Vpᴴ * E2p * Up = (-(Complex.I * (aR : ℂ))) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose hUp_E2p_Vp
    have hL : (Upᴴ * E2p * Vp)ᴴ = Vpᴴ * E2p * Up := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hUm_E2p_Vm : Umᴴ * E2p * Vm = (Complex.I * (aR : ℂ)) • ((-(bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ) := by
    rw [hVm_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUm_E2p_Up, Matrix.add_mul, hE2_E1, Matrix.smul_mul, hE1_Sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVm_E2p_Um : Vmᴴ * E2p * Um = (-(Complex.I * (aR : ℂ))) • ((-(bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose hUm_E2p_Vm
    have hL : (Umᴴ * E2p * Vm)ᴴ = Vmᴴ * E2p * Um := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h00_E2p_01 : G00ᴴ * E2p * G01 = (-(aR : ℂ) / 2) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) + pauliZ) := by
    rw [hG00_uv, hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_E2p_Up, hVp_E2p_Vp, hUp_E2p_Vp, hVp_E2p_Up]
    have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hHalf]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination ((aR : ℂ) * ((bR : ℂ) * (s : ℂ) * (1 : QMat) i j + pauliZ i j) / 2) * hI2
  have h10_E2p_11 : G10ᴴ * E2p * G11 = ((aR : ℂ) / 2) • (((bR : ℂ) * (s : ℂ)) • (1 : QMat) - pauliZ) := by
    rw [hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_E2p_Um, hVm_E2p_Vm, hUm_E2p_Vm, hVm_E2p_Um]
    have hHalfI : star (Complex.I / 2 : ℂ) = -Complex.I / 2 := by simp [star_div₀]
    rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -((aR : ℂ) * ((bR : ℂ) * (s : ℂ) * (1 : QMat) i j - pauliZ i j) / 2) * hI2
  -- `pauliZ` blocks:
  have hUp_Z_Up : Upᴴ * pauliZ * Up = 0 := by
    rw [hUp_f, hU_Z _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination (s : ℂ) * E1 i j / 2 * hbRC
  have hUm_Z_Um : Umᴴ * pauliZ * Um = 0 := by
    rw [hUm_f, hU_Z _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination (s : ℂ) * E1 i j / 2 * hbRC
  have hUp_Z_Um : Upᴴ * pauliZ * Um = (-(s : ℂ)) • E1 + (Complex.I * (bR : ℂ)) • E2 := by
    rw [hUp_f, hUm_f, hU_Z _ _ hbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(s : ℂ) * E1 i j / 2 * hbRC
  have hUm_Z_Up : Umᴴ * pauliZ * Up = (-(s : ℂ)) • E1 + (-(Complex.I * (bR : ℂ))) • E2 := by
    rw [hUm_f, hUp_f, hU_Z _ _ hmbSt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(s : ℂ) * E1 i j / 2 * hbRC
  have hVp_Z_Vp : Vpᴴ * pauliZ * Vp = 0 := by
    rw [hVp_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc _ = ((aR : ℂ) * star (aR : ℂ)) • (E1ᴴ * (Umᴴ * pauliZ * Um) * E1) := by simp only [smul_smul, Matrix.mul_assoc]
      _ = 0 := by rw [hUm_Z_Um, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hVm_Z_Vm : Vmᴴ * pauliZ * Vm = 0 := by
    rw [hVm_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc _ = ((aR : ℂ) * star (aR : ℂ)) • (E1ᴴ * (Upᴴ * pauliZ * Up) * E1) := by simp only [smul_smul, Matrix.mul_assoc]
      _ = 0 := by rw [hUp_Z_Up, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hUp_Z_Vp : Upᴴ * pauliZ * Vp = (-(aR : ℂ)) • ((s : ℂ) • (1 : QMat) + (bR : ℂ) • pauliZ) := by
    rw [hVp_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUp_Z_Um, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      hE1_Sq, hE2_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (aR : ℂ) * (bR : ℂ) * pauliZ i j * hI2
  have hVp_Z_Up : Vpᴴ * pauliZ * Up = Upᴴ * pauliZ * Vp := by
    have h1 := congrArg Matrix.conjTranspose hUp_Z_Vp
    have hL : (Upᴴ * pauliZ * Vp)ᴴ = Vpᴴ * pauliZ * Up := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1, hUp_Z_Vp]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_neg, Complex.star_def, Complex.conj_ofReal]
  have hUm_Z_Vm : Umᴴ * pauliZ * Vm = (-(aR : ℂ)) • ((s : ℂ) • (1 : QMat) - (bR : ℂ) • pauliZ) := by
    rw [hVm_eq, Matrix.mul_smul, ← Matrix.mul_assoc, hUm_Z_Up, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      hE1_Sq, hE2_E1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(aR : ℂ) * (bR : ℂ) * pauliZ i j * hI2
  have hVm_Z_Um : Vmᴴ * pauliZ * Um = Umᴴ * pauliZ * Vm := by
    have h1 := congrArg Matrix.conjTranspose hUm_Z_Vm
    have hL : (Umᴴ * pauliZ * Vm)ᴴ = Vmᴴ * pauliZ * Um := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1, hUm_Z_Vm]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_neg, Complex.star_def, Complex.conj_ofReal]
  have h00_Z_01 : G00ᴴ * pauliZ * G01 = 0 := by
    rw [hG00_uv, hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_Z_Up, hVp_Z_Vp, hVp_Z_Up]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h10_Z_11 : G10ᴴ * pauliZ * G11 = 0 := by
    rw [hG10_uv, hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_Z_Um, hVm_Z_Vm, hVm_Z_Um]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h00_Z_00 : G00ᴴ * pauliZ * G00 = (-(aR : ℂ) / 2) • ((s : ℂ) • (1 : QMat) + (bR : ℂ) • pauliZ) := by
    rw [hG00_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_Z_Up, hVp_Z_Vp, hVp_Z_Up, hUp_Z_Vp]
    have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hHalf]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h10_Z_10 : G10ᴴ * pauliZ * G10 = (-(aR : ℂ) / 2) • ((s : ℂ) • (1 : QMat) - (bR : ℂ) • pauliZ) := by
    rw [hG10_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_Z_Um, hVm_Z_Vm, hVm_Z_Um, hUm_Z_Vm]
    have hHalfI : star (Complex.I / 2 : ℂ) = -Complex.I / 2 := by simp [star_div₀]
    rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination ((aR : ℂ) * ((s : ℂ) * (1 : QMat) i j - (bR : ℂ) * pauliZ i j) / 2) * hI2
  have h01_Z_01 : G01ᴴ * pauliZ * G01 = ((aR : ℂ) / 2) • ((s : ℂ) • (1 : QMat) + (bR : ℂ) • pauliZ) := by
    rw [hG01_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Upᴴ, ← Matrix.mul_assoc Vpᴴ, ← Matrix.mul_assoc Vpᴴ,
      hUp_Z_Up, hVp_Z_Vp, hVp_Z_Up, hUp_Z_Vp]
    have hHalfI : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp [star_div₀]
    rw [hHalfI]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -((aR : ℂ) * ((s : ℂ) * (1 : QMat) i j + (bR : ℂ) * pauliZ i j) / 2) * hI2
  have h11_Z_11 : G11ᴴ * pauliZ * G11 = ((aR : ℂ) / 2) • ((s : ℂ) • (1 : QMat) - (bR : ℂ) • pauliZ) := by
    rw [hG11_uv]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Umᴴ, ← Matrix.mul_assoc Vmᴴ, ← Matrix.mul_assoc Vmᴴ,
      hUm_Z_Um, hVm_Z_Vm, hVm_Z_Um, hUm_Z_Vm]
    have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hHalf]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h00_Z_sum : G00ᴴ * pauliZ * G00 + G10ᴴ * pauliZ * G10 = (-(aR : ℂ) * (s : ℂ)) • (1 : QMat) := by
    rw [h00_Z_00, h10_Z_10]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h01_Z_sum : G01ᴴ * pauliZ * G01 + G11ᴴ * pauliZ * G11 = ((aR : ℂ) * (s : ℂ)) • (1 : QMat) := by
    rw [h01_Z_01, h11_Z_11]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨⟨hBlockZero, E1p, E2p, OA_E, aR, bR, s, my, mz, haRSq, hbRSq, hsSq, hmyNe,
    hE1p_H, hE2p_H, hA0Z_eq, hA1Z_eq, hA0E, hA1E,
    h00_E1p_01, h10_E1p_11, h00_E1p_00, h10_E1p_10, h01_E1p_01, h11_E1p_11,
    h00_E2p_01, h10_E2p_11, h00_Z_sum, h01_Z_sum, h00_Z_01, h10_Z_11⟩⟩

end Section3BBr2Package

/-! ## Section 3C: Universal `Br2` Single-Edge Support-Locking (Alice & Bob) → `False` -/

section Section3CBr2SupportLocking

/-- Bob counterpart of `eq_tilted_subset_comm_gives_strictB2L_proj`: if `localLiftB g ∈ ctx.G`
and `gᴴ (O ⊗ 1) g` has zero blocks across the cut `(S, Sᶜ)`, then `g * siteSupport S * gᴴ = onSite Q`
for a Hermitian idempotent `Q ∈ StrictB2L(h.H)` of trace `|S|`. -/
private lemma c4a_subset_comm_gives_strictB2L_proj_B
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (S : Finset (Bus B))
    (hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0) :
    ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (S.card : ℂ) ∧
      g * siteSupport S * gᴴ = onSite Q ∧
      Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H := by
  have hgSwap : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rw [← swapWholeMatrix_localLiftB g, swapWholeMatrix_involutive]; exact hg
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.swap.hG_unit _ hgSwap).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftB gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact ctx.hG_adj _ hg
  have hSup (x y : Qubit × Bus B) :
      siteSupport S x y = if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2 ∈ S then (1 : ℂ) else 0 := by
    rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
    simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases ha : ax = ay <;> by_cases hm : mx = my <;> by_cases hs : mx ∈ S <;> simp [ha, hm, hs]
  have hCommP (O : QMat) :
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * siteSupport S =
      siteSupport S * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : Qubit, ∑ m : Bus B,
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a, m) *
            siteSupport S (a, m) (a2, m2)) =
        if m2 ∈ S then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single m2]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [ha]
      · intro ha; exact (ha (Finset.mem_univ a2)).elim
    rw [hL]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR :
        (∑ a : Qubit, ∑ m : Bus B,
          siteSupport S (a1, m1) (a, m) *
            (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, m) (a2, m2)) =
        if m1 ∈ S then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [Ne.symm ha]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S
    · simp [h1, h2]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inl ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inr ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · simp [h1, h2]
  let M : SiteGate B := g * siteSupport S * gᴴ
  have hCommM (O : QMat) :
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have hC := congrArg (fun X => g * X * gᴴ) (hCommP O)
    dsimp only at hC
    have hL : g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * siteSupport S) * gᴴ =
        (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
      simp only [M, Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
    have hR : g * (siteSupport S * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ =
        M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      simp only [M, Matrix.mul_assoc, hgR, Matrix.mul_one]
    rw [hL, hR] at hC; exact hC
  let Q : CMatrix (Bus B) (Bus B) := fun x y => M (0, x) (0, y)
  have hM_eq : M = onSite Q := siteGate_comm_qubit_eq_onSite M hCommM
  have hSupH : (siteSupport S).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, hSup]
    by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases hs : m1 ∈ S <;> simp_all [eq_comm]
  have hSupI : siteSupport S * siteSupport S = siteSupport S := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext x; by_cases hx : x ∈ S <;> simp [hx]
  have hQH : Q.IsHermitian := by
    have hMH : M.IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hSupH.eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]; ext i j
    simpa [Q, Matrix.conjTranspose_apply] using congrFun (congrFun hMH.eq (0, i)) (0, j)
  have hQI : Q * Q = Q := by
    have hMI : M * M = M := by
      calc M * M = g * (siteSupport S * ((gᴴ * g) * siteSupport S)) * gᴴ := by simp only [M, Matrix.mul_assoc]
        _ = M := by rw [hgU, Matrix.one_mul, hSupI]
    apply kron_one_left_injective
    simpa only [hM_eq, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hMI
  have hQtr : Q.trace = (S.card : ℂ) := by
    have hTrM : M.trace = (siteSupport S).trace := by
      calc M.trace = (gᴴ * (g * siteSupport S)).trace := by simp only [M]; rw [Matrix.trace_mul_comm]
        _ = (siteSupport S).trace := by rw [← Matrix.mul_assoc, hgU, Matrix.one_mul]
    have hMtr : M.trace = 2 * Q.trace := by
      rw [hM_eq]; simp only [onSite, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Fin.sum_univ_two]; ring
    have hStr : (siteSupport S).trace = 2 * (S.card : ℂ) := by
      rw [siteSupport, Matrix.trace_kronecker]
      have hTr1 : ((1 : QMat)).trace = 2 := by simp [Matrix.trace]
      have hTrS : (mediatorSupportProj S).trace = (S.card : ℂ) := by simp [mediatorSupportProj, Matrix.trace]
      rw [hTr1, hTrS]
    exact mul_left_cancel₀ (by norm_num) (by linear_combination hTrM - hMtr + hStr : (2 : ℂ) * Q.trace = 2 * (S.card : ℂ))
  have hOrth (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      (Q * X).trace = 0 := by
    have hPop := (ctx.hAnn (localLiftB gᴴ) hgH X hX).2
    have hSum0 : (∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftB gᴴ) j * X).trace) = 0 :=
      Finset.sum_eq_zero fun j _ => hPop j
    have hSumEq :
        (∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftB gᴴ) j * X).trace) = (Q * X).trace := by
      have hEach (j : Bus B) :
          (compressedEffect ctx.ω.matrix (localLiftB gᴴ) j * X).trace =
          ∑ q : Path, (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ) (q, j) (q, j) := by
        rw [compressedEffect_trace_eq_diag_sum]
      simp_rw [hEach]
      have hTrPull :
          (∑ j ∈ S, ∑ q : Path,
            (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ) (q, j) (q, j)) =
          (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
            (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ)).trace := by
        conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
        have hFilt :
            (∑ j : Bus B, ∑ q : Path,
              (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
                (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ)) (q, j) (q, j)) =
            ∑ j : Bus B, if j ∈ S then
              ∑ q : Path, (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ) (q, j) (q, j)
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single j]
              · simp [mediatorSupportProj, Matrix.kroneckerMap_apply, hj]
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hkj)]
              · intro hk; exact (hk (Finset.mem_univ j)).elim
            · intro r _ hrq; refine Finset.sum_eq_zero fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)]
            · intro hr; exact (hr (Finset.mem_univ q)).elim
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => by
              simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hj]
        symm
        calc (∑ j : Bus B, ∑ q : Path,
              Matrix.diag (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
                (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ)) (q, j))
            = ∑ j : Bus B, if j ∈ S then
                ∑ q : Path, (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ) (q, j) (q, j)
              else 0 := hFilt
          _ = ∑ j ∈ S, ∑ q : Path,
                (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ) (q, j) (q, j) := by
              rw [← Finset.sum_filter]; congr 1; ext j; simp
      rw [hTrPull]
      have hLiftS : ((1 : Matter) ⊗ₖ mediatorSupportProj S) = localLiftB (siteSupport S) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
          by_cases hs : m1 ∈ S <;>
          simp [localLiftB, bgLayout, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            ha, hb, hm]
      have hLiftQ : ((1 : Matter) ⊗ₖ Q) = localLiftB (onSite Q) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [localLiftB, bgLayout, onSite, Matrix.kroneckerMap_apply, ha, hb]
      calc (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
              (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gᴴ)ᴴ)).trace
          = ((localLiftB gᴴ)ᴴ * (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
              (localLiftB gᴴ * (ctx.ω.matrix ⊗ₖ X)))).trace := by
            rw [← Matrix.mul_assoc _ _ (localLiftB gᴴ)ᴴ, Matrix.trace_mul_comm]
        _ = (localLiftB (g * siteSupport S * gᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            rw [hLiftS]
            simp only [← Matrix.mul_assoc, ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
              Matrix.conjTranspose_conjTranspose, ← HeadlineShadowGQFTExclusion.localLiftB_mul]
        _ = (((1 : Matter) ⊗ₖ Q) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            change (localLiftB M * (ctx.ω.matrix ⊗ₖ X)).trace = _; rw [hM_eq, ← hLiftQ]
        _ = (ctx.ω.matrix ⊗ₖ (Q * X)).trace := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = ctx.ω.matrix.trace * (Q * X).trace := Matrix.trace_kronecker _ _
        _ = (Q * X).trace := by rw [ctx.ω.trace_one, one_mul]
    rw [← hSumEq]; exact hSum0
  have hExEdge : ∃ u₀ v₀ : Bus B, h.H u₀ v₀ ≠ 0 := by
    by_contra hAll0; push_neg at hAll0; exact h.nonzero (by ext i j; exact hAll0 i j)
  obtain ⟨u₀, v₀, hH0⟩ := hExEdge
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
  let tC : ℂ := Q u₀ v₀ / h.H u₀ v₀
  have hOffEq (i j : Bus B) (hij : i ≠ j) : Q i j = tC * h.H i j := by
    by_cases hHij : h.H i j = 0
    · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
        apply (h.kernel _).mpr; refine ⟨fun k => ?_, ?_⟩
        · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm); simp [hne]
        · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
      have hO := hOrth _ hKer
      simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at hO
      rw [hHij, mul_zero]; exact hO
    · let X : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
      have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        apply (h.kernel _).mpr; refine ⟨fun k => ?_, ?_⟩
        · have hne1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          have hne2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
          simp [X, hne1, hne2]
        · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, one_smul, MulOpposite.op_one, smul_eq_mul]; ring
      have hO := hOrth X hKer
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, one_smul, MulOpposite.op_one, smul_eq_mul] at hO
      dsimp only [tC]; field_simp [hH0]; linear_combination hO
  have htReal : tC.im = 0 := by
    have h1 := hOffEq v₀ u₀ huv₀.symm
    have hQH' : Q v₀ u₀ = star (Q u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq v₀) u₀).symm
    have hHH' : h.H v₀ u₀ = star (h.H u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian v₀) u₀).symm
    have h2 : Q u₀ v₀ = tC * h.H u₀ v₀ := hOffEq u₀ v₀ huv₀
    rw [hQH', hHH', h2, star_mul'] at h1
    have hStar : star tC = tC := mul_right_cancel₀ (star_ne_zero.mpr hH0) h1
    have := congrArg Complex.im hStar; simp at this; linarith
  have hdReal (x : Bus B) : (Q x x).im = 0 := by
    have h1 : Q x x = star (Q x x) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq x) x).symm
    have := congrArg Complex.im h1; simp at this; linarith
  refine ⟨Q, fun x => (Q x x).re, tC.re, hQH, hQI, hQtr, hM_eq, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
    exact Complex.ext rfl (hdReal i)
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [hOffEq i j hij]; congr 1; exact Complex.ext rfl htReal

/-- Unified Alice/Bob moving-ray extractor on `edgeCount = 1`: if unitary `g` satisfies
`ZeroOffPhaseA` for `g` and `gᴴ`, admits `StrictB2L` cut-projectors for `g` and `gᴴ`, and does NOT
commute with `siteSupport {u, v}`, then replacing `g` by `g` (we actually extract the moving column
`m ∉ {u, v}` for `g` OR `gᴴ` — here we take `g * siteSupport S ≠ siteSupport S * g` and get `m ∉ S`
with `gᴴ * siteSupport {m} * g = onSite (rayOuter ψ ψ)`, so applying to `gᴴ` gives
`g * siteSupport {m} * gᴴ = onSite (rayOuter ψ ψ)`!). -/
private lemma c4a_moving_ray_column_data
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1) (u v : Bus B) (huv : h.H u v ≠ 0)
    (g : SiteGate B) (hgU : gᴴ * g = 1)
    (hZero_g : ZeroOffPhaseA ctx h g) (hZero_gH : ZeroOffPhaseA ctx h gᴴ)
    (hProj_g : ∀ S : Finset (Bus B),
      (∀ (O : QMat) (m1 m2 : Bus B), (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0) →
      ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
        Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (S.card : ℂ) ∧
        g * siteSupport S * gᴴ = onSite Q ∧
        Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H)
    (hProj_gH : ∀ S : Finset (Bus B),
      (∀ (O : QMat) (m1 m2 : Bus B), (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
        siteBlock (gᴴᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) m1 m2 = 0) →
      ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
        Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (S.card : ℂ) ∧
        gᴴ * siteSupport S * gᴴᴴ = onSite Q ∧
        Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H)
    (hNotComm : g * siteSupport ({u, v} : Finset (Bus B)) ≠ siteSupport ({u, v} : Finset (Bus B)) * g) :
    let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
    ∃ (m : Bus B) (U_m : QMat) (c0 c1 : ℝ) (Gperp : Bus B → QMat),
      m ∉ ({u, v} : Finset (Bus B)) ∧
      U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1 ∧
      c0 ^ 2 + c1 ^ 2 = 1 ∧
      (∀ (a b : Qubit) (k : Bus B),
        gᴴ (a, k) (b, m) = U_m a b * (if k = u then (c0 : ℂ) else if k = v then (c1 : ℂ) * star φ else 0)) ∧
      (∀ (m' : Bus B), m' ≠ m → ∀ (a b : Qubit) (k : Bus B), k ∈ ({u, v} : Finset (Bus B)) →
        gᴴ (a, k) (b, m') = Gperp m' a b * (if k = u then -(c1 : ℂ) else if k = v then (c0 : ℂ) * star φ else 0)) ∧
      Gperp m = 0 ∧
      (∑ m' : Bus B, Gperp m' * (Gperp m')ᴴ = 1) := by
  have huv_ne : u ≠ v := fun hEq => huv (hEq ▸ h.diagonal_zero u)
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    obtain ⟨u0, v0, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  let S : Finset (Bus B) := {u, v}
  let PS : CMatrix (Bus B) (Bus B) := mediatorSupportProj S
  have hScard : S.card = 2 := Finset.card_pair huv_ne
  have hCutS : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0 := by
    intro O m1 m2 hCut
    have hne : m1 ≠ m2 := by
      rintro rfl; rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hOff : h.H m1 m2 = 0 := by
      by_contra hnz
      rcases hOnly m1 m2 hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hCut with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp [S] at *
    exact hZero_g O m1 m2 hne hOff
  obtain ⟨Q, dQ, tQ, hQH, hQI, hQT, hQMap, hQForm⟩ := hProj_g S hCutS
  rw [hScard] at hQT
  have hQOut (x : Bus B) (hx : x ∉ S) :
      (∀ y : Bus B, y ≠ x → Q x y = 0 ∧ Q y x = 0) ∧ (dQ x = 0 ∨ dQ x = 1) := by
    have hOff (y : Bus B) (hyx : y ≠ x) : h.H x y = 0 ∧ h.H y x = 0 := by
      constructor
      · by_contra hnz; rcases hOnly x y hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hx (by simp [S])
      · by_contra hnz; rcases hOnly y x hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hx (by simp [S])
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
      rcases mul_eq_zero.mp (by linarith : dQ x * (dQ x - 1) = 0) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · intro y _ hyx; rw [(hQ0 y hyx).1, zero_mul]
    · intro hx'; exact (hx' (Finset.mem_univ x)).elim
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
  have hExOut : ∃ m : Bus B, m ∉ S ∧ dQ m = 1 := by
    by_contra hNo; push_neg at hNo
    have hQeqPS : Q = PS := by
      have hQOut0 (x : Bus B) (hx : x ∉ S) (y : Bus B) : Q x y = 0 ∧ Q y x = 0 := by
        by_cases hyx : y = x
        · subst hyx
          have hdx0 : dQ y = 0 := ((hQOut y hx).2).resolve_right (hNo y hx)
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
    apply hNotComm
    calc g * siteSupport S = (g * siteSupport S * gᴴ) * g := by rw [Matrix.mul_assoc, hgU, Matrix.mul_one]
      _ = siteSupport S * g := by rw [hQMap, hQeqPS]
  obtain ⟨m, hmOut, hdm1⟩ := hExOut
  have hCutM : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ ({m} : Finset (Bus B)) ∧ m2 ∉ ({m} : Finset (Bus B)) ∨
       m1 ∉ ({m} : Finset (Bus B)) ∧ m2 ∈ ({m} : Finset (Bus B))) →
      siteBlock (gᴴᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) m1 m2 = 0 := by
    intro O m1 m2 hCut
    have hne : m1 ≠ m2 := by
      rintro rfl; rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hOff : h.H m1 m2 = 0 := by
      by_contra hnz
      rcases hCut with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hm1 : m1 = m := Finset.mem_singleton.mp h1; subst hm1
        rcases hOnly m1 m2 hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [S] at hmOut
      · have hm2 : m2 = m := Finset.mem_singleton.mp h2; subst hm2
        rcases hOnly m1 m2 hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [S] at hmOut
    exact hZero_gH O m1 m2 hne hOff
  obtain ⟨R, dR, tR, hRH, hRI, hRT, hRMap, hRForm⟩ := hProj_gH ({m} : Finset (Bus B)) hCutM
  simp only [Finset.card_singleton, Nat.cast_one, Matrix.conjTranspose_conjTranspose] at hRT hRMap
  let Q0 : CMatrix (Bus B) (Bus B) := Matrix.single m m (1 : ℂ)
  have hSupM : siteSupport ({m} : Finset (Bus B)) = onSite Q0 := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    by_cases ha : a1 = a2 <;> by_cases h1 : m1 = m <;> by_cases h2 : m2 = m
    · subst ha h1 h2; simp [siteSupport, onSite, mediatorSupportProj, Q0]
    · subst ha h1; simp [siteSupport, onSite, mediatorSupportProj, Q0, Ne.symm h2]
    · subst ha h2; simp [siteSupport, onSite, mediatorSupportProj, Q0, Ne.symm h1, h1]
    · subst ha; simp [siteSupport, onSite, mediatorSupportProj, Q0, Matrix.diagonal_apply, Ne.symm h1, h1, Ne.symm h2]
    · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
    · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
    · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
    · simp [siteSupport, onSite, mediatorSupportProj, Q0, ha]
  have hQ0MulQ : Q0 * Q = Q0 := by
    ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · by_cases hi : i = m
      · subst hi
        by_cases hj : j = i
        · subst hj
          have hQii : Q j j = 1 := by
            rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero,
              smul_zero, add_zero, hdm1]; norm_num
          simp [Q0, hQii]
        · simp [Q0, (hQOut i hmOut).1 j hj, Ne.symm hj]
      · simp [Q0, Ne.symm hi]
    · intro k _ hk; simp [Q0, Ne.symm hk]
    · intro hm'; exact (hm' (Finset.mem_univ m)).elim
  have hRMulPS : R * PS = R := by
    apply kron_one_left_injective
    change onSite (R * PS) = onSite R
    rw [show onSite (R * PS) = onSite R * onSite PS by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    rw [← hRMap, hSupM, show onSite PS = siteSupport S from rfl]
    calc (gᴴ * onSite Q0 * g) * siteSupport S
        = gᴴ * (onSite Q0 * ((g * siteSupport S) * (gᴴ * g))) := by rw [hgU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = gᴴ * (onSite Q0 * (g * siteSupport S * gᴴ)) * g := by simp only [Matrix.mul_assoc]
      _ = gᴴ * (onSite Q0 * onSite Q) * g := by rw [hQMap]
      _ = gᴴ * onSite (Q0 * Q) * g := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = gᴴ * onSite Q0 * g := by rw [hQ0MulQ]
  have hPSMulR : PS * R = R := by
    calc PS * R = (R * PS)ᴴ := by rw [Matrix.conjTranspose_mul, hRH.eq, hPS_H]
      _ = R := by rw [hRMulPS, hRH.eq]
  have hROut (k l : Bus B) (hk : k ∉ S ∨ l ∉ S) : R k l = 0 := by
    rcases hk with hk | hl
    · have h1 := congrFun (congrFun hPSMulR k) l
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
      · simp [PS, mediatorSupportProj, hk] at h1; exact h1.symm
      · intro x _ hx; simp [PS, mediatorSupportProj, Ne.symm hx]
      · intro hx; exact (hx (Finset.mem_univ k)).elim
    · have h1 := congrFun (congrFun hRMulPS k) l
      rw [Matrix.mul_apply, Finset.sum_eq_single l] at h1
      · simp [PS, mediatorSupportProj, hl] at h1; exact h1.symm
      · intro x _ hx; simp [PS, mediatorSupportProj, hx]
      · intro hx; exact (hx (Finset.mem_univ l)).elim
  -- Parameterize the rank-1 projection `R` on `{u, v}` with `R = rayOuter ψ ψ`!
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
  have hφUnit' : φ * star φ = 1 := by rw [mul_comm]; exact hφUnit
  have hHuv_eq : h.H u v = (rH : ℂ) * φ := by dsimp only [φ]; field_simp [hrHNe]
  have hRuu : R u u = (dR u : ℂ) := by
    rw [hRForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
  have hRvv : R v v = (dR v : ℂ) := by
    rw [hRForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero]
  have hRuv : R u v = ((tR * rH : ℝ) : ℂ) * φ := by
    rw [hRForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv_ne, zero_add, Matrix.smul_apply, smul_eq_mul, hHuv_eq]
    push_cast; ring
  have hRvu : R v u = ((tR * rH : ℝ) : ℂ) * star φ := by
    have h1 : R v u = star (R u v) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hRH.eq v) u).symm
    rw [h1, hRuv, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hdSum : dR u + dR v = 1 := by
    have hTr := hRT
    simp only [Matrix.trace, Matrix.diag_apply] at hTr
    rw [show ∑ k : Bus B, R k k = ∑ k ∈ S, R k k from by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => hROut k k (Or.inl hk)] at hTr
    rw [Finset.sum_pair huv_ne, hRuu, hRvv] at hTr
    exact_mod_cast hTr
  have hSumS (f : Bus B → ℂ) (hf : ∀ k ∉ S, f k = 0) : ∑ k : Bus B, f k = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro k _ hk; exact hf k hk
  have hdProd : dR u * dR v = (tR * rH) ^ 2 := by
    have h1 := congrFun (congrFun hRI u) u
    rw [Matrix.mul_apply, hSumS _ fun k hk => by rw [hROut u k (Or.inr hk), zero_mul],
      hRuu, hRuv, hRvu] at h1
    have h2 : (dR u : ℂ) * (dR u : ℂ) + ((tR * rH : ℝ) : ℂ) ^ 2 = (dR u : ℂ) := by
      linear_combination h1 - ((tR * rH : ℝ) : ℂ) ^ 2 * hφUnit'
    have hR : dR u * dR u + (tR * rH) ^ 2 = dR u := by exact_mod_cast h2
    nlinarith [hdSum]
  have hdu0 : 0 ≤ dR u := by nlinarith [hdSum, hdProd, sq_nonneg (tR * rH)]
  have hdv0 : 0 ≤ dR v := by nlinarith [hdSum, hdProd, sq_nonneg (tR * rH)]
  let c0 : ℝ := Real.sqrt (dR u)
  let c1 : ℝ := if 0 ≤ tR * rH then Real.sqrt (dR v) else -Real.sqrt (dR v)
  have hc0Sq : c0 ^ 2 = dR u := Real.sq_sqrt hdu0
  have hc1Sq : c1 ^ 2 = dR v := by
    dsimp only [c1]; split_ifs <;> simp [Real.sq_sqrt hdv0]
  have hc01Sq : c0 ^ 2 + c1 ^ 2 = 1 := by linarith [hc0Sq, hc1Sq, hdSum]
  have hc0c1 : c0 * c1 = tR * rH := by
    have hSq : (c0 * c1) ^ 2 = (tR * rH) ^ 2 := by nlinarith [hc0Sq, hc1Sq, hdProd]
    have hSign : 0 ≤ c0 * c1 * (tR * rH) := by
      dsimp only [c0, c1]; split_ifs with hpos
      · positivity
      · have hneg : tR * rH < 0 := not_le.mp hpos
        have h1 : 0 ≤ Real.sqrt (dR u) * Real.sqrt (dR v) := by positivity
        nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hEq | hNeg
    · exact hEq
    · have h0 : (tR * rH) ^ 2 = 0 := by nlinarith [hSign, hNeg, sq_nonneg (tR * rH)]
      have ht0 : tR * rH = 0 := sq_eq_zero_iff.mp h0
      linarith [hNeg, ht0]
  let ψ : Bus B → ℂ := fun k => if k = u then (c0 : ℂ) else if k = v then (c1 : ℂ) * star φ else 0
  let ψp : Bus B → ℂ := fun k => if k = u then -(c1 : ℂ) else if k = v then (c0 : ℂ) * star φ else 0
  have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  have hc0C : (c0 : ℂ) * (c0 : ℂ) = (dR u : ℂ) := by exact_mod_cast (by simpa [sq] using hc0Sq : c0 * c0 = dR u)
  have hc1C : (c1 : ℂ) * (c1 : ℂ) = (dR v : ℂ) := by exact_mod_cast (by simpa [sq] using hc1Sq : c1 * c1 = dR v)
  have hR_ray : R = rayOuter ψ ψ := by
    ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ↓reduceIte, hRuu, hStarR]
          exact hc0C.symm
        · simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ↓reduceIte, huv_ne.symm, hRuv,
            star_mul', star_star, hStarR]
          have : (c0 : ℂ) * (c1 : ℂ) = ((tR * rH : ℝ) : ℂ) := by exact_mod_cast hc0c1
          rw [← mul_assoc, this]
        · simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ↓reduceIte, huv_ne.symm, hRvu, hStarR]
          have : (c1 : ℂ) * (c0 : ℂ) = ((tR * rH : ℝ) : ℂ) := by exact_mod_cast (by linarith [hc0c1] : c1 * c0 = tR * rH)
          linear_combination -star φ * this
        · simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ↓reduceIte, huv_ne.symm, hRvv,
            star_mul', star_star, hStarR]
          linear_combination -hc1C - (c1 : ℂ) * (c1 : ℂ) * hφUnit
      · have hψj : ψ j = 0 := by simp [ψ, show j ≠ u from fun e => hj (by simp [S, e]), show j ≠ v from fun e => hj (by simp [S, e])]
        rw [hROut i j (Or.inr hj)]; simp [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, hψj]
    · have hψi : ψ i = 0 := by simp [ψ, show i ≠ u from fun e => hi (by simp [S, e]), show i ≠ v from fun e => hi (by simp [S, e])]
      rw [hROut i j (Or.inl hi)]; simp [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, hψi]
  have hψNorm : ∑ k : Bus B, star (ψ k) * ψ k = 1 := by
    rw [hSumS _ fun k hk => by simp [ψ, show k ≠ u from fun e => hk (by simp [S, e]), show k ≠ v from fun e => hk (by simp [S, e])]]
    simp only [ψ, ↓reduceIte, huv_ne.symm, star_mul', star_star, hStarR]
    have h1 : (c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using hc01Sq : c0 * c0 + c1 * c1 = 1)
    linear_combination h1 + (c1 : ℂ) * (c1 : ℂ) * hφUnit'
  have hψpNorm : ∑ k : Bus B, star (ψp k) * ψp k = 1 := by
    rw [hSumS _ fun k hk => by simp [ψp, show k ≠ u from fun e => hk (by simp [S, e]), show k ≠ v from fun e => hk (by simp [S, e])]]
    simp only [ψp, ↓reduceIte, huv_ne.symm, star_neg, star_mul', star_star, hStarR]
    have h1 : (c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using hc01Sq : c0 * c0 + c1 * c1 = 1)
    linear_combination h1 + (c0 : ℂ) * (c0 : ℂ) * hφUnit'
  have hψOrth : ∑ k : Bus B, star (ψp k) * ψ k = 0 := by
    rw [hSumS _ fun k hk => by simp [ψ, show k ≠ u from fun e => hk (by simp [S, e]), show k ≠ v from fun e => hk (by simp [S, e])]]
    simp only [ψ, ψp, ↓reduceIte, huv_ne.symm, star_neg, star_mul', star_star, hStarR]
    linear_combination (c0 : ℂ) * (c1 : ℂ) * hφUnit'
  have hProjSum : rayOuter ψ ψ + rayOuter ψp ψp = PS := by
    ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi hj
        have h1 : (c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ) = 1 := by
          exact_mod_cast (by simpa [sq] using hc01Sq : c0 * c0 + c1 * c1 = 1)
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ψp, ↓reduceIte,
            PS, mediatorSupportProj, Matrix.diagonal_apply_eq, S, Finset.mem_insert, true_or,
            star_neg, hStarR]; linear_combination h1
        · simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ψp, ↓reduceIte,
            huv_ne.symm, PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ huv_ne,
            star_mul', star_star, hStarR]; ring
        · simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ψp, ↓reduceIte,
            huv_ne.symm, PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ huv_ne.symm,
            star_neg, hStarR]; ring
        · simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, ψ, ψp, ↓reduceIte,
            huv_ne.symm, PS, mediatorSupportProj, Matrix.diagonal_apply_eq, S, Finset.mem_insert,
            Finset.mem_singleton, or_true, star_mul', star_star, hStarR]
          linear_combination h1 + ((c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ)) * hφUnit
      · have hψj : ψ j = 0 := by simp [ψ, show j ≠ u from fun e => hj (by simp [S, e]), show j ≠ v from fun e => hj (by simp [S, e])]
        have hψpj : ψp j = 0 := by simp [ψp, show j ≠ u from fun e => hj (by simp [S, e]), show j ≠ v from fun e => hj (by simp [S, e])]
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        simp [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, hψj, hψpj, PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij]
    · have hψi : ψ i = 0 := by simp [ψ, show i ≠ u from fun e => hi (by simp [S, e]), show i ≠ v from fun e => hi (by simp [S, e])]
      have hψpi : ψp i = 0 := by simp [ψp, show i ≠ u from fun e => hi (by simp [S, e]), show i ≠ v from fun e => hi (by simp [S, e])]
      by_cases hij : i = j
      · subst hij; simp [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, hψi, hψpi, PS, mediatorSupportProj, hi]
      · simp [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, hψi, hψpi, PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij]
  -- Extract `U_m` and `Gperp` for `gᴴ`!
  have hMapH : onSite (rayOuter ψ ψ) * gᴴ = gᴴ * siteSupport ({m} : Finset (Bus B)) := by
    rw [← hR_ray, ← hRMap]
    calc (gᴴ * siteSupport ({m} : Finset (Bus B)) * g) * gᴴ
        = gᴴ * siteSupport ({m} : Finset (Bus B)) * (g * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = gᴴ * siteSupport ({m} : Finset (Bus B)) := by rw [hgR, Matrix.mul_one]
  let U_m : QMat := Matrix.of fun a b => ∑ k : Bus B, star (ψ k) * gᴴ (a, k) (b, m)
  let Gperp : Bus B → QMat := fun m' => Matrix.of fun a b => ∑ k : Bus B, star (ψp k) * gᴴ (a, k) (b, m')
  have hOnSiteRay (w : Bus B → ℂ) (M : SiteGate B) (a b : Qubit) (k m' : Bus B) :
      (onSite (rayOuter w w) * M) (a, k) (b, m') = w k * ∑ j : Bus B, star (w j) * M (a, j) (b, m') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp [onSite, rayOuter, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; ring
    · intro q _ hq; refine Finset.sum_eq_zero fun j _ => by
        simp [onSite, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hSupMRHS (a b : Qubit) (k m' : Bus B) :
      (gᴴ * siteSupport ({m} : Finset (Bus B))) (a, k) (b, m') = if m' = m then gᴴ (a, k) (b, m) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single m']
      · by_cases hm' : m' = m <;> simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hm']
      · intro j _ hj; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hj]
      · intro hm'; exact (hm' (Finset.mem_univ m')).elim
    · intro q _ hq; refine Finset.sum_eq_zero fun j _ => by
        simp [siteSupport, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hgH_col_m (a b : Qubit) (k : Bus B) : gᴴ (a, k) (b, m) = U_m a b * ψ k := by
    have h1 := congrFun (congrFun hMapH (a, k)) (b, m)
    rw [hOnSiteRay, hSupMRHS] at h1
    simp only [↓reduceIte] at h1
    rw [← h1]; simp only [U_m, Matrix.of_apply, mul_comm]
  have hUm_L : U_mᴴ * U_m = 1 := by
    ext a b
    have h1 := congrFun (congrFun hgR (a, m)) (b, m)
    have hLHS : (g * gᴴ) (a, m) (b, m) = (U_mᴴ * U_m) a b * ∑ k : Bus B, star (ψ k) * ψ k := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hg_eq : g (a, m) (q, k) = star (gᴴ (q, k) (a, m)) := by simp [Matrix.conjTranspose_apply]
      rw [hg_eq, hgH_col_m q a k, hgH_col_m q b k, star_mul', Matrix.conjTranspose_apply]; ring
    rw [hLHS, hψNorm, mul_one] at h1
    simpa [Matrix.one_apply] using h1
  have hUm_R : U_m * U_mᴴ = 1 := mul_eq_one_comm.mp hUm_L
  have hDotZero (m' : Bus B) (hm' : m' ≠ m) (a b : Qubit) :
      ∑ j : Bus B, star (ψ j) * gᴴ (a, j) (b, m') = 0 := by
    have hEx : ∃ k0 : Bus B, ψ k0 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h0 : (∑ k : Bus B, star (ψ k) * ψ k) = 0 := Finset.sum_eq_zero fun k _ => by simp [hAll k]
      rw [hψNorm] at h0; exact one_ne_zero h0
    obtain ⟨k0, hk0⟩ := hEx
    have h1 := congrFun (congrFun hMapH (a, k0)) (b, m')
    rw [hOnSiteRay, hSupMRHS, if_neg hm'] at h1
    exact (mul_eq_zero.mp h1).resolve_left hk0
  have hgH_col_m' (m' : Bus B) (hm' : m' ≠ m) (a b : Qubit) (k : Bus B) (hk : k ∈ S) :
      gᴴ (a, k) (b, m') = Gperp m' a b * ψp k := by
    have hPS_gH : (onSite PS * gᴴ) (a, k) (b, m') = gᴴ (a, k) (b, m') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single k]
        · simp [onSite, PS, mediatorSupportProj, Matrix.kroneckerMap_apply, hk]
        · intro j _ hj; simp [onSite, PS, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun j _ => by
          simp [onSite, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [← hPS_gH, ← hProjSum]
    have hOnAdd : onSite (rayOuter ψ ψ + rayOuter ψp ψp) * gᴴ =
        onSite (rayOuter ψ ψ) * gᴴ + onSite (rayOuter ψp ψp) * gᴴ := by
      simp only [onSite, Matrix.kronecker_add, Matrix.add_mul]
    rw [hOnAdd, Matrix.add_apply, hOnSiteRay, hOnSiteRay, hDotZero m' hm' a b, mul_zero, zero_add]
    simp only [Gperp, Matrix.of_apply, mul_comm]
  have hGperp_m : Gperp m = 0 := by
    ext a b; simp only [Gperp, Matrix.of_apply, Matrix.zero_apply]
    simp_rw [hgH_col_m a b]
    calc (∑ k : Bus B, star (ψp k) * (U_m a b * ψ k))
        = U_m a b * ∑ k : Bus B, star (ψp k) * ψ k := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hψOrth, mul_zero]
  have hGperp_sum : ∑ m' : Bus B, Gperp m' * (Gperp m')ᴴ = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    have hExpand : (∑ m' : Bus B, (Gperp m' * (Gperp m')ᴴ) a b) =
        ∑ k1 : Bus B, ∑ k2 : Bus B, star (ψp k1) * ψp k2 * (gᴴ * g) (a, k1) (b, k2) := by
      have hTerm (m' : Bus B) : (Gperp m' * (Gperp m')ᴴ) a b =
          ∑ q : Qubit, ∑ k1 : Bus B, ∑ k2 : Bus B,
            star (ψp k1) * ψp k2 * (gᴴ (a, k1) (q, m') * g (q, m') (b, k2)) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Gperp, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
        have hEq : star (gᴴ (b, k2) (q, m')) = g (q, m') (b, k2) := by simp [Matrix.conjTranspose_apply]
        simp only [Matrix.conjTranspose_apply, star_star] at hEq ⊢; ring
      simp_rw [hTerm]
      let F : Bus B → Qubit → Bus B → Bus B → ℂ := fun m' q k1 k2 =>
        star (ψp k1) * ψp k2 * (gᴴ (a, k1) (q, m') * g (q, m') (b, k2))
      have hSwap : (∑ m' : Bus B, ∑ q : Qubit, ∑ k1 : Bus B, ∑ k2 : Bus B, F m' q k1 k2) =
          ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ q : Qubit, ∑ m' : Bus B, F m' q k1 k2 := by
        calc (∑ m' : Bus B, ∑ q : Qubit, ∑ k1 : Bus B, ∑ k2 : Bus B, F m' q k1 k2)
            = ∑ q : Qubit, ∑ m' : Bus B, ∑ k1 : Bus B, ∑ k2 : Bus B, F m' q k1 k2 := Finset.sum_comm
          _ = ∑ q : Qubit, ∑ k1 : Bus B, ∑ m' : Bus B, ∑ k2 : Bus B, F m' q k1 k2 :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ k1 : Bus B, ∑ q : Qubit, ∑ m' : Bus B, ∑ k2 : Bus B, F m' q k1 k2 := Finset.sum_comm
          _ = ∑ k1 : Bus B, ∑ q : Qubit, ∑ k2 : Bus B, ∑ m' : Bus B, F m' q k1 k2 :=
              Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ q : Qubit, ∑ m' : Bus B, F m' q k1 k2 :=
              Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      calc (∑ m' : Bus B, ∑ q : Qubit, ∑ k1 : Bus B, ∑ k2 : Bus B, F m' q k1 k2)
          = ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ q : Qubit, ∑ m' : Bus B, F m' q k1 k2 := hSwap
        _ = ∑ k1 : Bus B, ∑ k2 : Bus B, star (ψp k1) * ψp k2 * (gᴴ * g) (a, k1) (b, k2) := by
            refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
    rw [hExpand, hgU]
    have hDiag (k1 : Bus B) :
        (∑ k2 : Bus B, star (ψp k1) * ψp k2 * (1 : SiteGate B) (a, k1) (b, k2)) =
        star (ψp k1) * ψp k1 * (1 : QMat) a b := by
      rw [Finset.sum_eq_single k1]
      · by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      · intro k2 _ hk2; simp [Ne.symm hk2]
      · intro hk1; exact (hk1 (Finset.mem_univ k1)).elim
    simp_rw [hDiag, ← Finset.sum_mul, hψpNorm, one_mul]
  exact ⟨m, U_m, c0, c1, Gperp, hmOut, hUm_L, hUm_R, hc01Sq, hgH_col_m, hgH_col_m', hGperp_m, hGperp_sum⟩

/-- Master `hAnn` evaluator for `W = M_gate * L` on `X = Matrix.single m m' 1` (`m ≠ m', h.H m m' = 0`). -/
private lemma c4a_hAnn_single_trace_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G)
    (m m' : Bus B) (hne : m ≠ m') (hOff : h.H m m' = 0)
    (OA OB : QMat) :
    ∑ p : Path, ∑ q : Path,
      (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) (p, m') (q, m) * ctx.ω.matrix q p = 0 := by
  let X : CMatrix (Bus B) (Bus B) := Matrix.single m m' (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (h.kernel _).mpr; refine ⟨fun k => ?_, ?_⟩
    · have : ¬ (m = k ∧ m' = k) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm); simp [X, this]
    · have hH' : h.H m' m = 0 := by
        have := congrFun (congrFun h.hermitian m') m; simp only [Matrix.conjTranspose_apply] at this
        rw [← this, hOff, star_zero]
      simpa only [X, Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hH'
  have hP0 := (ctx.hAnn W hW X hKer).1
  have hTr0 : ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)).trace = 0 := by
    rw [hP0, Matrix.mul_zero, Matrix.trace_zero]
  rw [trace_mul_partialTraceRight] at hTr0
  have hCyc : (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)).trace =
      ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) * (ctx.ω.matrix ⊗ₖ X)).trace := by
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)).trace
        = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (W * (ctx.ω.matrix ⊗ₖ X)))).trace := by
          rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hCyc] at hTr0
  rw [Matrix.trace, Fintype.sum_prod_type] at hTr0
  have hEval (p : Path) :
      (∑ k : Bus B, ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) * (ctx.ω.matrix ⊗ₖ X)) (p, k) (p, k)) =
      ∑ q : Path, (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) (p, m') (q, m) * ctx.ω.matrix q p := by
    rw [Finset.sum_eq_single m']
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [X, Matrix.kroneckerMap_apply]
      · intro l _ hl; simp [X, Matrix.kroneckerMap_apply, Ne.symm hl]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · intro k _ hk
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun l _ => ?_
      simp [X, Matrix.kroneckerMap_apply, Ne.symm hk]
    · intro hm'; exact (hm' (Finset.mem_univ m')).elim
  simp only [Matrix.diag_apply] at hTr0
  simp_rw [hEval] at hTr0
  exact hTr0

/-- Helper: if `∀ Y : QMat, (Y * K).trace = 0`, then `K = 0`. -/
private lemma qmat_eq_zero_of_forall_trace_mul (K : QMat) (hK : ∀ Y : QMat, (Y * K).trace = 0) : K = 0 := by
  ext i j
  have h1 := hK (Matrix.single j i (1 : ℂ))
  simpa only [Matrix.trace_single_mul, one_smul] using h1

/-- Exact sum expansion of `(OB * sliceB ctx OA).trace` over `Path × Path`. -/
private lemma trace_mul_sliceB_eq_sum (ctx : QuantumContext B) (OA OB : QMat) :
    (OB * sliceB ctx OA).trace =
    ∑ p : Path, ∑ q : Path, (OA p.1 q.1 * OB p.2 q.2) * ctx.ω.matrix q p := by
  rw [trace_mul_sliceB, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, Fintype.sum_prod_type, 
    Fin.sum_univ_two]
  ring

omit [Nonempty B] in
/-- Factorization of `(localLiftA U)ᴴ * ((OA ⊗ OB) ⊗ 1) * localLiftA U`. -/
private lemma localLiftA_conj_kron (U : SiteGate B) (OA OB : QMat) :
    (localLiftA U)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA U =
    localLiftA (Uᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) *
      (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
  have hLift (V : SiteGate B) (p1 p2 : Path) (k1 k2 : Bus B) :
      localLiftA V (p1, k1) (p2, k2) = if p1.2 = p2.2 then V (p1.1, k1) (p2.1, k2) else 0 := by
    rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
    by_cases hy : y1 = y2 <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, hy]
  rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
  ext ⟨⟨x1, y1⟩, k1⟩ ⟨⟨x2, y2⟩, k2⟩
  have hLHS :
      (localLiftA Uᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA U) ((x1, y1), k1) ((x2, y2), k2) =
      (∑ x : Qubit, ∑ k : Bus B, ∑ p : Qubit, Uᴴ (x1, k1) (p, k) * OA p x * U (x, k) (x2, k2)) * OB y1 y2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y2]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hLift, if_pos rfl, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single y1]
      · rw [Finset.sum_eq_single k]
        · rw [hLift, if_pos rfl]; simp [Matrix.kroneckerMap_apply]; ring
        · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun l _ => by rw [hLift, if_neg (Ne.symm hq), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y1)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by rw [hLift, if_neg hy, mul_zero]
    · intro hy; exact (hy (Finset.mem_univ y2)).elim
  have hRHS :
      (localLiftA (Uᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) *
        (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), k1) ((x2, y2), k2) =
      (Uᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) (x1, k1) (x2, k2) * OB y1 y2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x2]
    · rw [Finset.sum_eq_single y1]
      · rw [Finset.sum_eq_single k2]
        · rw [hLift, if_pos rfl]; simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
        · intro hk; exact (hk (Finset.mem_univ k2)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by rw [hLift, if_neg (Ne.symm hy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y1)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
    · intro hx; exact (hx (Finset.mem_univ x2)).elim
  rw [hLHS, hRHS]; congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [Matrix.kroneckerMap_apply]
  · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Unified `Br2` Alice support-locking: under `Br2Data` on `{u, v}`, EVERY `IsPureChoiA` Alice gate
`gW ∈ ctx.G` with `IsPureChoiA gWᴴ` commutes with `siteSupport {u, v}`! -/
private lemma c4a_br2_locks_siteA_pureChoi
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1) (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (br : Br2Data ctx h gA u v)
    (gW : SiteGate B) (hgW : localLiftA gW ∈ ctx.G) :
    gW * siteSupport ({u, v} : Finset (Bus B)) = siteSupport ({u, v} : Finset (Bus B)) * gW := by
  by_contra hNotComm
  have huv_ne : u ≠ v := fun hEq => huv (hEq ▸ h.diagonal_zero u)
  have hgWU : gWᴴ * gW = 1 := localLiftA_unitary_left gW (ctx.hG_unit _ hgW).1
  have hgWH : localLiftA gWᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgW
  have hZeroAll := c4a_zeroOffPhaseA ctx h hOne hNotP00 hNotP11 hP01
  let S : Finset (Bus B) := {u, v}
  obtain ⟨m, U_m, c0, c1, Gperp, hmOut, hUm_L, hUm_R, hc01Sq, hgH_m, hgH_m', hGperp_m, hGperp_sum⟩ :=
    c4a_moving_ray_column_data ctx h hOne u v huv gW hgWU (hZeroAll gW hgW) (hZeroAll gWᴴ hgWH)
      (fun T hCut => eq_tilted_subset_comm_gives_strictB2L_proj ctx h gW hgW T hCut)
      (fun T hCut => eq_tilted_subset_comm_gives_strictB2L_proj ctx h gWᴴ hgWH T hCut)
      hNotComm
  let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
  have hφUnit : star φ * φ = 1 := by
    have hrHPos : 0 < ‖h.H u v‖ := norm_pos_iff.mpr huv
    have hrHNe : (‖h.H u v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrHPos)
    have hNorm : (starRingEnd ℂ) (h.H u v) * h.H u v = (‖h.H u v‖ : ℂ) ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast Complex.normSq_eq_norm_sq (h.H u v)
    simp only [φ, Complex.star_def, map_div₀, Complex.conj_ofReal]
    calc (starRingEnd ℂ) (h.H u v) / (‖h.H u v‖ : ℂ) * (h.H u v / (‖h.H u v‖ : ℂ))
        = ((starRingEnd ℂ) (h.H u v) * h.H u v) / (‖h.H u v‖ : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hNorm, div_self (pow_ne_zero 2 hrHNe)]
  have hφUnit' : φ * star φ = 1 := by rw [mul_comm]; exact hφUnit
  let G00 : QMat := siteBlock gA u u
  let G01 : QMat := star φ • siteBlock gA u v
  let G10 : QMat := φ • siteBlock gA v u
  let G11 : QMat := siteBlock gA v v
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB_L : UBᴴ * UB = 1 := by
    dsimp only [UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 1)ᴴ * ctx.LB 0 * ((ctx.LB 0)ᴴ * ctx.LB 1)
        = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hUB_R : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB_L
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    obtain ⟨u0, v0, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  have hOffM (m' : Bus B) : h.H m m' = 0 := by
    by_contra hnz; rcases hOnly m m' hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hmOut (by simp)
  have hSumS (f : Bus B → ℂ) (hf : ∀ k ∉ S, f k = 0) : ∑ k : Bus B, f k = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro k _ hk; exact hf k hk
  let ψ : Bus B → ℂ := fun k => if k = u then (c0 : ℂ) else if k = v then (c1 : ℂ) * star φ else 0
  let ψp : Bus B → ℂ := fun k => if k = u then -(c1 : ℂ) else if k = v then (c0 : ℂ) * star φ else 0
  change ∀ (a b : Qubit) (k : Bus B), gWᴴ (a, k) (b, m) = U_m a b * ψ k at hgH_m
  change ∀ (m' : Bus B), m' ≠ m → ∀ (a b : Qubit) (k : Bus B), k ∈ S → gWᴴ (a, k) (b, m') = Gperp m' a b * ψp k at hgH_m'
  have hEvalW1 (m' : Bus B) (hm' : m' ≠ m) (OA : QMat) :
      let B00 := G00ᴴ * OA * G00 + G10ᴴ * OA * G10
      let B11 := G01ᴴ * OA * G01 + G11ᴴ * OA * G11
      let B01 := G00ᴴ * OA * G01 + G10ᴴ * OA * G11
      let B10 := G01ᴴ * OA * G00 + G11ᴴ * OA * G10
      let C := (-(c0 : ℂ) * (c1 : ℂ)) • B00 + ((c0 : ℂ) * (c1 : ℂ)) • B11 +
        (-((c1 : ℂ) * (c1 : ℂ))) • B01 + ((c0 : ℂ) * (c0 : ℂ)) • B10
      sliceB ctx ((Gperp m')ᴴ * C * U_m) = 0 := by
    dsimp only
    apply qmat_eq_zero_of_forall_trace_mul
    intro OB
    have hWmem : localLiftA (gA * gWᴴ) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA _ hgWH
    have h0 := c4a_hAnn_single_trace_zero ctx h _ hWmem m m' hm'.symm (hOffM m') OA OB
    -- Compute the `((a1, b1), m') ((a2, b2), m)` entry of `(localLiftA (gA * gWᴴ))ᴴ * ((OA ⊗ OB) ⊗ 1) * localLiftA (gA * gWᴴ)`:
    let B00 := G00ᴴ * OA * G00 + G10ᴴ * OA * G10
    let B11 := G01ᴴ * OA * G01 + G11ᴴ * OA * G11
    let B01 := G00ᴴ * OA * G01 + G10ᴴ * OA * G11
    let B10 := G01ᴴ * OA * G00 + G11ᴴ * OA * G10
    let C := (-(c0 : ℂ) * (c1 : ℂ)) • B00 + ((c0 : ℂ) * (c1 : ℂ)) • B11 +
      (-((c1 : ℂ) * (c1 : ℂ))) • B01 + ((c0 : ℂ) * (c0 : ℂ)) • B10
    have hEntry (a1 a2 b1 b2 : Qubit) :
        ((localLiftA (gA * gWᴴ))ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA (gA * gWᴴ))
          ((a1, b1), m') ((a2, b2), m) =
        ((Gperp m')ᴴ * C * U_m) a1 a2 * OB b1 b2 := by
      have hLift (U : SiteGate B) (p1 p2 : Path) (k1 k2 : Bus B) :
          localLiftA U (p1, k1) (p2, k2) = if p1.2 = p2.2 then U (p1.1, k1) (p2.1, k2) else 0 := by
        rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
        by_cases hy : y1 = y2 <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, hy]
      have hMid :
          (localLiftA (gA * gWᴴ))ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA (gA * gWᴴ) =
          (localLiftA ((gA * gWᴴ)ᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA * gWᴴ))) *
            (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) :=
        localLiftA_conj_kron (gA * gWᴴ) OA OB
      rw [hMid, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a2, b1)]
      · rw [Finset.sum_eq_single m]
        · rw [hLift]; simp only [↓reduceIte, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one]
          congr 1
          have hAssoc : (gA * gWᴴ)ᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA * gWᴴ) =
              gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) * gWᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type]
          have hSum2 (q2 : Qubit) :
              (∑ k2 : Bus B, (gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) (a1, m') (q2, k2) * gWᴴ (q2, k2) (a2, m)) =
              ∑ k2 ∈ S, (gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) (a1, m') (q2, k2) * (U_m q2 a2 * ψ k2) := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun k2 _ => by rw [hgH_m q2 a2 k2]
            · intro k2 _ hk2
              rw [hgH_m q2 a2 k2, show ψ k2 = 0 by
                simp [ψ, show k2 ≠ u from fun e => hk2 (by simp [S, e]), show k2 ≠ v from fun e => hk2 (by simp [S, e])], mul_zero, mul_zero]
          simp_rw [hSum2]
          have hInner (q2 : Qubit) (k2 : Bus B) (hk2 : k2 ∈ S) :
              (gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) (a1, m') (q2, k2) =
              ∑ q1 : Qubit, ∑ k1 ∈ S, star (Gperp m' q1 a1 * ψp k1) *
                (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (q1, k1) (q2, k2) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q1 _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun k1 hk1 => ?_
              have h1 : gW (a1, m') (q1, k1) = star (gWᴴ (q1, k1) (a1, m')) := by simp [Matrix.conjTranspose_apply]
              rw [h1, hgH_m' m' hm' q1 a1 k1 hk1]
            · intro k1 _ hk1
              have hZeroM : (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (q1, k1) (q2, k2) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
                by_cases hl : l ∈ S
                · have h0 : (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (r, l) = 0 := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type]
                    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun j _ => ?_
                    by_cases hjl : j = l
                    · subst hjl
                      have h1 : gAᴴ (q1, k1) (t, j) = 0 := by
                        simp only [Matrix.conjTranspose_apply, br.hBlockZero t q1 j k1 (Or.inl ⟨hl, hk1⟩), star_zero]
                      rw [h1, zero_mul]
                    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hjl]
                  rw [h0, zero_mul]
                · rw [br.hBlockZero r q2 l k2 (Or.inr ⟨hl, hk2⟩), mul_zero]
              rw [hZeroM, mul_zero]
          have hSiteBlk (k1 k2 : Bus B) (hk1 : k1 ∈ S) (hk2 : k2 ∈ S) (q1 q2 : Qubit) :
              (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (q1, k1) (q2, k2) =
              ((siteBlock gA u k1)ᴴ * OA * siteBlock gA u k2 + (siteBlock gA v k1)ᴴ * OA * siteBlock gA v k2) q1 q2 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            have hS' (r : Qubit) :
                (∑ l : Bus B, (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (r, l) * gA (r, l) (q2, k2)) =
                (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (r, u) * gA (r, u) (q2, k2) +
                (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (r, v) * gA (r, v) (q2, k2) :=
              hSumS _ fun l hl => by rw [br.hBlockZero r q2 l k2 (Or.inr ⟨hl, hk2⟩), mul_zero]
            have hL' (r : Qubit) (l : Bus B) :
                (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, k1) (r, l) =
                ∑ t : Qubit, star (gA (t, l) (q1, k1)) * OA t r := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single l]
              · simp [Matrix.kroneckerMap_apply]
              · intro j _ hj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hj]
              · intro hl; exact (hl (Finset.mem_univ l)).elim
            simp_rw [hS', hL']
            simp only [siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
          -- Evaluate the `{u, v} × {u, v}` double sum into `((Gperp m')ᴴ * C * U_m) a1 a2`!
          have hBlkUU (q1 q2 : Qubit) :
              ((siteBlock gA u u)ᴴ * OA * siteBlock gA u u + (siteBlock gA v u)ᴴ * OA * siteBlock gA v u) q1 q2 = B00 q1 q2 := by
            simp only [B00, G00, G10, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]
            linear_combination -((star (siteBlock gA v u 0 q1) * OA 0 0 + star (siteBlock gA v u 1 q1) * OA 1 0) * siteBlock gA v u 0 q2 +
              (star (siteBlock gA v u 0 q1) * OA 0 1 + star (siteBlock gA v u 1 q1) * OA 1 1) * siteBlock gA v u 1 q2) * hφUnit
          have hBlkVV (q1 q2 : Qubit) :
              ((siteBlock gA u v)ᴴ * OA * siteBlock gA u v + (siteBlock gA v v)ᴴ * OA * siteBlock gA v v) q1 q2 = B11 q1 q2 := by
            simp only [B11, G01, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.smul_apply, smul_eq_mul, star_mul', star_star, Fin.sum_univ_two]
            linear_combination -((star (siteBlock gA u v 0 q1) * OA 0 0 + star (siteBlock gA u v 1 q1) * OA 1 0) * siteBlock gA u v 0 q2 +
              (star (siteBlock gA u v 0 q1) * OA 0 1 + star (siteBlock gA u v 1 q1) * OA 1 1) * siteBlock gA u v 1 q2) * hφUnit'
          have hBlkUV (q1 q2 : Qubit) :
              star φ * ((siteBlock gA u u)ᴴ * OA * siteBlock gA u v + (siteBlock gA v u)ᴴ * OA * siteBlock gA v v) q1 q2 = B01 q1 q2 := by
            simp only [B01, G00, G01, G10, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]; ring
          have hBlkVU (q1 q2 : Qubit) :
              φ * ((siteBlock gA u v)ᴴ * OA * siteBlock gA u u + (siteBlock gA v v)ᴴ * OA * siteBlock gA v u) q1 q2 = B10 q1 q2 := by
            simp only [B10, G00, G01, G10, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.smul_apply, smul_eq_mul, star_mul', star_star, Fin.sum_univ_two]; ring
          have hPairS (f : Bus B → ℂ) : ∑ k ∈ S, f k = f u + f v := Finset.sum_pair huv_ne
          have hMain :
              (∑ q2 : Qubit, ∑ k2 ∈ S,
                (gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) (a1, m') (q2, k2) * (U_m q2 a2 * ψ k2)) =
              ((Gperp m')ᴴ * C * U_m) a1 a2 := by
            have hStep1 : ∀ q2 : Qubit,
                (∑ k2 ∈ S, (gW * (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) (a1, m') (q2, k2) * (U_m q2 a2 * ψ k2)) =
                ∑ q1 : Qubit, star (Gperp m' q1 a1) * C q1 q2 * U_m q2 a2 := by
              intro q2
              rw [hPairS, hInner q2 u (by simp [S]), hInner q2 v (by simp [S])]
              simp_rw [hPairS, hSiteBlk u u (by simp [S]) (by simp [S]), hSiteBlk v u (by simp [S]) (by simp [S]),
                hSiteBlk u v (by simp [S]) (by simp [S]), hSiteBlk v v (by simp [S]) (by simp [S])]
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q1 _ => ?_
              have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
              simp only [ψ, ψp, ↓reduceIte, huv_ne.symm, star_mul', star_neg, star_star, hStarR]
              have hE00 := hBlkUU q1 q2; have hE11 := hBlkVV q1 q2
              have hE01 := hBlkUV q1 q2; have hE10 := hBlkVU q1 q2
              simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hE00 hE11 hE01 hE10 ⊢
              linear_combination
                -(c0 : ℂ) * (c1 : ℂ) * star (Gperp m' q1 a1) * U_m q2 a2 * hE00 +
                (c0 : ℂ) * (c1 : ℂ) * star (Gperp m' q1 a1) * U_m q2 a2 * (φ * star φ) * hE11 -
                (c1 : ℂ) * (c1 : ℂ) * star (Gperp m' q1 a1) * U_m q2 a2 * hE01 +
                (c0 : ℂ) * (c0 : ℂ) * star (Gperp m' q1 a1) * U_m q2 a2 * hE10 +
                (c0 : ℂ) * (c1 : ℂ) * star (Gperp m' q1 a1) * U_m q2 a2 * B11 q1 q2 * hφUnit'
            simp_rw [hStep1]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q2 _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun q1 _ => ?_
            simp [Matrix.conjTranspose_apply]
          exact hMain
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      · rintro ⟨x, y⟩ _ hxy
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hLift]
        by_cases hx : x = a2
        · by_cases hy : b1 = y
          · exact (hxy (Prod.ext hx hy.symm)).elim
          · simp [hy]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hEq0 : (OB * sliceB ctx ((Gperp m')ᴴ * C * U_m)).trace =
        ∑ p : Path, ∑ q : Path,
          ((localLiftA (gA * gWᴴ))ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA (gA * gWᴴ))
            (p, m') (q, m) * ctx.ω.matrix q p := by
      rw [trace_mul_sliceB_eq_sum]
      refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => Finset.sum_congr rfl fun ⟨a2, b2⟩ _ => ?_
      rw [hEntry a1 a2 b1 b2]
    rw [hEq0]; exact h0
  -- Master evaluator for `W = D * localLiftA gA * localLiftA gWᴴ` on `(m', m)` (`m' ≠ m`) when `c0 * c1 = 0`:
  have hEvalW2 (m' : Bus B) (hm' : m' ≠ m) (hc01 : c0 * c1 = 0) (OA Y : QMat) :
      let P0 := (ctx.LA 0)ᴴ * OA * ctx.LA 0
      let P1 := (ctx.LA 1)ᴴ * OA * ctx.LA 1
      let C0 := (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * P0 * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * P0 * G00)
      let C1 := (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * P1 * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * P1 * G10)
      (Y * (sliceB ctx ((Gperp m')ᴴ * C0 * U_m) + UB * sliceB ctx ((Gperp m')ᴴ * C1 * U_m) * UBᴴ)).trace = 0 := by
    dsimp only
    let OB : QMat := ctx.LB 0 * Y * (ctx.LB 0)ᴴ
    have hQ0 : (ctx.LB 0)ᴴ * OB * ctx.LB 0 = Y := by
      dsimp only [OB]
      calc (ctx.LB 0)ᴴ * (ctx.LB 0 * Y * (ctx.LB 0)ᴴ) * ctx.LB 0
          = ((ctx.LB 0)ᴴ * ctx.LB 0) * Y * ((ctx.LB 0)ᴴ * ctx.LB 0) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
    have hQ1 : (ctx.LB 1)ᴴ * OB * ctx.LB 1 = UBᴴ * Y * UB := by
      dsimp only [OB, UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    let W2 : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB * (localLiftA gA * localLiftA gWᴴ)
    have hW2mem : W2 ∈ ctx.G :=
      ctx.hG_mul _ ctx.hD_mem _ (ctx.hG_mul _ hgA _ hgWH)
    have h0 := c4a_hAnn_single_trace_zero ctx h W2 hW2mem m m' hm'.symm (hOffM m') OA OB
    let P0 := (ctx.LA 0)ᴴ * OA * ctx.LA 0
    let P1 := (ctx.LA 1)ᴴ * OA * ctx.LA 1
    let C0 := (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * P0 * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * P0 * G00)
    let C1 := (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * P1 * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * P1 * G10)
    have hEntry (a1 a2 b1 b2 : Qubit) :
        (W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2) ((a1, b1), m') ((a2, b2), m) =
        ((Gperp m')ᴴ * C0 * U_m) a1 a2 * Y b1 b2 + ((Gperp m')ᴴ * C1 * U_m) a1 a2 * (UBᴴ * Y * UB) b1 b2 := by
      -- First compute `Dᴴ * ((OA ⊗ OB) ⊗ 1) * D` (diagonal in `Bus B`!):
      let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
      have hDconj (x1 x2 y1 y2 : Qubit) (l1 l2 : Bus B) :
          (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) ((x1, y1), l1) ((x2, y2), l2) =
          if l1 = l2 then ((ctx.LA l1.1)ᴴ * OA * ctx.LA l1.1) x1 x2 * ((ctx.LB l1.1)ᴴ * OB * ctx.LB l1.1) y1 y2 else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hD_e (p1 p2 : Path) (k1 k2 : Bus B) :
            D (p1, k1) (p2, k2) = if k1 = k2 then ctx.LA k1.1 p1.1 p2.1 * ctx.LB k1.1 p1.2 p2.2 else 0 :=
          sharedTemporalOp_entry ctx.LA ctx.LB p1 p2 k1 k2
        have hDH_e (p1 p2 : Path) (k1 k2 : Bus B) :
            Dᴴ (p1, k1) (p2, k2) = if k1 = k2 then (ctx.LA k1.1)ᴴ p1.1 p2.1 * (ctx.LB k1.1)ᴴ p1.2 p2.2 else 0 := by
          rw [Matrix.conjTranspose_apply, hD_e]
          by_cases hk : k1 = k2
          · subst hk; simp [Matrix.conjTranspose_apply, star_mul']
          · simp [hk, Ne.symm hk]
        by_cases hl : l1 = l2
        · subst hl; simp only [↓reduceIte]
          have hSum (p : Path) :
              (∑ l : Bus B, (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l) * D (p, l) ((x2, y2), l1)) =
              (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l1) *
                (ctx.LA l1.1 p.1 x2 * ctx.LB l1.1 p.2 y2) := by
            rw [Finset.sum_eq_single l1]
            · rw [hD_e]; simp
            · intro l _ hl'; rw [hD_e, if_neg hl', mul_zero]
            · intro h'; exact (h' (Finset.mem_univ l1)).elim
          simp_rw [hSum]
          have hLeft (p : Path) :
              (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l1) =
              ((ctx.LA l1.1)ᴴ * OA) x1 p.1 * ((ctx.LB l1.1)ᴴ * OB) y1 p.2 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            have hInner (r : Path) :
                (∑ j : Bus B, Dᴴ ((x1, y1), l1) (r, j) * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (r, j) (p, l1))) =
                ((ctx.LA l1.1)ᴴ x1 r.1 * (ctx.LB l1.1)ᴴ y1 r.2) * (OA r.1 p.1 * OB r.2 p.2) := by
              rw [Finset.sum_eq_single l1]
              · rw [hDH_e]; simp [Matrix.kroneckerMap_apply]
              · intro j _ hj; rw [hDH_e, if_neg (Ne.symm hj), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ l1)).elim
            simp_rw [hInner, Fintype.sum_prod_type]
            simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
          simp_rw [hLeft, Fintype.sum_prod_type]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hl2 : l = l2
          · subst hl2
            have hL0 : (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l) = 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : l1 = j
              · subst hj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
              · rw [hDH_e, if_neg hj, zero_mul]
            rw [hL0, zero_mul]
          · rw [hD_e, if_neg hl2, mul_zero]
      have hLift (U : SiteGate B) (p1 p2 : Path) (k1 k2 : Bus B) :
          localLiftA U (p1, k1) (p2, k2) = if p1.2 = p2.2 then U (p1.1, k1) (p2.1, k2) else 0 := by
        rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
        by_cases hy : y1 = y2 <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, hy]
      have hW2_eq : W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2 =
          localLiftA (gA * gWᴴ)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftA (gA * gWᴴ) := by
        dsimp only [W2, D]
        rw [HeadlineShadowGQFTExclusion.localLiftA_mul, Matrix.conjTranspose_mul,
          HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hW2_eq, Matrix.mul_apply, Fintype.sum_prod_type]
      have hProd : (∑ p : Path, ∑ l : Bus B,
          (localLiftA (gA * gWᴴ)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)) ((a1, b1), m') (p, l) *
            localLiftA (gA * gWᴴ) (p, l) ((a2, b2), m)) =
          ∑ x : Qubit, ∑ l : Bus B,
            (∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t x) *
            (gA * gWᴴ) (x, l) (a2, m) * ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) b1 b2 := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b2]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [hLift]; simp only [↓reduceIte]
          have hL : (localLiftA (gA * gWᴴ)ᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
              ((a1, b1), m') ((x, b2), l) =
              (∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t x) *
              ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) b1 b2 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single b1]
            · rw [Finset.sum_eq_single l]
              · rw [hLift, hDconj]; simp; ring
              · intro j _ hj; rw [hDconj, if_neg hj, mul_zero]
              · intro hl; exact (hl (Finset.mem_univ l)).elim
            · intro y _ hy; refine Finset.sum_eq_zero fun j _ => by rw [hLift, if_neg (Ne.symm hy), zero_mul]
            · intro hb; exact (hb (Finset.mem_univ b1)).elim
          rw [hL]; ring
        · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by rw [hLift, if_neg hy, mul_zero]
        · intro hb; exact (hb (Finset.mem_univ b2)).elim
      rw [hProd]
      -- Note `(gA * gWᴴ) (x, l) (a2, m) = 0` for `l ∉ S` because `gA` preserves `S` and `gWᴴ` column `m` is supported in `S`!
      have hColS (x : Qubit) (l : Bus B) (hl : l ∉ S) : (gA * gWᴴ) (x, l) (a2, m) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ S
        · rw [br.hBlockZero x r l k (Or.inr ⟨hl, hk⟩), zero_mul]
        · rw [hgH_m r a2 k, show ψ k = 0 by
            simp [ψ, show k ≠ u from fun e => hk (by simp [S, e]), show k ≠ v from fun e => hk (by simp [S, e])], mul_zero, mul_zero]
      have hSumLS (x : Qubit) :
          (∑ l : Bus B, (∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t x) *
            (gA * gWᴴ) (x, l) (a2, m) * ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) b1 b2) =
          ((∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, u) * P0 t x) * (gA * gWᴴ) (x, u) (a2, m)) * Y b1 b2 +
          ((∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, v) * P1 t x) * (gA * gWᴴ) (x, v) (a2, m)) * (UBᴴ * Y * UB) b1 b2 := by
        rw [hSumS _ fun l hl => by rw [hColS x l hl, mul_zero, zero_mul]]
        simp only [hu0, hv1, hQ0, hQ1, P0, P1]
      simp_rw [hSumLS, Finset.sum_add_distrib, ← Finset.sum_mul]
      -- Compute the `l = u` and `l = v` factors!
      have hEvalL (l : Bus B) (hl : l ∈ S) (P : QMat) :
          (∑ x : Qubit, (∑ t : Qubit, (gA * gWᴴ)ᴴ (a1, m') (t, l) * P t x) * (gA * gWᴴ) (x, l) (a2, m)) =
          ((Gperp m')ᴴ *
            ((-(c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA l u)ᴴ * P * siteBlock gA l u) +
             ((c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA l v)ᴴ * P * siteBlock gA l v) +
             (-((c1 : ℂ) * (c1 : ℂ)) * star φ) • ((siteBlock gA l u)ᴴ * P * siteBlock gA l v) +
             (((c0 : ℂ) * (c0 : ℂ)) * φ) • ((siteBlock gA l v)ᴴ * P * siteBlock gA l u)) * U_m) a1 a2 := by
        have hR (x : Qubit) : (gA * gWᴴ) (x, l) (a2, m) =
            ∑ q2 : Qubit, (gA (x, l) (q2, u) * (U_m q2 a2 * (c0 : ℂ)) +
              gA (x, l) (q2, v) * (U_m q2 a2 * ((c1 : ℂ) * star φ))) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q2 _ => ?_
          rw [hSumS _ fun k hk => by rw [br.hBlockZero x q2 l k (Or.inl ⟨hl, hk⟩), zero_mul]]
          rw [hgH_m q2 a2 u, hgH_m q2 a2 v]; simp only [ψ, ↓reduceIte, huv_ne.symm]
        have hL (t : Qubit) : (gA * gWᴴ)ᴴ (a1, m') (t, l) =
            ∑ q1 : Qubit, (star (Gperp m' q1 a1) * (-(c1 : ℂ)) * star (gA (t, l) (q1, u)) +
              star (Gperp m' q1 a1) * ((c0 : ℂ) * φ) * star (gA (t, l) (q1, v))) := by
          have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
          rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type, star_sum]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [hSumS _ fun k hk => by rw [br.hBlockZero t q1 l k (Or.inl ⟨hl, hk⟩), zero_mul], star_add, star_mul', star_mul']
          rw [hgH_m' m' hm' q1 a1 u (by simp [S]), hgH_m' m' hm' q1 a1 v (by simp [S])]
          simp only [ψp, ↓reduceIte, huv_ne.symm, star_mul', star_neg, star_star, hStarR]; ring
        simp_rw [hL, hR]
        simp only [siteBlock, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          smul_eq_mul, Fin.sum_univ_two]
        have h1 : (c0 : ℂ) * (c1 : ℂ) = 0 := by exact_mod_cast hc01
        linear_combination (star (Gperp m' 0 a1) * U_m 0 a2 *
            ((star (gA (0, l) (0, v)) * P 0 0 + star (gA (1, l) (0, v)) * P 1 0) * gA (0, l) (0, v) +
             (star (gA (0, l) (0, v)) * P 0 1 + star (gA (1, l) (0, v)) * P 1 1) * gA (1, l) (0, v)) +
          star (Gperp m' 0 a1) * U_m 1 a2 *
            ((star (gA (0, l) (0, v)) * P 0 0 + star (gA (1, l) (0, v)) * P 1 0) * gA (0, l) (1, v) +
             (star (gA (0, l) (0, v)) * P 0 1 + star (gA (1, l) (0, v)) * P 1 1) * gA (1, l) (1, v)) +
          star (Gperp m' 1 a1) * U_m 0 a2 *
            ((star (gA (0, l) (1, v)) * P 0 0 + star (gA (1, l) (1, v)) * P 1 0) * gA (0, l) (0, v) +
             (star (gA (0, l) (1, v)) * P 0 1 + star (gA (1, l) (1, v)) * P 1 1) * gA (1, l) (0, v)) +
          star (Gperp m' 1 a1) * U_m 1 a2 *
            ((star (gA (0, l) (1, v)) * P 0 0 + star (gA (1, l) (1, v)) * P 1 0) * gA (0, l) (1, v) +
             (star (gA (0, l) (1, v)) * P 0 1 + star (gA (1, l) (1, v)) * P 1 1) * gA (1, l) (1, v))) * (φ * star φ - 1) * h1
      have hc01C : (c0 : ℂ) * (c1 : ℂ) = 0 := by exact_mod_cast hc01
      have hU_eq :
          (-(c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA u u)ᴴ * P0 * siteBlock gA u u) +
          ((c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA u v)ᴴ * P0 * siteBlock gA u v) +
          (-((c1 : ℂ) * (c1 : ℂ)) * star φ) • ((siteBlock gA u u)ᴴ * P0 * siteBlock gA u v) +
          (((c0 : ℂ) * (c0 : ℂ)) * φ) • ((siteBlock gA u v)ᴴ * P0 * siteBlock gA u u) = C0 := by
        have h01 : star φ • ((siteBlock gA u u)ᴴ * P0 * siteBlock gA u v) = G00ᴴ * P0 * G01 := by
          simp only [G00, G01, Matrix.mul_smul]
        have h10 : φ • ((siteBlock gA u v)ᴴ * P0 * siteBlock gA u u) = G01ᴴ * P0 * G00 := by
          simp only [G00, G01, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul]
        rw [show -(c0 : ℂ) * (c1 : ℂ) = -((c0 : ℂ) * (c1 : ℂ)) by ring, hc01C]
        simp only [C0, neg_zero, zero_smul, zero_add, mul_smul, h01, h10]
      have hV_eq :
          (-(c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA v u)ᴴ * P1 * siteBlock gA v u) +
          ((c0 : ℂ) * (c1 : ℂ)) • ((siteBlock gA v v)ᴴ * P1 * siteBlock gA v v) +
          (-((c1 : ℂ) * (c1 : ℂ)) * star φ) • ((siteBlock gA v u)ᴴ * P1 * siteBlock gA v v) +
          (((c0 : ℂ) * (c0 : ℂ)) * φ) • ((siteBlock gA v v)ᴴ * P1 * siteBlock gA v u) = C1 := by
        have h01 : star φ • ((siteBlock gA v u)ᴴ * P1 * siteBlock gA v v) = G10ᴴ * P1 * G11 := by
          simp only [G10, G11, Matrix.conjTranspose_smul, Matrix.smul_mul]
        have h10 : φ • ((siteBlock gA v v)ᴴ * P1 * siteBlock gA v u) = G11ᴴ * P1 * G10 := by
          simp only [G10, G11, Matrix.mul_smul]
        rw [show -(c0 : ℂ) * (c1 : ℂ) = -((c0 : ℂ) * (c1 : ℂ)) by ring, hc01C]
        simp only [C1, neg_zero, zero_smul, zero_add, mul_smul, h01, h10]
      rw [hEvalL u (by simp [S]) P0, hEvalL v (by simp [S]) P1, hU_eq, hV_eq]
    have hTrEq :
        (Y * (sliceB ctx ((Gperp m')ᴴ * C0 * U_m) + UB * sliceB ctx ((Gperp m')ᴴ * C1 * U_m) * UBᴴ)).trace =
        ∑ p : Path, ∑ q : Path,
          (W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2) (p, m') (q, m) * ctx.ω.matrix q p := by
      have hCyc1 : (Y * (UB * sliceB ctx ((Gperp m')ᴴ * C1 * U_m) * UBᴴ)).trace =
          ((UBᴴ * Y * UB) * sliceB ctx ((Gperp m')ᴴ * C1 * U_m)).trace := by
        calc (Y * (UB * sliceB ctx ((Gperp m')ᴴ * C1 * U_m) * UBᴴ)).trace
            = (UBᴴ * (Y * (UB * sliceB ctx ((Gperp m')ᴴ * C1 * U_m)))).trace := by
              rw [← Matrix.mul_assoc _ _ UBᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.trace_add, hCyc1, trace_mul_sliceB_eq_sum, trace_mul_sliceB_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a2, b2⟩ _ => ?_
      rw [hEntry a1 a2 b1 b2]; ring
    rw [hTrEq]; exact h0
  -- Now prove BOTH `sliceB ((Gperp m')ᴴ * pauliZ * U_m) = 0` AND `sliceB ((Gperp m')ᴴ * U_m) = 0` for all `m' ≠ m`!
  have hSNe : (br.s : ℂ) ≠ 0 := fun h0 => by have h' : br.s = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.hsSq]
  have hANe : (br.aR : ℂ) ≠ 0 := fun h0 => by have h' : br.aR = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.haRSq]
  have hBNe : (br.bR : ℂ) ≠ 0 := fun h0 => by have h' : br.bR = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.hbRSq]
  have hMyNe : (br.my : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr br.hmyNe
  have hc01C_sum : (c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using hc01Sq : c0 * c0 + c1 * c1 = 1)
  have h01_E1p_00 : G01ᴴ * br.E1p * G00 = (Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) + (br.s : ℂ) • pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h00_E1p_01
    have hL : ((siteBlock gA u u)ᴴ * br.E1p * (star φ • siteBlock gA u v))ᴴ = G01ᴴ * br.E1p * G00 := by
      simp only [G00, G01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE1p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, star_ofNat, neg_neg]
  have h11_E1p_10 : G11ᴴ * br.E1p * G10 = (-Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) - (br.s : ℂ) • pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h10_E1p_11
    have hL : ((φ • siteBlock gA v u)ᴴ * br.E1p * siteBlock gA v v)ᴴ = G11ᴴ * br.E1p * G10 := by
      simp only [G10, G11, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE1p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, star_ofNat]
  have h01_E2p_00 : G01ᴴ * br.E2p * G00 = (-(br.aR : ℂ) / 2) • (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) + pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h00_E2p_01
    have hL : ((siteBlock gA u u)ᴴ * br.E2p * (star φ • siteBlock gA u v))ᴴ = G01ᴴ * br.E2p * G00 := by
      simp only [G00, G01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, star_ofNat]
  have h11_E2p_10 : G11ᴴ * br.E2p * G10 = ((br.aR : ℂ) / 2) • (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) - pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h10_E2p_11
    have hL : ((φ • siteBlock gA v u)ᴴ * br.E2p * siteBlock gA v v)ᴴ = G11ᴴ * br.E2p * G10 := by
      simp only [G10, G11, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, star_ofNat]
  have h01_Z_00 : G01ᴴ * pauliZ * G00 = 0 := by
    have h1 := congrArg Matrix.conjTranspose br.h00_Z_01
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose,
      Matrix.conjTranspose_zero] at h1
    simpa only [G00, G01, Matrix.mul_assoc] using h1
  have h11_Z_10 : G11ᴴ * pauliZ * G10 = 0 := by
    have h1 := congrArg Matrix.conjTranspose br.h10_Z_11
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose,
      Matrix.conjTranspose_zero] at h1
    simpa only [G10, G11, Matrix.mul_assoc] using h1
  have hSliceZ (m' : Bus B) (hm' : m' ≠ m) : sliceB ctx ((Gperp m')ᴴ * pauliZ * U_m) = 0 := by
    have h1 := hEvalW1 m' hm' br.E1p
    dsimp only at h1
    have hB00 : G00ᴴ * br.E1p * G00 + G10ᴴ * br.E1p * G10 = 0 := by
      change (siteBlock gA u u)ᴴ * br.E1p * siteBlock gA u u + _ = 0; rw [br.h00_E1p_00, br.h10_E1p_10, add_zero]
    have hB11 : G01ᴴ * br.E1p * G01 + G11ᴴ * br.E1p * G11 = 0 := by
      change (star φ • siteBlock gA u v)ᴴ * br.E1p * (star φ • siteBlock gA u v) + _ = 0; rw [br.h01_E1p_01, br.h11_E1p_11, add_zero]
    have hB01 : G00ᴴ * br.E1p * G01 + G10ᴴ * br.E1p * G11 = (-Complex.I * (br.s : ℂ)) • pauliZ := by
      change (siteBlock gA u u)ᴴ * br.E1p * (star φ • siteBlock gA u v) + _ = _
      rw [br.h00_E1p_01, br.h10_E1p_11]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hB10 : G01ᴴ * br.E1p * G00 + G11ᴴ * br.E1p * G10 = (Complex.I * (br.s : ℂ)) • pauliZ := by
      rw [h01_E1p_00, h11_E1p_10]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hB00, hB11, hB01, hB10] at h1
    have hC : (-(c0 : ℂ) * (c1 : ℂ)) • (0 : QMat) + ((c0 : ℂ) * (c1 : ℂ)) • (0 : QMat) +
        (-((c1 : ℂ) * (c1 : ℂ))) • ((-Complex.I * (br.s : ℂ)) • pauliZ) +
        ((c0 : ℂ) * (c0 : ℂ)) • ((Complex.I * (br.s : ℂ)) • pauliZ) = (Complex.I * (br.s : ℂ)) • pauliZ := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (Complex.I * (br.s : ℂ) * pauliZ i j) * hc01C_sum
    rw [hC, Matrix.mul_smul, Matrix.smul_mul, sliceB_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero Complex.I_ne_zero hSNe)
  have hSlice1 (m' : Bus B) (hm' : m' ≠ m) : sliceB ctx ((Gperp m')ᴴ * U_m) = 0 := by
    by_cases hc01 : c0 * c1 = 0
    · -- `c0 * c1 = 0`: `W2` at `OA = pauliZ` gives `K + UB K UBᴴ = 0`, at `OA = OA_E` gives `K - UB K UBᴴ = 0`!
      have hcDiffNe : (c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ) ≠ 0 := by
        intro h0
        have hR : c0 * c0 - c1 * c1 = 0 := by exact_mod_cast h0
        rcases mul_eq_zero.mp hc01 with rfl | rfl <;> nlinarith [hc01Sq]
      have hAdd : sliceB ctx ((Gperp m')ᴴ * U_m) + UB * sliceB ctx ((Gperp m')ᴴ * U_m) * UBᴴ = 0 := by
        apply qmat_eq_zero_of_forall_trace_mul; intro Y
        have h2 := hEvalW2 m' hm' hc01 pauliZ Y
        dsimp only at h2
        rw [br.hA0Z, br.hA1Z] at h2
        have hC0 : (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * ((br.my : ℂ) • br.E2p + (br.mz : ℂ) • pauliZ) * G01) +
            ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * ((br.my : ℂ) • br.E2p + (br.mz : ℂ) • pauliZ) * G00) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
              (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) + pauliZ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [show G00ᴴ * pauliZ * G01 = 0 from br.h00_Z_01, h01_Z_00,
            show G00ᴴ * br.E2p * G01 = _ from br.h00_E2p_01, h01_E2p_00]
          simp only [smul_zero, add_zero]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hC1 : (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * ((-(br.my : ℂ)) • br.E2p + (br.mz : ℂ) • pauliZ) * G11) +
            ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * ((-(br.my : ℂ)) • br.E2p + (br.mz : ℂ) • pauliZ) * G10) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
              (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) - pauliZ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [show G10ᴴ * pauliZ * G11 = 0 from br.h10_Z_11, h11_Z_10,
            show G10ᴴ * br.E2p * G11 = _ from br.h10_E2p_11, h11_E2p_10]
          simp only [smul_zero, add_zero]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hC0, hC1] at h2
        have hS0 : sliceB ctx ((Gperp m')ᴴ * (((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
            (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) + pauliZ)) * U_m) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ)) * ((br.bR : ℂ) * (br.s : ℂ))) •
              sliceB ctx ((Gperp m')ᴴ * U_m) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            sliceB_smul, sliceB_add, hSliceZ m' hm', add_zero, smul_smul]
        have hS1 : sliceB ctx ((Gperp m')ᴴ * (((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
            (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) - pauliZ)) * U_m) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ)) * ((br.bR : ℂ) * (br.s : ℂ))) •
              sliceB ctx ((Gperp m')ᴴ * U_m) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            sliceB_smul, sliceB_sub, hSliceZ m' hm', sub_zero, smul_smul]
        rw [hS0, hS1, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_smul, Matrix.trace_smul] at h2
        have hCoefNe : (br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ)) * ((br.bR : ℂ) * (br.s : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hMyNe (div_ne_zero (neg_ne_zero.mpr hANe) (by norm_num))) hcDiffNe) (mul_ne_zero hBNe hSNe)
        exact (smul_eq_zero.mp h2).resolve_left hCoefNe
      have hSub : sliceB ctx ((Gperp m')ᴴ * U_m) - UB * sliceB ctx ((Gperp m')ᴴ * U_m) * UBᴴ = 0 := by
        apply qmat_eq_zero_of_forall_trace_mul; intro Y
        have h2 := hEvalW2 m' hm' hc01 br.OA_E Y
        dsimp only at h2
        rw [br.hA0E, br.hA1E] at h2
        have hC0 : (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * br.E1p * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * br.E1p * G00) =
            (Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) + (br.s : ℂ) • pauliZ) := by
          rw [show G00ᴴ * br.E1p * G01 = _ from br.h00_E1p_01, h01_E1p_00]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination ((Complex.I / 2) * ((br.bR : ℂ) * (1 : QMat) i j + (br.s : ℂ) * pauliZ i j)) * hc01C_sum
        have hC1 : (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * br.E1p * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * br.E1p * G10) =
            (-Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) - (br.s : ℂ) • pauliZ) := by
          rw [show G10ᴴ * br.E1p * G11 = _ from br.h10_E1p_11, h11_E1p_10]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination ((-Complex.I / 2) * ((br.bR : ℂ) * (1 : QMat) i j - (br.s : ℂ) * pauliZ i j)) * hc01C_sum
        rw [hC0, hC1] at h2
        have hS0 : sliceB ctx ((Gperp m')ᴴ * ((Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) + (br.s : ℂ) • pauliZ)) * U_m) =
            (Complex.I / 2 * (br.bR : ℂ)) • sliceB ctx ((Gperp m')ᴴ * U_m) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            sliceB_smul, sliceB_add, hSliceZ m' hm', smul_zero, add_zero, smul_smul]
        have hS1 : sliceB ctx ((Gperp m')ᴴ * ((-Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) - (br.s : ℂ) • pauliZ)) * U_m) =
            (-(Complex.I / 2 * (br.bR : ℂ))) • sliceB ctx ((Gperp m')ᴴ * U_m) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            sliceB_smul, sliceB_sub, hSliceZ m' hm', smul_zero, sub_zero, smul_smul]; congr 1; ring
        rw [hS0, hS1, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub,
          Matrix.mul_smul, Matrix.trace_smul] at h2
        have hCoefNe : Complex.I / 2 * (br.bR : ℂ) ≠ 0 := mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) hBNe
        exact (smul_eq_zero.mp h2).resolve_left hCoefNe
      ext i j
      have e1 := congrFun (congrFun hAdd i) j; have e2 := congrFun (congrFun hSub i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination (e1 + e2) / 2
    · -- `c0 * c1 ≠ 0`: `W1` at `OA = pauliZ` kills `sliceB ((Gperp m')ᴴ * U_m)` in ONE line!
      have h1 := hEvalW1 m' hm' pauliZ
      dsimp only at h1
      rw [show G00ᴴ * pauliZ * G00 + G10ᴴ * pauliZ * G10 = _ from br.h00_Z_sum,
        show G01ᴴ * pauliZ * G01 + G11ᴴ * pauliZ * G11 = _ from br.h01_Z_sum,
        show G00ᴴ * pauliZ * G01 = 0 from br.h00_Z_01, show G10ᴴ * pauliZ * G11 = 0 from br.h10_Z_11,
        h01_Z_00, h11_Z_10] at h1
      simp only [add_zero, smul_zero] at h1
      have hC : (-(c0 : ℂ) * (c1 : ℂ)) • ((-(br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat)) +
          ((c0 : ℂ) * (c1 : ℂ)) • (((br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat)) =
          (2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sliceB_smul] at h1
      have hc01Ne : (c0 : ℂ) * (c1 : ℂ) ≠ 0 := by exact_mod_cast hc01
      have hCoefNe : 2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ) ≠ 0 := by
        rw [show 2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ) =
          2 * ((c0 : ℂ) * (c1 : ℂ)) * ((br.aR : ℂ) * (br.s : ℂ)) by ring]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hc01Ne) (mul_ne_zero hANe hSNe)
      exact (smul_eq_zero.mp h1).resolve_left hCoefNe
  -- Final 5-line contradiction: `U_mᴴ * Z * U_m = (∑ m', star (c m') * d m') • 1`!
  have hPairZ (m' : Bus B) : ∃ c d : ℂ, (Gperp m')ᴴ * U_m = c • pauliZ ∧ (Gperp m')ᴴ * pauliZ * U_m = d • pauliZ := by
    by_cases hm' : m' = m
    · subst hm'; refine ⟨0, 0, by simp [hGperp_m], by simp [hGperp_m]⟩
    · obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h _).mp (hSlice1 m' hm')
      obtain ⟨d, hd⟩ := (sliceB_eq_zero_iff ctx h _).mp (hSliceZ m' hm')
      exact ⟨c, d, hc, hd⟩
  choose c d hc hd using hPairZ
  have hScal : U_mᴴ * pauliZ * U_m = (∑ m' : Bus B, star (c m') * d m') • (1 : QMat) := by
    calc U_mᴴ * pauliZ * U_m = U_mᴴ * (∑ m' : Bus B, Gperp m' * (Gperp m')ᴴ) * pauliZ * U_m := by
          rw [hGperp_sum, Matrix.mul_one]
      _ = ∑ m' : Bus B, ((Gperp m')ᴴ * U_m)ᴴ * ((Gperp m')ᴴ * pauliZ * U_m) := by
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = ∑ m' : Bus B, (star (c m') * d m') • (1 : QMat) := by
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [hc m', hd m', Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, pauliZ_sq]
      _ = (∑ m' : Bus B, star (c m') * d m') • (1 : QMat) := by rw [← Finset.sum_smul]
  have hTr0 : (U_mᴴ * pauliZ * U_m).trace = 0 := by
    calc (U_mᴴ * pauliZ * U_m).trace = (U_m * (U_mᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by rw [← Matrix.mul_assoc, hUm_R, Matrix.one_mul, pauliZ_trace]
  rw [hScal, Matrix.trace_smul, show (1 : QMat).trace = 2 by simp [Matrix.trace], smul_eq_mul] at hTr0
  have hSum0 : (∑ m' : Bus B, star (c m') * d m') = 0 := by linear_combination hTr0 / 2
  rw [hSum0, zero_smul] at hScal
  have hSq1 : (U_mᴴ * pauliZ * U_m) * (U_mᴴ * pauliZ * U_m) = 1 := by
    calc _ = U_mᴴ * pauliZ * (U_m * U_mᴴ) * pauliZ * U_m := by simp only [Matrix.mul_assoc]
      _ = U_mᴴ * (pauliZ * pauliZ) * U_m := by rw [hUm_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_sq, Matrix.mul_one, hUm_L]
  rw [hScal, Matrix.zero_mul] at hSq1
  have h01 := congrFun (congrFun hSq1 0) 0; simp at h01

/-- Unified `Br2` Bob support-locking: under `Br2Data` on `{u, v}`, EVERY admitted Bob gate
`localLiftB gB ∈ ctx.G` commutes with `siteSupport {u, v}`! -/
private lemma c4a_br2_locks_siteB
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hu0 : u.1 = 0) (hv1 : v.1 = 1)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (br : Br2Data ctx h gA u v)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) :
    gB * siteSupport ({u, v} : Finset (Bus B)) = siteSupport ({u, v} : Finset (Bus B)) * gB := by
  by_contra hNotComm
  have huv_ne : u ≠ v := fun hEq => huv (hEq ▸ h.diagonal_zero u)
  have hgBSwap : localLiftA gB ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA gB) ∈ ctx.G
    rw [← swapWholeMatrix_localLiftB gB, swapWholeMatrix_involutive]; exact hgB
  have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgBSwap).1
  have hgBH : localLiftB gBᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact ctx.hG_adj _ hgB
  have hZeroOfPure (g : SiteGate B) (hPC : IsPureChoiA h.H g) : ZeroOffPhaseA ctx h g := by
    intro O i j hij hOff; ext a1 a2
    obtain ⟨d, c, hEq⟩ := hPC O a1 a2
    have h1 := congrFun (congrFun hEq i) j
    simpa [siteBlock, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, hOff] using h1
  let S : Finset (Bus B) := {u, v}
  obtain ⟨m, U_m, c0, c1, Gperp, hmOut, hUm_L, hUm_R, hc01Sq, hgH_m, hgH_m', hGperp_m, hGperp_sum⟩ :=
    c4a_moving_ray_column_data ctx h hOne u v huv gB hgBU
      (hZeroOfPure gB (eq_tilted_localB_pureChoi ctx h gB hgB))
      (hZeroOfPure gBᴴ (eq_tilted_localB_pureChoi ctx h gBᴴ hgBH))
      (fun T hCut => c4a_subset_comm_gives_strictB2L_proj_B ctx h gB hgB T hCut)
      (fun T hCut => c4a_subset_comm_gives_strictB2L_proj_B ctx h gBᴴ hgBH T hCut)
      hNotComm
  let φ : ℂ := h.H u v / (‖h.H u v‖ : ℂ)
  have hφUnit : star φ * φ = 1 := by
    have hrHPos : 0 < ‖h.H u v‖ := norm_pos_iff.mpr huv
    have hrHNe : (‖h.H u v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrHPos)
    have hNorm : (starRingEnd ℂ) (h.H u v) * h.H u v = (‖h.H u v‖ : ℂ) ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast Complex.normSq_eq_norm_sq (h.H u v)
    simp only [φ, Complex.star_def, map_div₀, Complex.conj_ofReal]
    calc (starRingEnd ℂ) (h.H u v) / (‖h.H u v‖ : ℂ) * (h.H u v / (‖h.H u v‖ : ℂ))
        = ((starRingEnd ℂ) (h.H u v) * h.H u v) / (‖h.H u v‖ : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hNorm, div_self (pow_ne_zero 2 hrHNe)]
  have hφUnit' : φ * star φ = 1 := by rw [mul_comm]; exact hφUnit
  let G00 : QMat := siteBlock gA u u
  let G01 : QMat := star φ • siteBlock gA u v
  let G10 : QMat := φ • siteBlock gA v u
  let G11 : QMat := siteBlock gA v v
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    obtain ⟨u0, v0, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  have hOffM (m' : Bus B) : h.H m m' = 0 := by
    by_contra hnz; rcases hOnly m m' hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hmOut (by simp)
  have hSumS (f : Bus B → ℂ) (hf : ∀ k ∉ S, f k = 0) : ∑ k : Bus B, f k = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_pair huv_ne
    · intro k _ hk; exact hf k hk
  let ψ : Bus B → ℂ := fun k => if k = u then (c0 : ℂ) else if k = v then (c1 : ℂ) * star φ else 0
  let ψp : Bus B → ℂ := fun k => if k = u then -(c1 : ℂ) else if k = v then (c0 : ℂ) * star φ else 0
  change ∀ (a b : Qubit) (k : Bus B), gBᴴ (a, k) (b, m) = U_m a b * ψ k at hgH_m
  change ∀ (m' : Bus B), m' ≠ m → ∀ (a b : Qubit) (k : Bus B), k ∈ S → gBᴴ (a, k) (b, m') = Gperp m' a b * ψp k at hgH_m'
  have hZ0 : sliceB ctx pauliZ = 0 := (sliceB_eq_zero_iff ctx h pauliZ).mpr ⟨1, by simp⟩
  have hLiftA (U : SiteGate B) (p1 p2 : Path) (k1 k2 : Bus B) :
      localLiftA U (p1, k1) (p2, k2) = if p1.2 = p2.2 then U (p1.1, k1) (p2.1, k2) else 0 := by
    rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
    by_cases hy : y1 = y2 <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, hy]
  have hLiftB (U : SiteGate B) (p1 p2 : Path) (k1 k2 : Bus B) :
      localLiftB U (p1, k1) (p2, k2) = if p1.1 = p2.1 then U (p1.2, k1) (p2.2, k2) else 0 := by
    rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
    by_cases hx : x1 = x2 <;> simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, hx]
  -- Master evaluator for `W1 = localLiftA gA * localLiftB gBᴴ` on `(m', m)` (`m' ≠ m`):
  have hEvalW1 (m' : Bus B) (hm' : m' ≠ m) (OA : QMat) :
      let B00 := G00ᴴ * OA * G00 + G10ᴴ * OA * G10
      let B11 := G01ᴴ * OA * G01 + G11ᴴ * OA * G11
      let B01 := G00ᴴ * OA * G01 + G10ᴴ * OA * G11
      let B10 := G01ᴴ * OA * G00 + G11ᴴ * OA * G10
      let C := (-(c0 : ℂ) * (c1 : ℂ)) • B00 + ((c0 : ℂ) * (c1 : ℂ)) • B11 +
        (-((c1 : ℂ) * (c1 : ℂ))) • B01 + ((c0 : ℂ) * (c0 : ℂ)) • B10
      U_m * sliceB ctx C * (Gperp m')ᴴ = 0 := by
    dsimp only
    apply qmat_eq_zero_of_forall_trace_mul
    intro OB
    let W1 : Gate (Bus B) := localLiftA gA * localLiftB gBᴴ
    have hW1mem : W1 ∈ ctx.G := ctx.hG_mul _ hgA _ hgBH
    have h0 := c4a_hAnn_single_trace_zero ctx h W1 hW1mem m m' hm'.symm (hOffM m') OA OB
    let B00 := G00ᴴ * OA * G00 + G10ᴴ * OA * G10
    let B11 := G01ᴴ * OA * G01 + G11ᴴ * OA * G11
    let B01 := G00ᴴ * OA * G01 + G10ᴴ * OA * G11
    let B10 := G01ᴴ * OA * G00 + G11ᴴ * OA * G10
    let C := (-(c0 : ℂ) * (c1 : ℂ)) • B00 + ((c0 : ℂ) * (c1 : ℂ)) • B11 +
      (-((c1 : ℂ) * (c1 : ℂ))) • B01 + ((c0 : ℂ) * (c0 : ℂ)) • B10
    have hEntry (a1 a2 b1 b2 : Qubit) :
        (W1ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W1) ((a1, b1), m') ((a2, b2), m) =
        C a1 a2 * ((Gperp m')ᴴ * OB * U_m) b1 b2 := by
      have hMid :
          W1ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W1 =
          localLiftB gB * (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
            (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * localLiftB gBᴴ := by
        dsimp only [W1]
        rw [Matrix.conjTranspose_mul, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]
        have hInner :
            localLiftA gAᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA =
            localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
              (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
          exact localLiftA_conj_kron gA OA OB
        calc localLiftB gB * localLiftA gAᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA gA * localLiftB gBᴴ)
            = localLiftB gB * (localLiftA gAᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA) * localLiftB gBᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hInner]
      rw [hMid, Matrix.mul_apply, Fintype.sum_prod_type]
      have hMidEntry (y1 y2 : Qubit) (k1 k2 : Bus B) :
          (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
            (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, y1), k1) ((a2, y2), k2) =
          (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, k1) (a2, k2) * OB y1 y2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single y1]
          · rw [Finset.sum_eq_single k2]
            · rw [hLiftA]; simp [Matrix.kroneckerMap_apply]
            · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
            · intro hk; exact (hk (Finset.mem_univ k2)).elim
          · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by rw [hLiftA, if_neg (Ne.symm hy), zero_mul]
          · intro hy; exact (hy (Finset.mem_univ y1)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · intro hx; exact (hx (Finset.mem_univ a2)).elim
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
      · have hSum2 (y2 : Qubit) :
            (∑ k2 : Bus B,
              (localLiftB gB * (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
                (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) ((a1, b1), m') ((a2, y2), k2) *
                localLiftB gBᴴ ((a2, y2), k2) ((a2, b2), m)) =
            ∑ k2 ∈ S,
              (localLiftB gB * (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
                (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) ((a1, b1), m') ((a2, y2), k2) *
                (U_m y2 b2 * ψ k2) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun k2 _ => by rw [hLiftB, if_pos rfl, hgH_m y2 b2 k2]
          · intro k2 _ hk2; rw [hLiftB, if_pos rfl, hgH_m y2 b2 k2]
            rw [show ψ k2 = 0 by
              simp [ψ, show k2 ≠ u from fun e => hk2 (by simp [S, e]), show k2 ≠ v from fun e => hk2 (by simp [S, e])], mul_zero, mul_zero]
        simp_rw [hSum2]
        have hInner (y2 : Qubit) (k2 : Bus B) (hk2 : k2 ∈ S) :
            (localLiftB gB * (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
              (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) ((a1, b1), m') ((a2, y2), k2) =
            ∑ y1 : Qubit, ∑ k1 ∈ S, star (Gperp m' y1 b1 * ψp k1) *
              ((gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, k1) (a2, k2) * OB y1 y2) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a1]
          · refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun k1 hk1 => ?_
              rw [hLiftB]; simp only [↓reduceIte, hMidEntry y1 y2 k1 k2]
              have h1 : gB (b1, m') (y1, k1) = star (gBᴴ (y1, k1) (b1, m')) := by simp [Matrix.conjTranspose_apply]
              rw [h1, hgH_m' m' hm' y1 b1 k1 hk1]
            · intro k1 _ hk1
              rw [hLiftB]; simp only [↓reduceIte, hMidEntry y1 y2 k1 k2]
              have hZeroM : (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, k1) (a2, k2) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
                by_cases hl : l ∈ S
                · have h0 : (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, k1) (r, l) = 0 := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type]
                    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun j _ => ?_
                    by_cases hjl : j = l
                    · subst hjl
                      have h1 : gAᴴ (a1, k1) (t, j) = 0 := by
                        simp only [Matrix.conjTranspose_apply, br.hBlockZero t a1 j k1 (Or.inl ⟨hl, hk1⟩), star_zero]
                      rw [h1, zero_mul]
                    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hjl]
                  rw [h0, zero_mul]
                · rw [br.hBlockZero r a2 l k2 (Or.inr ⟨hl, hk2⟩), mul_zero]
              rw [hZeroM, zero_mul, mul_zero]
          · intro x _ hx; refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun k1 _ => by
              rw [hLiftB, if_neg (Ne.symm hx), zero_mul]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        have hSiteBlk (k1 k2 : Bus B) (hk1 : k1 ∈ S) (hk2 : k2 ∈ S) :
            (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, k1) (a2, k2) =
            ((siteBlock gA u k1)ᴴ * OA * siteBlock gA u k2 + (siteBlock gA v k1)ᴴ * OA * siteBlock gA v k2) a1 a2 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          have hS' (r : Qubit) :
              (∑ l : Bus B, (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, k1) (r, l) * gA (r, l) (a2, k2)) =
              (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, k1) (r, u) * gA (r, u) (a2, k2) +
              (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, k1) (r, v) * gA (r, v) (a2, k2) :=
            hSumS _ fun l hl => by rw [br.hBlockZero r a2 l k2 (Or.inr ⟨hl, hk2⟩), mul_zero]
          have hL' (r : Qubit) (l : Bus B) :
              (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a1, k1) (r, l) =
              ∑ t : Qubit, star (gA (t, l) (a1, k1)) * OA t r := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single l]
            · simp [Matrix.kroneckerMap_apply]
            · intro j _ hj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hj]
            · intro hl; exact (hl (Finset.mem_univ l)).elim
          simp_rw [hS', hL']
          simp only [siteBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
        have hBlkUU : ((siteBlock gA u u)ᴴ * OA * siteBlock gA u u + (siteBlock gA v u)ᴴ * OA * siteBlock gA v u) a1 a2 = B00 a1 a2 := by
          simp only [B00, G00, G10, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]
          linear_combination -((star (siteBlock gA v u 0 a1) * OA 0 0 + star (siteBlock gA v u 1 a1) * OA 1 0) * siteBlock gA v u 0 a2 +
            (star (siteBlock gA v u 0 a1) * OA 0 1 + star (siteBlock gA v u 1 a1) * OA 1 1) * siteBlock gA v u 1 a2) * hφUnit
        have hBlkVV : ((siteBlock gA u v)ᴴ * OA * siteBlock gA u v + (siteBlock gA v v)ᴴ * OA * siteBlock gA v v) a1 a2 = B11 a1 a2 := by
          simp only [B11, G01, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', star_star, Fin.sum_univ_two]
          linear_combination -((star (siteBlock gA u v 0 a1) * OA 0 0 + star (siteBlock gA u v 1 a1) * OA 1 0) * siteBlock gA u v 0 a2 +
            (star (siteBlock gA u v 0 a1) * OA 0 1 + star (siteBlock gA u v 1 a1) * OA 1 1) * siteBlock gA u v 1 a2) * hφUnit'
        have hBlkUV : star φ * ((siteBlock gA u u)ᴴ * OA * siteBlock gA u v + (siteBlock gA v u)ᴴ * OA * siteBlock gA v v) a1 a2 = B01 a1 a2 := by
          simp only [B01, G00, G01, G10, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]; ring
        have hBlkVU : φ * ((siteBlock gA u v)ᴴ * OA * siteBlock gA u u + (siteBlock gA v v)ᴴ * OA * siteBlock gA v u) a1 a2 = B10 a1 a2 := by
          simp only [B10, G00, G01, G10, G11, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', star_star, Fin.sum_univ_two]; ring
        have hPairS (f : Bus B → ℂ) : ∑ k ∈ S, f k = f u + f v := Finset.sum_pair huv_ne
        have hStep1 (y2 : Qubit) :
            (∑ k2 ∈ S, (localLiftB gB * (localLiftA (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
              (((1 : QMat) ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) ((a1, b1), m') ((a2, y2), k2) * (U_m y2 b2 * ψ k2)) =
            C a1 a2 * ((∑ y1 : Qubit, star (Gperp m' y1 b1) * OB y1 y2) * U_m y2 b2) := by
          rw [hPairS, hInner y2 u (by simp [S]), hInner y2 v (by simp [S])]
          simp_rw [hPairS, hSiteBlk u u (by simp [S]) (by simp [S]), hSiteBlk v u (by simp [S]) (by simp [S]),
            hSiteBlk u v (by simp [S]) (by simp [S]), hSiteBlk v v (by simp [S]) (by simp [S])]
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y1 _ => ?_
          have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
          simp only [ψ, ψp, ↓reduceIte, huv_ne.symm, star_mul', star_neg, star_star, hStarR]
          simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hBlkUU hBlkVV hBlkUV hBlkVU ⊢
          linear_combination
            -(c0 : ℂ) * (c1 : ℂ) * star (Gperp m' y1 b1) * OB y1 y2 * U_m y2 b2 * hBlkUU +
            (c0 : ℂ) * (c1 : ℂ) * star (Gperp m' y1 b1) * OB y1 y2 * U_m y2 b2 * (φ * star φ) * hBlkVV -
            (c1 : ℂ) * (c1 : ℂ) * star (Gperp m' y1 b1) * OB y1 y2 * U_m y2 b2 * hBlkUV +
            (c0 : ℂ) * (c0 : ℂ) * star (Gperp m' y1 b1) * OB y1 y2 * U_m y2 b2 * hBlkVU +
            (c0 : ℂ) * (c1 : ℂ) * star (Gperp m' y1 b1) * OB y1 y2 * U_m y2 b2 * B11 a1 a2 * hφUnit'
        simp_rw [hStep1, ← Finset.mul_sum]
        congr 1
      · intro x _ hx; refine Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun k2 _ => by
          rw [hLiftB, if_neg hx, mul_zero]
      · intro ha; exact (ha (Finset.mem_univ a2)).elim
    have hEq0 : (OB * (U_m * sliceB ctx C * (Gperp m')ᴴ)).trace =
        ∑ p : Path, ∑ q : Path,
          (W1ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W1) (p, m') (q, m) * ctx.ω.matrix q p := by
      have hCyc : (OB * (U_m * sliceB ctx C * (Gperp m')ᴴ)).trace = (((Gperp m')ᴴ * OB * U_m) * sliceB ctx C).trace := by
        calc (OB * (U_m * sliceB ctx C * (Gperp m')ᴴ)).trace
            = ((Gperp m')ᴴ * (OB * (U_m * sliceB ctx C))).trace := by
              rw [← Matrix.mul_assoc _ _ (Gperp m')ᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hCyc, trace_mul_sliceB_eq_sum]
      refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => Finset.sum_congr rfl fun ⟨a2, b2⟩ _ => ?_
      rw [hEntry a1 a2 b1 b2]
    rw [hEq0]; exact h0
  -- Master evaluator for `W2 = D * localLiftA gA * localLiftB gBᴴ` on `(m', m)` (`m' ≠ m`) when `c0 * c1 = 0`:
  have hEvalW2 (m' : Bus B) (hm' : m' ≠ m) (hc01 : c0 * c1 = 0) (OA Y : QMat) :
      let P0 := (ctx.LA 0)ᴴ * OA * ctx.LA 0
      let P1 := (ctx.LA 1)ᴴ * OA * ctx.LA 1
      let C0 := (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * P0 * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * P0 * G00)
      let C1 := (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * P1 * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * P1 * G10)
      (Y * (U_m * sliceB ctx C0 * (Gperp m')ᴴ + UB * (U_m * sliceB ctx C1 * (Gperp m')ᴴ) * UBᴴ)).trace = 0 := by
    dsimp only
    let OB : QMat := ctx.LB 0 * Y * (ctx.LB 0)ᴴ
    have hQ0 : (ctx.LB 0)ᴴ * OB * ctx.LB 0 = Y := by
      dsimp only [OB]
      calc (ctx.LB 0)ᴴ * (ctx.LB 0 * Y * (ctx.LB 0)ᴴ) * ctx.LB 0
          = ((ctx.LB 0)ᴴ * ctx.LB 0) * Y * ((ctx.LB 0)ᴴ * ctx.LB 0) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
    have hQ1 : (ctx.LB 1)ᴴ * OB * ctx.LB 1 = UBᴴ * Y * UB := by
      dsimp only [OB, UB]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    let W2 : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB * (localLiftA gA * localLiftB gBᴴ)
    have hW2mem : W2 ∈ ctx.G := ctx.hG_mul _ ctx.hD_mem _ (ctx.hG_mul _ hgA _ hgBH)
    have h0 := c4a_hAnn_single_trace_zero ctx h W2 hW2mem m m' hm'.symm (hOffM m') OA OB
    let P0 := (ctx.LA 0)ᴴ * OA * ctx.LA 0
    let P1 := (ctx.LA 1)ᴴ * OA * ctx.LA 1
    let C0 := (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * P0 * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * P0 * G00)
    let C1 := (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * P1 * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * P1 * G10)
    have hEntry (a1 a2 b1 b2 : Qubit) :
        (W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2) ((a1, b1), m') ((a2, b2), m) =
        C0 a1 a2 * ((Gperp m')ᴴ * Y * U_m) b1 b2 + C1 a1 a2 * ((Gperp m')ᴴ * (UBᴴ * Y * UB) * U_m) b1 b2 := by
      let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
      have hDconj (x1 x2 y1 y2 : Qubit) (l1 l2 : Bus B) :
          (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) ((x1, y1), l1) ((x2, y2), l2) =
          if l1 = l2 then ((ctx.LA l1.1)ᴴ * OA * ctx.LA l1.1) x1 x2 * ((ctx.LB l1.1)ᴴ * OB * ctx.LB l1.1) y1 y2 else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hD_e (p1 p2 : Path) (k1 k2 : Bus B) :
            D (p1, k1) (p2, k2) = if k1 = k2 then ctx.LA k1.1 p1.1 p2.1 * ctx.LB k1.1 p1.2 p2.2 else 0 :=
          sharedTemporalOp_entry ctx.LA ctx.LB p1 p2 k1 k2
        have hDH_e (p1 p2 : Path) (k1 k2 : Bus B) :
            Dᴴ (p1, k1) (p2, k2) = if k1 = k2 then (ctx.LA k1.1)ᴴ p1.1 p2.1 * (ctx.LB k1.1)ᴴ p1.2 p2.2 else 0 := by
          rw [Matrix.conjTranspose_apply, hD_e]
          by_cases hk : k1 = k2
          · subst hk; simp [Matrix.conjTranspose_apply, star_mul']
          · simp [hk, Ne.symm hk]
        by_cases hl : l1 = l2
        · subst hl; simp only [↓reduceIte]
          have hSum (p : Path) :
              (∑ l : Bus B, (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l) * D (p, l) ((x2, y2), l1)) =
              (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l1) *
                (ctx.LA l1.1 p.1 x2 * ctx.LB l1.1 p.2 y2) := by
            rw [Finset.sum_eq_single l1]
            · rw [hD_e]; simp
            · intro l _ hl'; rw [hD_e, if_neg hl', mul_zero]
            · intro h'; exact (h' (Finset.mem_univ l1)).elim
          simp_rw [hSum]
          have hLeft (p : Path) :
              (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l1) =
              ((ctx.LA l1.1)ᴴ * OA) x1 p.1 * ((ctx.LB l1.1)ᴴ * OB) y1 p.2 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            have hInner (r : Path) :
                (∑ j : Bus B, Dᴴ ((x1, y1), l1) (r, j) * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (r, j) (p, l1))) =
                ((ctx.LA l1.1)ᴴ x1 r.1 * (ctx.LB l1.1)ᴴ y1 r.2) * (OA r.1 p.1 * OB r.2 p.2) := by
              rw [Finset.sum_eq_single l1]
              · rw [hDH_e]; simp [Matrix.kroneckerMap_apply]
              · intro j _ hj; rw [hDH_e, if_neg (Ne.symm hj), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ l1)).elim
            simp_rw [hInner, Fintype.sum_prod_type]
            simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
          simp_rw [hLeft, Fintype.sum_prod_type]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hl2 : l = l2
          · subst hl2
            have hL0 : (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((x1, y1), l1) (p, l) = 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : l1 = j
              · subst hj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
              · rw [hDH_e, if_neg hj, zero_mul]
            rw [hL0, zero_mul]
          · rw [hD_e, if_neg hl2, mul_zero]
      -- Compute `M_AB := localLiftA gAᴴ * (Dᴴ * ((OA ⊗ OB) ⊗ 1) * D) * localLiftA gA` on `(k1, k2) ∈ S × S`!
      let M_AB : Gate (Bus B) := localLiftA gAᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftA gA
      have hM_AB_eq (x1 x2 y1 y2 : Qubit) (k1 k2 : Bus B) :
          M_AB ((x1, y1), k1) ((x2, y2), k2) =
          ∑ l : Bus B,
            ((siteBlock gA l k1)ᴴ * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) * siteBlock gA l k2) x1 x2 *
            ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) y1 y2 := by
        dsimp only [M_AB]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hSum1 :
            (∑ p : Qubit, ∑ q : Qubit, ∑ l : Bus B,
              (localLiftA gAᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)) ((x1, y1), k1) ((p, q), l) *
                localLiftA gA ((p, q), l) ((x2, y2), k2)) =
            ∑ l : Bus B, ∑ p : Qubit,
              (∑ t : Qubit, gAᴴ (x1, k1) (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t p) *
                gA (p, l) (x2, k2) * ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) y1 y2 := by
          have h1 : ∀ p : Qubit,
              (∑ q : Qubit, ∑ l : Bus B,
                (localLiftA gAᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)) ((x1, y1), k1) ((p, q), l) *
                  localLiftA gA ((p, q), l) ((x2, y2), k2)) =
              ∑ l : Bus B, (∑ t : Qubit, gAᴴ (x1, k1) (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t p) *
                gA (p, l) (x2, k2) * ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) y1 y2 := by
            intro p; rw [Finset.sum_eq_single y2]
            · refine Finset.sum_congr rfl fun l _ => ?_
              rw [hLiftA]; simp only [↓reduceIte]
              have hL : (localLiftA gAᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))
                  ((x1, y1), k1) ((p, y2), l) =
                  (∑ t : Qubit, gAᴴ (x1, k1) (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t p) *
                    ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) y1 y2 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_eq_single y1]
                · rw [Finset.sum_eq_single l]
                  · rw [hLiftA, hDconj]; simp; ring
                  · intro j _ hj; rw [hDconj, if_neg hj, mul_zero]
                  · intro hl; exact (hl (Finset.mem_univ l)).elim
                · intro q _ hq; refine Finset.sum_eq_zero fun j _ => by rw [hLiftA, if_neg (Ne.symm hq), zero_mul]
                · intro hy; exact (hy (Finset.mem_univ y1)).elim
              rw [hL]; ring
            · intro q _ hq; refine Finset.sum_eq_zero fun l _ => by rw [hLiftA, if_neg hq, mul_zero]
            · intro hy; exact (hy (Finset.mem_univ y2)).elim
          calc (∑ p : Qubit, ∑ q : Qubit, ∑ l : Bus B,
                  (localLiftA gAᴴ * (Dᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)) ((x1, y1), k1) ((p, q), l) *
                    localLiftA gA ((p, q), l) ((x2, y2), k2))
              = ∑ p : Qubit, ∑ l : Bus B,
                  (∑ t : Qubit, gAᴴ (x1, k1) (t, l) * ((ctx.LA l.1)ᴴ * OA * ctx.LA l.1) t p) *
                    gA (p, l) (x2, k2) * ((ctx.LB l.1)ᴴ * OB * ctx.LB l.1) y1 y2 :=
                Finset.sum_congr rfl fun p _ => h1 p
            _ = _ := Finset.sum_comm
        rw [hSum1]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul]; rfl
      have hM_AB_zero (x1 x2 y1 y2 : Qubit) (k1 k2 : Bus B) (hk1 : k1 ∉ S) (hk2 : k2 ∈ S) :
          M_AB ((x1, y1), k1) ((x2, y2), k2) = 0 := by
        rw [hM_AB_eq]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ∈ S
        · have h0 : siteBlock gA l k1 = 0 := by ext r t; exact br.hBlockZero r t l k1 (Or.inl ⟨hl, hk1⟩)
          rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply, zero_mul]
        · have h0 : siteBlock gA l k2 = 0 := by ext r t; exact br.hBlockZero r t l k2 (Or.inr ⟨hl, hk2⟩)
          rw [h0, Matrix.mul_zero, Matrix.zero_apply, zero_mul]
      have hM_AB_S (x1 x2 y1 y2 : Qubit) (k1 k2 : Bus B) (hk1 : k1 ∈ S) (hk2 : k2 ∈ S) :
          M_AB ((x1, y1), k1) ((x2, y2), k2) =
          ((siteBlock gA u k1)ᴴ * P0 * siteBlock gA u k2) x1 x2 * Y y1 y2 +
          ((siteBlock gA v k1)ᴴ * P1 * siteBlock gA v k2) x1 x2 * (UBᴴ * Y * UB) y1 y2 := by
        rw [hM_AB_eq]
        rw [hSumS _ fun l hl => by
          have h0 : siteBlock gA l k2 = 0 := by ext r t; exact br.hBlockZero r t l k2 (Or.inr ⟨hl, hk2⟩)
          rw [h0, Matrix.mul_zero, Matrix.zero_apply, zero_mul]]
        simp only [hu0, hv1, hQ0, hQ1, P0, P1]
      have hW2_eq : W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2 =
          localLiftB gB * M_AB * localLiftB gBᴴ := by
        dsimp only [W2, M_AB, D]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hW2_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a2]
      · have hSum2 (y2 : Qubit) :
            (∑ k2 : Bus B, (localLiftB gB * M_AB) ((a1, b1), m') ((a2, y2), k2) * localLiftB gBᴴ ((a2, y2), k2) ((a2, b2), m)) =
            ∑ k2 ∈ S, (localLiftB gB * M_AB) ((a1, b1), m') ((a2, y2), k2) * (U_m y2 b2 * ψ k2) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun k2 _ => by rw [hLiftB, if_pos rfl, hgH_m y2 b2 k2]
          · intro k2 _ hk2; rw [hLiftB, if_pos rfl, hgH_m y2 b2 k2]
            rw [show ψ k2 = 0 by
              simp [ψ, show k2 ≠ u from fun e => hk2 (by simp [S, e]), show k2 ≠ v from fun e => hk2 (by simp [S, e])], mul_zero, mul_zero]
        simp_rw [hSum2]
        have hInner (y2 : Qubit) (k2 : Bus B) (hk2 : k2 ∈ S) :
            (localLiftB gB * M_AB) ((a1, b1), m') ((a2, y2), k2) =
            ∑ y1 : Qubit, ∑ k1 ∈ S, star (Gperp m' y1 b1 * ψp k1) * M_AB ((a1, y1), k1) ((a2, y2), k2) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a1]
          · refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun k1 hk1 => ?_
              rw [hLiftB]; simp only [↓reduceIte]
              have h1 : gB (b1, m') (y1, k1) = star (gBᴴ (y1, k1) (b1, m')) := by simp [Matrix.conjTranspose_apply]
              rw [h1, hgH_m' m' hm' y1 b1 k1 hk1]
            · intro k1 _ hk1; rw [hLiftB]; simp only [↓reduceIte, hM_AB_zero a1 a2 y1 y2 k1 k2 hk1 hk2, mul_zero]
          · intro x _ hx; refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun k1 _ => by
              rw [hLiftB, if_neg (Ne.symm hx), zero_mul]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        have hPairS (f : Bus B → ℂ) : ∑ k ∈ S, f k = f u + f v := Finset.sum_pair huv_ne
        have hc01C : (c0 : ℂ) * (c1 : ℂ) = 0 := by exact_mod_cast hc01
        have hStep1 (y2 : Qubit) :
            (∑ k2 ∈ S, (localLiftB gB * M_AB) ((a1, b1), m') ((a2, y2), k2) * (U_m y2 b2 * ψ k2)) =
            C0 a1 a2 * ((∑ y1 : Qubit, star (Gperp m' y1 b1) * Y y1 y2) * U_m y2 b2) +
            C1 a1 a2 * ((∑ y1 : Qubit, star (Gperp m' y1 b1) * (UBᴴ * Y * UB) y1 y2) * U_m y2 b2) := by
          rw [hPairS, hInner y2 u (by simp [S]), hInner y2 v (by simp [S])]
          simp_rw [hPairS, hM_AB_S a1 a2 _ y2 u u (by simp [S]) (by simp [S]),
            hM_AB_S a1 a2 _ y2 v u (by simp [S]) (by simp [S]),
            hM_AB_S a1 a2 _ y2 u v (by simp [S]) (by simp [S]),
            hM_AB_S a1 a2 _ y2 v v (by simp [S]) (by simp [S])]
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y1 _ => ?_
          have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
          simp only [ψ, ψp, ↓reduceIte, huv_ne.symm, star_mul', star_neg, star_star, hStarR]
          have h01U : star φ * ((siteBlock gA u u)ᴴ * P0 * siteBlock gA u v) a1 a2 = (G00ᴴ * P0 * G01) a1 a2 := by
            simp only [G00, G01, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          have h10U : φ * ((siteBlock gA u v)ᴴ * P0 * siteBlock gA u u) a1 a2 = (G01ᴴ * P0 * G00) a1 a2 := by
            simp only [G00, G01, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          have h01V : star φ * ((siteBlock gA v u)ᴴ * P1 * siteBlock gA v v) a1 a2 = (G10ᴴ * P1 * G11) a1 a2 := by
            simp only [G10, G11, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          have h10V : φ * ((siteBlock gA v v)ᴴ * P1 * siteBlock gA v u) a1 a2 = (G11ᴴ * P1 * G10) a1 a2 := by
            simp only [G10, G11, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          simp only [C0, C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination
            star (Gperp m' y1 b1) * Y y1 y2 * U_m y2 b2 *
              ((-((siteBlock gA u u)ᴴ * P0 * siteBlock gA u u) a1 a2 +
                φ * star φ * ((siteBlock gA u v)ᴴ * P0 * siteBlock gA u v) a1 a2) * hc01C -
                (c1 : ℂ) * (c1 : ℂ) * h01U + (c0 : ℂ) * (c0 : ℂ) * h10U) +
            star (Gperp m' y1 b1) * (UBᴴ * Y * UB) y1 y2 * U_m y2 b2 *
              ((-((siteBlock gA v u)ᴴ * P1 * siteBlock gA v u) a1 a2 +
                φ * star φ * ((siteBlock gA v v)ᴴ * P1 * siteBlock gA v v) a1 a2) * hc01C -
                (c1 : ℂ) * (c1 : ℂ) * h01V + (c0 : ℂ) * (c0 : ℂ) * h10V)
        simp_rw [hStep1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
      · intro x _ hx; refine Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun k2 _ => by
          rw [hLiftB, if_neg hx, mul_zero]
      · intro ha; exact (ha (Finset.mem_univ a2)).elim
    have hTrEq :
        (Y * (U_m * sliceB ctx C0 * (Gperp m')ᴴ + UB * (U_m * sliceB ctx C1 * (Gperp m')ᴴ) * UBᴴ)).trace =
        ∑ p : Path, ∑ q : Path,
          (W2ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W2) (p, m') (q, m) * ctx.ω.matrix q p := by
      have hCyc0 : (Y * (U_m * sliceB ctx C0 * (Gperp m')ᴴ)).trace = (((Gperp m')ᴴ * Y * U_m) * sliceB ctx C0).trace := by
        calc (Y * (U_m * sliceB ctx C0 * (Gperp m')ᴴ)).trace
            = ((Gperp m')ᴴ * (Y * (U_m * sliceB ctx C0))).trace := by
              rw [← Matrix.mul_assoc _ _ (Gperp m')ᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hCyc1 : (Y * (UB * (U_m * sliceB ctx C1 * (Gperp m')ᴴ) * UBᴴ)).trace =
          (((Gperp m')ᴴ * (UBᴴ * Y * UB) * U_m) * sliceB ctx C1).trace := by
        calc (Y * (UB * (U_m * sliceB ctx C1 * (Gperp m')ᴴ) * UBᴴ)).trace
            = (UBᴴ * (Y * (UB * (U_m * sliceB ctx C1 * (Gperp m')ᴴ)))).trace := by
              rw [← Matrix.mul_assoc _ _ UBᴴ, Matrix.trace_mul_comm]
          _ = ((UBᴴ * Y * UB) * (U_m * sliceB ctx C1 * (Gperp m')ᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Gperp m')ᴴ * ((UBᴴ * Y * UB) * (U_m * sliceB ctx C1))).trace := by
              rw [← Matrix.mul_assoc _ _ (Gperp m')ᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.trace_add, hCyc0, hCyc1, trace_mul_sliceB_eq_sum, trace_mul_sliceB_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a2, b2⟩ _ => ?_
      rw [hEntry a1 a2 b1 b2]; ring
    rw [hTrEq]; exact h0
  -- Now prove `U_m * sliceB ctx 1 * (Gperp m')ᴴ = 0` for ALL `m' ≠ m`!
  have hSNe : (br.s : ℂ) ≠ 0 := fun h0 => by have h' : br.s = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.hsSq]
  have hANe : (br.aR : ℂ) ≠ 0 := fun h0 => by have h' : br.aR = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.haRSq]
  have hBNe : (br.bR : ℂ) ≠ 0 := fun h0 => by have h' : br.bR = 0 := Complex.ofReal_eq_zero.mp h0; nlinarith [br.hbRSq]
  have hMyNe : (br.my : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr br.hmyNe
  have hc01C_sum : (c0 : ℂ) * (c0 : ℂ) + (c1 : ℂ) * (c1 : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using hc01Sq : c0 * c0 + c1 * c1 = 1)
  have h01_E1p_00 : G01ᴴ * br.E1p * G00 = (Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) + (br.s : ℂ) • pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h00_E1p_01
    have hL : ((siteBlock gA u u)ᴴ * br.E1p * (star φ • siteBlock gA u v))ᴴ = G01ᴴ * br.E1p * G00 := by
      simp only [G00, G01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE1p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, star_ofNat, neg_neg]
  have h11_E1p_10 : G11ᴴ * br.E1p * G10 = (-Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) - (br.s : ℂ) • pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h10_E1p_11
    have hL : ((φ • siteBlock gA v u)ᴴ * br.E1p * siteBlock gA v v)ᴴ = G11ᴴ * br.E1p * G10 := by
      simp only [G10, G11, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE1p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, star_ofNat]
  have h01_E2p_00 : G01ᴴ * br.E2p * G00 = (-(br.aR : ℂ) / 2) • (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) + pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h00_E2p_01
    have hL : ((siteBlock gA u u)ᴴ * br.E2p * (star φ • siteBlock gA u v))ᴴ = G01ᴴ * br.E2p * G00 := by
      simp only [G00, G01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, star_ofNat]
  have h11_E2p_10 : G11ᴴ * br.E2p * G10 = ((br.aR : ℂ) / 2) • (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) - pauliZ) := by
    have h1 := congrArg Matrix.conjTranspose br.h10_E2p_11
    have hL : ((φ • siteBlock gA v u)ᴴ * br.E2p * siteBlock gA v v)ᴴ = G11ᴴ * br.E2p * G10 := by
      simp only [G10, G11, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, br.hE2p_H, Matrix.mul_assoc]
    rw [hL] at h1; rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pauliZ_conjTranspose,
      star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, star_ofNat]
  have h01_Z_00 : G01ᴴ * pauliZ * G00 = 0 := by
    have h1 := congrArg Matrix.conjTranspose br.h00_Z_01
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose,
      Matrix.conjTranspose_zero] at h1
    simpa only [G00, G01, Matrix.mul_assoc] using h1
  have h11_Z_10 : G11ᴴ * pauliZ * G10 = 0 := by
    have h1 := congrArg Matrix.conjTranspose br.h10_Z_11
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_conjTranspose,
      Matrix.conjTranspose_zero] at h1
    simpa only [G10, G11, Matrix.mul_assoc] using h1
  have hK0 (m' : Bus B) (hm' : m' ≠ m) : U_m * sliceB ctx 1 * (Gperp m')ᴴ = 0 := by
    by_cases hc01 : c0 * c1 = 0
    · have hcDiffNe : (c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ) ≠ 0 := by
        intro h0; have hR : c0 * c0 - c1 * c1 = 0 := by exact_mod_cast h0
        rcases mul_eq_zero.mp hc01 with rfl | rfl <;> nlinarith [hc01Sq]
      let K : QMat := U_m * sliceB ctx 1 * (Gperp m')ᴴ
      have hAdd : K + UB * K * UBᴴ = 0 := by
        apply qmat_eq_zero_of_forall_trace_mul; intro Y
        have h2 := hEvalW2 m' hm' hc01 pauliZ Y
        dsimp only at h2
        rw [br.hA0Z, br.hA1Z] at h2
        have hC0 : (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * ((br.my : ℂ) • br.E2p + (br.mz : ℂ) • pauliZ) * G01) +
            ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * ((br.my : ℂ) • br.E2p + (br.mz : ℂ) • pauliZ) * G00) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
              (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) + pauliZ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [show G00ᴴ * pauliZ * G01 = 0 from br.h00_Z_01, h01_Z_00,
            show G00ᴴ * br.E2p * G01 = _ from br.h00_E2p_01, h01_E2p_00]
          simp only [smul_zero, add_zero]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hC1 : (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * ((-(br.my : ℂ)) • br.E2p + (br.mz : ℂ) • pauliZ) * G11) +
            ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * ((-(br.my : ℂ)) • br.E2p + (br.mz : ℂ) • pauliZ) * G10) =
            ((br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ))) •
              (((br.bR : ℂ) * (br.s : ℂ)) • (1 : QMat) - pauliZ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [show G10ᴴ * pauliZ * G11 = 0 from br.h10_Z_11, h11_Z_10,
            show G10ᴴ * br.E2p * G11 = _ from br.h10_E2p_11, h11_E2p_10]
          simp only [smul_zero, add_zero]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hC0, hC1] at h2
        simp only [sliceB_smul, sliceB_add, sliceB_sub, hZ0, add_zero, sub_zero, smul_smul,
          Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.trace_smul] at h2
        have hCoefNe : (br.my : ℂ) * (-(br.aR : ℂ) / 2) * ((c0 : ℂ) * (c0 : ℂ) - (c1 : ℂ) * (c1 : ℂ)) * ((br.bR : ℂ) * (br.s : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hMyNe (div_ne_zero (neg_ne_zero.mpr hANe) (by norm_num))) hcDiffNe) (mul_ne_zero hBNe hSNe)
        exact (smul_eq_zero.mp h2).resolve_left hCoefNe
      have hSub : K - UB * K * UBᴴ = 0 := by
        apply qmat_eq_zero_of_forall_trace_mul; intro Y
        have h2 := hEvalW2 m' hm' hc01 br.OA_E Y
        dsimp only at h2
        rw [br.hA0E, br.hA1E] at h2
        have hC0 : (-((c1 : ℂ) * (c1 : ℂ))) • (G00ᴴ * br.E1p * G01) + ((c0 : ℂ) * (c0 : ℂ)) • (G01ᴴ * br.E1p * G00) =
            (Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) + (br.s : ℂ) • pauliZ) := by
          rw [show G00ᴴ * br.E1p * G01 = _ from br.h00_E1p_01, h01_E1p_00]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination ((Complex.I / 2) * ((br.bR : ℂ) * (1 : QMat) i j + (br.s : ℂ) * pauliZ i j)) * hc01C_sum
        have hC1 : (-((c1 : ℂ) * (c1 : ℂ))) • (G10ᴴ * br.E1p * G11) + ((c0 : ℂ) * (c0 : ℂ)) • (G11ᴴ * br.E1p * G10) =
            (-Complex.I / 2 : ℂ) • ((br.bR : ℂ) • (1 : QMat) - (br.s : ℂ) • pauliZ) := by
          rw [show G10ᴴ * br.E1p * G11 = _ from br.h10_E1p_11, h11_E1p_10]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination ((-Complex.I / 2) * ((br.bR : ℂ) * (1 : QMat) i j - (br.s : ℂ) * pauliZ i j)) * hc01C_sum
        rw [hC0, hC1] at h2
        simp only [sliceB_smul, sliceB_add, sliceB_sub, hZ0, smul_zero, add_zero, sub_zero, smul_smul,
          Matrix.mul_smul, Matrix.smul_mul] at h2
        have hNeg : (-Complex.I / 2 : ℂ) * (br.bR : ℂ) = -(Complex.I / 2 * (br.bR : ℂ)) := by ring
        rw [hNeg, neg_smul, ← sub_eq_add_neg, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul] at h2
        have hCoefNe : Complex.I / 2 * (br.bR : ℂ) ≠ 0 := mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) hBNe
        exact (smul_eq_zero.mp h2).resolve_left hCoefNe
      ext i j
      have e1 := congrFun (congrFun hAdd i) j; have e2 := congrFun (congrFun hSub i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination (e1 + e2) / 2
    · have h1 := hEvalW1 m' hm' pauliZ
      dsimp only at h1
      rw [show G00ᴴ * pauliZ * G00 + G10ᴴ * pauliZ * G10 = _ from br.h00_Z_sum,
        show G01ᴴ * pauliZ * G01 + G11ᴴ * pauliZ * G11 = _ from br.h01_Z_sum,
        show G00ᴴ * pauliZ * G01 = 0 from br.h00_Z_01, show G10ᴴ * pauliZ * G11 = 0 from br.h10_Z_11,
        h01_Z_00, h11_Z_10] at h1
      simp only [add_zero, smul_zero] at h1
      have hC : (-(c0 : ℂ) * (c1 : ℂ)) • ((-(br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat)) +
          ((c0 : ℂ) * (c1 : ℂ)) • (((br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat)) =
          (2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ)) • (1 : QMat) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hC, sliceB_smul, Matrix.mul_smul, Matrix.smul_mul] at h1
      have hc01Ne : (c0 : ℂ) * (c1 : ℂ) ≠ 0 := by exact_mod_cast hc01
      have hCoefNe : 2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ) ≠ 0 := by
        rw [show 2 * (c0 : ℂ) * (c1 : ℂ) * (br.aR : ℂ) * (br.s : ℂ) =
          2 * ((c0 : ℂ) * (c1 : ℂ)) * ((br.aR : ℂ) * (br.s : ℂ)) by ring]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hc01Ne) (mul_ne_zero hANe hSNe)
      exact (smul_eq_zero.mp h1).resolve_left hCoefNe
  -- Final 4-line contradiction via `c4_rhoB_left_cancel`!
  have hAllZero (m' : Bus B) : Gperp m' = 0 := by
    by_cases hm' : m' = m
    · subst hm'; exact hGperp_m
    · have h1 : sliceB ctx 1 * (Gperp m')ᴴ = 0 := by
        calc sliceB ctx 1 * (Gperp m')ᴴ = (U_mᴴ * U_m) * (sliceB ctx 1 * (Gperp m')ᴴ) := by rw [hUm_L, Matrix.one_mul]
          _ = U_mᴴ * (U_m * sliceB ctx 1 * (Gperp m')ᴴ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hK0 m' hm', Matrix.mul_zero]
      have h2 := c4_rhoB_left_cancel ctx h (Gperp m')ᴴ h1
      simpa [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h2
  have hSum0 : (∑ m' : Bus B, Gperp m' * (Gperp m')ᴴ) = 0 :=
    Finset.sum_eq_zero fun m' _ => by rw [hAllZero m', Matrix.zero_mul]
  rw [hSum0] at hGperp_sum
  have h01 := congrFun (congrFun hGperp_sum 0) 0; simp at h01

/-- **MAIN `C4A` NON-SYMMETRIC CROSS-ORDER CONTRADICTION (`False`):**
Under `hOne : h.edgeCount = 1`, `¬ClockP00`, `¬ClockP11`, `ClockP01`, cross-order unique edge,
and ANY non-symmetric Alice gate `gA ∈ ctx.G`, EVERY letter `l ∈ wordLetters` commutes with
`busObs (mediatorSupportProj {u, v})`, contradicting `cross_order_terminal_contradiction`! -/
theorem c4a_edge1_crossOrder_br2_false
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (hNotAllSym : ¬ ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    False := by
  push_neg at hNotAllSym
  obtain ⟨gA, O₀, u0, v0, hgA, huv0, hNe0⟩ := hNotAllSym
  have hCross0 : u0.1 ≠ v0.1 := hAllCross u0 v0 huv0
  -- Orient `(u, v)` so `u.1 = 0, v.1 = 1`:
  have hOriented : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 = 0 ∧ v.1 = 1 ∧
      h.H u v • siteBlock (gAᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) v u ≠
      h.H v u • siteBlock (gAᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v := by
    rcases qubit_eq_zero_or_one u0.1 with hu | hu <;> rcases qubit_eq_zero_or_one v0.1 with hv | hv
    · exact (hCross0 (hu.trans hv.symm)).elim
    · exact ⟨u0, v0, huv0, hu, hv, hNe0⟩
    · have hvu : h.H v0 u0 ≠ 0 := by
        have h1 := congrFun (congrFun h.hermitian v0) u0; simp only [Matrix.conjTranspose_apply] at h1
        rw [← h1]; exact star_ne_zero.mpr huv0
      exact ⟨v0, u0, hvu, hv, hu, hNe0.symm⟩
    · exact (hCross0 (hu.trans hv.symm)).elim
  obtain ⟨u, v, huv, hu0, hv1, hNe⟩ := hOriented
  obtain ⟨br⟩ := c4a_edge1_nonsym_br2_data ctx h hOne hNotP00 hNotP11 hP01 gA hgA u v huv hu0 hv1 ⟨O₀, hNe⟩
  obtain ⟨c, u', v', he', hC', hOnly'⟩ := unique_edge_data h hOne
  have hS_eq : compSet h.H h.hermitian c = ({u, v} : Finset (Bus B)) := by
    rw [hC']
    rcases hOnly' u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm v u
  let S : Finset (Bus B) := {u, v}
  let P : Gate (Bus B) := busObs (mediatorSupportProj S)
  have hFixed : ∀ l ∈ wordLetters, Commute P l.toMatrix := by
    intro l hl
    have hMem := hWordMem l hl
    cases l with
    | siteA gW =>
      have hCommS : gW * siteSupport S = siteSupport S * gW :=
        c4a_br2_locks_siteA_pureChoi ctx h hOne hNotP00 hNotP11 hP01 u v huv hu0 hv1 gA hgA br gW hMem
      have hLiftP : P = localLiftA (siteSupport S) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> by_cases hs : m1 ∈ S <;>
          simp [P, busObs, localLiftA, agLayout, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, ha, hb, hm]
      show P * localLiftA gW = localLiftA gW * P
      rw [hLiftP, HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hCommS]
    | siteB gB =>
      have hCommS : gB * siteSupport S = siteSupport S * gB :=
        c4a_br2_locks_siteB ctx h hOne u v huv hu0 hv1 gA hgA br gB hMem
      have hLiftP : P = localLiftB (siteSupport S) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> by_cases hs : m1 ∈ S <;>
          simp [P, busObs, localLiftB, bgLayout, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, ha, hb, hm]
      show P * localLiftB gB = localLiftB gB * P
      rw [hLiftP, HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hCommS]
  have hAll : Commute P (localCircuit wordLetters) := by
    clear hWordT hWordMem
    induction wordLetters with
    | nil => exact Commute.one_right P
    | cons l tl ih =>
      exact (ih (fun k hk => hFixed k (List.mem_cons_of_mem l hk))).mul_right (hFixed l (by simp))
  rw [hWordT] at hAll
  apply cross_order_terminal_contradiction h u v huv (hAllCross u v huv) A f hCompare
  intro i j hi hj p q
  have hEntry := congrFun (congrFun hAll.eq (p, i)) (q, j)
  have hiS : i ∉ S := by simpa [S] using hi
  have hjS : j ∈ S := by simpa [S] using hj
  change (P * ctx.T) (p, i) (q, j) = (ctx.T * P) (p, i) (q, j) at hEntry
  have hP_diag (x y : Whole (Bus B)) :
      P x y = if x = y then (if x.2 ∈ S then (1 : ℂ) else 0) else 0 := by
    rcases x with ⟨px, ix⟩; rcases y with ⟨py, iy⟩
    simp only [P, busObs, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hp : px = py <;> by_cases hi' : ix = iy <;> simp [hp, hi']
  have hL0 : (P * ctx.T) (p, i) (q, j) = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ => ?_
    rw [hP_diag]; by_cases hx : (p, i) = x
    · subst hx; simp [hiS]
    · simp [hx]
  have hR0 : (ctx.T * P) (p, i) (q, j) = ctx.T (p, i) (q, j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (q, j)]
    · rw [hP_diag]; simp [hjS]
    · intro x _ hx; rw [hP_diag, if_neg hx, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL0, hR0] at hEntry; exact hEntry.symm

end Section3CBr2SupportLocking

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Finish

/-! ## Section 4: Whole-Cell `C4A_REGIME3_ADV_EDGE1` Return & Frozen 4-Cell Partition Shrink (4 → 3 Open Cells) -/

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private unique_edge_data from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private siteBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

/-- **WHOLE-CELL `C4A_REGIME3_ADV_EDGE1` UNCONDITIONAL CLOSURE (ZERO UNPAID CALLBACKS):**
Discharges 100% of `EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h` (`h.edgeCount = 1 ∧ ¬ClockP00 ∧
¬ClockP11 ∧ ClockP01`) directly at the exact `hC4A` parameter type of frozen
`SixBirdsQGGR.Verdict.eq_tilted_edge_regime_4cell_partition`. -/
theorem eq_tilted_cell4a_close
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
      EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters _temporalLetters h hLayout hω hWmem _hTmem hWT _hTD hCirc hOut hC4A
  rcases hC4A with ⟨hOne, hNotP00, hNotP11, hP01⟩
  have hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hNotP00 ⟨w, hw⟩
  have hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP11 ⟨w, hw⟩
  have hZeroAll := c4a_zeroOffPhaseA ctx h hOne hNotP00 hNotP11 hP01
  have hZeroCross : ∀ (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest))),
      localLiftA g ∈ ctx.G →
      ∀ (O : CMatrix Qubit Qubit) (i j : Qubit × Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g) i j = 0 :=
    fun g hg O i j hij hHij => hZeroAll g hg O i j (fun hEq => hij (congrArg Prod.fst hEq)) hHij
  by_cases hAllSame : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = j.1
  · exact (false_of_eq_tilted_regime3_zeroCrossOff_edge1_sameOrder ctx h wordLetters hWmem hWT
      hOne hAllSame hR00 hR11 hZeroCross).elim
  · have hAllCross : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 ≠ j.1 := by
      push_neg at hAllSame
      obtain ⟨u0, v0, h0, hne0⟩ := hAllSame
      obtain ⟨_, a, b, _, _, hOnly⟩ := unique_edge_data h hOne
      rcases hOnly u0 v0 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne0
        · exact hne0.symm
      · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne0.symm
        · exact hne0
    obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
    by_cases hSymAll : ∀ (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
        (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
        localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
        h.H u v • siteBlock
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g) v u =
        h.H v u • siteBlock
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g) u v
    · have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA g ∈ ctx.G → HeadlineShadowGQuantumB2R3Repair.IsPureChoiA h.H g :=
        fun g hg => eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA ctx h hOne g hg (hZeroAll g hg)
          (fun O u v huv => hSymAll g O u v hg huv)
      apply not_gie_of_ppt_return m
      rw [← hOut]
      exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
        wordLetters hWmem hWT (K * ctx.ω.matrix) f hCompare
        _ (m.point.mediator.reindex e).positive
    · exact (c4a_edge1_crossOrder_br2_false ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hCompare hOne hAllCross hNotP00 hNotP11 hP01 hSymAll).elim

/-- **FROZEN 4-CELL PARTITION `EQ_TILTED_EDGE_REGIME_4CELL_V2` SHRUNK FROM 4 TO 3 OPEN CELLS
(`C4A_REGIME3_ADV_EDGE1` PAID!):**
Plugs `eq_tilted_cell4a_close` directly into frozen `SixBirdsQGGR.Verdict.eq_tilted_edge_regime_4cell_partition`,
leaving only `{C2_REGIME2_V2, C3_REGIME4_V2, C4B_REGIME3_ADV_EDGE2_16}` open. -/
theorem eq_tilted_v2_3cells_remaining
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
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4B : ∀ (rest : ℕ) (hrest : 0 < rest),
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
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  eq_tilted_edge_regime_4cell_partition kappa m hBase hShadow hBg hEqTilted hC2 hC3
    (eq_tilted_cell4a_close kappa m hBase hShadow hBg) hC4B

end SixBirdsQGGR.Verdict
