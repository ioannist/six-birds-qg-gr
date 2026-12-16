import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinitePartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1Close

/-!
# Cell-3 (`EQEQ_C3_BOTH_NON_Z_REL`) Exact 3-Regime / 9-Pair Classification,
Universal Non-Commutation of `ω` with `U_A ⊗ U_B`, Unified 3-Basis Non-`Z` Rigidity Laws,
and Honest Regime Dispatcher for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261203B-EQEQ-CELL3-BOTH-NONZ-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Target Cell:** `EQEQ_C3_BOTH_NON_Z_REL` (`¬ RelClockZPresA ctx' ∧ ¬ RelClockZPresB ctx'`) in
frozen 3-cell partition `EQ_EQ_REL_CLOCK_3CELL_V1` (`SixBirdsQGGR.Verdict.eq_eq_3cell_partition`).
**Strict Additive Child of Frozen `HeadlineShadowGQuantumB2R3EqEqFinitePartition.lean` &
`HeadlineShadowGQuantumB2R3EqEqCell1Close.lean`:** ZERO edits to any frozen file; strictly
standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Honest Scope Notice
Exact `ℚ(i)` Phase 0A verification (`physics_atlas/wp5_mediation/eqeq_cell3/check_phase0.py`)
established two strategy-changing obstructions inside `EQEQ_C3_BOTH_NON_Z_REL`:
1. Single-letter obstructions refuting the "no order-splitting letter" hypothesis:
   - bus-monomial order-splitting `SWAP(1,3)` is silent on all of `<g, D>` (`dim=49, stab=True`);
   - **non-monomial, strictly order-splitting** `g_eig3 = Y_A ⊗ R_{0,3} ⊕ I_{1,2}` is silent on
     100% full signed-orbit saturation of `<g_eig3, D>` (`dim=72, stab=True`, zero residuals!)
     in the `eqnp_eqnp` regime (`U_A = 3/5 I + 4/5 i Y`, `U_B = 3/5 I - 4/5 i X`).
2. Strict-B2 (`obs_rk = 5, Tr(K) = 1/3`) depth-2 `(T, D)` obstruction: global unitary `T_c3`
   in `eqnp_eqnp` passes `EquatorialMatchingContext + hCompare + ALL 6 {T, T†, DT, TD, DT†, T†D}`,
   dying only at `T^2` (`hit = (1, 'ptr')`). Meanwhile, the literal 2-letter circuit
   `T = SWAP(1,3) * g_eig3` (built from two individually silent letters!) dies immediately at
   `T†` and `D*T†` (`orderSliceRight` commutant violation).

Accordingly, this module proves ALL unconditional Cell-3 algebraic structure, non-commutation,
and unified 3-basis non-`Z` rigidity laws across all 9 regime pairs, and exports an honest Cell-3
regime dispatcher (`SixBirdsQGGR.Verdict.eq_eq_cell3_regime_dispatch`) with the remaining
multi-letter / `T^2` / `T†` arbitrary-word obligation `hC3Exit` explicit (zero hidden callbacks).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqZControl
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian HeadlineShadowGQuantumB2R3EqEqMomentSep
open HeadlineShadowGQuantumB2R3EqEqQuotientCert
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
open HeadlineShadowGQuantumB2R3EqEqActiveWordClose
open HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell1Close

open private equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj
  equatorialCoeff_dot_eq_zero_of_tensor_mem_d
  alice_dg_pauliZ_proj_mem_inOrbitPlusPerp
  bob_dg_pauliZ_proj_mem_inOrbitPlusPerp
  aliceOrderObsContract_add
  bobOrderObsContract_add from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Exact 3-Regime / 9-Pair Classification of `EQEQ_C3_BOTH_NON_Z_REL` & All-4-Entries-Nonzero -/

/-- Generic tilted non-`Z` relative clock (`Re(U 0 0) ≠ 0 ∧ Im(U 0 0) ≠ 0 ∧ U 0 1 ≠ 0`). -/
def RelClockTiltedGen (U : QMat) : Prop :=
  (U 0 0).re ≠ 0 ∧ (U 0 0).im ≠ 0 ∧ U 0 1 ≠ 0

/-- Equatorial non-`π` relative clock (`Re(U 0 0) ≠ 0 ∧ Im(U 0 0) = 0 ∧ U 0 1 ≠ 0`). -/
def RelClockEqNonPi (U : QMat) : Prop :=
  (U 0 0).re ≠ 0 ∧ (U 0 0).im = 0 ∧ U 0 1 ≠ 0

/-- Tilted `π`-rotation relative clock (`Re(U 0 0) = 0 ∧ Im(U 0 0) ≠ 0 ∧ U 0 1 ≠ 0`). -/
def RelClockTiltedPi (U : QMat) : Prop :=
  (U 0 0).re = 0 ∧ (U 0 0).im ≠ 0 ∧ U 0 1 ≠ 0

/-- Exact 3-regime classification of any non-`Z`-preserving relative clock. -/
inductive RelClockNonZRegime (U : QMat) : Prop
  | tiltedGen (h : RelClockTiltedGen U)
  | eqNonPi (h : RelClockEqNonPi U)
  | tiltedPi (h : RelClockTiltedPi U)

private lemma relClock_unitary_c3 {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = 1 ∧ (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  have hR : (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]
  exact ⟨mul_eq_one_comm.mp hR, hR⟩

/-- For any `2×2` unitary `U` with `det(U) = 1`, `U 1 1 = star (U 0 0)` and `U 1 0 = -star (U 0 1)`. -/
theorem su2_entries_of_unitary_det_one (U : QMat)
    (hUl : Uᴴ * U = 1) (hDet : U.det = 1) :
    U 1 1 = star (U 0 0) ∧ U 1 0 = -star (U 0 1) := by
  have hAdj : Matrix.adjugate U = Uᴴ := by
    calc Matrix.adjugate U = (Uᴴ * U) * Matrix.adjugate U := by rw [hUl, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.adjugate U) := by rw [Matrix.mul_assoc]
      _ = Uᴴ * (U.det • (1 : QMat)) := by rw [Matrix.mul_adjugate]
      _ = Uᴴ := by rw [hDet, one_smul, Matrix.mul_one]
  constructor
  · have h00 := congrFun (congrFun hAdj 0) 0
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h00
  · have h10 := congrFun (congrFun hAdj 1) 0
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.conjTranspose_apply] at h10
    linear_combination -h10

/-- **EXACT ALL-4-ENTRIES-NONZERO CHARACTERIZATION OF `¬ RelClockZPres`:**
For any `2×2` unitary `U` with `det(U) = 1` and `∀ μ, U ≠ μ • 1`,
`(¬ ∃ w, Uᴴ * pauliZ * U = w • pauliZ) ↔ U 0 0 ≠ 0 ∧ U 1 1 ≠ 0 ∧ U 0 1 ≠ 0 ∧ U 1 0 ≠ 0`. -/
theorem relClock_not_zPres_iff_all_four_nonzero (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hDet : U.det = 1)
    (hNS : ∀ μ : ℂ, U ≠ μ • (1 : QMat)) :
    (¬ ∃ w : ℂ, Uᴴ * pauliZ * U = w • pauliZ) ↔
      (U 0 0 ≠ 0 ∧ U 1 1 ≠ 0 ∧ U 0 1 ≠ 0 ∧ U 1 0 ≠ 0) := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  rw [relClock_zPres_iff_diag_or_pi U hUl hUr hDet hNS]
  constructor
  · intro hNot
    have h00 : U 0 0 ≠ 0 := by
      intro hz
      have hz11 : U 1 1 = 0 := by rw [h11, hz, star_zero]
      have hProd : U 0 1 * U 1 0 = -1 := by
        rw [Matrix.det_fin_two, hz, hz11] at hDet
        linear_combination -hDet
      have hSq : U * U = -(1 : QMat) := by
        ext a b
        fin_cases a <;> fin_cases b
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hz, hProd]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hz, hz11]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hz, hz11]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hz11, mul_comm (U 1 0) (U 0 1), hProd]
      exact hNot (Or.inr ⟨hz, hz11, hSq⟩)
    have h11ne : U 1 1 ≠ 0 := by rw [h11]; exact star_ne_zero.mpr h00
    have h01 : U 0 1 ≠ 0 := by
      intro hz
      have hz10 : U 1 0 = 0 := by rw [h10, hz, star_zero, neg_zero]
      have hNe : U 0 0 ≠ U 1 1 := by
        intro hEq
        apply hNS (U 0 0)
        ext a b; fin_cases a <;> fin_cases b <;> simp [hz, hz10, hEq]
      exact hNot (Or.inl ⟨hz, hz10, hNe⟩)
    have h10ne : U 1 0 ≠ 0 := by rw [h10]; exact neg_ne_zero.mpr (star_ne_zero.mpr h01)
    exact ⟨h00, h11ne, h01, h10ne⟩
  · rintro ⟨h00, _, h01, _⟩ (⟨hz01, _, _⟩ | ⟨hz00, _, _⟩)
    · exact h01 hz01
    · exact h00 hz00

/-- Every non-`Z`-preserving relative clock falls into one of the 3 exact regimes
`RelClockTiltedGen`, `RelClockEqNonPi`, or `RelClockTiltedPi`. -/
theorem relClock_nonZ_three_regimes (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hDet : U.det = 1)
    (hNS : ∀ μ : ℂ, U ≠ μ • (1 : QMat))
    (hNotZ : ¬ ∃ w : ℂ, Uᴴ * pauliZ * U = w • pauliZ) :
    RelClockNonZRegime U := by
  obtain ⟨h00, _, h01, _⟩ := (relClock_not_zPres_iff_all_four_nonzero U hUl hUr hDet hNS).mp hNotZ
  by_cases hRe : (U 0 0).re = 0
  · have hIm : (U 0 0).im ≠ 0 := fun hi => h00 (Complex.ext hRe hi)
    exact .tiltedPi ⟨hRe, hIm, h01⟩
  · by_cases hIm : (U 0 0).im = 0
    · exact .eqNonPi ⟨hRe, hIm, h01⟩
    · exact .tiltedGen ⟨hRe, hIm, h01⟩

theorem diag_ne_of_im_ne_zero (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (hIm : (U 0 0).im ≠ 0) : U 0 0 ≠ U 1 1 := by
  have h11 := (su2_entries_of_unitary_det_one U hUl hDet).1
  intro hEq
  have hImEq := congrArg Complex.im hEq
  rw [h11, Complex.star_def, Complex.conj_im] at hImEq
  exact hIm (by linarith)

theorem diag_eq_of_eqNonPi (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (h : RelClockEqNonPi U) : U 0 0 = U 1 1 ∧ U 0 0 ≠ 0 := by
  have h11 := (su2_entries_of_unitary_det_one U hUl hDet).1
  refine ⟨?_, fun hz => h.1 (by simp [hz])⟩
  rw [h11]
  apply Complex.ext
  · simp
  · simp [h.2.1]

theorem sq_eq_neg_one_of_tiltedPi (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (h : RelClockTiltedPi U) : U * U = -(1 : QMat) := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  have hSum : U 0 0 + U 1 1 = 0 := by
    rw [h11]
    apply Complex.ext <;> simp [h.1]
  have h11neg : U 1 1 = -U 0 0 := eq_neg_of_add_eq_zero_right hSum
  have hQuad : U 0 0 * U 0 0 + U 0 1 * U 1 0 = -1 := by
    rw [Matrix.det_fin_two, h11neg] at hDet
    linear_combination -hDet
  ext a b
  fin_cases a <;> fin_cases b
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hQuad]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h11neg]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h11neg]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h11neg]
    linear_combination hQuad

/-- Every `ctx` in `EQEQ_C3_BOTH_NON_Z_REL` splits into one of the 9 exact disjoint regime pairs
`RelClockNonZRegime U_A ∧ RelClockNonZRegime U_B`. -/
theorem eq_eq_cell3_nine_regimes {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hC3 : EqEqCell_C3_BOTH_NON_Z_REL ctx) :
    RelClockNonZRegime ((ctx.LA 0)ᴴ * ctx.LA 1) ∧
    RelClockNonZRegime ((ctx.LB 0)ᴴ * ctx.LB 1) := by
  have hUA := relClock_unitary_c3 (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hUB := relClock_unitary_c3 (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  have hNSA := relClock_non_scalar_c1 (ctx.hLA_unit 1) ctx.hTO_not_prop.1
  have hNSB := relClock_non_scalar_c1 (ctx.hLB_unit 1) ctx.hTO_not_prop.2
  exact ⟨relClock_nonZ_three_regimes _ hUA.1 hUA.2 hDetA hNSA hC3.1,
         relClock_nonZ_three_regimes _ hUB.1 hUB.2 hDetB hNSB hC3.2⟩

/-! ## Section 2: Universal Non-Commutation of Full-Rank Doubly-Equatorial States with `U_A ⊗ₖ U_B` -/

private lemma pauliZ_isHermitian_c3 : (pauliZ : QMat).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

private lemma pauli3_isHermitian_c3 (μ : Fin 3) : (pauli3 μ).IsHermitian := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli3, Matrix.conjTranspose_apply]

/-- For ANY `2×2` unitary `U` with `det(U) = 1` and `U 0 0 ≠ 0 ∧ U 0 1 ≠ 0`, `Uᴴ * pauliZ * U`
has strictly nonzero equatorial projection `eqCoord1 (Uᴴ * pauliZ * U) ≠ 0`. -/
theorem eqCoord1_conj_pauliZ_ne_zero_of_nonZ (U : QMat)
    (hUl : Uᴴ * U = 1) (hDet : U.det = 1) (h00 : U 0 0 ≠ 0) (h01 : U 0 1 ≠ 0) :
    eqCoord1 (Uᴴ * pauliZ * U) ≠ 0 := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  let Bz := Uᴴ * pauliZ * U
  have hBzH : Bz.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U pauliZ_isHermitian_c3
  have h01eq : Bz 0 1 = 2 * star (U 0 0) * U 0 1 := by
    simp only [Bz, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h11, h10, star_neg, star_star]
    ring
  have h01ne : Bz 0 1 ≠ 0 := by
    rw [h01eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (star_ne_zero.mpr h00)) h01
  intro hz
  have h1 : eqCoord1 Bz 1 = 0 := congrFun hz 1
  have h2 : eqCoord1 Bz 2 = 0 := congrFun hz 2
  have h10eq : Bz 1 0 = star (Bz 0 1) := (Matrix.IsHermitian.apply hBzH 1 0).symm
  simp only [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_two, h10eq] at h1 h2
  have hRe : (Bz 0 1).re = 0 := by simp [Complex.add_re, Complex.conj_re] at h1; linarith
  have hIm : (Bz 0 1).im = 0 := by simp [Complex.add_re, Complex.mul_re, Complex.conj_im] at h2; linarith
  exact h01ne (Complex.ext hRe hIm)

private lemma pauli_expand_hermitian_c3 (M : QMat) (hM : M.IsHermitian) :
    M = (eqCoord1 M 0 : ℂ) • pauli3 0 +
        (eqCoord1 M 1 : ℂ) • pauli3 1 +
        (eqCoord1 M 2 : ℂ) • pauli3 2 +
        (((M 0 0 - M 1 1).re / 2 : ℝ) : ℂ) • pauliZ := by
  have h00im : (M 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hM.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11im : (M 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hM.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10eq : M 1 0 = star (M 0 1) := (Matrix.IsHermitian.apply hM 1 0).symm
  ext a b
  fin_cases a <;> fin_cases b <;>
  · apply Complex.ext <;>
      simp [eqCoord1, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_two, h00im, h11im, h10eq] <;> ring

/-- **UNIVERSAL NON-COMMUTATION WITH `U_A ⊗ₖ U_B` (HOLDS ACROSS ALL OF CELL 3 & CELL 2!):**
Whenever Bob's relative clock `U_B` does not preserve `ℂ • pauliZ`, NO doubly-equatorial
Hermitian state `R` with `(equatorialCoeff R).det ≠ 0` can commute with `U_A ⊗ₖ U_B`! -/
theorem fullRank_equatorial_not_commute_nonZ_relClock_B
    (U_A U_B : QMat)
    (hUA : U_Aᴴ * U_A = 1 ∧ U_A * U_Aᴴ = 1)
    (hUB : U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1)
    (hDetB : U_B.det = 1) (hNSB : ∀ μ : ℂ, U_B ≠ μ • (1 : QMat))
    (hNotZB : ¬ ∃ w : ℂ, U_Bᴴ * pauliZ * U_B = w • pauliZ)
    (R : PMat) (hSliceB : ∀ A : QMat, ((A ⊗ₖ pauliZ) * R).trace = 0)
    (hDetR : (equatorialCoeff R).det ≠ 0) :
    (U_A ⊗ₖ U_B) * R * (U_A ⊗ₖ U_B)ᴴ ≠ R := by
  intro hComm
  obtain ⟨h00, _, h01, _⟩ := (relClock_not_zPres_iff_all_four_nonzero U_B hUB.1 hUB.2 hDetB hNSB).mp hNotZB
  let Bz : QMat := U_Bᴴ * pauliZ * U_B
  have hBzH : Bz.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U_B pauliZ_isHermitian_c3
  have hBzNe : eqCoord1 Bz ≠ 0 := eqCoord1_conj_pauliZ_ne_zero_of_nonZ U_B hUB.1 hDetB h00 h01
  -- Show (equatorialCoeff R) *ᵥ (eqCoord1 Bz) = 0, contradicting det ≠ 0!
  have hVecZero : equatorialCoeff R *ᵥ eqCoord1 Bz = 0 := by
    ext μ
    -- First show Tr((pauli3 μ ⊗ Bz) * R) = 0 via commutation with U_A ⊗ U_B!
    have hTr0 : ((pauli3 μ ⊗ₖ Bz) * R).trace = 0 := by
      let A' : QMat := U_A * pauli3 μ * U_Aᴴ
      have hPull : (U_A ⊗ₖ U_B)ᴴ * (A' ⊗ₖ pauliZ) * (U_A ⊗ₖ U_B) = pauli3 μ ⊗ₖ Bz := by
        simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, A', Bz]
        congr 1
        calc U_Aᴴ * (U_A * pauli3 μ * U_Aᴴ) * U_A
            = (U_Aᴴ * U_A) * pauli3 μ * (U_Aᴴ * U_A) := by simp only [Matrix.mul_assoc]
          _ = pauli3 μ := by rw [hUA.1, Matrix.one_mul, Matrix.mul_one]
      calc ((pauli3 μ ⊗ₖ Bz) * R).trace
          = (((U_A ⊗ₖ U_B)ᴴ * (A' ⊗ₖ pauliZ) * (U_A ⊗ₖ U_B)) * R).trace := by rw [hPull]
        _ = ((A' ⊗ₖ pauliZ) * ((U_A ⊗ₖ U_B) * R * (U_A ⊗ₖ U_B)ᴴ)).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (U_A ⊗ₖ U_B)ᴴ]
            simp only [Matrix.mul_assoc]
        _ = ((A' ⊗ₖ pauliZ) * R).trace := by rw [hComm]
        _ = 0 := hSliceB A'
    -- Expand Bz = ∑ ν (eqCoord1 Bz ν) • pauli3 ν + z • pauliZ
    have hExp := pauli_expand_hermitian_c3 Bz hBzH
    rw [hExp] at hTr0
    simp only [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hSliceB (pauli3 μ), mul_zero,
      add_zero] at hTr0
    have hRe := congrArg Complex.re hTr0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hRe
    have hComm0 : ((pauli3 μ ⊗ₖ pauli3 0) * R).trace = (R * (pauli3 μ ⊗ₖ pauli3 0)).trace :=
      Matrix.trace_mul_comm _ _
    have hComm1 : ((pauli3 μ ⊗ₖ pauli3 1) * R).trace = (R * (pauli3 μ ⊗ₖ pauli3 1)).trace :=
      Matrix.trace_mul_comm _ _
    have hComm2 : ((pauli3 μ ⊗ₖ pauli3 2) * R).trace = (R * (pauli3 μ ⊗ₖ pauli3 2)).trace :=
      Matrix.trace_mul_comm _ _
    rw [hComm0, hComm1, hComm2] at hRe
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, equatorialCoeff, Pi.zero_apply]
    linarith
  have hDet0 : (equatorialCoeff R).det = 0 := by
    by_contra hNe
    have hSmul : (equatorialCoeff R).det • eqCoord1 Bz = 0 := by
      calc (equatorialCoeff R).det • eqCoord1 Bz
          = ((equatorialCoeff R).det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ eqCoord1 Bz := by
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        _ = (Matrix.adjugate (equatorialCoeff R) * equatorialCoeff R) *ᵥ eqCoord1 Bz := by
            rw [Matrix.adjugate_mul]
        _ = Matrix.adjugate (equatorialCoeff R) *ᵥ (equatorialCoeff R *ᵥ eqCoord1 Bz) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hVecZero, Matrix.mulVec_zero]
    exact hBzNe ((smul_eq_zero.mp hSmul).resolve_left hNe)
  exact hDetR hDet0

/-- **CELL-3 COROLLARY:** In `EQEQ_C3_BOTH_NON_Z_REL` (in fact whenever `¬ RelClockZPresB ctx`),
`ctx.ω.matrix` NEVER commutes with `U_A ⊗ₖ U_B`! -/
theorem cell3_omega_not_commute_relClock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNotZB : ¬ RelClockZPresB ctx) :
    let U_AB : PMat := ((ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ ((ctx.LB 0)ᴴ * ctx.LB 1)
    U_AB * ctx.ω.matrix * U_ABᴴ ≠ ctx.ω.matrix := by
  have hUA := relClock_unitary_c3 (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hUB := relClock_unitary_c3 (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  have hNSB := relClock_non_scalar_c1 (ctx.hLB_unit 1) ctx.hTO_not_prop.2
  have hSliceB : ∀ A : QMat, ((A ⊗ₖ pauliZ) * ctx.ω.matrix).trace = 0 := by
    intro A
    have hB := (equatorial_of_ctx ctx h).2.1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hB 0 0, hB 0 1, hB 1 0, hB 1 1]
    ring
  have hDetOm : (equatorialCoeff ctx.ω.matrix).det ≠ 0 :=
    det_equatorialCoeff_ne_zero_of_ctx ctx h
  exact fullRank_equatorial_not_commute_nonZ_relClock_B _ _ hUA hUB hDetB hNSB hNotZB
    ctx.ω.matrix hSliceB hDetOm

/-! ## Section 3: Unified 3-Basis Non-`Z` Single-Letter Rigidity Laws (ALL 3 Regimes!) -/

/-- General fixed Bloch axis `B_* = Im(U 0 1) X + Re(U 0 1) Y + Im(U 0 0) Z` commuting with ANY
`SU(2)` matrix `U` (`Uᴴ * U = 1`, `det U = 1`). -/
def relClockFixedAxis (U : QMat) : QMat :=
  (((U 0 1).im : ℝ) : ℂ) • pauli3 1 +
  (((U 0 1).re : ℝ) : ℂ) • pauli3 2 +
  (((U 0 0).im : ℝ) : ℂ) • pauliZ

theorem relClockFixedAxis_isHermitian (U : QMat) : (relClockFixedAxis U).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [relClockFixedAxis, pauli3, pauliZ, Matrix.conjTranspose_apply]

theorem relClockFixedAxis_comm (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1) :
    Uᴴ * relClockFixedAxis U * U = relClockFixedAxis U := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  have hComm : relClockFixedAxis U * U = U * relClockFixedAxis U := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · apply Complex.ext <;>
      · simp [relClockFixedAxis, pauli3, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, h11, h10]
        try ring
  calc Uᴴ * relClockFixedAxis U * U = Uᴴ * (relClockFixedAxis U * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (U * relClockFixedAxis U) := by rw [hComm]
    _ = (Uᴴ * U) * relClockFixedAxis U := by rw [Matrix.mul_assoc]
    _ = relClockFixedAxis U := by rw [hUl, Matrix.one_mul]

/-- **STUNNING 1-LINE DETERMINANT IDENTITY FOR `{1, B_*, Uᴴ Z U}` (BOTH `RelClockTiltedGen` AND
`RelClockEqNonPi`!):**
`eqCoord1 B_* 1 * eqCoord1 (Uᴴ Z U) 2 - eqCoord1 B_* 2 * eqCoord1 (Uᴴ Z U) 1 = -2 * (U 0 0).re * normSq (U 0 1)`. -/
theorem det2D_fixedAxis_conjZ (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1) :
    eqCoord1 (relClockFixedAxis U) 1 * eqCoord1 (Uᴴ * pauliZ * U) 2 -
    eqCoord1 (relClockFixedAxis U) 2 * eqCoord1 (Uᴴ * pauliZ * U) 1 =
      -2 * (U 0 0).re * Complex.normSq (U 0 1) := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  simp [eqCoord1, relClockFixedAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11, h10,
    Complex.normSq_apply]
  ring

/-- Equatorial perpendicular axis `B_⊥ = Re(U 0 1) X - Im(U 0 1) Y` anticommuting with any
tilted `π`-rotation `U` (`(U 0 0).re = 0`, `det U = 1`). -/
def tiltedPiPerpAxis (U : QMat) : QMat :=
  (((U 0 1).re : ℝ) : ℂ) • pauli3 1 - (((U 0 1).im : ℝ) : ℂ) • pauli3 2

theorem tiltedPiPerpAxis_isHermitian (U : QMat) : (tiltedPiPerpAxis U).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · apply Complex.ext <;> simp [tiltedPiPerpAxis, pauli3, Matrix.conjTranspose_apply]

theorem tiltedPiPerpAxis_anti (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (hRe0 : (U 0 0).re = 0) :
    Uᴴ * tiltedPiPerpAxis U * U = -tiltedPiPerpAxis U := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  have hAnti : tiltedPiPerpAxis U * U = -(U * tiltedPiPerpAxis U) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · apply Complex.ext <;>
      · simp [tiltedPiPerpAxis, pauli3, Matrix.mul_apply, Fin.sum_univ_two, h11, h10, hRe0]
        try ring
  calc Uᴴ * tiltedPiPerpAxis U * U = Uᴴ * (tiltedPiPerpAxis U * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (-(U * tiltedPiPerpAxis U)) := by rw [hAnti]
    _ = -((Uᴴ * U) * tiltedPiPerpAxis U) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -tiltedPiPerpAxis U := by rw [hUl, Matrix.one_mul]

theorem det2D_fixedAxis_tiltedPiPerp (U : QMat) :
    eqCoord1 (relClockFixedAxis U) 1 * eqCoord1 (tiltedPiPerpAxis U) 2 -
    eqCoord1 (relClockFixedAxis U) 2 * eqCoord1 (tiltedPiPerpAxis U) 1 =
      -Complex.normSq (U 0 1) := by
  simp [eqCoord1, relClockFixedAxis, tiltedPiPerpAxis, pauli3, pauliZ, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_two, Complex.normSq_apply]
  ring

private lemma eqCoord1_fixedAxis_zero (U : QMat) : eqCoord1 (relClockFixedAxis U) 0 = 0 := by
  simp [eqCoord1, relClockFixedAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two]

private lemma eqCoord1_tiltedPiPerp_zero (U : QMat) : eqCoord1 (tiltedPiPerpAxis U) 0 = 0 := by
  simp [eqCoord1, tiltedPiPerpAxis, pauli3, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two]

private lemma eqCoord1_conjZ_zero (U : QMat) (hUr : U * Uᴴ = 1) :
    eqCoord1 (Uᴴ * pauliZ * U) 0 = 0 := by
  have hTr : (Uᴴ * pauliZ * U).trace = 0 := by
    calc (Uᴴ * pauliZ * U).trace = (U * (Uᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * pauliZ).trace := by simp only [Matrix.mul_assoc]
      _ = pauliZ.trace := by rw [hUr, Matrix.one_mul]
      _ = 0 := by simp [pauliZ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have h1 : (Uᴴ * pauliZ * U) * pauli3 0 = Uᴴ * pauliZ * U := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
  simp [eqCoord1, h1, hTr]

/-- General 3×3 determinant vanishing: if `u ≠ 0` annihilates `M` against `(1,0,0)` and two
vectors `v, w` with `v 0 = w 0 = 0` and `v 1 * w 2 - v 2 * w 1 ≠ 0`, then `M.det = 0`. -/
private lemma det_eq_zero_of_three_linindep_annihilation (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v w : Fin 3 → ℝ) (hu : u ≠ 0) (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hDet2 : v 1 * w 2 - v 2 * w 1 ≠ 0)
    (h1 : dotProduct u (M *ᵥ eqCoord1 (1 : QMat)) = 0)
    (hv : dotProduct u (M *ᵥ v) = 0)
    (hw : dotProduct u (M *ᵥ w) = 0) : M.det = 0 := by
  have hAdjDot (z : Fin 3 → ℝ) (hz : dotProduct u (M *ᵥ z) = 0) :
      dotProduct (M.transpose *ᵥ u) z = 0 := by
    have hEq : dotProduct (M.transpose *ᵥ u) z = dotProduct u (M *ᵥ z) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hEq, hz]
  have h1' := hAdjDot _ h1
  have hv' := hAdjDot _ hv
  have hw' := hAdjDot _ hw
  have he1 : eqCoord1 (1 : QMat) = ![1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [he1] at h1'
  let y := M.transpose *ᵥ u
  have hy0 : y 0 = 0 := by
    simpa [y, dotProduct, Fin.sum_univ_three] using h1'
  have hyv : y 1 * v 1 + y 2 * v 2 = 0 := by
    simpa [y, dotProduct, Fin.sum_univ_three, hv0, hy0] using hv'
  have hyw : y 1 * w 1 + y 2 * w 2 = 0 := by
    simpa [y, dotProduct, Fin.sum_univ_three, hw0, hy0] using hw'
  have hy1 : y 1 = 0 := by
    have hEq : (v 1 * w 2 - v 2 * w 1) * y 1 = 0 := by linear_combination w 2 * hyv - v 2 * hyw
    exact (mul_eq_zero.mp hEq).resolve_left hDet2
  have hy2 : y 2 = 0 := by
    have hEq : (v 1 * w 2 - v 2 * w 1) * y 2 = 0 := by linear_combination v 1 * hyw - w 1 * hyv
    exact (mul_eq_zero.mp hEq).resolve_left hDet2
  have hyz : M.transpose *ᵥ u = 0 := by
    ext i; fin_cases i
    · exact hy0
    · exact hy1
    · exact hy2
  by_contra hDetNe
  have hDetTNe : M.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hSmul : M.transpose.det • u = 0 := by
    calc M.transpose.det • u
        = (M.transpose.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ u := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      _ = (Matrix.adjugate M.transpose * M.transpose) *ᵥ u := by rw [Matrix.adjugate_mul]
      _ = Matrix.adjugate M.transpose *ᵥ (M.transpose *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hyz, Matrix.mulVec_zero]
  exact hu ((smul_eq_zero.mp hSmul).resolve_left hDetTNe)

private lemma det_eq_zero_of_three_linindep_annihilation_right (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v w : Fin 3 → ℝ) (hu : u ≠ 0) (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hDet2 : v 1 * w 2 - v 2 * w 1 ≠ 0)
    (h1 : dotProduct (eqCoord1 (1 : QMat)) (M *ᵥ u) = 0)
    (hv : dotProduct v (M *ᵥ u) = 0)
    (hw : dotProduct w (M *ᵥ u) = 0) : M.det = 0 := by
  have hSwap (z : Fin 3 → ℝ) (hz : dotProduct z (M *ᵥ u) = 0) :
      dotProduct u (M.transpose *ᵥ z) = 0 := by
    have hEq : dotProduct u (M.transpose *ᵥ z) = dotProduct z (M *ᵥ u) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hEq, hz]
  have hT := det_eq_zero_of_three_linindep_annihilation M.transpose u v w hu hv0 hw0 hDet2
    (hSwap _ h1) (hSwap _ hv) (hSwap _ hw)
  rwa [Matrix.det_transpose] at hT

private lemma kronecker_sub_left_c3 {ι κ : Type*} (A B : CMatrix ι ι) (C : CMatrix κ κ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext p q; simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma inOrbitPlusPerp_sub_c3 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {P Q : PMat}
    (hP : InOrbitPlusPerp ctx P) (hQ : InOrbitPlusPerp ctx Q) :
    InOrbitPlusPerp ctx (P - Q) := by
  rcases hP with ⟨M₁, N₁, hM₁, hN₁, rfl⟩
  rcases hQ with ⟨M₂, N₂, hM₂, hN₂, rfl⟩
  refine ⟨M₁ - M₂, N₁ - N₂, Submodule.sub_mem _ hM₁ hM₂, ?_, by abel⟩
  refine ⟨?_, fun R hR => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hN₁.1.eq, hN₂.1.eq]
  · rw [Matrix.mul_sub, Matrix.trace_sub, hN₁.2 R hR, hN₂.2 R hR, sub_self]

private lemma aliceOrderObsContract_sub_c3 {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (A₁ A₂ : QMat) (c : Qubit) :
    aliceOrderObsContract g X (A₁ - A₂) c =
      aliceOrderObsContract g X A₁ c - aliceOrderObsContract g X A₂ c := by
  ext a1 a2
  simp only [aliceOrderObsContract, Matrix.sub_apply, kronecker_sub_left_c3,
    Matrix.sub_mul, mul_sub, Finset.sum_sub_distrib]

private lemma bobOrderObsContract_sub_c3 {B : Type} [Fintype B] [DecidableEq B]
    (hL : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (B₁ B₂ : QMat) (c : Qubit) :
    bobOrderObsContract hL X (B₁ - B₂) c =
      bobOrderObsContract hL X B₁ c - bobOrderObsContract hL X B₂ c := by
  ext b1 b2
  simp only [bobOrderObsContract, Matrix.sub_apply, kronecker_sub_left_c3,
    Matrix.sub_mul, mul_sub, Finset.sum_sub_distrib]

/-- **UNIFIED 3-BASIS KILL FOR ALL `Re(U_B 0 0) ≠ 0 ∧ U_B 0 1 ≠ 0` (COVERS BOTH `RelClockTiltedGen`
AND `RelClockEqNonPi` WITHOUT REQUIRING `U_B 0 0 = U_B 1 1`!):**
Whenever `(U_B 0 0).re ≠ 0 ∧ U_B 0 1 ≠ 0`, ANY Alice gate `g ∈ G_A` with nonzero equatorial
`Δ(A₀) = aliceOrderObsContract g X (U_Aᴴ A₀ U_A) 1 - aliceOrderObsContract g X A₀ 1` yields `False`! -/
theorem false_of_alice_obs_amp_re_ne_zero_nonZ_clockB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hReB : (((ctx.LB 0)ᴴ * ctx.LB 1) 0 0).re ≠ 0)
    (hOffB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 1 ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hNe :
      let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
      let Δ := aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1 - aliceOrderObsContract g X A₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) ≠ 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary_c3 (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  let B_star := relClockFixedAxis U_B
  let B_z := U_Bᴴ * pauliZ * U_B
  let Δ := aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1 - aliceOrderObsContract g X A₀ 1
  let M := if useIm then imHerm Δ else reHerm Δ
  have hMH : M.IsHermitian := by cases useIm <;> simp [M, reHerm_isHermitian, imHerm_isHermitian]
  have hBsH : B_star.IsHermitian := relClockFixedAxis_isHermitian U_B
  have hBsFix : U_Bᴴ * B_star * U_B = B_star := relClockFixedAxis_comm U_B hUB.1 hDetB
  have hBzH : B_z.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U_B pauliZ_isHermitian_c3
  have hMI : M ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm
    · exact (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hg A₀ X hX).1
    · exact (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hg A₀ X hX).2
  have hMBs : M ⊗ₖ B_star ∈ orbitEffectSpan ctx := by
    cases useIm
    · exact (alice_dg_obs_diff_tensor_Bstar_mem_orbitEffectSpan ctx g hg A₀ B_star hBsH hBsFix X hX).1
    · exact (alice_dg_obs_diff_tensor_Bstar_mem_orbitEffectSpan ctx g hg A₀ B_star hBsH hBsFix X hX).2
  have hMBz : InOrbitPlusPerp ctx (equatorialProj1 M ⊗ₖ equatorialProj1 B_z) := by
    have h1 := alice_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx g hg (U_Aᴴ * A₀ * U_A) X hX
    have h2 := alice_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx g hg A₀ X hX
    have hSub : equatorialProj1 M =
        equatorialProj1 (if useIm then imHerm (aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1)
                         else reHerm (aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1)) -
        equatorialProj1 (if useIm then imHerm (aliceOrderObsContract g X A₀ 1)
                         else reHerm (aliceOrderObsContract g X A₀ 1)) := by
      cases useIm <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [M, Δ, equatorialProj1, eqCoord1, reHerm, imHerm, pauli3, Matrix.trace,
          Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
    rw [hSub, kronecker_sub_left_c3]
    cases useIm
    · exact inOrbitPlusPerp_sub_c3 ctx h1.1 h2.1
    · exact inOrbitPlusPerp_sub_c3 ctx h1.2 h2.2
  have hDet2 : eqCoord1 B_star 1 * eqCoord1 B_z 2 - eqCoord1 B_star 2 * eqCoord1 B_z 1 ≠ 0 := by
    rw [det2D_fixedAxis_conjZ U_B hUB.1 hDetB]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hReB) (Complex.normSq_pos.mpr hOffB).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_three_linindep_annihilation (equatorialCoeff R)
    (eqCoord1 M) (eqCoord1 B_star) (eqCoord1 B_z)
    hNe (eqCoord1_fixedAxis_zero U_B) (eqCoord1_conjZ_zero U_B hUB.2) hDet2
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M 1 hMH Matrix.isHermitian_one hMI)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M B_star hMH hBsH hMBs)
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR M B_z hMBz)

/-- Exact Bob mirror of `false_of_alice_obs_amp_re_ne_zero_nonZ_clockB` (covers BOTH
`RelClockTiltedGen U_A` AND `RelClockEqNonPi U_A`!). -/
theorem false_of_bob_obs_amp_re_ne_zero_nonZ_clockA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hReA : (((ctx.LA 0)ᴴ * ctx.LA 1) 0 0).re ≠ 0)
    (hOffA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 1 ≠ 0)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hNe :
      let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
      let Δ := bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1 - bobOrderObsContract hL X B₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) ≠ 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUA := relClock_unitary_c3 (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  let A_star := relClockFixedAxis U_A
  let A_z := U_Aᴴ * pauliZ * U_A
  let Δ := bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1 - bobOrderObsContract hL X B₀ 1
  let M := if useIm then imHerm Δ else reHerm Δ
  have hMH : M.IsHermitian := by cases useIm <;> simp [M, reHerm_isHermitian, imHerm_isHermitian]
  have hAsH : A_star.IsHermitian := relClockFixedAxis_isHermitian U_A
  have hAsFix : U_Aᴴ * A_star * U_A = A_star := relClockFixedAxis_comm U_A hUA.1 hDetA
  have hAzH : A_z.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U_A pauliZ_isHermitian_c3
  have hMI : (1 : QMat) ⊗ₖ M ∈ orbitEffectSpan ctx := by
    cases useIm
    · exact (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hh B₀ X hX).1
    · exact (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hh B₀ X hX).2
  have hMAs : A_star ⊗ₖ M ∈ orbitEffectSpan ctx := by
    cases useIm
    · exact (bob_dg_obs_diff_tensor_Astar_mem_orbitEffectSpan ctx hL hh A_star B₀ hAsH hAsFix X hX).1
    · exact (bob_dg_obs_diff_tensor_Astar_mem_orbitEffectSpan ctx hL hh A_star B₀ hAsH hAsFix X hX).2
  have hMAz : InOrbitPlusPerp ctx (equatorialProj1 A_z ⊗ₖ equatorialProj1 M) := by
    have h1 := bob_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx hL hh (U_Bᴴ * B₀ * U_B) X hX
    have h2 := bob_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx hL hh B₀ X hX
    have hSub : equatorialProj1 M =
        equatorialProj1 (if useIm then imHerm (bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1)
                         else reHerm (bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1)) -
        equatorialProj1 (if useIm then imHerm (bobOrderObsContract hL X B₀ 1)
                         else reHerm (bobOrderObsContract hL X B₀ 1)) := by
      cases useIm <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [M, Δ, equatorialProj1, eqCoord1, reHerm, imHerm, pauli3, Matrix.trace,
          Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
    have hSubK :
        equatorialProj1 A_z ⊗ₖ equatorialProj1 M =
        equatorialProj1 A_z ⊗ₖ
          equatorialProj1 (if useIm then imHerm (bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1)
                           else reHerm (bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1)) -
        equatorialProj1 A_z ⊗ₖ
          equatorialProj1 (if useIm then imHerm (bobOrderObsContract hL X B₀ 1)
                           else reHerm (bobOrderObsContract hL X B₀ 1)) := by
      rw [hSub]; ext p q; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hSubK]
    cases useIm
    · exact inOrbitPlusPerp_sub_c3 ctx h1.1 h2.1
    · exact inOrbitPlusPerp_sub_c3 ctx h1.2 h2.2
  have hDet2 : eqCoord1 A_star 1 * eqCoord1 A_z 2 - eqCoord1 A_star 2 * eqCoord1 A_z 1 ≠ 0 := by
    rw [det2D_fixedAxis_conjZ U_A hUA.1 hDetA]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hReA) (Complex.normSq_pos.mpr hOffA).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_three_linindep_annihilation_right (equatorialCoeff R)
    (eqCoord1 M) (eqCoord1 A_star) (eqCoord1 A_z)
    hNe (eqCoord1_fixedAxis_zero U_A) (eqCoord1_conjZ_zero U_A hUA.2) hDet2
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR 1 M Matrix.isHermitian_one hMH hMI)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_star M hAsH hMH hMAs)
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR A_z M hMAz)

/-- **UNIFIED 3-BASIS `Δ₂` KILL FOR TILTED `π`-ROTATION `U_B` (`RelClockTiltedPi U_B`):**
Whenever `(U_B 0 0).re = 0 ∧ U_B 0 1 ≠ 0`, `Δ₂(A₀)` annihilates `{1, B_*, B_⊥}` (`det = -|U_B 0 1|^2 ≠ 0`)! -/
theorem false_of_alice_obs_amp2_tiltedPi_clockB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hReB0 : (((ctx.LB 0)ᴴ * ctx.LB 1) 0 0).re = 0)
    (hOffB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 1 ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hNe :
      let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
      let Δ₂ := aliceOrderObsContract g X ((U_A * U_A)ᴴ * A₀ * (U_A * U_A)) 1 -
        aliceOrderObsContract g X A₀ 1
      eqCoord1 (if useIm then imHerm Δ₂ else reHerm Δ₂) ≠ 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary_c3 (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  let B_star := relClockFixedAxis U_B
  let B_perp := tiltedPiPerpAxis U_B
  have hBsH : B_star.IsHermitian := relClockFixedAxis_isHermitian U_B
  have hBsFix : U_Bᴴ * B_star * U_B = B_star := relClockFixedAxis_comm U_B hUB.1 hDetB
  have hBpH : B_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_B
  have hBpAnti : U_Bᴴ * B_perp * U_B = -B_perp := tiltedPiPerpAxis_anti U_B hUB.1 hDetB hReB0
  let Δ₂ := aliceOrderObsContract g X ((U_A * U_A)ᴴ * A₀ * (U_A * U_A)) 1 -
    aliceOrderObsContract g X A₀ 1
  have hId1 : Δ₂ =
      aliceOrderObsContract g X (U_Aᴴ * (U_Aᴴ * A₀ * U_A + A₀) * U_A) 1 -
      aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A + A₀) 1 := by
    have h1 : U_Aᴴ * (U_Aᴴ * A₀ * U_A + A₀) * U_A =
        (U_A * U_A)ᴴ * A₀ * (U_A * U_A) + U_Aᴴ * A₀ * U_A := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, aliceOrderObsContract_add, aliceOrderObsContract_add]
    ext a b; simp [Δ₂]; ring
  have hId2 : Δ₂ =
      aliceOrderObsContract g X (U_Aᴴ * (U_Aᴴ * A₀ * U_A - A₀) * U_A) 1 +
      aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A - A₀) 1 := by
    have h1 : U_Aᴴ * (U_Aᴴ * A₀ * U_A - A₀) * U_A =
        (U_A * U_A)ᴴ * A₀ * (U_A * U_A) - U_Aᴴ * A₀ * U_A := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, aliceOrderObsContract_sub_c3, aliceOrderObsContract_sub_c3]
    ext a b; simp [Δ₂]
  let M : QMat := if useIm then imHerm Δ₂ else reHerm Δ₂
  have hMH : M.IsHermitian := by cases useIm <;> simp [M, reHerm_isHermitian, imHerm_isHermitian]
  have hMI : M ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm
    · change reHerm Δ₂ ⊗ₖ 1 ∈ orbitEffectSpan ctx; rw [hId1]
      exact (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A + A₀) X hX).1
    · change imHerm Δ₂ ⊗ₖ 1 ∈ orbitEffectSpan ctx; rw [hId1]
      exact (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A + A₀) X hX).2
  have hMBs : M ⊗ₖ B_star ∈ orbitEffectSpan ctx := by
    cases useIm
    · change reHerm Δ₂ ⊗ₖ B_star ∈ orbitEffectSpan ctx; rw [hId1]
      exact (alice_dg_obs_diff_tensor_Bstar_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A + A₀)
        B_star hBsH hBsFix X hX).1
    · change imHerm Δ₂ ⊗ₖ B_star ∈ orbitEffectSpan ctx; rw [hId1]
      exact (alice_dg_obs_diff_tensor_Bstar_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A + A₀)
        B_star hBsH hBsFix X hX).2
  have hMBp : M ⊗ₖ B_perp ∈ orbitEffectSpan ctx := by
    cases useIm
    · change reHerm Δ₂ ⊗ₖ B_perp ∈ orbitEffectSpan ctx; rw [hId2]
      exact (alice_dg_obs_sum_tensor_Bperp_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A - A₀)
        B_perp hBpH hBpAnti X hX).1
    · change imHerm Δ₂ ⊗ₖ B_perp ∈ orbitEffectSpan ctx; rw [hId2]
      exact (alice_dg_obs_sum_tensor_Bperp_mem_orbitEffectSpan ctx g hg (U_Aᴴ * A₀ * U_A - A₀)
        B_perp hBpH hBpAnti X hX).2
  have hDet2 : eqCoord1 B_star 1 * eqCoord1 B_perp 2 - eqCoord1 B_star 2 * eqCoord1 B_perp 1 ≠ 0 := by
    rw [det2D_fixedAxis_tiltedPiPerp U_B]
    exact neg_ne_zero.mpr (Complex.normSq_pos.mpr hOffB).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_three_linindep_annihilation (equatorialCoeff R)
    (eqCoord1 M) (eqCoord1 B_star) (eqCoord1 B_perp)
    hNe (eqCoord1_fixedAxis_zero U_B) (eqCoord1_tiltedPiPerp_zero U_B) hDet2
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M 1 hMH Matrix.isHermitian_one hMI)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M B_star hMH hBsH hMBs)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M B_perp hMH hBpH hMBp)

/-- Exact Bob mirror of `false_of_alice_obs_amp2_tiltedPi_clockB` (`RelClockTiltedPi U_A`). -/
theorem false_of_bob_obs_amp2_tiltedPi_clockA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hReA0 : (((ctx.LA 0)ᴴ * ctx.LA 1) 0 0).re = 0)
    (hOffA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 1 ≠ 0)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hNe :
      let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
      let Δ₂ := bobOrderObsContract hL X ((U_B * U_B)ᴴ * B₀ * (U_B * U_B)) 1 -
        bobOrderObsContract hL X B₀ 1
      eqCoord1 (if useIm then imHerm Δ₂ else reHerm Δ₂) ≠ 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUA := relClock_unitary_c3 (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  let A_star := relClockFixedAxis U_A
  let A_perp := tiltedPiPerpAxis U_A
  have hAsH : A_star.IsHermitian := relClockFixedAxis_isHermitian U_A
  have hAsFix : U_Aᴴ * A_star * U_A = A_star := relClockFixedAxis_comm U_A hUA.1 hDetA
  have hApH : A_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_A
  have hApAnti : U_Aᴴ * A_perp * U_A = -A_perp := tiltedPiPerpAxis_anti U_A hUA.1 hDetA hReA0
  let Δ₂ := bobOrderObsContract hL X ((U_B * U_B)ᴴ * B₀ * (U_B * U_B)) 1 -
    bobOrderObsContract hL X B₀ 1
  have hId1 : Δ₂ =
      bobOrderObsContract hL X (U_Bᴴ * (U_Bᴴ * B₀ * U_B + B₀) * U_B) 1 -
      bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B + B₀) 1 := by
    have h1 : U_Bᴴ * (U_Bᴴ * B₀ * U_B + B₀) * U_B =
        (U_B * U_B)ᴴ * B₀ * (U_B * U_B) + U_Bᴴ * B₀ * U_B := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, bobOrderObsContract_add, bobOrderObsContract_add]
    ext a b; simp [Δ₂]; ring
  have hId2 : Δ₂ =
      bobOrderObsContract hL X (U_Bᴴ * (U_Bᴴ * B₀ * U_B - B₀) * U_B) 1 +
      bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B - B₀) 1 := by
    have h1 : U_Bᴴ * (U_Bᴴ * B₀ * U_B - B₀) * U_B =
        (U_B * U_B)ᴴ * B₀ * (U_B * U_B) - U_Bᴴ * B₀ * U_B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, bobOrderObsContract_sub_c3, bobOrderObsContract_sub_c3]
    ext a b; simp [Δ₂]
  let M : QMat := if useIm then imHerm Δ₂ else reHerm Δ₂
  have hMH : M.IsHermitian := by cases useIm <;> simp [M, reHerm_isHermitian, imHerm_isHermitian]
  have hMI : (1 : QMat) ⊗ₖ M ∈ orbitEffectSpan ctx := by
    cases useIm
    · change 1 ⊗ₖ reHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId1]
      exact (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hh (U_Bᴴ * B₀ * U_B + B₀) X hX).1
    · change 1 ⊗ₖ imHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId1]
      exact (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hh (U_Bᴴ * B₀ * U_B + B₀) X hX).2
  have hMAs : A_star ⊗ₖ M ∈ orbitEffectSpan ctx := by
    cases useIm
    · change A_star ⊗ₖ reHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId1]
      exact (bob_dg_obs_diff_tensor_Astar_mem_orbitEffectSpan ctx hL hh A_star (U_Bᴴ * B₀ * U_B + B₀)
        hAsH hAsFix X hX).1
    · change A_star ⊗ₖ imHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId1]
      exact (bob_dg_obs_diff_tensor_Astar_mem_orbitEffectSpan ctx hL hh A_star (U_Bᴴ * B₀ * U_B + B₀)
        hAsH hAsFix X hX).2
  have hMAp : A_perp ⊗ₖ M ∈ orbitEffectSpan ctx := by
    cases useIm
    · change A_perp ⊗ₖ reHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId2]
      exact (bob_dg_obs_sum_tensor_Aperp_mem_orbitEffectSpan ctx hL hh A_perp (U_Bᴴ * B₀ * U_B - B₀)
        hApH hApAnti X hX).1
    · change A_perp ⊗ₖ imHerm Δ₂ ∈ orbitEffectSpan ctx; rw [hId2]
      exact (bob_dg_obs_sum_tensor_Aperp_mem_orbitEffectSpan ctx hL hh A_perp (U_Bᴴ * B₀ * U_B - B₀)
        hApH hApAnti X hX).2
  have hDet2 : eqCoord1 A_star 1 * eqCoord1 A_perp 2 - eqCoord1 A_star 2 * eqCoord1 A_perp 1 ≠ 0 := by
    rw [det2D_fixedAxis_tiltedPiPerp U_A]
    exact neg_ne_zero.mpr (Complex.normSq_pos.mpr hOffA).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_three_linindep_annihilation_right (equatorialCoeff R)
    (eqCoord1 M) (eqCoord1 A_star) (eqCoord1 A_perp)
    hNe (eqCoord1_fixedAxis_zero U_A) (eqCoord1_tiltedPiPerp_zero U_A) hDet2
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR 1 M Matrix.isHermitian_one hMH hMI)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_star M hAsH hMH hMAs)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_perp M hApH hMH hMAp)

/-! ## Section 4: Honest Cell-3 Regime Dispatcher (`eq_eq_cell3_regime_dispatch`) -/

/-- Discharged Cell-3 structural bundle passed to any regime exit on `EQEQ_C3_BOTH_NON_Z_REL`:
bundles the exact 9-pair regime classification, universal non-commutation of `ω` with `U_A ⊗ U_B`,
the universal order-splitting letter in `wordLetters'`, and universal `(U_A ⊗ₖ U_B)`-commutant
invariance of `orderSliceRight` on all `W ∈ ctx'.G`. -/
structure Cell3DischargedInvariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B)) : Prop where
  regimes : RelClockNonZRegime ((ctx'.LA 0)ᴴ * ctx'.LA 1) ∧
            RelClockNonZRegime ((ctx'.LB 0)ᴴ * ctx'.LB 1)
  omegaNotCommute :
    let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
    U_AB * ctx'.ω.matrix * U_ABᴴ ≠ ctx'.ω.matrix
  hasOrderSplittingLetter : ∃ l ∈ wordLetters', IsOrderSplittingLetter l
  orderSliceComm : ∀ (W : Gate B), W ∈ ctx'.G →
    ∀ (X : CMatrix (Bus B) (Bus B)), InQuantumShadowKernel ctx'.ω.matrix ctx'.T X →
      let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
      U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ = orderSliceRight ctx' W X 1

/-- Checked Cell-3 exit disjunction extending `UniformWordRigidityExit` and `orderSliceRight`
commutant violations with our unified non-`Z` 3-basis kills (`gen`/`eqnp` & `tpi`) and inactive-site PPT. -/
inductive Cell3ExitWitness {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' temporalLetters' : List (LocalLetter B)) : Prop
  | ofUniformWord (hExit : UniformWordRigidityExit ctx' h wordLetters' temporalLetters')
  | ofOrderSliceCommViol
      (W : Gate B) (hW : W ∈ ctx'.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (hNe :
        let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
        U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ ≠ orderSliceRight ctx' W X 1)
  | ofAliceObsAmpReNeZeroB
      (hReB : (((ctx'.LB 0)ᴴ * ctx'.LB 1) 0 0).re ≠ 0)
      (hOffB : ((ctx'.LB 0)ᴴ * ctx'.LB 1) 0 1 ≠ 0)
      (g : SiteGate B) (hg : localLiftA g ∈ ctx'.G)
      (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (useIm : Bool)
      (hNe :
        let U_A := (ctx'.LA 0)ᴴ * ctx'.LA 1
        let Δ := aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1 - aliceOrderObsContract g X A₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) ≠ 0)
  | ofBobObsAmpReNeZeroA
      (hReA : (((ctx'.LA 0)ᴴ * ctx'.LA 1) 0 0).re ≠ 0)
      (hOffA : ((ctx'.LA 0)ᴴ * ctx'.LA 1) 0 1 ≠ 0)
      (hL : SiteGate B) (hh : localLiftB hL ∈ ctx'.G)
      (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (useIm : Bool)
      (hNe :
        let U_B := (ctx'.LB 0)ᴴ * ctx'.LB 1
        let Δ := bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1 - bobOrderObsContract hL X B₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) ≠ 0)
  | ofAliceObsAmp2TiltedPiB
      (hReB0 : (((ctx'.LB 0)ᴴ * ctx'.LB 1) 0 0).re = 0)
      (hOffB : ((ctx'.LB 0)ᴴ * ctx'.LB 1) 0 1 ≠ 0)
      (g : SiteGate B) (hg : localLiftA g ∈ ctx'.G)
      (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (useIm : Bool)
      (hNe :
        let U_A := (ctx'.LA 0)ᴴ * ctx'.LA 1
        let Δ₂ := aliceOrderObsContract g X ((U_A * U_A)ᴴ * A₀ * (U_A * U_A)) 1 -
          aliceOrderObsContract g X A₀ 1
        eqCoord1 (if useIm then imHerm Δ₂ else reHerm Δ₂) ≠ 0)
  | ofBobObsAmp2TiltedPiA
      (hReA0 : (((ctx'.LA 0)ᴴ * ctx'.LA 1) 0 0).re = 0)
      (hOffA : ((ctx'.LA 0)ᴴ * ctx'.LA 1) 0 1 ≠ 0)
      (hL : SiteGate B) (hh : localLiftB hL ∈ ctx'.G)
      (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (useIm : Bool)
      (hNe :
        let U_B := (ctx'.LB 0)ᴴ * ctx'.LB 1
        let Δ₂ := bobOrderObsContract hL X ((U_B * U_B)ᴴ * B₀ * (U_B * U_B)) 1 -
          bobOrderObsContract hL X B₀ 1
        eqCoord1 (if useIm then imHerm Δ₂ else reHerm Δ₂) ≠ 0)
  | ofInactiveSites
      (hOffA : ∀ g, localLiftA g ∈ ctx'.G → HasDiagonalMediatorOrbit g)
      (hOffB : ∀ g, localLiftB g ∈ ctx'.G → HasDiagonalMediatorOrbit g)

/-- Constructive discharge of all Cell-3 structural invariants directly from `EqEqCell_C3_BOTH_NON_Z_REL`. -/
theorem build_cell3_discharged_invariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B))
    (hT' : localCircuit wordLetters' = ctx'.T)
    (hC3 : EqEqCell_C3_BOTH_NON_Z_REL ctx') :
    Cell3DischargedInvariants ctx' h wordLetters' where
  regimes := eq_eq_cell3_nine_regimes ctx' hC3
  omegaNotCommute := cell3_omega_not_commute_relClock ctx' h hC3.2
  hasOrderSplittingLetter := exists_order_splitting_letter_of_eqEq_word ctx' h wordLetters' hT'
  orderSliceComm := fun W hW X hX => orderSliceRight_commutes_relClock ctx' W hW X hX

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3Close

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell1Close
open HeadlineShadowGQuantumB2R3EqEqCell3Close

/-- **HONEST CELL-3 REGIME DISPATCHER (`eq_eq_cell3_regime_dispatch`):**
Wires directly into the exact `hC3` parameter shape of frozen `SixBirdsQGGR.Verdict.eq_eq_3cell_partition`,
discharging all unconditional Section 1–3 Cell-3 invariants (`Cell3DischargedInvariants`) and every
`Cell3ExitWitness` directly to `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`,
while explicitly exposing the remaining multi-letter / `T^2` / `T†` arbitrary-word obligation `hC3Exit`. -/
theorem eq_eq_cell3_regime_dispatch
    (m : ConcreteSemantics.Model)
    (rest : ℕ) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hEqCtx' : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hT : localCircuit wordLetters = ctx.T)
    (hW' : ∀ l ∈ wordLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hD' : ∀ l ∈ temporalLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hT' : localCircuit (wordLetters.map (localLetterConjAB UA UB)) =
      (ctxConjLocalAB_r3 ctx UA UB hUA hUB).T)
    (hDword' : localCircuit (temporalLetters.map (localLetterConjAB UA UB)) =
      sharedTemporalOp (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LA
        (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LB)
    (hOut :
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hPPTBack :
      ∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
        (Classification.partialTranspose (partialTraceRight
          (localCircuit (wordLetters.map (localLetterConjAB UA UB)) *
            ((ctxConjLocalAB_r3 ctx UA UB hUA hUB).ω.matrix ⊗ₖ ρ) *
            (localCircuit (wordLetters.map (localLetterConjAB UA UB)))ᴴ))).PosSemidef →
        (Classification.partialTranspose (partialTraceRight
          (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) *
            (localCircuit wordLetters)ᴴ))).PosSemidef)
    (hC3 : EqEqCell_C3_BOTH_NON_Z_REL (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hC3Exit :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
      let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
      Cell3DischargedInvariants ctx' hEqCtx' wordLetters' →
      Cell3ExitWitness ctx' hEqCtx' wordLetters' temporalLetters') :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
  let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
  have hInv : Cell3DischargedInvariants ctx' hEqCtx' wordLetters' :=
    build_cell3_discharged_invariants ctx' hEqCtx' wordLetters' hT' hC3
  rcases hC3Exit hInv with
    hUnif | ⟨W, hW, X, hX, hNe⟩ |
    ⟨hReB, hOffB, g, hg, A₀, X, hX, useIm, hNe⟩ |
    ⟨hReA, hOffA, hL, hh, B₀, X, hX, useIm, hNe⟩ |
    ⟨hReB0, hOffB, g, hg, A₀, X, hX, useIm, hNe⟩ |
    ⟨hReA0, hOffA, hL, hh, B₀, X, hX, useIm, hNe⟩ |
    ⟨hOffA, hOffB⟩
  · exact False.elim (eqeq_uniform_word_rigidity ctx' hEqCtx' wordLetters' temporalLetters'
      hW' hD' hT' hDword' hUnif)
  · exact False.elim (false_of_orderSliceRight_not_commute_relClock ctx' W hW X hX hNe)
  · exact False.elim (false_of_alice_obs_amp_re_ne_zero_nonZ_clockB ctx' hEqCtx' hReB hOffB
      g hg A₀ X hX useIm hNe)
  · exact False.elim (false_of_bob_obs_amp_re_ne_zero_nonZ_clockA ctx' hEqCtx' hReA hOffA
      hL hh B₀ X hX useIm hNe)
  · exact False.elim (false_of_alice_obs_amp2_tiltedPi_clockB ctx' hEqCtx' hReB0 hOffB
      g hg A₀ X hX useIm hNe)
  · exact False.elim (false_of_bob_obs_amp2_tiltedPi_clockA ctx' hEqCtx' hReA0 hOffA
      hL hh B₀ X hX useIm hNe)
  · apply not_gie_of_ppt_return m
    rw [← hOut, ← hT]
    apply hPPTBack (m.point.mediator.reindex e).matrix
    exact r3_le2_full_word_ppt_of_inactive_sites ctx' hEqCtx'.H hEqCtx'.hermitian
      hEqCtx'.diagonal_zero hEqCtx'.nonzero hEqCtx'.kernel hEqCtx'.small
      ((hEqCtx'.sliceA _).mpr (by simp)) ((hEqCtx'.sliceA _).mpr (by simp))
      ((hEqCtx'.sliceB _).mpr (by simp)) ((hEqCtx'.sliceB _).mpr (by simp))
      hOffA hOffB wordLetters' hW' _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict
