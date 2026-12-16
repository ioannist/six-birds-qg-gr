import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinitePartition

/-!
# Cell-1 (`EQEQ_C1_BOTH_Z_REL`) Exact 4-Subcase Classification, Unconditional `|B| ≥ 2`,
Single-Letter Rigidity Laws, Universal `orderSliceRight` Commutant Invariance,
and Honest Subcase Dispatcher for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261203A-EQEQ-CELL1-BOTH-Z-REL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Target Cell:** `EQEQ_C1_BOTH_Z_REL` (`RelClockZPresA ctx' ∧ RelClockZPresB ctx'`) in frozen
3-cell partition `EQ_EQ_REL_CLOCK_3CELL_V1` (`SixBirdsQGGR.Verdict.eq_eq_3cell_partition`).
**Strict Additive Child of Frozen `HeadlineShadowGQuantumB2R3EqEqFinitePartition.lean`:**
ZERO edits to any frozen upstream file; strictly standard axioms (`propext`, `Quot.sound`,
`Classical.choice`).

## Honest Scope Notice
Exact `ℚ(i)` Phase 0A verification (`physics_atlas/wp5_mediation/eqeq_cell1/check_phase0.py`)
established two strategy-changing obstructions inside `EQEQ_C1_BOTH_Z_REL`:
1. Single-letter obstructions: same-order `phaseExchange(0,1)` survives `<g, D>` in `(π, π)`
   Z-normalizing clocks, and cross-order `H`-edge `X_A ⊗ R_{0,3} ⊕ I_{1,2}` survives `<g, D>`
   on X-state `ω_4` in `(Z, Z) iZ`.
2. Strict-B2 (`obs_rk = 5, Tr(K) = 1/6`) depth-2 `(T, D)` obstruction: Bell-diagonal `T_bell`
   satisfies `EquatorialMatchingContext + hCompare + ALL 6 {T, T†, DT, TD, DT†, T†D}` on
   `(Z, Z) iZ`, dying only at `T^2` (and dying at `D*T†` on `(π, π)` via the universal
   `orderSliceRight` commutant law proved in Section 3 below).

Accordingly, this module proves ALL unconditional Cell-1 algebraic structure, rigidity laws,
and universal commutant exits, and exposes an honest Cell-1 subcase dispatcher
(`SixBirdsQGGR.Verdict.eq_eq_cell1_subcase_dispatch`) with the remaining multi-letter /
`T^2` arbitrary-word rigidity obligation stated explicitly (zero hidden callbacks).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1Close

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

open private sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Exact 4-Way Algebraic Classification of `EQEQ_C1_BOTH_Z_REL` & Unconditional `|B| ≥ 2` -/

/-- Diagonal non-scalar `Z`-rotation relative clock (`w = +1` in `Uᴴ Z U = w • Z`). -/
def RelClockZDiag (U : QMat) : Prop :=
  U 0 1 = 0 ∧ U 1 0 = 0 ∧ U 0 0 ≠ U 1 1

/-- Anti-diagonal equatorial `π`-flip relative clock (`w = -1` in `Uᴴ Z U = w • Z`, `U² = -1`). -/
def RelClockZPi (U : QMat) : Prop :=
  U 0 0 = 0 ∧ U 1 1 = 0 ∧ U * U = -(1 : QMat)

private lemma det_pauliZ_c1 : (pauliZ : QMat).det = -1 := by
  simp [Matrix.det_fin_two, pauliZ]

private lemma relClock_unitary_c1 {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = 1 ∧ (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  have hR : (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]
  exact ⟨mul_eq_one_comm.mp hR, hR⟩

/-- Any relative clock `(L 0)ᴴ * L 1` built from unitarily similar unitaries `L 0, L 1`
has determinant `1`. -/
theorem relClock_det_one (L : Qubit → QMat)
    (hU0 : (L 0)ᴴ * L 0 = 1)
    (hSim : ∃ V : QMat, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ L 1 = V * L 0 * Vᴴ) :
    ((L 0)ᴴ * L 1).det = 1 := by
  obtain ⟨V, _, hVr, hEq⟩ := hSim
  have hVdet : V.det * Vᴴ.det = (1 : ℂ) := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hVr
  have hLdet : (L 1).det = (L 0).det := by
    rw [hEq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hVdet, one_mul]
  rw [Matrix.det_mul, hLdet, ← Matrix.det_mul, hU0, Matrix.det_one]

/-- Non-proportionality `∀ c, U0 ≠ c • U1` implies the relative clock `U0ᴴ * U1` is non-scalar. -/
theorem relClock_non_scalar_c1 {U0 U1 : QMat}
    (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1)
    (hNotProp : ∀ c : ℂ, U0 ≠ c • U1) :
    ∀ μ : ℂ, U0ᴴ * U1 ≠ μ • (1 : QMat) := by
  intro μ hEq
  apply hNotProp (star μ)
  have hAdj : U1ᴴ * U0 = star μ • (1 : QMat) := by
    have h := congrArg Matrix.conjTranspose hEq
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using h
  calc U0 = (U1 * U1ᴴ) * U0 := by rw [h1.2, Matrix.one_mul]
    _ = U1 * (U1ᴴ * U0) := by rw [Matrix.mul_assoc]
    _ = U1 * (star μ • (1 : QMat)) := by rw [hAdj]
    _ = star μ • U1 := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- `RelClockZDiag` and `RelClockZPi` are strictly disjoint. -/
theorem relClock_zDiag_disjoint_zPi (U : QMat) :
    ¬ (RelClockZDiag U ∧ RelClockZPi U) := by
  rintro ⟨⟨_, _, hNe⟩, ⟨h00, h11, _⟩⟩
  exact hNe (h00.trans h11.symm)

/-- **EXACT 2-WAY CLASSIFICATION OF `RelClockZPres`:**
For any `2×2` unitary `U` with `det(U) = 1` and `∀ μ, U ≠ μ • 1`,
`(∃ w, Uᴴ * pauliZ * U = w • pauliZ) ↔ RelClockZDiag U ∨ RelClockZPi U`. -/
theorem relClock_zPres_iff_diag_or_pi (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hDet : U.det = 1)
    (hNS : ∀ μ : ℂ, U ≠ μ • (1 : QMat)) :
    (∃ w : ℂ, Uᴴ * pauliZ * U = w • pauliZ) ↔ (RelClockZDiag U ∨ RelClockZPi U) := by
  constructor
  · rintro ⟨w, hw⟩
    have hDetU : Uᴴ.det * U.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hUl
    have hdw := congrArg Matrix.det hw
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hDetU, one_mul,
      Matrix.det_smul, Fintype.card_fin, det_pauliZ_c1] at hdw
    have hwSq : (w - 1) * (w + 1) = 0 := by linear_combination hdw
    have hComm : pauliZ * U = w • (U * pauliZ) := by
      calc pauliZ * U = (U * Uᴴ) * pauliZ * U := by rw [hUr, Matrix.one_mul]
        _ = U * (Uᴴ * pauliZ * U) := by simp only [Matrix.mul_assoc]
        _ = U * (w • pauliZ) := by rw [hw]
        _ = w • (U * pauliZ) := by rw [Matrix.mul_smul]
    rcases mul_eq_zero.mp hwSq with hw1 | hwm1
    · have hwEq : w = 1 := sub_eq_zero.mp hw1
      rw [hwEq, one_smul] at hComm
      have h01 : U 0 1 = 0 := by
        have h := congrFun (congrFun hComm 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linear_combination h / 2
      have h10 : U 1 0 = 0 := by
        have h := congrFun (congrFun hComm 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linear_combination -h / 2
      have hNe : U 0 0 ≠ U 1 1 := by
        intro hEq
        apply hNS (U 0 0)
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h01, h10, hEq]
      exact Or.inl ⟨h01, h10, hNe⟩
    · have hwEq : w = -1 := eq_neg_of_add_eq_zero_left hwm1
      rw [hwEq, neg_smul, one_smul] at hComm
      have h00 : U 0 0 = 0 := by
        have h := congrFun (congrFun hComm 0) 0
        simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linear_combination h / 2
      have h11 : U 1 1 = 0 := by
        have h := congrFun (congrFun hComm 1) 1
        simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linear_combination -h / 2
      have hProd : U 0 1 * U 1 0 = -1 := by
        rw [Matrix.det_fin_two, h00, h11] at hDet
        linear_combination -hDet
      have hSq : U * U = -(1 : QMat) := by
        ext a b
        fin_cases a <;> fin_cases b
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, hProd]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h11, mul_comm (U 1 0) (U 0 1), hProd]
      exact Or.inr ⟨h00, h11, hSq⟩
  · rintro (⟨h01, h10, _⟩ | ⟨h00, h11, _⟩)
    · refine ⟨1, ?_⟩
      have h00n : star (U 0 0) * U 0 0 = 1 := by
        have h := congrFun (congrFun hUl 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
      have h11n : star (U 1 1) * U 1 1 = 1 := by
        have h := congrFun (congrFun hUl 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
      ext a b
      fin_cases a <;> fin_cases b
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h10] using h00n
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01, h10]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01, h10]
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01] using h11n
    · refine ⟨-1, ?_⟩
      have h10n : star (U 1 0) * U 1 0 = 1 := by
        have h := congrFun (congrFun hUl 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h
      have h01n : star (U 0 1) * U 0 1 = 1 := by
        have h := congrFun (congrFun hUl 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h
      ext a b
      fin_cases a <;> fin_cases b
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00] using h10n
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00, h11]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00, h11]
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h11] using h01n

/-- Exact 4-way disjoint subcase decomposition of `EQEQ_C1_BOTH_Z_REL`. -/
inductive EqEqCell1Subcase {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Prop
  | zz (hA : RelClockZDiag ((ctx.LA 0)ᴴ * ctx.LA 1))
       (hB : RelClockZDiag ((ctx.LB 0)ᴴ * ctx.LB 1))
  | zpi (hA : RelClockZDiag ((ctx.LA 0)ᴴ * ctx.LA 1))
        (hB : RelClockZPi ((ctx.LB 0)ᴴ * ctx.LB 1))
  | piz (hA : RelClockZPi ((ctx.LA 0)ᴴ * ctx.LA 1))
        (hB : RelClockZDiag ((ctx.LB 0)ᴴ * ctx.LB 1))
  | pipi (hA : RelClockZPi ((ctx.LA 0)ᴴ * ctx.LA 1))
         (hB : RelClockZPi ((ctx.LB 0)ᴴ * ctx.LB 1))

/-- Every instance in `EQEQ_C1_BOTH_Z_REL` falls into exactly one of the four subcases
`(Z, Z)`, `(Z, π)`, `(π, Z)`, `(π, π)`. -/
theorem eq_eq_cell1_four_subcases {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hC1 : EqEqCell_C1_BOTH_Z_REL ctx) :
    EqEqCell1Subcase ctx := by
  have hUA := relClock_unitary_c1 (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hUB := relClock_unitary_c1 (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  have hNSA := relClock_non_scalar_c1 (ctx.hLA_unit 1) ctx.hTO_not_prop.1
  have hNSB := relClock_non_scalar_c1 (ctx.hLB_unit 1) ctx.hTO_not_prop.2
  have hA := (relClock_zPres_iff_diag_or_pi _ hUA.1 hUA.2 hDetA hNSA).mp hC1.1
  have hB := (relClock_zPres_iff_diag_or_pi _ hUB.1 hUB.2 hDetB hNSB).mp hC1.2
  rcases hA with hAd | hAp <;> rcases hB with hBd | hBp
  · exact .zz hAd hBd
  · exact .zpi hAd hBp
  · exact .piz hAp hBd
  · exact .pipi hAp hBp

/-- **UNCONDITIONAL `|B| ≥ 2` FROM `EquatorialMatchingContext` + REACHED COMPARISON SIGN:**
If `|B| = 1`, `hOpp : ∀ b, f (0, b) = -f (1, b)` forces `f (0, b) ≠ f (1, b)`, so `hEdges` and
`h.diagonal_zero` force `h.H = 0`, contradicting `h.nonzero`! -/
theorem card_B_ge_two_of_eqEq_sign {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hEdges : ∀ i j : Bus B, h.H i j ≠ 0 → f i = f j) :
    2 ≤ Fintype.card B := by
  by_contra hLt
  have hLe1 : Fintype.card B ≤ 1 := by omega
  have hSub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hLe1
  apply h.nonzero
  ext i j
  by_cases hij : i = j
  · subst hij; exact h.diagonal_zero i
  · by_contra hNe
    have hF := hEdges i j hNe
    have hBusEq : i.2 = j.2 := Subsingleton.elim i.2 j.2
    have hOrdNe : i.1 ≠ j.1 := fun ho => hij (Prod.ext ho hBusEq)
    rcases i with ⟨ai, bi⟩; rcases j with ⟨aj, bj⟩
    dsimp only at hBusEq hOrdNe
    subst hBusEq
    have hF0ne : f (0, bi) ≠ 0 := by
      rcases hf (0, bi) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hNe01 : f (0, bi) ≠ f (1, bi) := by
      intro hEq
      rw [hOpp bi] at hEq
      have h1z : f (1, bi) = 0 := by linear_combination -hEq / 2
      rw [hOpp bi, h1z, neg_zero] at hF0ne
      exact hF0ne rfl
    fin_cases ai <;> fin_cases aj
    · exact hOrdNe rfl
    · exact hNe01 hF
    · exact hNe01 hF.symm
    · exact hOrdNe rfl

/-! ## Section 2: Unconditional Single-Letter Rigidity Laws in `(Z, Z)`, `(Z, π)`, `(π, Z)` -/

/-- Whenever Bob's relative clock is diagonal (`RelClockZDiag U_B`), every Alice gate `g ∈ G_A`
has purely `Z`-aligned order contraction `aliceOrderContract g X 1` for every `X ∈ Ker_T`. -/
theorem cell1_alice_orderContract_in_Z_of_diagB {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDiagB : RelClockZDiag ((ctx.LB 0)ᴴ * ctx.LB 1))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    equatorialProj1 (reHerm (aliceOrderContract g X 1)) = 0 ∧
    equatorialProj1 (imHerm (aliceOrderContract g X 1)) = 0 := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  constructor
  · by_contra hNz
    exact false_of_alice_order_mix_non_equatorial_clockB ctx h hDiagB.2.2 g hg hgU X hX (Or.inl hNz)
  · by_contra hNz
    exact false_of_alice_order_mix_non_equatorial_clockB ctx h hDiagB.2.2 g hg hgU X hX (Or.inr hNz)

/-- Exact Bob mirror: whenever Alice's relative clock is diagonal (`RelClockZDiag U_A`),
every Bob gate `hL ∈ G_B` has purely `Z`-aligned order contraction `bobOrderContract hL X 1`. -/
theorem cell1_bob_orderContract_in_Z_of_diagA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDiagA : RelClockZDiag ((ctx.LA 0)ᴴ * ctx.LA 1))
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    equatorialProj1 (reHerm (bobOrderContract hL X 1)) = 0 ∧
    equatorialProj1 (imHerm (bobOrderContract hL X 1)) = 0 := by
  have hhSwap : localLiftA hL ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA hL) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  have hhU : hLᴴ * hL = 1 := localLiftA_unitary_left hL (ctx.swap.hG_unit _ hhSwap).1
  constructor
  · by_contra hNz
    exact false_of_bob_order_mix_non_equatorial_clockA ctx h hDiagA.2.2 hL hh hhU X hX (Or.inl hNz)
  · by_contra hNz
    exact false_of_bob_order_mix_non_equatorial_clockA ctx h hDiagA.2.2 hL hh hhU X hX (Or.inr hNz)

private lemma z_control_of_cross_order_transport (L : Qubit → QMat)
    (hU0 : (L 0)ᴴ * L 0 = 1 ∧ L 0 * (L 0)ᴴ = 1)
    (c1 c2 : Qubit) (hne : c1 ≠ c2) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hTr : (L c1)ᴴ * pauliZ * L c2 = s • pauliZ) :
    ((L 0)ᴴ * L 1) 0 0 = ((L 0)ᴴ * L 1) 1 1 := by
  have hZ01 : (L 0)ᴴ * pauliZ * L 1 = s • pauliZ := by
    fin_cases c1 <;> fin_cases c2
    · exact (hne rfl).elim
    · exact hTr
    · have hStar : star s = s := by rcases hs with rfl | rfl <;> simp
      have hAdj := congrArg Matrix.conjTranspose hTr
      have hZH : (pauliZ : QMat)ᴴ = pauliZ := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, hZH, hStar, Matrix.mul_assoc] using hAdj
    · exact (hne rfl).elim
  have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
  have hL1 : L 1 = s • (pauliZ * L 0 * pauliZ) := by
    calc L 1 = (pauliZ * pauliZ) * L 1 := by rw [hZsq, Matrix.one_mul]
      _ = pauliZ * (L 0 * (L 0)ᴴ) * pauliZ * L 1 := by rw [hU0.2, Matrix.mul_one]
      _ = pauliZ * L 0 * ((L 0)ᴴ * pauliZ * L 1) := by simp only [Matrix.mul_assoc]
      _ = pauliZ * L 0 * (s • pauliZ) := by rw [hZ01]
      _ = s • (pauliZ * L 0 * pauliZ) := by rw [Matrix.mul_smul]
  exact z_control_relClock_diag_eq L hU0.1 s hL1

/-- **UNCONDITIONAL CROSS-ORDER OFF-PHASE VANISHING FOR DIAGONAL RELATIVE CLOCKS (ALICE):**
Whenever Alice's relative clock is diagonal (`RelClockZDiag U_A`), EVERY Alice gate `g ∈ G_A`
has ZERO cross-order off-phase Heisenberg block (`siteHeisenbergBlock g i j O = 0` for all
`i.1 ≠ j.1`, `h.H i j = 0`, `O : QMat`)! -/
theorem cell1_alice_cross_order_heisenberg_zero_of_diagA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDiagA : RelClockZDiag ((ctx.LA 0)ᴴ * ctx.LA 1))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hOrd : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = 0 := by
  by_contra hBlock
  have hij : i ≠ j := fun he => hOrd (congrArg Prod.fst he)
  obtain ⟨s, hs, hTr⟩ := eqeq_localA_off_phase_clock_transport ctx h g hg O i j hij hOff hBlock
  exact hDiagA.2.2 (z_control_of_cross_order_transport ctx.LA
    (ctx.hLA_unit 0) i.1 j.1 hOrd s hs hTr)

/-- Exact Bob mirror: whenever Bob's relative clock is diagonal (`RelClockZDiag U_B`), EVERY
Bob gate `hL ∈ G_B` has ZERO cross-order off-phase Heisenberg block! -/
theorem cell1_bob_cross_order_heisenberg_zero_of_diagB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDiagB : RelClockZDiag ((ctx.LB 0)ᴴ * ctx.LB 1))
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (i j : Bus B) (hOrd : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock hL i j O = 0 := by
  by_contra hBlock
  have hij : i ≠ j := fun he => hOrd (congrArg Prod.fst he)
  obtain ⟨s, hs, hTr⟩ := eqeq_localB_off_phase_clock_transport ctx h hL hh O i j hij hOff hBlock
  exact hDiagB.2.2 (z_control_of_cross_order_transport ctx.LB
    (ctx.hLB_unit 0) i.1 j.1 hOrd s hs hTr)

/-- Whenever Bob's relative clock is an equatorial `π`-flip (`RelClockZPi U_B`), every Alice
gate `g ∈ G_A` satisfies `eqCoord1 (reHerm Δ₂) = 0 ∧ eqCoord1 (imHerm Δ₂) = 0` for all `A₀` and `X ∈ Ker_T`. -/
theorem cell1_alice_obs_amp2_eqCoord_zero_of_piB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hPiB : RelClockZPi ((ctx.LB 0)ᴴ * ctx.LB 1))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    let Δ₂ := aliceOrderObsContract g X ((U_A * U_A)ᴴ * A₀ * (U_A * U_A)) 1 -
      aliceOrderObsContract g X A₀ 1
    eqCoord1 (reHerm Δ₂) = 0 ∧ eqCoord1 (imHerm Δ₂) = 0 := by
  constructor
  · by_contra hNe
    exact false_of_alice_obs_amp2_pi_clockB ctx h hPiB.1 hPiB.2.1 g hg A₀ X hX false hNe
  · by_contra hNe
    exact false_of_alice_obs_amp2_pi_clockB ctx h hPiB.1 hPiB.2.1 g hg A₀ X hX true hNe

/-- Exact Bob mirror for `RelClockZPi U_A`. -/
theorem cell1_bob_obs_amp2_eqCoord_zero_of_piA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hPiA : RelClockZPi ((ctx.LA 0)ᴴ * ctx.LA 1))
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    let Δ₂ := bobOrderObsContract hL X ((U_B * U_B)ᴴ * B₀ * (U_B * U_B)) 1 -
      bobOrderObsContract hL X B₀ 1
    eqCoord1 (reHerm Δ₂) = 0 ∧ eqCoord1 (imHerm Δ₂) = 0 := by
  constructor
  · by_contra hNe
    exact false_of_bob_obs_amp2_pi_clockA ctx h hPiA.1 hPiA.2.1 hL hh B₀ X hX false hNe
  · by_contra hNe
    exact false_of_bob_obs_amp2_pi_clockA ctx h hPiA.1 hPiA.2.1 hL hh B₀ X hX true hNe

/-! ## Section 3: Universal `orderSliceRight` `(U_A ⊗ₖ U_B)`-Commutant Law & Exact `(π, π)` Clock-Order Identity -/

/-- Order-sector right partial trace `ρ_c(W, X) := Tr_bus((1 ⊗ orderProj c) * W * (ω ⊗ X) * Wᴴ)`
defined for ANY word `W ∈ ctx.G` (arbitrary word length, arbitrary `|B|`, all 4 subcases!). -/
def orderSliceRight {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (X : CMatrix (Bus B) (Bus B)) (c : Qubit) : PMat :=
  partialTraceRight (((1 : PMat) ⊗ₖ orderProj (B := B) c) * W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)

private lemma orderSliceRight_apply {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (X : CMatrix (Bus B) (Bus B))
    (c : Qubit) (p q : Path) :
    orderSliceRight ctx W X c p q =
      ∑ b : B, (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (p, (c, b)) (q, (c, b)) := by
  let M : Gate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc : ((1 : PMat) ⊗ₖ orderProj (B := B) c) * W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ =
      ((1 : PMat) ⊗ₖ orderProj (B := B) c) * M := by
    simp only [M, Matrix.mul_assoc]
  have hRow (c' : Qubit) (b : B) :
      (((1 : PMat) ⊗ₖ orderProj (B := B) c) * M) (p, (c', b)) (q, (c', b)) =
      if c' = c then M (p, (c', b)) (q, (c', b)) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single b]
        · by_cases hc : c' = c <;>
            simp [Matrix.kroneckerMap_apply, orderProj, hc]
        · intro b'' _ hb
          simp [Matrix.kroneckerMap_apply, orderProj, Ne.symm hb]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro c'' _ hc
        apply Finset.sum_eq_zero; intro b'' _
        simp [Matrix.kroneckerMap_apply, orderProj, Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ c')).elim
    · intro x _ hx
      apply Finset.sum_eq_zero; intro m _
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
    · intro h; exact (h (Finset.mem_univ p)).elim
  rw [orderSliceRight, hAssoc]
  simp only [partialTraceRight, Fintype.sum_prod_type, Fin.sum_univ_two, hRow]
  fin_cases c <;> simp [M]

/-- For ANY `W ∈ ctx.G` and `X ∈ Ker_T`, the two order slices sum to zero:
`orderSliceRight ctx W X 0 + orderSliceRight ctx W X 1 = 0`. -/
theorem orderSliceRight_sum_zero {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderSliceRight ctx W X 0 + orderSliceRight ctx W X 1 = 0 := by
  have hAnn0 := (ctx.hAnn W hW X hX).1
  ext p q
  have hpq := congrFun (congrFun hAnn0 p) q
  simp only [Matrix.add_apply, Matrix.zero_apply, orderSliceRight_apply]
  simpa only [partialTraceRight, Fintype.sum_prod_type, Fin.sum_univ_two] using hpq

/-- Exact action of the shared temporal operator `D` on `partialTraceRight`:
`Tr_bus(D * W * (ω ⊗ X) * (D * W)ᴴ) = L₀ * ρ₀ * L₀ᴴ + L₁ * ρ₁ * L₁ᴴ`. -/
theorem partialTraceRight_D_mul_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (X : CMatrix (Bus B) (Bus B)) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let L₀ := ctx.LA 0 ⊗ₖ ctx.LB 0
    let L₁ := ctx.LA 1 ⊗ₖ ctx.LB 1
    partialTraceRight (D * W * (ctx.ω.matrix ⊗ₖ X) * (D * W)ᴴ) =
      L₀ * orderSliceRight ctx W X 0 * L₀ᴴ + L₁ * orderSliceRight ctx W X 1 * L₁ᴴ := by
  intro D L₀ L₁
  let M : Gate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc : D * W * (ctx.ω.matrix ⊗ₖ X) * (D * W)ᴴ = D * M * Dᴴ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  ext p q
  simp only [partialTraceRight, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hSector (c : Qubit) :
      ∑ b : B, (D * M * Dᴴ) (p, (c, b)) (q, (c, b)) =
        ((ctx.LA c ⊗ₖ ctx.LB c) * orderSliceRight ctx W X c * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) p q := by
    have hEntry (b : B) :
        (D * M * Dᴴ) (p, (c, b)) (q, (c, b)) =
          ∑ s : Path, ∑ r : Path,
            (ctx.LA c ⊗ₖ ctx.LB c) p r * M (r, (c, b)) (s, (c, b)) *
              ((ctx.LA c ⊗ₖ ctx.LB c)ᴴ) s q := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (c, b)]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single (c, b)]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, ite_true]
        · intro m _ hm
          apply Finset.sum_eq_zero; intro r _
          simp only [D, sharedTemporalOp_entry ctx, if_neg (Ne.symm hm), zero_mul]
        · intro h; exact (h (Finset.mem_univ (c, b))).elim
      · intro m _ hm
        apply Finset.sum_eq_zero; intro s _
        simp only [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, if_neg (Ne.symm hm),
          star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ (c, b))).elim
    simp_rw [hEntry]
    rw [Finset.sum_comm]
    calc ∑ s : Path, ∑ b : B, ∑ r : Path,
            (ctx.LA c ⊗ₖ ctx.LB c) p r * M (r, (c, b)) (s, (c, b)) *
              ((ctx.LA c ⊗ₖ ctx.LB c)ᴴ) s q
        = ∑ s : Path, ∑ r : Path, ∑ b : B,
            (ctx.LA c ⊗ₖ ctx.LB c) p r * M (r, (c, b)) (s, (c, b)) *
              ((ctx.LA c ⊗ₖ ctx.LB c)ᴴ) s q := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s : Path, ∑ r : Path,
            (ctx.LA c ⊗ₖ ctx.LB c) p r * (∑ b : B, M (r, (c, b)) (s, (c, b))) *
              ((ctx.LA c ⊗ₖ ctx.LB c)ᴴ) s q := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((ctx.LA c ⊗ₖ ctx.LB c) * orderSliceRight ctx W X c * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) p q := by
          simp only [Matrix.mul_apply, orderSliceRight_apply, M, Finset.sum_mul]
  rw [hSector 0, hSector 1]

/-- **UNIVERSAL `orderSliceRight` `(U_A ⊗ₖ U_B)`-COMMUTANT INVARIANCE LAW (ALL 4 SUBCASES,
ARBITRARY `W ∈ ctx.G`, ARBITRARY `|B|`!):**
For EVERY word `W ∈ ctx.G` (including `T`, `Tᴴ`, `T * T`, individual letters, and composite
prefixes!) and EVERY `X ∈ Ker_T`, the order-1 right partial trace `orderSliceRight ctx W X 1`
MUST commute with the joint relative clock `U_A ⊗ₖ U_B`! -/
theorem orderSliceRight_commutes_relClock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let U_AB : PMat := ((ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ ((ctx.LB 0)ᴴ * ctx.LB 1)
    U_AB * orderSliceRight ctx W X 1 * U_ABᴴ = orderSliceRight ctx W X 1 := by
  intro U_AB
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let L₀ : PMat := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L₁ : PMat := ctx.LA 1 ⊗ₖ ctx.LB 1
  have hDW : D * W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem W hW
  have hAnnDW := (ctx.hAnn (D * W) hDW X hX).1
  rw [partialTraceRight_D_mul_eq ctx W X] at hAnnDW
  have hSum := orderSliceRight_sum_zero ctx W hW X hX
  have hNeg : orderSliceRight ctx W X 0 = -orderSliceRight ctx W X 1 :=
    eq_neg_of_add_eq_zero_left hSum
  rw [hNeg, Matrix.mul_neg, Matrix.neg_mul] at hAnnDW
  have hEq : L₁ * orderSliceRight ctx W X 1 * L₁ᴴ = L₀ * orderSliceRight ctx W X 1 * L₀ᴴ := by
    have := eq_neg_of_add_eq_zero_right hAnnDW
    simpa only [neg_neg] using this
  have hL0l : L₀ᴴ * L₀ = 1 := by
    simp only [L₀, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, Matrix.one_kronecker_one]
  have hUAB : L₀ᴴ * L₁ = U_AB := by
    simp only [L₀, L₁, U_AB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  calc U_AB * orderSliceRight ctx W X 1 * U_ABᴴ
      = (L₀ᴴ * L₁) * orderSliceRight ctx W X 1 * (L₀ᴴ * L₁)ᴴ := by rw [hUAB]
    _ = L₀ᴴ * (L₁ * orderSliceRight ctx W X 1 * L₁ᴴ) * L₀ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = L₀ᴴ * (L₀ * orderSliceRight ctx W X 1 * L₀ᴴ) * L₀ := by rw [hEq]
    _ = (L₀ᴴ * L₀) * orderSliceRight ctx W X 1 * (L₀ᴴ * L₀) := by simp only [Matrix.mul_assoc]
    _ = orderSliceRight ctx W X 1 := by rw [hL0l, Matrix.one_mul, Matrix.mul_one]

/-- Immediate `False` exit whenever any `W ∈ ctx.G` and `X ∈ Ker_T` violate `(U_A ⊗ₖ U_B)`-commutant
invariance of `orderSliceRight ctx W X 1` (witnessed on all 8/8 Phase 0A fixtures `C1_F1`–`C1_F8`
and on `A4` `D * Tᴴ` in `(π, π)`!). -/
theorem false_of_orderSliceRight_not_commute_relClock
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hNe :
      let U_AB : PMat := ((ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ ((ctx.LB 0)ᴴ * ctx.LB 1)
      U_AB * orderSliceRight ctx W X 1 * U_ABᴴ ≠ orderSliceRight ctx W X 1) : False :=
  hNe (orderSliceRight_commutes_relClock ctx W hW X hX)

/-- **EXACT `(π, π)` CLOCK-ORDER IDENTITY (ALICE):**
Whenever `U_A = (LA 0)ᴴ * LA 1` flips `A_perp` (`U_Aᴴ * A_perp * U_A = -A_perp`), conjugating
the bare matter observable `(LA 0 * A_perp * (LA 0)ᴴ) ⊗ I_B ⊗ I_M` by `D` yields the exact
order-weighted observable `A_perp ⊗ I_B ⊗ Z_order`! -/
theorem sharedTemporalOp_conj_pi_perp_A {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (A_perp : QMat)
    (hAntiA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A_perp * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A_perp) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let A_tilde := ctx.LA 0 * A_perp * (ctx.LA 0)ᴴ
    Dᴴ * ((A_tilde ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      (A_perp ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.diagonal (physicalSign (B := B)) := by
  intro D A_tilde
  have hConj0 : (ctx.LA 0)ᴴ * A_tilde * ctx.LA 0 = A_perp := by
    calc (ctx.LA 0)ᴴ * A_tilde * ctx.LA 0
        = ((ctx.LA 0)ᴴ * ctx.LA 0) * A_perp * ((ctx.LA 0)ᴴ * ctx.LA 0) := by
          simp only [A_tilde, Matrix.mul_assoc]
      _ = A_perp := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
  have hConj1 : (ctx.LA 1)ᴴ * A_tilde * ctx.LA 1 = -A_perp := by
    calc (ctx.LA 1)ᴴ * A_tilde * ctx.LA 1
        = ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A_perp * ((ctx.LA 0)ᴴ * ctx.LA 1) := by
          simp only [A_tilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = -A_perp := hAntiA
  ext ⟨p, m1⟩ ⟨q, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m2]
  · rw [Matrix.kroneckerMap_apply]
    by_cases hm : m1 = m2
    · subst hm
      have hSub (s : Path) :
          (Dᴴ * ((A_tilde ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, m1) (s, m1) =
            ∑ r : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r * (A_tilde ⊗ₖ (1 : QMat)) r s := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single m1]
        · refine Finset.sum_congr rfl fun r _ => ?_
          have hDadj : Dᴴ (p, m1) (r, m1) = ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r := by
            dsimp only [D]
            rw [Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, if_pos rfl,
              ← Matrix.conjTranspose_apply, Matrix.conjTranspose_kronecker]
          rw [hDadj]
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
        · intro m _ hm'
          apply Finset.sum_eq_zero; intro r _
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm', mul_zero]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      simp_rw [hSub]
      dsimp only [D]
      simp only [sharedTemporalOp_entry ctx, ite_true]
      have hMat :
          ∑ s : Path,
            (∑ r : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r * (A_tilde ⊗ₖ (1 : QMat)) r s) *
              (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) s q =
          (((ctx.LA m1.1)ᴴ * A_tilde * ctx.LA m1.1) ⊗ₖ (1 : QMat)) p q := by
        have hEqM :
            (((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) * (A_tilde ⊗ₖ (1 : QMat))) *
              (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) =
            ((ctx.LA m1.1)ᴴ * A_tilde * ctx.LA m1.1) ⊗ₖ (1 : QMat) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            (ctx.hLB_unit m1.1).1]
        simpa only [Matrix.mul_apply] using congrFun (congrFun hEqM p) q
      rw [hMat, Matrix.diagonal_apply_eq]
      rcases m1 with ⟨c, b⟩
      fin_cases c
      · simp [hConj0, physicalSign]
      · simp [hConj1, physicalSign, Matrix.kroneckerMap_apply]
    · rw [Matrix.diagonal_apply_ne _ hm, mul_zero]
      apply Finset.sum_eq_zero; intro s _
      have hZero :
          (Dᴴ * ((A_tilde ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, m1) (s, m2) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro m _
        by_cases h1 : m = m1
        · subst h1
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
        · simp only [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx,
            if_neg h1, star_zero, zero_mul]
      rw [hZero, zero_mul]
  · intro m _ hm
    apply Finset.sum_eq_zero; intro s _
    simp only [D, sharedTemporalOp_entry ctx, if_neg hm, mul_zero]
  · intro h; exact (h (Finset.mem_univ m2)).elim

/-- Exact Bob mirror of `sharedTemporalOp_conj_pi_perp_A`. -/
theorem sharedTemporalOp_conj_pi_perp_B {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (B_perp : QMat)
    (hAntiB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B_perp * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B_perp) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let B_tilde := ctx.LB 0 * B_perp * (ctx.LB 0)ᴴ
    Dᴴ * (((1 : QMat) ⊗ₖ B_tilde) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      ((1 : QMat) ⊗ₖ B_perp) ⊗ₖ Matrix.diagonal (physicalSign (B := B)) := by
  intro D B_tilde
  have hConj0 : (ctx.LB 0)ᴴ * B_tilde * ctx.LB 0 = B_perp := by
    calc (ctx.LB 0)ᴴ * B_tilde * ctx.LB 0
        = ((ctx.LB 0)ᴴ * ctx.LB 0) * B_perp * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
          simp only [B_tilde, Matrix.mul_assoc]
      _ = B_perp := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
  have hConj1 : (ctx.LB 1)ᴴ * B_tilde * ctx.LB 1 = -B_perp := by
    calc (ctx.LB 1)ᴴ * B_tilde * ctx.LB 1
        = ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B_perp * ((ctx.LB 0)ᴴ * ctx.LB 1) := by
          simp only [B_tilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = -B_perp := hAntiB
  ext ⟨p, m1⟩ ⟨q, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m2]
  · rw [Matrix.kroneckerMap_apply]
    by_cases hm : m1 = m2
    · subst hm
      have hSub (s : Path) :
          (Dᴴ * (((1 : QMat) ⊗ₖ B_tilde) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, m1) (s, m1) =
            ∑ r : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r * ((1 : QMat) ⊗ₖ B_tilde) r s := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single m1]
        · refine Finset.sum_congr rfl fun r _ => ?_
          have hDadj : Dᴴ (p, m1) (r, m1) = ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r := by
            dsimp only [D]
            rw [Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, if_pos rfl,
              ← Matrix.conjTranspose_apply, Matrix.conjTranspose_kronecker]
          rw [hDadj]
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
        · intro m _ hm'
          apply Finset.sum_eq_zero; intro r _
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm', mul_zero]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      simp_rw [hSub]
      dsimp only [D]
      simp only [sharedTemporalOp_entry ctx, ite_true]
      have hMat :
          ∑ s : Path,
            (∑ r : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) p r * ((1 : QMat) ⊗ₖ B_tilde) r s) *
              (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) s q =
          ((1 : QMat) ⊗ₖ ((ctx.LB m1.1)ᴴ * B_tilde * ctx.LB m1.1)) p q := by
        have hEqM :
            (((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) * ((1 : QMat) ⊗ₖ B_tilde)) *
              (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) =
            (1 : QMat) ⊗ₖ ((ctx.LB m1.1)ᴴ * B_tilde * ctx.LB m1.1) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            (ctx.hLA_unit m1.1).1]
        simpa only [Matrix.mul_apply] using congrFun (congrFun hEqM p) q
      rw [hMat, Matrix.diagonal_apply_eq]
      rcases m1 with ⟨c, b⟩
      fin_cases c
      · simp [hConj0, physicalSign]
      · simp [hConj1, physicalSign, Matrix.kroneckerMap_apply]
    · rw [Matrix.diagonal_apply_ne _ hm, mul_zero]
      apply Finset.sum_eq_zero; intro s _
      have hZero :
          (Dᴴ * (((1 : QMat) ⊗ₖ B_tilde) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, m1) (s, m2) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro m _
        by_cases h1 : m = m1
        · subst h1
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
        · simp only [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx,
            if_neg h1, star_zero, zero_mul]
      rw [hZero, zero_mul]
  · intro m _ hm
    apply Finset.sum_eq_zero; intro s _
    simp only [D, sharedTemporalOp_entry ctx, if_neg hm, mul_zero]
  · intro h; exact (h (Finset.mem_univ m2)).elim

/-! ## Section 4: Honest Cell-1 Subcase Dispatcher (`eq_eq_cell1_subcase_dispatch`) -/

/-- Discharged Cell-1 structural bundle passed to any subcase exit on `EQEQ_C1_BOTH_Z_REL`:
bundles the exact 4-way clock subcase, the universal order-splitting letter in `wordLetters'`,
and universal `(U_A ⊗ₖ U_B)`-commutant invariance of `orderSliceRight` on all `W ∈ ctx'.G`. -/
structure Cell1DischargedInvariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B)) : Prop where
  subcase : EqEqCell1Subcase ctx'
  hasOrderSplittingLetter : ∃ l ∈ wordLetters', IsOrderSplittingLetter l
  orderSliceComm : ∀ (W : Gate B), W ∈ ctx'.G →
    ∀ (X : CMatrix (Bus B) (Bus B)), InQuantumShadowKernel ctx'.ω.matrix ctx'.T X →
      let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
      U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ = orderSliceRight ctx' W X 1

/-- Checked Cell-1 exit disjunction: discharges `UniformWordRigidityExit`, any
`orderSliceRight` `(U_A ⊗ₖ U_B)`-commutant violation on any `W ∈ ctx'.G`, or inactive-site PPT. -/
inductive Cell1ExitWitness {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' temporalLetters' : List (LocalLetter B)) : Prop
  | ofUniformWord (hExit : UniformWordRigidityExit ctx' h wordLetters' temporalLetters')
  | ofOrderSliceCommViol
      (W : Gate B) (hW : W ∈ ctx'.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (hNe :
        let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
        U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ ≠ orderSliceRight ctx' W X 1)
  | ofInactiveSites
      (hOffA : ∀ g, localLiftA g ∈ ctx'.G → HasDiagonalMediatorOrbit g)
      (hOffB : ∀ g, localLiftB g ∈ ctx'.G → HasDiagonalMediatorOrbit g)

/-- Constructive discharge of all Cell-1 structural invariants directly from `EqEqCell_C1_BOTH_Z_REL`. -/
theorem build_cell1_discharged_invariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B))
    (hT' : localCircuit wordLetters' = ctx'.T)
    (hC1 : EqEqCell_C1_BOTH_Z_REL ctx') :
    Cell1DischargedInvariants ctx' h wordLetters' where
  subcase := eq_eq_cell1_four_subcases ctx' hC1
  hasOrderSplittingLetter := exists_order_splitting_letter_of_eqEq_word ctx' h wordLetters' hT'
  orderSliceComm := fun W hW X hX => orderSliceRight_commutes_relClock ctx' W hW X hX

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1Close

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

/-- **HONEST CELL-1 SUBCASE DISPATCHER (`eq_eq_cell1_subcase_dispatch`):**
Wires directly into the exact `hC1` parameter shape of frozen `SixBirdsQGGR.Verdict.eq_eq_3cell_partition`,
discharging all unconditional Section 1–3 Cell-1 invariants (`Cell1DischargedInvariants`) and every
`Cell1ExitWitness` (`UniformWordRigidityExit`, `orderSliceRight` commutant violation, or inactive-site
PPT) directly to `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`, while
explicitly exposing the remaining multi-letter / `T^2` arbitrary-word obligation `hC1Exit`. -/
theorem eq_eq_cell1_subcase_dispatch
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
    (hC1 : EqEqCell_C1_BOTH_Z_REL (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hC1Exit :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
      let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
      Cell1DischargedInvariants ctx' hEqCtx' wordLetters' →
      Cell1ExitWitness ctx' hEqCtx' wordLetters' temporalLetters') :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
  let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
  have hInv : Cell1DischargedInvariants ctx' hEqCtx' wordLetters' :=
    build_cell1_discharged_invariants ctx' hEqCtx' wordLetters' hT' hC1
  rcases hC1Exit hInv with hUnif | ⟨W, hW, X, hX, hNe⟩ | ⟨hOffA, hOffB⟩
  · exact False.elim (eqeq_uniform_word_rigidity ctx' hEqCtx' wordLetters' temporalLetters'
      hW' hD' hT' hDword' hUnif)
  · exact False.elim (false_of_orderSliceRight_not_commute_relClock ctx' W hW X hX hNe)
  · apply not_gie_of_ppt_return m
    rw [← hOut, ← hT]
    apply hPPTBack (m.point.mediator.reindex e).matrix
    exact r3_le2_full_word_ppt_of_inactive_sites ctx' hEqCtx'.H hEqCtx'.hermitian
      hEqCtx'.diagonal_zero hEqCtx'.nonzero hEqCtx'.kernel hEqCtx'.small
      ((hEqCtx'.sliceA _).mpr (by simp)) ((hEqCtx'.sliceA _).mpr (by simp))
      ((hEqCtx'.sliceB _).mpr (by simp)) ((hEqCtx'.sliceB _).mpr (by simp))
      hOffA hOffB wordLetters' hW' _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict
