import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3Close

/-!
# Cell-3 (`EQEQ_C3_BOTH_NON_Z_REL`) Active-Group Z-Normalizer & Cross-Order Exclusions,
`(tpi, tpi)` Anti-Commuting / Fixed-Axis Rank-2 Closures, Transported `hCompare` (`O3`-Trap Kill),
and Automatic Inactive-Branch Split Dispatcher for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261203C-EQEQ-CELL3-ACTIVE-GROUP-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Target Cell:** `EQEQ_C3_BOTH_NON_Z_REL` (`¬ RelClockZPresA ctx' ∧ ¬ RelClockZPresB ctx'`) in
frozen 3-cell partition `EQ_EQ_REL_CLOCK_3CELL_V1` (`SixBirdsQGGR.Verdict.eq_eq_3cell_partition`).
**Strict Additive Child of Frozen `HeadlineShadowGQuantumB2R3EqEqCell3Close.lean`:**
ZERO edits to any frozen upstream file; strictly standard axioms (`propext`, `Quot.sound`,
`Classical.choice`).

## Honest Scope Notice (FS6 Honesty Rule)
Exact `ℚ(i)` Phase 0A verification (`physics_atlas/wp5_mediation/eqeq_cell3_active/check_phase0.py`)
established THREE strategy-changing active-group (`¬ HasDiagonalMediatorOrbit`) obstructions inside
`EQEQ_C3_BOTH_NON_Z_REL` that refute the V4 Mode B `hAnn`-only active-group hypothesis:
1. `O1`: same-order active `phaseExchange(0, 1)` survives 100% full signed-orbit saturation of
   `<W_ex01, W_DA, W_DB>` (`dim = 44, stab = True, res = None`) whenever `LA 0` normalizes `pauliZ`;
2. `O2`: `|B| = 3` same-order `H`-edge active gate `P0 ⊗ SWAP(0, 1) + P1 ⊗ I_6` literally commutes
   with `D` (`[D, W] = 0`) in `(gen, gen)` and `(eqnp, eqnp)`;
3. `O3` (decisive full-circuit obstruction): complete strict-B2 (`obs_rk = 5, H = H_03`) 3-letter
   literal circuit `T = W_eig3_A * W_iX_B * W_iY_A` in `(eqnp, eqnp)` with BOTH Alice (`g_iY`) and
   Bob (`g_iX`) strictly active, strictly order-splitting, and non-monomial, passing 100% full
   signed-orbit saturation of the entire infinite group `<W_iY_A, W_iX_B, W_eig3_A, W_DA, W_DB>`
   (`dim = 80, stab = True, res = None, hAnn_viol = False`), PPT (exact Sylvester minors > 0),
   failing ONLY `hCompare` (violating `terminal_matching_two_label_exclusion`), while dying at
   `arm2` on all other 8/9 regime pairs and dying immediately when `hCompare`-restoring `SWAP(1, 3)`
   is adjoined (`dim = 129, res = 82`).

Accordingly, this module:
- Automatically discharges 100% of the inactive-group branch to PPT inside the dispatcher;
- Proves all unconditional Cell-3 active-group Z-normalizer / cross-order off-phase exclusions;
- Closes the `(tpi, tpi)` `Δ₂ = 0` blind spot of Wave B via `tiltedPiPerpAxis2` and exact 2×2 / 3×3
  determinant kills against `{1, B_*, U_Bᴴ Z U_B, B_⊥}`;
- Constructively transports `hCompare` (`K', f, hOpp, hEdges, hVar, 2 ≤ rest`) into `ctx'` and
  wires `terminal_matching_two_label_exclusion` (directly eliminating `O3`-type cross-order traps);
- Exposes the honest active-group dispatcher `SixBirdsQGGR.Verdict.eq_eq_cell3_active_dispatch`
  with ONLY the remaining `hCompare`-coupled active-group arbitrary-word obligation `hActiveExit`
  explicit (zero hidden callbacks, zero faked whole-cell closure).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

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
open HeadlineShadowGQuantumB2R3EqEqCell3Close

open private reachedOrderReflection_conjLocalAB from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
open private equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj
  equatorialCoeff_dot_eq_zero_of_tensor_mem_d
  alice_dg_pauliZ_proj_mem_inOrbitPlusPerp
  bob_dg_pauliZ_proj_mem_inOrbitPlusPerp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open private strict_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

private lemma pauliZ_isHermitian_c3a : (pauliZ : QMat).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

private lemma pauli3_isHermitian_c3a (μ : Fin 3) : (pauli3 μ).IsHermitian := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli3, Matrix.conjTranspose_apply]

private lemma relClock_unitary_c3a {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = 1 ∧ (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  have hR : (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]
  exact ⟨mul_eq_one_comm.mp hR, hR⟩

/-! ## Section 1: Universal Cell-3 Active-Group Z-Normalizer & Cross-Order Off-Phase Exclusions -/

/-- **AT-MOST-ONE-ORDER Z-NORMALIZER LAW (ALICE, ALL 9 CELL-3 REGIMES):**
Whenever `¬ RelClockZPresA ctx`, `ctx.LA` CANNOT normalize `pauliZ` on both order 0 and order 1! -/
theorem cell3_not_both_orders_z_normalizer_A {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hNotZA : ¬ RelClockZPresA ctx) :
    ¬ ((∃ s₀ : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = s₀ • pauliZ) ∧
       (∃ s₁ : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = s₁ • pauliZ)) := by
  rintro ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩
  have hs0_ne : s₀ ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hs₀
    have h0 : pauliZ = 0 := by
      calc pauliZ = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by
            rw [(ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_one]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * (ctx.LA 0)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hs₀, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun h0 0) 0
    simp [pauliZ] at h00
  have hL0conj : ctx.LA 0 * pauliZ * (ctx.LA 0)ᴴ = s₀⁻¹ • pauliZ := by
    have h1 : ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * (ctx.LA 0)ᴴ =
        ctx.LA 0 * (s₀ • pauliZ) * (ctx.LA 0)ᴴ := by rw [hs₀]
    have hL : ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * (ctx.LA 0)ᴴ = pauliZ := by
      calc _ = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
    have h2 := congrArg (s₀⁻¹ • ·) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hs0_ne] using h2
  apply hNotZA
  refine ⟨s₀⁻¹ * s₁, ?_⟩
  calc ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
      = (ctx.LA 1)ᴴ * (ctx.LA 0 * pauliZ * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (ctx.LA 1)ᴴ * (s₀⁻¹ • pauliZ) * ctx.LA 1 := by rw [hL0conj]
    _ = s₀⁻¹ • ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = s₀⁻¹ • (s₁ • pauliZ) := by rw [hs₁]
    _ = (s₀⁻¹ * s₁) • pauliZ := by rw [smul_smul]

/-- **AT-MOST-ONE-ORDER Z-NORMALIZER LAW (BOB, ALL 9 CELL-3 REGIMES):**
Whenever `¬ RelClockZPresB ctx`, `ctx.LB` CANNOT normalize `pauliZ` on both order 0 and order 1! -/
theorem cell3_not_both_orders_z_normalizer_B {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hNotZB : ¬ RelClockZPresB ctx) :
    ¬ ((∃ s₀ : ℂ, (ctx.LB 0)ᴴ * pauliZ * ctx.LB 0 = s₀ • pauliZ) ∧
       (∃ s₁ : ℂ, (ctx.LB 1)ᴴ * pauliZ * ctx.LB 1 = s₁ • pauliZ)) :=
  cell3_not_both_orders_z_normalizer_A ctx.swap hNotZB

/-- **NO SIMULTANEOUS ORDER-0 & ORDER-1 SAME-ORDER OFF-PHASE ACTIVE BLOCKS (ALICE, ALL 9 REGIMES):**
In `EQEQ_C3_BOTH_NON_Z_REL`, the Alice group `G_A` cannot simultaneously support a nonzero
same-order off-phase block in order `0` and another in order `1`! -/
theorem cell3_false_of_alice_both_orders_same_order_off_phase
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNotZA : ¬ RelClockZPresA ctx)
    (g₀ g₁ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₁ : localLiftA g₁ ∈ ctx.G)
    (i₀ j₀ i₁ j₁ : Bus B) (hij₀ : i₀ ≠ j₀) (hij₁ : i₁ ≠ j₁)
    (hOrd0 : i₀.1 = 0 ∧ j₀.1 = 0) (hOrd1 : i₁.1 = 1 ∧ j₁.1 = 1)
    (hOff0 : h.H i₀ j₀ = 0) (hOff1 : h.H i₁ j₁ = 0)
    (O₀ O₁ : QMat)
    (hBlk0 : siteHeisenbergBlock g₀ i₀ j₀ O₀ ≠ 0)
    (hBlk1 : siteHeisenbergBlock g₁ i₁ j₁ O₁ ≠ 0) : False := by
  obtain ⟨s₀, _, hs₀⟩ := eqeq_localA_off_phase_clock_transport ctx h g₀ hg₀ O₀ i₀ j₀ hij₀ hOff0 hBlk0
  obtain ⟨s₁, _, hs₁⟩ := eqeq_localA_off_phase_clock_transport ctx h g₁ hg₁ O₁ i₁ j₁ hij₁ hOff1 hBlk1
  rw [hOrd0.1, hOrd0.2] at hs₀
  rw [hOrd1.1, hOrd1.2] at hs₁
  exact cell3_not_both_orders_z_normalizer_A ctx hNotZA ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩

/-- Exact Bob mirror of `cell3_false_of_alice_both_orders_same_order_off_phase`. -/
theorem cell3_false_of_bob_both_orders_same_order_off_phase
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNotZB : ¬ RelClockZPresB ctx)
    (h₀ h₁ : SiteGate B) (hh₀ : localLiftB h₀ ∈ ctx.G) (hh₁ : localLiftB h₁ ∈ ctx.G)
    (i₀ j₀ i₁ j₁ : Bus B) (hij₀ : i₀ ≠ j₀) (hij₁ : i₁ ≠ j₁)
    (hOrd0 : i₀.1 = 0 ∧ j₀.1 = 0) (hOrd1 : i₁.1 = 1 ∧ j₁.1 = 1)
    (hOff0 : h.H i₀ j₀ = 0) (hOff1 : h.H i₁ j₁ = 0)
    (O₀ O₁ : QMat)
    (hBlk0 : siteHeisenbergBlock h₀ i₀ j₀ O₀ ≠ 0)
    (hBlk1 : siteHeisenbergBlock h₁ i₁ j₁ O₁ ≠ 0) : False := by
  obtain ⟨s₀, _, hs₀⟩ := eqeq_localB_off_phase_clock_transport ctx h h₀ hh₀ O₀ i₀ j₀ hij₀ hOff0 hBlk0
  obtain ⟨s₁, _, hs₁⟩ := eqeq_localB_off_phase_clock_transport ctx h h₁ hh₁ O₁ i₁ j₁ hij₁ hOff1 hBlk1
  rw [hOrd0.1, hOrd0.2] at hs₀
  rw [hOrd1.1, hOrd1.2] at hs₁
  exact cell3_not_both_orders_z_normalizer_B ctx hNotZB ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩

/-- **CROSS-ORDER OFF-PHASE EXCLUSION ON ALL 6 NON-EQUATORIAL ALICE REGIMES (`gen` & `tpi`):**
Whenever `Im(U_A 0 0) ≠ 0` (covering both `RelClockTiltedGen U_A` and `RelClockTiltedPi U_A`),
EVERY admitted Alice gate `g ∈ G_A` has ZERO cross-order off-phase Heisenberg block! -/
theorem cell3_cross_order_off_phase_zero_of_im_ne_zero_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hImA : (((ctx.LA 0)ᴴ * ctx.LA 1) 0 0).im ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = 0 := by
  have hUA := relClock_unitary_c3a (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  have hNonEqA := diag_ne_of_im_ne_zero _ hUA.1 hDetA hImA
  exact cross_order_off_phase_zero_of_non_equatorial_clockA ctx h hNonEqA g hg i j hCross hOff O

/-- Exact Bob mirror: cross-order off-phase exclusion on all 6 non-equatorial Bob regimes (`gen` & `tpi`). -/
theorem cell3_cross_order_off_phase_zero_of_im_ne_zero_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hImB : (((ctx.LB 0)ᴴ * ctx.LB 1) 0 0).im ≠ 0)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock hL i j O = 0 := by
  have hUB := relClock_unitary_c3a (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  have hNonEqB := diag_ne_of_im_ne_zero _ hUB.1 hDetB hImB
  exact cross_order_off_phase_zero_of_non_equatorial_clockB ctx h hNonEqB hL hh i j hCross hOff O

/-- **MUTUAL EXCLUSION OF CROSS-ORDER AND SAME-ORDER OFF-PHASE BLOCKS (ALICE, ALL 9 REGIMES!):**
Across ALL 9 Cell-3 regimes (including `RelClockEqNonPi`!), if ANY `g ∈ G_A` has a nonzero
cross-order off-phase block, then NO `g' ∈ G_A` (including `g` and `gᴴ`!) can have a nonzero
same-order off-phase block! Directly closes `phaseExchange(2, 3) * SWAP(1, 2)` via `gᴴ`. -/
theorem cell3_false_of_alice_cross_and_same_order_off_phase
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (i₁ j₁ i₂ j₂ : Bus B) (hCross : i₁.1 ≠ j₁.1) (hij₂ : i₂ ≠ j₂) (hSame : i₂.1 = j₂.1)
    (hOff1 : h.H i₁ j₁ = 0) (hOff2 : h.H i₂ j₂ = 0)
    (O₁ O₂ : QMat)
    (hBlk1 : siteHeisenbergBlock g₁ i₁ j₁ O₁ ≠ 0)
    (hBlk2 : siteHeisenbergBlock g₂ i₂ j₂ O₂ ≠ 0) : False := by
  obtain ⟨_, _, _, hNoNorm⟩ := eqeq_localA_cross_order_z_control ctx h g₁ hg₁ O₁ i₁ j₁ hCross hOff1 hBlk1
  obtain ⟨s, _, hTr⟩ := eqeq_localA_off_phase_clock_transport ctx h g₂ hg₂ O₂ i₂ j₂ hij₂ hOff2 hBlk2
  rw [hSame] at hTr
  exact hNoNorm j₂.1 s hTr

/-- Exact Bob mirror of `cell3_false_of_alice_cross_and_same_order_off_phase`. -/
theorem cell3_false_of_bob_cross_and_same_order_off_phase
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (h₁ h₂ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (i₁ j₁ i₂ j₂ : Bus B) (hCross : i₁.1 ≠ j₁.1) (hij₂ : i₂ ≠ j₂) (hSame : i₂.1 = j₂.1)
    (hOff1 : h.H i₁ j₁ = 0) (hOff2 : h.H i₂ j₂ = 0)
    (O₁ O₂ : QMat)
    (hBlk1 : siteHeisenbergBlock h₁ i₁ j₁ O₁ ≠ 0)
    (hBlk2 : siteHeisenbergBlock h₂ i₂ j₂ O₂ ≠ 0) : False := by
  obtain ⟨_, _, _, hNoNorm⟩ := eqeq_localB_cross_order_z_control ctx h h₁ hh₁ O₁ i₁ j₁ hCross hOff1 hBlk1
  obtain ⟨s, _, hTr⟩ := eqeq_localB_off_phase_clock_transport ctx h h₂ hh₂ O₂ i₂ j₂ hij₂ hOff2 hBlk2
  rw [hSame] at hTr
  exact hNoNorm j₂.1 s hTr

/-! ## Section 2: Closing the `(tpi, tpi)` `Δ₂ = 0` Blind Spot (`tiltedPiPerpAxis2` & Rank-2 / 3-Basis Kills) -/

/-- Second orthogonal Hermitian axis `A_{⊥,2} = (s z) X + (r z) Y - (r² + s²) Z` (where
`z = Im(U 0 0)`, `r = Re(U 0 1)`, `s = Im(U 0 1)`) anticommuting with any tilted `π`-rotation `U`
(`(U 0 0).re = 0`, `det U = 1`). Together with `tiltedPiPerpAxis U`, spans the entire `-1`-eigenspace
of `Ad_U` on `M₂(ℂ)` with zero square roots! -/
def tiltedPiPerpAxis2 (U : QMat) : QMat :=
  (((U 0 1).im * (U 0 0).im : ℝ) : ℂ) • pauli3 1 +
  (((U 0 1).re * (U 0 0).im : ℝ) : ℂ) • pauli3 2 -
  ((Complex.normSq (U 0 1) : ℝ) : ℂ) • pauliZ

theorem tiltedPiPerpAxis2_isHermitian (U : QMat) : (tiltedPiPerpAxis2 U).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · apply Complex.ext <;> simp [tiltedPiPerpAxis2, pauli3, pauliZ, Matrix.conjTranspose_apply]

theorem tiltedPiPerpAxis2_anti (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (hRe0 : (U 0 0).re = 0) :
    Uᴴ * tiltedPiPerpAxis2 U * U = -tiltedPiPerpAxis2 U := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  have hAnti : tiltedPiPerpAxis2 U * U = -(U * tiltedPiPerpAxis2 U) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · apply Complex.ext <;>
      · simp [tiltedPiPerpAxis2, pauli3, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
          h11, h10, hRe0, Complex.normSq_apply]
        ring
  calc Uᴴ * tiltedPiPerpAxis2 U * U = Uᴴ * (tiltedPiPerpAxis2 U * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (-(U * tiltedPiPerpAxis2 U)) := by rw [hAnti]
    _ = -((Uᴴ * U) * tiltedPiPerpAxis2 U) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -tiltedPiPerpAxis2 U := by rw [hUl, Matrix.one_mul]

/-- Exact 2D determinant between `eqCoord1 (Uᴴ * pauliZ * U)` and `eqCoord1 (tiltedPiPerpAxis U)`
for any tilted `π`-rotation `U` (`(U 0 0).re = 0`, `det U = 1`):
`det = -2 * Im(U 0 0) * normSq(U 0 1) ≠ 0`! -/
theorem det2D_conjZ_tiltedPiPerp (U : QMat) (hUl : Uᴴ * U = 1) (hDet : U.det = 1)
    (hRe0 : (U 0 0).re = 0) :
    eqCoord1 (Uᴴ * pauliZ * U) 1 * eqCoord1 (tiltedPiPerpAxis U) 2 -
    eqCoord1 (Uᴴ * pauliZ * U) 2 * eqCoord1 (tiltedPiPerpAxis U) 1 =
      -2 * (U 0 0).im * Complex.normSq (U 0 1) := by
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one U hUl hDet
  simp [eqCoord1, tiltedPiPerpAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11, h10, hRe0,
    Complex.normSq_apply]
  ring

private lemma eqCoord1_fixedAxis_zero_c3a (U : QMat) : eqCoord1 (relClockFixedAxis U) 0 = 0 := by
  simp [eqCoord1, relClockFixedAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two]

private lemma eqCoord1_tiltedPiPerp_zero_c3a (U : QMat) : eqCoord1 (tiltedPiPerpAxis U) 0 = 0 := by
  simp [eqCoord1, tiltedPiPerpAxis, pauli3, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two]

private lemma eqCoord1_conjZ_zero_c3a (U : QMat) (hUr : U * Uᴴ = 1) :
    eqCoord1 (Uᴴ * pauliZ * U) 0 = 0 := by
  have hTr : (Uᴴ * pauliZ * U).trace = 0 := by
    calc (Uᴴ * pauliZ * U).trace = (U * (Uᴴ * pauliZ)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * pauliZ).trace := by simp only [Matrix.mul_assoc]
      _ = pauliZ.trace := by rw [hUr, Matrix.one_mul]
      _ = 0 := by simp [pauliZ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have h1 : (Uᴴ * pauliZ * U) * pauli3 0 = Uᴴ * pauliZ * U := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
  simp [eqCoord1, h1, hTr]

private lemma neg_kronecker_c3a {ι κ : Type*} (A : CMatrix ι ι) (B : CMatrix κ κ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext p q; simp [Matrix.kroneckerMap_apply]

private lemma aliceOrderObsContract_neg_c3a {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (A₀ : QMat) (c : Qubit) :
    aliceOrderObsContract g X (-A₀) c = -aliceOrderObsContract g X A₀ c := by
  ext a1 a2
  simp only [aliceOrderObsContract, Matrix.neg_apply, neg_kronecker_c3a,
    Matrix.neg_mul, mul_neg, Finset.sum_neg_distrib]

private lemma bobOrderObsContract_neg_c3a {B : Type} [Fintype B] [DecidableEq B]
    (hL : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (B₀ : QMat) (c : Qubit) :
    bobOrderObsContract hL X (-B₀) c = -bobOrderObsContract hL X B₀ c := by
  ext b1 b2
  simp only [bobOrderObsContract, Matrix.neg_apply, neg_kronecker_c3a,
    Matrix.neg_mul, mul_neg, Finset.sum_neg_distrib]

private lemma reHerm_smul_real_c3a {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (M : CMatrix ι ι) :
    reHerm ((c : ℂ) • M) = c • reHerm M := by
  ext i j
  simp [reHerm, Complex.real_smul]
  ring

private lemma imHerm_smul_real_c3a {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (M : CMatrix ι ι) :
    imHerm ((c : ℂ) • M) = c • imHerm M := by
  ext i j
  simp [imHerm, Complex.real_smul]
  ring

private lemma reHerm_kronecker_right_herm_c3a {A B : QMat} (hB : B.IsHermitian) :
    reHerm (A ⊗ₖ B) = reHerm A ⊗ₖ B := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hB' : star (B b2 b1) = B b1 b2 := congrFun (congrFun hB.eq b1) b2
  simp only [reHerm, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, star_mul', hB']
  ring

private lemma imHerm_kronecker_right_herm_c3a {A B : QMat} (hB : B.IsHermitian) :
    imHerm (A ⊗ₖ B) = imHerm A ⊗ₖ B := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hB' : star (B b2 b1) = B b1 b2 := congrFun (congrFun hB.eq b1) b2
  simp only [imHerm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, star_mul', hB']
  ring

private lemma reHerm_kronecker_left_herm_c3a {A B : QMat} (hA : A.IsHermitian) :
    reHerm (A ⊗ₖ B) = A ⊗ₖ reHerm B := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hA' : star (A a2 a1) = A a1 a2 := congrFun (congrFun hA.eq a1) a2
  simp only [reHerm, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, star_mul', hA']
  ring

private lemma imHerm_kronecker_left_herm_c3a {A B : QMat} (hA : A.IsHermitian) :
    imHerm (A ⊗ₖ B) = A ⊗ₖ imHerm B := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hA' : star (A a2 a1) = A a1 a2 := congrFun (congrFun hA.eq a1) a2
  simp only [imHerm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, star_mul', hA']
  ring

private lemma reHerm_sub_c3a {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : CMatrix ι ι) :
    reHerm (M₁ - M₂) = reHerm M₁ - reHerm M₂ := by
  ext i j; simp [reHerm, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply]; ring

private lemma imHerm_sub_c3a {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : CMatrix ι ι) :
    imHerm (M₁ - M₂) = imHerm M₁ - imHerm M₂ := by
  ext i j; simp [imHerm, Matrix.sub_apply, Matrix.conjTranspose_apply]; ring

/-- Whenever `A₀` anticommutes with `U_A` (`U_Aᴴ * A₀ * U_A = -A₀`) and `B₀` commutes with `U_B`
(`U_Bᴴ * B₀ * U_B = B₀`), `re/imHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx`! -/
theorem alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (A₀ B₀ : QMat) (hB₀ : B₀.IsHermitian)
    (hAntiA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A₀)
    (hFixB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    reHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx ∧
    imHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDiff := matterContract_D_sub_localLiftA_general_seed ctx g A₀ B₀ X
  dsimp only at hDiff
  rw [hAntiA, hFixB, aliceOrderObsContract_neg_c3a] at hDiff
  have hNegTwo :
      (-aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ - aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀ =
      ((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.kroneckerMap_apply]; ring
  rw [hNegTwo] at hDiff
  have hW1 : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hg
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hReSub : reHerm (((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, reHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inl rfl⟩)
      (Submodule.subset_span ⟨localLiftA g, hg, _, hO2, X, hX, Or.inl rfl⟩)
  have hImSub : imHerm (((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, imHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inr rfl⟩)
      (Submodule.subset_span ⟨localLiftA g, hg, _, hO2, X, hX, Or.inr rfl⟩)
  rw [reHerm_smul_real_c3a, reHerm_kronecker_right_herm_c3a hB₀] at hReSub
  rw [imHerm_smul_real_c3a, imHerm_kronecker_right_herm_c3a hB₀] at hImSub
  constructor
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hReSub
    simpa [smul_smul] using h
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hImSub
    simpa [smul_smul] using h

/-- Exact Bob mirror of `alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan`. -/
theorem bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (A₀ B₀ : QMat) (hA₀ : A₀.IsHermitian)
    (hFixA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₀)
    (hAntiB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    A₀ ⊗ₖ reHerm (bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx ∧
    A₀ ⊗ₖ imHerm (bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDiff := matterContract_D_sub_localLiftB_general_seed ctx hL A₀ B₀ X
  dsimp only at hDiff
  rw [hFixA, hAntiB, bobOrderObsContract_neg_c3a] at hDiff
  have hNegTwo :
      A₀ ⊗ₖ (-bobOrderObsContract hL X B₀ 1) - A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1 =
      ((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.kroneckerMap_apply]; ring
  rw [hNegTwo] at hDiff
  have hW1 : D * localLiftB hL ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftB hL) hh
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hReSub : reHerm (((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, reHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inl rfl⟩)
      (Submodule.subset_span ⟨localLiftB hL, hh, _, hO2, X, hX, Or.inl rfl⟩)
  have hImSub : imHerm (((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, imHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inr rfl⟩)
      (Submodule.subset_span ⟨localLiftB hL, hh, _, hO2, X, hX, Or.inr rfl⟩)
  rw [reHerm_smul_real_c3a, reHerm_kronecker_left_herm_c3a hA₀] at hReSub
  rw [imHerm_smul_real_c3a, imHerm_kronecker_left_herm_c3a hA₀] at hImSub
  constructor
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hReSub
    simpa [smul_smul] using h
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hImSub
    simpa [smul_smul] using h

/-- Whenever `A₀` commutes with `U_A` and `B₀` anticommutes with `U_B`,
`re/imHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx`! -/
theorem alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (A₀ B₀ : QMat) (hB₀ : B₀.IsHermitian)
    (hFixA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₀)
    (hAntiB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    reHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx ∧
    imHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ B₀ ∈ orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDiff := matterContract_D_sub_localLiftA_general_seed ctx g A₀ B₀ X
  dsimp only at hDiff
  rw [hFixA, hAntiB] at hDiff
  have hNegTwo :
      aliceOrderObsContract g X A₀ 1 ⊗ₖ (-B₀) - aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀ =
      ((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.kroneckerMap_apply]; ring
  rw [hNegTwo] at hDiff
  have hW1 : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hg
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hReSub : reHerm (((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, reHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inl rfl⟩)
      (Submodule.subset_span ⟨localLiftA g, hg, _, hO2, X, hX, Or.inl rfl⟩)
  have hImSub : imHerm (((-2 : ℝ) : ℂ) • (aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, imHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inr rfl⟩)
      (Submodule.subset_span ⟨localLiftA g, hg, _, hO2, X, hX, Or.inr rfl⟩)
  rw [reHerm_smul_real_c3a, reHerm_kronecker_right_herm_c3a hB₀] at hReSub
  rw [imHerm_smul_real_c3a, imHerm_kronecker_right_herm_c3a hB₀] at hImSub
  constructor
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hReSub
    simpa [smul_smul] using h
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hImSub
    simpa [smul_smul] using h

/-- Exact Bob mirror of `alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan`. -/
theorem bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (A₀ B₀ : QMat) (hA₀ : A₀.IsHermitian)
    (hAntiA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A₀)
    (hFixB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    A₀ ⊗ₖ reHerm (bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx ∧
    A₀ ⊗ₖ imHerm (bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDiff := matterContract_D_sub_localLiftB_general_seed ctx hL A₀ B₀ X
  dsimp only at hDiff
  rw [hAntiA, hFixB] at hDiff
  have hNegTwo :
      (-A₀) ⊗ₖ bobOrderObsContract hL X B₀ 1 - A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1 =
      ((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.kroneckerMap_apply]; ring
  rw [hNegTwo] at hDiff
  have hW1 : D * localLiftB hL ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftB hL) hh
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hReSub : reHerm (((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, reHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inl rfl⟩)
      (Submodule.subset_span ⟨localLiftB hL, hh, _, hO2, X, hX, Or.inl rfl⟩)
  have hImSub : imHerm (((-2 : ℝ) : ℂ) • (A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1)) ∈
      orbitEffectSpan ctx := by
    rw [← hDiff, imHerm_sub_c3a]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inr rfl⟩)
      (Submodule.subset_span ⟨localLiftB hL, hh, _, hO2, X, hX, Or.inr rfl⟩)
  rw [reHerm_smul_real_c3a, reHerm_kronecker_left_herm_c3a hA₀] at hReSub
  rw [imHerm_smul_real_c3a, imHerm_kronecker_left_herm_c3a hA₀] at hImSub
  constructor
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hReSub
    simpa [smul_smul] using h
  · have h := (orbitEffectSpan ctx).smul_mem ((-2 : ℝ)⁻¹) hImSub
    simpa [smul_smul] using h

private lemma linindep_one_fixedAxis_of_off_ne_zero (U : QMat) (hOff : U 0 1 ≠ 0) :
    ∀ a b : ℝ, a • eqCoord1 (1 : QMat) + b • eqCoord1 (relClockFixedAxis U) = 0 →
      a = 0 ∧ b = 0 := by
  intro a b hEq
  have h0 := congrFun hEq 0
  have h1 := congrFun hEq 1
  have h2 := congrFun hEq 2
  have he0 : eqCoord1 (1 : QMat) 0 = 1 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have he1 : eqCoord1 (1 : QMat) 1 = 0 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have he2 : eqCoord1 (1 : QMat) 2 = 0 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hf1 : eqCoord1 (relClockFixedAxis U) 1 = (U 0 1).im := by
    simp [eqCoord1, relClockFixedAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
  have hf2 : eqCoord1 (relClockFixedAxis U) 2 = (U 0 1).re := by
    simp [eqCoord1, relClockFixedAxis, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    he0, he1, he2, eqCoord1_fixedAxis_zero_c3a, hf1, hf2] at h0 h1 h2
  have ha : a = 0 := by linarith
  have hb : b = 0 := by
    by_contra hbn
    have hre : (U 0 1).re = 0 := (mul_eq_zero.mp (by linarith : b * (U 0 1).re = 0)).resolve_left hbn
    have him : (U 0 1).im = 0 := (mul_eq_zero.mp (by linarith : b * (U 0 1).im = 0)).resolve_left hbn
    exact hOff (Complex.ext hre him)
  exact ⟨ha, hb⟩

private lemma linindep_of_det2D_ne_zero (v w : Fin 3 → ℝ)
    (hDet : v 1 * w 2 - v 2 * w 1 ≠ 0) :
    ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  intro a b hEq
  have h1 : a * v 1 + b * w 1 = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hEq 1
  have h2 : a * v 2 + b * w 2 = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hEq 2
  have ha : (v 1 * w 2 - v 2 * w 1) * a = 0 := by linear_combination w 2 * h1 - w 1 * h2
  have hb : (v 1 * w 2 - v 2 * w 1) * b = 0 := by linear_combination v 1 * h2 - v 2 * h1
  exact ⟨(mul_eq_zero.mp ha).resolve_left hDet, (mul_eq_zero.mp hb).resolve_left hDet⟩

/-- **`(tpi, tpi)` ANTI-COMMUTING RANK-2 KILL (ALICE — CLOSES WAVE B `Δ₂ = 0` BLIND SPOT!):**
Whenever `U_B 0 1 ≠ 0` (ALL of Cell 3!), ANY two Hermitian `A₁, A₂` anticommuting with `U_A`
(e.g., `tiltedPiPerpAxis U_A` and `tiltedPiPerpAxis2 U_A` on `(tpi, tpi)`) whose order contractions
for any `g₁, g₂ ∈ G_A` and `X₁, X₂ ∈ Ker_T` are linearly independent in `ℝ³` yield `False` via
`det_eq_zero_of_two_by_two_annihilation` against `{1, B_*}`! -/
theorem false_of_alice_tpi_anticomm_rank2
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hOffB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 1 ≠ 0)
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (A₁ A₂ : QMat)
    (hAnti1 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₁ * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A₁)
    (hAnti2 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₂ * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A₂)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hInd :
      let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
      let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
                else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
      ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0) : False := by
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary_c3a (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  let B_star := relClockFixedAxis U_B
  have hBsH : B_star.IsHermitian := relClockFixedAxis_isHermitian U_B
  have hBsFix : U_Bᴴ * B_star * U_B = B_star := relClockFixedAxis_comm U_B hUB.1 hDetB
  have h1Fix : U_Bᴴ * (1 : QMat) * U_B = 1 := by rw [Matrix.mul_one, hUB.1]
  let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
            else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
  let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
            else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₂H : M₂.IsHermitian := by cases useIm₂ <;> simp [M₂, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁1 : M₁ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ 1
        Matrix.isHermitian_one hAnti1 h1Fix X₁ hX₁).1
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ 1
        Matrix.isHermitian_one hAnti1 h1Fix X₁ hX₁).2
  have hM₁Bs : M₁ ⊗ₖ B_star ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ B_star
        hBsH hAnti1 hBsFix X₁ hX₁).1
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ B_star
        hBsH hAnti1 hBsFix X₁ hX₁).2
  have hM₂1 : M₂ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₂ hg₂ A₂ 1
        Matrix.isHermitian_one hAnti2 h1Fix X₂ hX₂).1
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₂ hg₂ A₂ 1
        Matrix.isHermitian_one hAnti2 h1Fix X₂ hX₂).2
  have hM₂Bs : M₂ ⊗ₖ B_star ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₂ hg₂ A₂ B_star
        hBsH hAnti2 hBsFix X₂ hX₂).1
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₂ hg₂ A₂ B_star
        hBsH hAnti2 hBsFix X₂ hX₂).2
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 M₁) (eqCoord1 M₂) (eqCoord1 (1 : QMat)) (eqCoord1 B_star)
    hInd (linindep_one_fixedAxis_of_off_ne_zero U_B hOffB)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₁ 1 hM₁H Matrix.isHermitian_one hM₁1)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₁ B_star hM₁H hBsH hM₁Bs)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₂ 1 hM₂H Matrix.isHermitian_one hM₂1)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₂ B_star hM₂H hBsH hM₂Bs)

/-- Exact Bob mirror of `false_of_alice_tpi_anticomm_rank2`. -/
theorem false_of_bob_tpi_anticomm_rank2
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hOffA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 1 ≠ 0)
    (h₁ h₂ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (B₁ B₂ : QMat)
    (hAnti1 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₁ * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B₁)
    (hAnti2 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₂ * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B₂)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hInd :
      let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
      let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
                else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
      ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA := relClock_unitary_c3a (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  let A_star := relClockFixedAxis U_A
  have hAsH : A_star.IsHermitian := relClockFixedAxis_isHermitian U_A
  have hAsFix : U_Aᴴ * A_star * U_A = A_star := relClockFixedAxis_comm U_A hUA.1 hDetA
  have h1Fix : U_Aᴴ * (1 : QMat) * U_A = 1 := by rw [Matrix.mul_one, hUA.1]
  let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
            else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
  let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
            else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₂H : M₂.IsHermitian := by cases useIm₂ <;> simp [M₂, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁1 : (1 : QMat) ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ 1 B₁
        Matrix.isHermitian_one h1Fix hAnti1 X₁ hX₁).1
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ 1 B₁
        Matrix.isHermitian_one h1Fix hAnti1 X₁ hX₁).2
  have hM₁As : A_star ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ A_star B₁
        hAsH hAsFix hAnti1 X₁ hX₁).1
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ A_star B₁
        hAsH hAsFix hAnti1 X₁ hX₁).2
  have hM₂1 : (1 : QMat) ⊗ₖ M₂ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₂ hh₂ 1 B₂
        Matrix.isHermitian_one h1Fix hAnti2 X₂ hX₂).1
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₂ hh₂ 1 B₂
        Matrix.isHermitian_one h1Fix hAnti2 X₂ hX₂).2
  have hM₂As : A_star ⊗ₖ M₂ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₂ hh₂ A_star B₂
        hAsH hAsFix hAnti2 X₂ hX₂).1
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₂ hh₂ A_star B₂
        hAsH hAsFix hAnti2 X₂ hX₂).2
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 (1 : QMat)) (eqCoord1 A_star) (eqCoord1 M₁) (eqCoord1 M₂)
    (linindep_one_fixedAxis_of_off_ne_zero U_A hOffA) hInd
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR 1 M₁ Matrix.isHermitian_one hM₁H hM₁1)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR 1 M₂ Matrix.isHermitian_one hM₂H hM₂1)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_star M₁ hAsH hM₁H hM₁As)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_star M₂ hAsH hM₂H hM₂As)

/-- **`(tpi, tpi)` FIXED-AXIS RANK-2 KILL (ALICE):**
On `RelClockTiltedPi U_B`, ANY two fixed-axis (`U_Aᴴ * A_r * U_A = A_r`) Alice order contractions
with linearly independent `eqCoord1` vectors yield `False` against `{U_Bᴴ Z U_B, B_⊥}`! -/
theorem false_of_alice_tpi_fixed_rank2
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hTpiB : RelClockTiltedPi ((ctx.LB 0)ᴴ * ctx.LB 1))
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (A₁ A₂ : QMat)
    (hFix1 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₁ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₁)
    (hFix2 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₂ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₂)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hInd :
      let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
      let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
                else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
      ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0) : False := by
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary_c3a (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  let B_z := U_Bᴴ * pauliZ * U_B
  let B_perp := tiltedPiPerpAxis U_B
  have hBpH : B_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_B
  have hBpAnti : U_Bᴴ * B_perp * U_B = -B_perp := tiltedPiPerpAxis_anti U_B hUB.1 hDetB hTpiB.1
  let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
            else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
  let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
            else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₂H : M₂.IsHermitian := by cases useIm₂ <;> simp [M₂, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁Bz : InOrbitPlusPerp ctx (equatorialProj1 M₁ ⊗ₖ equatorialProj1 B_z) := by
    have h0 := alice_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx g₁ hg₁ A₁ X₁ hX₁
    cases useIm₁
    · exact h0.1
    · exact h0.2
  have hM₂Bz : InOrbitPlusPerp ctx (equatorialProj1 M₂ ⊗ₖ equatorialProj1 B_z) := by
    have h0 := alice_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx g₂ hg₂ A₂ X₂ hX₂
    cases useIm₂
    · exact h0.1
    · exact h0.2
  have hM₁Bp : M₁ ⊗ₖ B_perp ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₁ hg₁ A₁ B_perp
        hBpH hFix1 hBpAnti X₁ hX₁).1
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₁ hg₁ A₁ B_perp
        hBpH hFix1 hBpAnti X₁ hX₁).2
  have hM₂Bp : M₂ ⊗ₖ B_perp ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₂ hg₂ A₂ B_perp
        hBpH hFix2 hBpAnti X₂ hX₂).1
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₂ hg₂ A₂ B_perp
        hBpH hFix2 hBpAnti X₂ hX₂).2
  have hDet2 : eqCoord1 B_z 1 * eqCoord1 B_perp 2 - eqCoord1 B_z 2 * eqCoord1 B_perp 1 ≠ 0 := by
    rw [det2D_conjZ_tiltedPiPerp U_B hUB.1 hDetB hTpiB.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hTpiB.2.1) (Complex.normSq_pos.mpr hTpiB.2.2).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 M₁) (eqCoord1 M₂) (eqCoord1 B_z) (eqCoord1 B_perp)
    hInd (linindep_of_det2D_ne_zero _ _ hDet2)
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR M₁ B_z hM₁Bz)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₁ B_perp hM₁H hBpH hM₁Bp)
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR M₂ B_z hM₂Bz)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₂ B_perp hM₂H hBpH hM₂Bp)

/-- Exact Bob mirror of `false_of_alice_tpi_fixed_rank2`. -/
theorem false_of_bob_tpi_fixed_rank2
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hTpiA : RelClockTiltedPi ((ctx.LA 0)ᴴ * ctx.LA 1))
    (h₁ h₂ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (B₁ B₂ : QMat)
    (hFix1 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₁ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₁)
    (hFix2 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₂ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₂)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hInd :
      let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
      let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
                else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
      ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA := relClock_unitary_c3a (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  let A_z := U_Aᴴ * pauliZ * U_A
  let A_perp := tiltedPiPerpAxis U_A
  have hApH : A_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_A
  have hApAnti : U_Aᴴ * A_perp * U_A = -A_perp := tiltedPiPerpAxis_anti U_A hUA.1 hDetA hTpiA.1
  let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
            else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
  let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
            else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₂H : M₂.IsHermitian := by cases useIm₂ <;> simp [M₂, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁Az : InOrbitPlusPerp ctx (equatorialProj1 A_z ⊗ₖ equatorialProj1 M₁) := by
    have h0 := bob_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx h₁ hh₁ B₁ X₁ hX₁
    cases useIm₁
    · exact h0.1
    · exact h0.2
  have hM₂Az : InOrbitPlusPerp ctx (equatorialProj1 A_z ⊗ₖ equatorialProj1 M₂) := by
    have h0 := bob_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx h₂ hh₂ B₂ X₂ hX₂
    cases useIm₂
    · exact h0.1
    · exact h0.2
  have hM₁Ap : A_perp ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₁ hh₁ A_perp B₁
        hApH hApAnti hFix1 X₁ hX₁).1
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₁ hh₁ A_perp B₁
        hApH hApAnti hFix1 X₁ hX₁).2
  have hM₂Ap : A_perp ⊗ₖ M₂ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₂ hh₂ A_perp B₂
        hApH hApAnti hFix2 X₂ hX₂).1
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₂ hh₂ A_perp B₂
        hApH hApAnti hFix2 X₂ hX₂).2
  have hDet2 : eqCoord1 A_z 1 * eqCoord1 A_perp 2 - eqCoord1 A_z 2 * eqCoord1 A_perp 1 ≠ 0 := by
    rw [det2D_conjZ_tiltedPiPerp U_A hUA.1 hDetA hTpiA.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hTpiA.2.1) (Complex.normSq_pos.mpr hTpiA.2.2).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 A_z) (eqCoord1 A_perp) (eqCoord1 M₁) (eqCoord1 M₂)
    (linindep_of_det2D_ne_zero _ _ hDet2) hInd
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR A_z M₁ hM₁Az)
    (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR A_z M₂ hM₂Az)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_perp M₁ hApH hM₁H hM₁Ap)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_perp M₂ hApH hM₂H hM₂Ap)

private lemma det_eq_zero_of_three_linindep_c3a (M : Matrix (Fin 3) (Fin 3) ℝ)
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
  have hy0 : y 0 = 0 := by simpa [y, dotProduct, Fin.sum_univ_three] using h1'
  have hyv : y 1 * v 1 + y 2 * v 2 = 0 := by simpa [y, dotProduct, Fin.sum_univ_three, hv0, hy0] using hv'
  have hyw : y 1 * w 1 + y 2 * w 2 = 0 := by simpa [y, dotProduct, Fin.sum_univ_three, hw0, hy0] using hw'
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

/-- **`(tpi, tpi)` FIXED + ANTI-COMMUTING COLLINEAR 3-BASIS KILL (ALICE):**
On `RelClockTiltedPi U_B`, if a fixed-axis contraction `M₀` and an anti-commuting contraction `M₁`
are nonzero and collinear (`eqCoord1 M₀ = c • eqCoord1 M₁`, `c ≠ 0`), then `eqCoord1 M₁`
annihilates all 3 basis vectors `{1, U_Bᴴ Z U_B, B_⊥}` (`det ≠ 0`), yielding `False`! -/
theorem false_of_alice_tpi_fixed_anticomm_collinear
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hTpiB : RelClockTiltedPi ((ctx.LB 0)ᴴ * ctx.LB 1))
    (g₀ g₁ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₁ : localLiftA g₁ ∈ ctx.G)
    (A₀ A₁ : QMat)
    (hFix0 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₀)
    (hAnti1 : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₁ * ((ctx.LA 0)ᴴ * ctx.LA 1) = -A₁)
    (X₀ X₁ : CMatrix (Bus B) (Bus B))
    (hX₀ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀)
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (useIm₀ useIm₁ : Bool) (c : ℝ) (hc : c ≠ 0)
    (hNe :
      let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
      eqCoord1 M₁ ≠ 0)
    (hCol :
      let M₀ := if useIm₀ then imHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
                else reHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
      let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
      eqCoord1 M₀ = c • eqCoord1 M₁) : False := by
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary_c3a (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hDetB := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  let B_z := U_Bᴴ * pauliZ * U_B
  let B_perp := tiltedPiPerpAxis U_B
  have hBpH : B_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_B
  have hBpAnti : U_Bᴴ * B_perp * U_B = -B_perp := tiltedPiPerpAxis_anti U_B hUB.1 hDetB hTpiB.1
  have h1Fix : U_Bᴴ * (1 : QMat) * U_B = 1 := by rw [Matrix.mul_one, hUB.1]
  let M₀ := if useIm₀ then imHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
            else reHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
  let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
            else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
  have hM₀H : M₀.IsHermitian := by cases useIm₀ <;> simp [M₀, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁1 : M₁ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ 1
        Matrix.isHermitian_one hAnti1 h1Fix X₁ hX₁).1
    · exact (alice_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx g₁ hg₁ A₁ 1
        Matrix.isHermitian_one hAnti1 h1Fix X₁ hX₁).2
  have hM₀Bz : InOrbitPlusPerp ctx (equatorialProj1 M₀ ⊗ₖ equatorialProj1 B_z) := by
    have h0 := alice_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx g₀ hg₀ A₀ X₀ hX₀
    cases useIm₀
    · exact h0.1
    · exact h0.2
  have hM₀Bp : M₀ ⊗ₖ B_perp ∈ orbitEffectSpan ctx := by
    cases useIm₀
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₀ hg₀ A₀ B_perp
        hBpH hFix0 hBpAnti X₀ hX₀).1
    · exact (alice_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx g₀ hg₀ A₀ B_perp
        hBpH hFix0 hBpAnti X₀ hX₀).2
  have hDet2 : eqCoord1 B_z 1 * eqCoord1 B_perp 2 - eqCoord1 B_z 2 * eqCoord1 B_perp 1 ≠ 0 := by
    rw [det2D_conjZ_tiltedPiPerp U_B hUB.1 hDetB hTpiB.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hTpiB.2.1) (Complex.normSq_pos.mpr hTpiB.2.2).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  have hd0Bz := equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR M₀ B_z hM₀Bz
  have hd0Bp := equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₀ B_perp hM₀H hBpH hM₀Bp
  have hd1Bz : dotProduct (eqCoord1 M₁) (equatorialCoeff R *ᵥ eqCoord1 B_z) = 0 := by
    rw [hCol, smul_dotProduct, smul_eq_mul] at hd0Bz
    exact (mul_eq_zero.mp hd0Bz).resolve_left hc
  have hd1Bp : dotProduct (eqCoord1 M₁) (equatorialCoeff R *ᵥ eqCoord1 B_perp) = 0 := by
    rw [hCol, smul_dotProduct, smul_eq_mul] at hd0Bp
    exact (mul_eq_zero.mp hd0Bp).resolve_left hc
  exact det_eq_zero_of_three_linindep_c3a (equatorialCoeff R)
    (eqCoord1 M₁) (eqCoord1 B_z) (eqCoord1 B_perp)
    hNe (eqCoord1_conjZ_zero_c3a U_B hUB.2) (eqCoord1_tiltedPiPerp_zero_c3a U_B) hDet2
    (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR M₁ 1 hM₁H Matrix.isHermitian_one hM₁1)
    hd1Bz hd1Bp

/-- Exact Bob mirror of `false_of_alice_tpi_fixed_anticomm_collinear`. -/
theorem false_of_bob_tpi_fixed_anticomm_collinear
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hTpiA : RelClockTiltedPi ((ctx.LA 0)ᴴ * ctx.LA 1))
    (h₀ h₁ : SiteGate B) (hh₀ : localLiftB h₀ ∈ ctx.G) (hh₁ : localLiftB h₁ ∈ ctx.G)
    (B₀ B₁ : QMat)
    (hFix0 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₀)
    (hAnti1 : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₁ * ((ctx.LB 0)ᴴ * ctx.LB 1) = -B₁)
    (X₀ X₁ : CMatrix (Bus B) (Bus B))
    (hX₀ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀)
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (useIm₀ useIm₁ : Bool) (c : ℝ) (hc : c ≠ 0)
    (hNe :
      let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
      eqCoord1 M₁ ≠ 0)
    (hCol :
      let M₀ := if useIm₀ then imHerm (bobOrderObsContract h₀ X₀ B₀ 1)
                else reHerm (bobOrderObsContract h₀ X₀ B₀ 1)
      let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
      eqCoord1 M₀ = c • eqCoord1 M₁) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA := relClock_unitary_c3a (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hDetA := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  let A_z := U_Aᴴ * pauliZ * U_A
  let A_perp := tiltedPiPerpAxis U_A
  have hApH : A_perp.IsHermitian := tiltedPiPerpAxis_isHermitian U_A
  have hApAnti : U_Aᴴ * A_perp * U_A = -A_perp := tiltedPiPerpAxis_anti U_A hUA.1 hDetA hTpiA.1
  have h1Fix : U_Aᴴ * (1 : QMat) * U_A = 1 := by rw [Matrix.mul_one, hUA.1]
  let M₀ := if useIm₀ then imHerm (bobOrderObsContract h₀ X₀ B₀ 1)
            else reHerm (bobOrderObsContract h₀ X₀ B₀ 1)
  let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
            else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
  have hM₀H : M₀.IsHermitian := by cases useIm₀ <;> simp [M₀, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁H : M₁.IsHermitian := by cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₁1 : (1 : QMat) ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ 1 B₁
        Matrix.isHermitian_one h1Fix hAnti1 X₁ hX₁).1
    · exact (bob_dg_anticomm_tensor_fixed_mem_orbitEffectSpan ctx h₁ hh₁ 1 B₁
        Matrix.isHermitian_one h1Fix hAnti1 X₁ hX₁).2
  have hM₀Az : InOrbitPlusPerp ctx (equatorialProj1 A_z ⊗ₖ equatorialProj1 M₀) := by
    have h0 := bob_dg_pauliZ_proj_mem_inOrbitPlusPerp ctx h₀ hh₀ B₀ X₀ hX₀
    cases useIm₀
    · exact h0.1
    · exact h0.2
  have hM₀Ap : A_perp ⊗ₖ M₀ ∈ orbitEffectSpan ctx := by
    cases useIm₀
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₀ hh₀ A_perp B₀
        hApH hApAnti hFix0 X₀ hX₀).1
    · exact (bob_dg_fixed_tensor_anticomm_mem_orbitEffectSpan ctx h₀ hh₀ A_perp B₀
        hApH hApAnti hFix0 X₀ hX₀).2
  have hDet2 : eqCoord1 A_z 1 * eqCoord1 A_perp 2 - eqCoord1 A_z 2 * eqCoord1 A_perp 1 ≠ 0 := by
    rw [det2D_conjZ_tiltedPiPerp U_A hUA.1 hDetA hTpiA.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hTpiA.2.1) (Complex.normSq_pos.mpr hTpiA.2.2).ne'
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  have hSwap (u v : Fin 3 → ℝ) (hz : dotProduct u (equatorialCoeff R *ᵥ v) = 0) :
      dotProduct v ((equatorialCoeff R).transpose *ᵥ u) = 0 := by
    have hEq : dotProduct v ((equatorialCoeff R).transpose *ᵥ u) =
        dotProduct u (equatorialCoeff R *ᵥ v) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hEq, hz]
  have hd0Az := hSwap _ _ (equatorialCoeff_dot_eq_zero_of_inOrbitPlusPerp_proj ctx hR A_z M₀ hM₀Az)
  have hd0Ap := hSwap _ _ (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR A_perp M₀ hApH hM₀H hM₀Ap)
  have hd1Az : dotProduct (eqCoord1 M₁) ((equatorialCoeff R).transpose *ᵥ eqCoord1 A_z) = 0 := by
    rw [hCol, smul_dotProduct, smul_eq_mul] at hd0Az
    exact (mul_eq_zero.mp hd0Az).resolve_left hc
  have hd1Ap : dotProduct (eqCoord1 M₁) ((equatorialCoeff R).transpose *ᵥ eqCoord1 A_perp) = 0 := by
    rw [hCol, smul_dotProduct, smul_eq_mul] at hd0Ap
    exact (mul_eq_zero.mp hd0Ap).resolve_left hc
  have hT := det_eq_zero_of_three_linindep_c3a (equatorialCoeff R).transpose
    (eqCoord1 M₁) (eqCoord1 A_z) (eqCoord1 A_perp)
    hNe (eqCoord1_conjZ_zero_c3a U_A hUA.2) (eqCoord1_tiltedPiPerp_zero_c3a U_A) hDet2
    (hSwap _ _ (equatorialCoeff_dot_eq_zero_of_tensor_mem_d ctx hR 1 M₁ Matrix.isHermitian_one hM₁H hM₁1))
    hd1Az hd1Ap
  rwa [Matrix.det_transpose] at hT

/-! ## Section 3: Constructive `hCompare` Transport, `2 ≤ rest`, O3-Trap Exclusion & Active-Group Dispatcher -/

/-- **CONSTRUCTIVE `hCompare` TRANSPORT INTO `ctx'`:**
Extracts the exact reached comparison `reachedOrderReflection ctx' * (ctx'.ω.matrix ⊗ₖ 1) = K' ⊗ₖ diag(f)`
together with `hf`, `hOpp`, `hEdges`, `hVar`, and unconditional `2 ≤ rest` directly on the
equatorial-frame context `ctx' = ctxConjLocalAB_r3 ctx UA UB hUA hUB`! -/
theorem transport_matching_sign_to_ctxConj
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hReidx : ctx.T = reindexedCircuit m e m.core.word)
    (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (hEqCtx' : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB)) :
    let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
    2 ≤ rest ∧
    ∃ (K' : PMat) (f : Bus (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0, b) = -f (1, b)) ∧
      (∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j) ∧
      (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
      reachedOrderReflection ctx' *
        (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K' ⊗ₖ Matrix.diagonal f := by
  intro ctx'
  have hProps := ctxConjLocalAB_r3_props ctx UA UB hUA hUB
  have hKernCtx : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (hEqCtx'.H * X) = 0 :=
    fun X => (hProps.1 X).symm.trans (hEqCtx'.kernel X)
  have hH_mem_ctx : hEqCtx'.H ∈ actualShadowSubspace ctx := by
    obtain ⟨k, i, j, hij, hk⟩ := r3_terminal_has_nondiagonal_population ctx hEqCtx'.H
      hEqCtx'.diagonal_zero hEqCtx'.nonzero hKernCtx
    obtain ⟨d, t, ht⟩ := compressedEffect_in_L_real ctx hEqCtx'.H hEqCtx'.hermitian
      hEqCtx'.diagonal_zero hEqCtx'.nonzero hKernCtx ctx.T ctx.hT_mem k
    have ht0 : t ≠ 0 := by
      intro hz; apply hk; rw [ht, hz]; simp [Matrix.diagonal_apply_ne _ hij]
    have hd : Matrix.diagonal (fun r => (d r : ℂ)) ∈ actualShadowSubspace ctx := by
      apply diagRealSubspace_le_actualShadow ctx
      let D := diagRealSubspace (Bus (Fin rest))
      have hsum : (∑ r : Bus (Fin rest), d r • Matrix.single r r (1 : ℂ)) ∈ D :=
        D.sum_mem fun r _ => D.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
      convert hsum using 1
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
      by_cases he : r = s
      · subst s
        rw [Finset.sum_eq_single r]
        · simp [Complex.real_smul]
        · intro x _ hx; simp [hx]
        · simp
      · rw [Matrix.diagonal_apply_ne _ he]; symm
        exact Finset.sum_eq_zero fun x _ => by
          rw [if_neg (fun hx => he (hx.1.symm.trans hx.2)), smul_zero]
    have he : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
      Submodule.subset_span (Or.inl ⟨k, rfl⟩)
    rw [ht] at he
    have hs := (actualShadowSubspace ctx).sub_mem he hd
    rw [add_sub_cancel_left] at hs
    have hReal : t • hEqCtx'.H = (t : ℂ) • hEqCtx'.H := by ext a b; simp [Complex.real_smul]
    rw [← hReal] at hs
    have hInv := (actualShadowSubspace ctx).smul_mem t⁻¹ hs
    simpa [smul_smul, inv_mul_cancel₀ ht0] using hInv
  obtain ⟨f, F, rfl, hf, hOpp, _, _, _, _, hEdgesF, K, hWeighted, _⟩ :=
    ctx_reached_comparison_sign_commutes_H kappa m hBase hShadow hBg e hOrder ctx hω hReidx
      hEqCtx'.H hH_mem_ctx
  have hEdges : ∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j := fun i j hij => by
    simpa [Matrix.diagonal_apply_eq] using hEdgesF i j hij
  have hCompareCtx :
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K ⊗ₖ Matrix.diagonal f := by
    calc reachedOrderReflection ctx *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))
        = ctx.Tᴴ * (outputOrderSign Prod.fst * ctx.T *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))) := by
            simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (ctx.T * (K ⊗ₖ Matrix.diagonal f)) := by rw [hWeighted]
      _ = (ctx.Tᴴ * ctx.T) * (K ⊗ₖ Matrix.diagonal f) := by simp only [Matrix.mul_assoc]
      _ = K ⊗ₖ Matrix.diagonal f := by rw [(ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  have hCompare' := reachedOrderReflection_conjLocalAB ctx UA UB hUA hUB K f hCompareCtx
  have hCardGe2 : 2 ≤ rest := by
    have hGe := card_B_ge_two_of_eqEq_sign ctx' hEqCtx' f hf hOpp hEdges
    simpa using hGe
  have hVar : ∃ b d : Fin rest, f (0, b) ≠ f (0, d) := by
    by_contra! hConst
    apply strict_not_diagonal ctx' hEqCtx'
    apply HeadlineShadowGQuantumB2NativeR2NoCrossSector.ctx_isDiagonalB1_of_comparison_sign_support
      ctx' ((UA ⊗ₖ UB) * K * (UA ⊗ₖ UB)ᴴ) f hf hOpp hCompare'
    intro p q i j hNe
    exact (hNe (hConst i.2 j.2)).elim
  exact ⟨hCardGe2, (UA ⊗ₖ UB) * K * (UA ⊗ₖ UB)ᴴ, f, hf, hOpp, hEdges, hVar, hCompare'⟩

/-- **EXTENDED DISCHARGED ACTIVE-GROUP INVARIANTS ON `EQEQ_C3_BOTH_NON_Z_REL`:**
Automatically discharges the entire inactive-group branch before calling `hActiveExit`, so the
remaining active-group callback receives:
1. All `Cell3DischargedInvariants` (9-pair regimes, `ω` non-commutation, order-splitting letter,
   universal `orderSliceRight` commutant invariance),
2. Unconditional `2 ≤ rest` and constructively transported `hCompare'` (`K', f, hf, hOpp, hEdges, hVar`),
3. Unconditional at-most-one-order Z-normalizer bounds on BOTH Alice and Bob, AND
4. An explicit active-group site witness (`∃ gA ∈ G_A, ¬ HasDiagonalMediatorOrbit gA` or Bob mirror)! -/
structure Cell3ActiveDischargedInvariants {rest : ℕ} [Nonempty (Fin rest)]
    (ctx' : QuantumContext (Fin rest)) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter (Fin rest))) : Prop where
  base : Cell3DischargedInvariants ctx' h wordLetters'
  cardGeTwo : 2 ≤ rest
  hasCompare :
    ∃ (K' : PMat) (f : Bus (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0, b) = -f (1, b)) ∧
      (∀ i j, h.H i j ≠ 0 → f i = f j) ∧
      (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
      reachedOrderReflection ctx' *
        (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K' ⊗ₖ Matrix.diagonal f
  notBothZNormA :
    ¬ ((∃ s₀ : ℂ, (ctx'.LA 0)ᴴ * pauliZ * ctx'.LA 0 = s₀ • pauliZ) ∧
       (∃ s₁ : ℂ, (ctx'.LA 1)ᴴ * pauliZ * ctx'.LA 1 = s₁ • pauliZ))
  notBothZNormB :
    ¬ ((∃ s₀ : ℂ, (ctx'.LB 0)ᴴ * pauliZ * ctx'.LB 0 = s₀ • pauliZ) ∧
       (∃ s₁ : ℂ, (ctx'.LB 1)ᴴ * pauliZ * ctx'.LB 1 = s₁ • pauliZ))
  hasActiveSite :
    (∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
    (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB)

/-- **EXTENDED ACTIVE-GROUP EXIT DISJUNCTION (`Cell3ActiveExitWitness`):**
Strictly extends Wave B's `Cell3ExitWitness` with:
- Section 1 simultaneous order-0/order-1 off-phase kills & cross-order/same-order mutual exclusions,
- Section 2 `(tpi, tpi)` anti-commuting rank-2, fixed-axis rank-2, and fixed+anti-commuting
  collinear 3-basis kills (closing Wave B's `Δ₂ = 0` blind spot!), AND
- Direct `O3`-trap exclusion via `terminal_matching_two_label_exclusion` using transported `hCompare'`! -/
inductive Cell3ActiveExitWitness {rest : ℕ} [Nonempty (Fin rest)]
    (ctx' : QuantumContext (Fin rest)) (h : EquatorialMatchingContext ctx')
    (wordLetters' temporalLetters' : List (LocalLetter (Fin rest))) : Prop
  | ofBase (hBase : Cell3ExitWitness ctx' h wordLetters' temporalLetters')
  | ofAliceBothOrdersOffPhase
      (g₀ g₁ : SiteGate (Fin rest)) (hg₀ : localLiftA g₀ ∈ ctx'.G) (hg₁ : localLiftA g₁ ∈ ctx'.G)
      (i₀ j₀ i₁ j₁ : Bus (Fin rest)) (hij₀ : i₀ ≠ j₀) (hij₁ : i₁ ≠ j₁)
      (hOrd0 : i₀.1 = 0 ∧ j₀.1 = 0) (hOrd1 : i₁.1 = 1 ∧ j₁.1 = 1)
      (hOff0 : h.H i₀ j₀ = 0) (hOff1 : h.H i₁ j₁ = 0)
      (O₀ O₁ : QMat)
      (hBlk0 : siteHeisenbergBlock g₀ i₀ j₀ O₀ ≠ 0)
      (hBlk1 : siteHeisenbergBlock g₁ i₁ j₁ O₁ ≠ 0)
  | ofBobBothOrdersOffPhase
      (h₀ h₁ : SiteGate (Fin rest)) (hh₀ : localLiftB h₀ ∈ ctx'.G) (hh₁ : localLiftB h₁ ∈ ctx'.G)
      (i₀ j₀ i₁ j₁ : Bus (Fin rest)) (hij₀ : i₀ ≠ j₀) (hij₁ : i₁ ≠ j₁)
      (hOrd0 : i₀.1 = 0 ∧ j₀.1 = 0) (hOrd1 : i₁.1 = 1 ∧ j₁.1 = 1)
      (hOff0 : h.H i₀ j₀ = 0) (hOff1 : h.H i₁ j₁ = 0)
      (O₀ O₁ : QMat)
      (hBlk0 : siteHeisenbergBlock h₀ i₀ j₀ O₀ ≠ 0)
      (hBlk1 : siteHeisenbergBlock h₁ i₁ j₁ O₁ ≠ 0)
  | ofAliceCrossAndSameOffPhase
      (g₁ g₂ : SiteGate (Fin rest)) (hg₁ : localLiftA g₁ ∈ ctx'.G) (hg₂ : localLiftA g₂ ∈ ctx'.G)
      (i₁ j₁ i₂ j₂ : Bus (Fin rest)) (hCross : i₁.1 ≠ j₁.1) (hij₂ : i₂ ≠ j₂) (hSame : i₂.1 = j₂.1)
      (hOff1 : h.H i₁ j₁ = 0) (hOff2 : h.H i₂ j₂ = 0)
      (O₁ O₂ : QMat)
      (hBlk1 : siteHeisenbergBlock g₁ i₁ j₁ O₁ ≠ 0)
      (hBlk2 : siteHeisenbergBlock g₂ i₂ j₂ O₂ ≠ 0)
  | ofBobCrossAndSameOffPhase
      (h₁ h₂ : SiteGate (Fin rest)) (hh₁ : localLiftB h₁ ∈ ctx'.G) (hh₂ : localLiftB h₂ ∈ ctx'.G)
      (i₁ j₁ i₂ j₂ : Bus (Fin rest)) (hCross : i₁.1 ≠ j₁.1) (hij₂ : i₂ ≠ j₂) (hSame : i₂.1 = j₂.1)
      (hOff1 : h.H i₁ j₁ = 0) (hOff2 : h.H i₂ j₂ = 0)
      (O₁ O₂ : QMat)
      (hBlk1 : siteHeisenbergBlock h₁ i₁ j₁ O₁ ≠ 0)
      (hBlk2 : siteHeisenbergBlock h₂ i₂ j₂ O₂ ≠ 0)
  | ofAliceTpiAnticommRank2
      (hOffB : ((ctx'.LB 0)ᴴ * ctx'.LB 1) 0 1 ≠ 0)
      (g₁ g₂ : SiteGate (Fin rest)) (hg₁ : localLiftA g₁ ∈ ctx'.G) (hg₂ : localLiftA g₂ ∈ ctx'.G)
      (A₁ A₂ : QMat)
      (hAnti1 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₁ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = -A₁)
      (hAnti2 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₂ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = -A₂)
      (X₁ X₂ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (hX₂ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hInd :
        let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                  else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
        let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
                  else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
        ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0)
  | ofBobTpiAnticommRank2
      (hOffA : ((ctx'.LA 0)ᴴ * ctx'.LA 1) 0 1 ≠ 0)
      (h₁ h₂ : SiteGate (Fin rest)) (hh₁ : localLiftB h₁ ∈ ctx'.G) (hh₂ : localLiftB h₂ ∈ ctx'.G)
      (B₁ B₂ : QMat)
      (hAnti1 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₁ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = -B₁)
      (hAnti2 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₂ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = -B₂)
      (X₁ X₂ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (hX₂ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hInd :
        let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                  else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
        let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
                  else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
        ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0)
  | ofAliceTpiFixedRank2
      (hTpiB : RelClockTiltedPi ((ctx'.LB 0)ᴴ * ctx'.LB 1))
      (g₁ g₂ : SiteGate (Fin rest)) (hg₁ : localLiftA g₁ ∈ ctx'.G) (hg₂ : localLiftA g₂ ∈ ctx'.G)
      (A₁ A₂ : QMat)
      (hFix1 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₁ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = A₁)
      (hFix2 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₂ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = A₂)
      (X₁ X₂ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (hX₂ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hInd :
        let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                  else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
        let M₂ := if useIm₂ then imHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
                  else reHerm (aliceOrderObsContract g₂ X₂ A₂ 1)
        ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0)
  | ofBobTpiFixedRank2
      (hTpiA : RelClockTiltedPi ((ctx'.LA 0)ᴴ * ctx'.LA 1))
      (h₁ h₂ : SiteGate (Fin rest)) (hh₁ : localLiftB h₁ ∈ ctx'.G) (hh₂ : localLiftB h₂ ∈ ctx'.G)
      (B₁ B₂ : QMat)
      (hFix1 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₁ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = B₁)
      (hFix2 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₂ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = B₂)
      (X₁ X₂ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (hX₂ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hInd :
        let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                  else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
        let M₂ := if useIm₂ then imHerm (bobOrderObsContract h₂ X₂ B₂ 1)
                  else reHerm (bobOrderObsContract h₂ X₂ B₂ 1)
        ∀ a b : ℝ, a • eqCoord1 M₁ + b • eqCoord1 M₂ = 0 → a = 0 ∧ b = 0)
  | ofAliceTpiFixedAnticommCollinear
      (hTpiB : RelClockTiltedPi ((ctx'.LB 0)ᴴ * ctx'.LB 1))
      (g₀ g₁ : SiteGate (Fin rest)) (hg₀ : localLiftA g₀ ∈ ctx'.G) (hg₁ : localLiftA g₁ ∈ ctx'.G)
      (A₀ A₁ : QMat)
      (hFix0 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₀ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = A₀)
      (hAnti1 : ((ctx'.LA 0)ᴴ * ctx'.LA 1)ᴴ * A₁ * ((ctx'.LA 0)ᴴ * ctx'.LA 1) = -A₁)
      (X₀ X₁ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₀ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₀)
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (useIm₀ useIm₁ : Bool) (c : ℝ) (hc : c ≠ 0)
      (hNe :
        let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                  else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
        eqCoord1 M₁ ≠ 0)
      (hCol :
        let M₀ := if useIm₀ then imHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
                  else reHerm (aliceOrderObsContract g₀ X₀ A₀ 1)
        let M₁ := if useIm₁ then imHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
                  else reHerm (aliceOrderObsContract g₁ X₁ A₁ 1)
        eqCoord1 M₀ = c • eqCoord1 M₁)
  | ofBobTpiFixedAnticommCollinear
      (hTpiA : RelClockTiltedPi ((ctx'.LA 0)ᴴ * ctx'.LA 1))
      (h₀ h₁ : SiteGate (Fin rest)) (hh₀ : localLiftB h₀ ∈ ctx'.G) (hh₁ : localLiftB h₁ ∈ ctx'.G)
      (B₀ B₁ : QMat)
      (hFix0 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₀ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = B₀)
      (hAnti1 : ((ctx'.LB 0)ᴴ * ctx'.LB 1)ᴴ * B₁ * ((ctx'.LB 0)ᴴ * ctx'.LB 1) = -B₁)
      (X₀ X₁ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
      (hX₀ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₀)
      (hX₁ : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X₁)
      (useIm₀ useIm₁ : Bool) (c : ℝ) (hc : c ≠ 0)
      (hNe :
        let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                  else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
        eqCoord1 M₁ ≠ 0)
      (hCol :
        let M₀ := if useIm₀ then imHerm (bobOrderObsContract h₀ X₀ B₀ 1)
                  else reHerm (bobOrderObsContract h₀ X₀ B₀ 1)
        let M₁ := if useIm₁ then imHerm (bobOrderObsContract h₁ X₁ B₁ 1)
                  else reHerm (bobOrderObsContract h₁ X₁ B₁ 1)
        eqCoord1 M₀ = c • eqCoord1 M₁)
  | ofTwoLabelTrap
      (i j u v : Bus (Fin rest)) (hEdge : h.H j i ≠ 0) (huv : u ≠ v)
      (hOrder : i.1 = j.1 ∨ u.1 ≠ v.1)
      (hArrival : ∀ k, k ≠ u → k ≠ v → ∀ p q : Path,
        ctx'.T (p, k) (q, i) = 0 ∧ ctx'.T (p, k) (q, j) = 0)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell1Close
open HeadlineShadowGQuantumB2R3EqEqCell3Close
open HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

/-- **HONEST CELL-3 ACTIVE-GROUP DISPATCHER (`eq_eq_cell3_active_dispatch`):**
Wires directly into the exact `hC3` parameter shape of frozen `SixBirdsQGGR.Verdict.eq_eq_3cell_partition`:
1. **AUTOMATICALLY discharges 100% of the inactive-group branch** to PPT via `Cell3ExitWitness.ofInactiveSites`
   and `eq_eq_cell3_regime_dispatch`;
2. On the complementary strictly active-group branch, constructively supplies `Cell3ActiveDischargedInvariants`
   (including transported `hCompare'`, `2 ≤ rest`, at-most-one-order Z-normalizers, and an explicit active
   site witness) and discharges every arm of `Cell3ActiveExitWitness` (including `(tpi, tpi)` rank-2/3-basis
   kills and `O3`-trap `terminal_matching_two_label_exclusion`) to `¬ thresholdCompatible .pos ...`;
3. Transparently exposes ONLY the remaining `hCompare`-coupled active-group arbitrary-word obligation
   `hActiveExit` (proven necessary by exact `ℚ(i)` obstructions `O1`, `O2`, `O3`; zero hidden callbacks!). -/
theorem eq_eq_cell3_active_dispatch
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (rest : ℕ) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hEqCtx' : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hOrder : m.core.order = .shared rest e)
    (hω : ctx.ω = m.point.matter)
    (hT : localCircuit wordLetters = ctx.T)
    (hReidx : ctx.T = reindexedCircuit m e m.core.word)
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
    (hActiveExit :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
      let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
      Cell3ActiveDischargedInvariants ctx' hEqCtx' wordLetters' →
      Cell3ActiveExitWitness ctx' hEqCtx' wordLetters' temporalLetters') :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
  let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
  by_cases hInact :
      (∀ gA, localLiftA gA ∈ ctx'.G → HasDiagonalMediatorOrbit gA) ∧
      (∀ gB, localLiftB gB ∈ ctx'.G → HasDiagonalMediatorOrbit gB)
  · exact eq_eq_cell3_regime_dispatch m rest e ctx UA UB hUA hUB wordLetters temporalLetters
      hEqCtx' hT hW' hD' hT' hDword' hOut hPPTBack hC3
      (fun _ => Cell3ExitWitness.ofInactiveSites hInact.1 hInact.2)
  · have hActiveSite :
        (∃ gA, localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
        (∃ gB, localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB) := by
      by_contra hNone
      push_neg at hNone
      exact hInact hNone
    obtain ⟨hCardGe2, hComparePack⟩ :=
      transport_matching_sign_to_ctxConj kappa m hBase hShadow hBg e hOrder ctx hω hReidx
        UA UB hUA hUB hEqCtx'
    have hInv : Cell3ActiveDischargedInvariants ctx' hEqCtx' wordLetters' :=
      { base := build_cell3_discharged_invariants ctx' hEqCtx' wordLetters' hT' hC3
        cardGeTwo := hCardGe2
        hasCompare := hComparePack
        notBothZNormA := cell3_not_both_orders_z_normalizer_A ctx' hC3.1
        notBothZNormB := cell3_not_both_orders_z_normalizer_B ctx' hC3.2
        hasActiveSite := hActiveSite }
    rcases hActiveExit hInv with
      hBaseExit |
      ⟨g₀, g₁, hg₀, hg₁, i₀, j₀, i₁, j₁, hij₀, hij₁, hOrd0, hOrd1, hOff0, hOff1, O₀, O₁, hBlk0, hBlk1⟩ |
      ⟨h₀, h₁, hh₀, hh₁, i₀, j₀, i₁, j₁, hij₀, hij₁, hOrd0, hOrd1, hOff0, hOff1, O₀, O₁, hBlk0, hBlk1⟩ |
      ⟨g₁, g₂, hg₁, hg₂, i₁, j₁, i₂, j₂, hCross, hij₂, hSame, hOff1, hOff2, O₁, O₂, hBlk1, hBlk2⟩ |
      ⟨h₁, h₂, hh₁, hh₂, i₁, j₁, i₂, j₂, hCross, hij₂, hSame, hOff1, hOff2, O₁, O₂, hBlk1, hBlk2⟩ |
      ⟨hOffB, g₁, g₂, hg₁, hg₂, A₁, A₂, hAnti1, hAnti2, X₁, X₂, hX₁, hX₂, useIm₁, useIm₂, hInd⟩ |
      ⟨hOffA, h₁, h₂, hh₁, hh₂, B₁, B₂, hAnti1, hAnti2, X₁, X₂, hX₁, hX₂, useIm₁, useIm₂, hInd⟩ |
      ⟨hTpiB, g₁, g₂, hg₁, hg₂, A₁, A₂, hFix1, hFix2, X₁, X₂, hX₁, hX₂, useIm₁, useIm₂, hInd⟩ |
      ⟨hTpiA, h₁, h₂, hh₁, hh₂, B₁, B₂, hFix1, hFix2, X₁, X₂, hX₁, hX₂, useIm₁, useIm₂, hInd⟩ |
      ⟨hTpiB, g₀, g₁, hg₀, hg₁, A₀, A₁, hFix0, hAnti1, X₀, X₁, hX₀, hX₁, useIm₀, useIm₁, c, hc, hNe, hCol⟩ |
      ⟨hTpiA, h₀, h₁, hh₀, hh₁, B₀, B₁, hFix0, hAnti1, X₀, X₁, hX₀, hX₁, useIm₀, useIm₁, c, hc, hNe, hCol⟩ |
      ⟨i, j, u, v, hEdge, huv, hOrd, hArr⟩
    · exact eq_eq_cell3_regime_dispatch m rest e ctx UA UB hUA hUB wordLetters temporalLetters
        hEqCtx' hT hW' hD' hT' hDword' hOut hPPTBack hC3 (fun _ => hBaseExit)
    · exact False.elim (cell3_false_of_alice_both_orders_same_order_off_phase ctx' hEqCtx' hC3.1
        g₀ g₁ hg₀ hg₁ i₀ j₀ i₁ j₁ hij₀ hij₁ hOrd0 hOrd1 hOff0 hOff1 O₀ O₁ hBlk0 hBlk1)
    · exact False.elim (cell3_false_of_bob_both_orders_same_order_off_phase ctx' hEqCtx' hC3.2
        h₀ h₁ hh₀ hh₁ i₀ j₀ i₁ j₁ hij₀ hij₁ hOrd0 hOrd1 hOff0 hOff1 O₀ O₁ hBlk0 hBlk1)
    · exact False.elim (cell3_false_of_alice_cross_and_same_order_off_phase ctx' hEqCtx'
        g₁ g₂ hg₁ hg₂ i₁ j₁ i₂ j₂ hCross hij₂ hSame hOff1 hOff2 O₁ O₂ hBlk1 hBlk2)
    · exact False.elim (cell3_false_of_bob_cross_and_same_order_off_phase ctx' hEqCtx'
        h₁ h₂ hh₁ hh₂ i₁ j₁ i₂ j₂ hCross hij₂ hSame hOff1 hOff2 O₁ O₂ hBlk1 hBlk2)
    · exact False.elim (false_of_alice_tpi_anticomm_rank2 ctx' hEqCtx' hOffB
        g₁ g₂ hg₁ hg₂ A₁ A₂ hAnti1 hAnti2 X₁ X₂ hX₁ hX₂ useIm₁ useIm₂ hInd)
    · exact False.elim (false_of_bob_tpi_anticomm_rank2 ctx' hEqCtx' hOffA
        h₁ h₂ hh₁ hh₂ B₁ B₂ hAnti1 hAnti2 X₁ X₂ hX₁ hX₂ useIm₁ useIm₂ hInd)
    · exact False.elim (false_of_alice_tpi_fixed_rank2 ctx' hEqCtx' hTpiB
        g₁ g₂ hg₁ hg₂ A₁ A₂ hFix1 hFix2 X₁ X₂ hX₁ hX₂ useIm₁ useIm₂ hInd)
    · exact False.elim (false_of_bob_tpi_fixed_rank2 ctx' hEqCtx' hTpiA
        h₁ h₂ hh₁ hh₂ B₁ B₂ hFix1 hFix2 X₁ X₂ hX₁ hX₂ useIm₁ useIm₂ hInd)
    · exact False.elim (false_of_alice_tpi_fixed_anticomm_collinear ctx' hEqCtx' hTpiB
        g₀ g₁ hg₀ hg₁ A₀ A₁ hFix0 hAnti1 X₀ X₁ hX₀ hX₁ useIm₀ useIm₁ c hc hNe hCol)
    · exact False.elim (false_of_bob_tpi_fixed_anticomm_collinear ctx' hEqCtx' hTpiA
        h₀ h₁ hh₀ hh₁ B₀ B₁ hFix0 hAnti1 X₀ X₁ hX₀ hX₁ useIm₀ useIm₁ c hc hNe hCol)
    · obtain ⟨K', f, _, _, _, _, hCompare'⟩ := hComparePack
      exact False.elim (terminal_matching_two_label_exclusion ctx' hEqCtx' K' f hCompare'
        i j u v hEdge huv hOrd hArr)

end SixBirdsQGGR.Verdict
