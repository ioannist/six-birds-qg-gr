import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish

/-!
# `V2.V.ROWS.Q.3.EQ_TILTED` — `C2_REGIME2_V2` Structural Machinery, Full `ZeroOffPhaseOnOrder c0` Closure & Master Two-Callback Reduction

Strictly additive child module importing already-compiled, independently verified
`HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish` (ZERO edits to any frozen file).

## Main Results
1. **Unconditional `C2_REGIME2_V2` Structural Machinery (`Section 1`, ZERO `ZeroOffPhaseOnOrder c0`):**
   - `c2_cross_order_decoupling`: every cross-order edge `{u, v}` is either inactive in `g` or
     100% decoupled from `{u, v}ᶜ` in `mgMat g O` for all `O`.
   - `c2_hAllZ_ord_notP_zero` & `c2_hAllZ_ord_notP_vertex_bare`: under `hAllZ` (ZERO
     `ZeroOffPhaseOnOrder c0`!), every `g ∈ ctx.G` has zero off-diagonal blocks touching `ord c1`
     (`¬ ClockP c1`), and for `2 ≤ h.edgeCount` maps every `v ∈ ord c1` to a single bare vertex
     `siteSupport {π v}` (hence maps `ord c1` to a bare subset `siteSupport S`).
   - `c2_hAllZ_no_c0_edges_diag`: under `ZeroOffPhaseOnOrder c0`, `hAllZ`, and no `c0`-edges,
     every `g ∈ ctx.G` satisfies `HasDiagonalMediatorOrbit g`.
2. **Unconditional `ZeroOffPhaseOnOrder c0` Closure Without `c0`-Edges (`Section 2`):**
   - `SixBirdsQGGR.Verdict.eq_tilted_c2_no_c0_edges_zeroOnP`: closes 100% of `C2_REGIME2_V2`
     across ALL `1 ≤ h.edgeCount ≤ 16` whenever no matching edge lies inside `ord c0` (including
     `edgeCount = 1` cross-order via `c2_edge1_crossOrder_sym_of_zeroOnP` → native full-cone
     `IsPPT`), with ZERO `hBranch`, ZERO `hAllZ`, and ZERO `Active Bob` side premises.
3. **Full `ZeroOffPhaseOnOrder c0` Closure Across ALL `1 ≤ h.edgeCount ≤ 16` (`Section 3`):**
   - `c2_edge2_split_order_no_split`: eliminates splitting gates on 1 `c0`-edge + 1 `c1`-edge.
   - `c2_edge2_both_c0_false_of_branch`: closes `edgeCount = 2` with both edges in `ord c0`
     via bare-subset invariance on the edge-free order `ord c1`.
   - `c2_edge1_c0_false_of_branch`: closes `edgeCount = 1` in `ord c0`.
   - `SixBirdsQGGR.Verdict.eq_tilted_c2_of_zeroOnP_and_branch`: discharges 100% of
     `EqTiltedCell_C2_REGIME2_V2` under `ZeroOffPhaseOnOrder c0` and
     `(Active Bob ∨ hNonZ ∨ ∀ gA HasDiagonalMediatorOrbit)`.
4. **Master `C2_REGIME2_V2` Two-Callback Reduction (`Section 4`):**
   - `SixBirdsQGGR.Verdict.eq_tilted_c2_reduction`: reduces 100% of `EqTiltedCell_C2_REGIME2_V2`
     to two exact, disjoint residual callbacks:
     (i) `hC2_AllZ_InactB` (`ZeroOffPhaseOnOrder c0 ∧ Inactive Bob ∧ hAllZ ∧ ∃ c0-edge ∧ ∃ active gA`),
     (ii) `hC2_NonZeroOnP` (`∃ gA₀, ¬ ZeroOffPhaseOnOrder c0 gA₀`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Close

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock siteSupport kron_one_left_injective support_injective three_edges_have_two MovesMatchingComponents word_moves_whole_supports from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private siteA_monomial_of_two_edges from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private small_component_vertices swap_kernel liftA_mem_swap_iff monomial_columns_of_empty_split from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private unique_edge_data from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private onSite pairProj EdgeComponents tilted_same_site_moves_two_edges
  PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.edge
  PhasePair.distinct PhasePair.vertices phasePair_of_card_two PairRayTransport
  PairRayTransport.U0 PairRayTransport.U1 PairRayTransport.u0 PairRayTransport.u1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private kronecker_sub eq_tilted_subset_comm_gives_strictB2L_proj
  strictB2L_proj_t_zero_of_trace_lt_edgeCount diag_proj_eq_mediatorSupportProj
  eq_tilted_zeroOffPhase_edge2_bare_of_no_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private siteSupport_singleton_eq_implies_monomial_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open private mgMat Sg Δg c4_S_M01_M10_in_strictB2L inStrictB2L_off_comp_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4b_m2_mul_ker_rank1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open private pauliZ_sq pauliZ_trace pauliZ_conjTranspose qubit_eq_zero_or_one
  sliceB sliceB_add sliceB_sub sliceB_smul sliceB_conjTranspose sliceB_eq_zero_iff
  sliceB_one_herm sliceB_one_ne_scalar qmat_eq_zero_of_trace_conjTranspose_mul_self
  unitary_commute_of_conj_add_eq_two qmat_nonscalar_herm_involution
  sliceB_commute_rhoB_imp_diag unitary_commute_involution_conj_dich
  det_eq_of_unitary_sim det_unitary_mul_adj_eq_one sharedTemporalOp_conjTranspose_eq sharedTemporalOp_one_eq
  m1_DL_g_DR_sliceB_eq m1_split_branch_table
  M10_of_blocks m2_Y_basis_blocks_structure m2_kernel_dim_le_one
  m2_stage3_clock_contradiction m2_rank1_proj_ray m2_rank1_block_factor
  m2_hAnn_g_DR_Xanti from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Path × M) (Path × M)

private lemma q_eq (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma q_ne_of_eq_other {c0 c1 a : Qubit} (hc01 : c0 ≠ c1) (ha : a ≠ c0) : a = c1 := by
  rcases q_eq c0 with rfl | rfl <;> rcases q_eq c1 with rfl | rfl <;> rcases q_eq a with rfl | rfl <;>
    first | rfl | exact (hc01 rfl).elim | exact (ha rfl).elim

private lemma pauliZ_sq' : pauliZ * pauliZ = 1 := by
  ext a b
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]

private lemma pauliZ_herm' : (pauliZ : QMat)ᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-! ## Section 1: Unconditional `C2_REGIME2_V2` Structural Machinery (ZERO `ZeroOffPhaseOnOrder c0`) -/

section Section1UnconditionalC2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Extract the canonical ordered pair `(c0, c1)` with `c0 ≠ c1`, `ClockP c0`, `¬ ClockP c1`,
and `∀ w, LA 0ᴴ Z LA 1 ≠ w • Z` from `EqTiltedCell_C2_REGIME2_V2 ctx h`. -/
lemma c2_extract_orders
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hC2 : EqTiltedCell_C2_REGIME2_V2 ctx h) :
    ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
      (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
      (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
      (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
      (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) := by
  rcases hC2 with ⟨_, _, hReg⟩
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases hReg with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact Or.inl h0
    · exact Or.inr h1
  have hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hR10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw
    have hAdj := congrArg Matrix.conjTranspose hw
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauliZ_herm', Matrix.mul_assoc] at hAdj
    exact hR01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
  rcases hReg with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨0, 1, by decide, h0, fun w hw => h1 ⟨w, hw⟩, hR01, hR10⟩
  · exact ⟨1, 0, by decide, h1, fun w hw => h0 ⟨w, hw⟩, hR01, hR10⟩

/-- Unconditional cross-order non-edge vanishing in `C2_REGIME2_V2`. -/
private lemma c2_zeroCrossOff
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 : Qubit) (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hij : i.1 ≠ j.1) (hOff : h.H i j = 0) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases q_eq c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  exact eq_tilted_regime2_cross_non_edge_zero ctx h hP g hg O i j hij hOff

/-- Unconditional non-`Z`-order (`ord c1`) non-edge vanishing in `C2_REGIME2_V2`. -/
private lemma c2_zeroOffPhase_notP
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c1 : Qubit) (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hi : i.1 = c1) (hj : j.1 = c1) (hne : i ≠ j) (hOff : h.H i j = 0) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  refine eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hne hOff ?_
  rw [hi, hj]; exact hNotPc1

/-- Helper: any vertex `v` in a matching edge `{u, v}` (`h.H u v ≠ 0`) has no other neighbor `w ≠ u`. -/
private lemma c2_matching_unique_neighbor
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx) {u v w : Bus B}
    (huv : h.H u v ≠ 0) (hwu : w ≠ u) : h.H v w = 0 := by
  by_contra hvw
  have huv_ne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  have hvw_ne : v ≠ w := fun eq => hvw (eq ▸ h.diagonal_zero v)
  have hC := compOf_eq_iff h.H h.hermitian u v
  have hCu : u ∈ compSet h.H h.hermitian (compOf h.H h.hermitian v) := by
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv_ne, huv⟩)
  have hCv : v ∈ compSet h.H h.hermitian (compOf h.H h.hermitian v) := by
    simp [compSet]
  have hCw : w ∈ compSet h.H h.hermitian (compOf h.H h.hermitian v) := by
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((compOf_eq_iff h.H h.hermitian v w).mpr (Relation.ReflTransGen.single ⟨hvw_ne, hvw⟩)).symm
  have hSub : ({u, v, w} : Finset (Bus B)) ⊆ compSet h.H h.hermitian (compOf h.H h.hermitian v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hCard : ({u, v, w} : Finset (Bus B)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw_ne]
    simp [huv_ne, hwu.symm]
  have hLe := h.small (compOf h.H h.hermitian v)
  have hLe3 : 3 ≤ (compSet h.H h.hermitian (compOf h.H h.hermitian v)).card :=
    hCard ▸ Finset.card_le_card hSub
  omega

/-- **3-LINE UNCONDITIONAL CROSS-ORDER EDGE DECOUPLING LEMMA (ZERO `ZeroOffPhaseOnOrder c0`!):**
In `C2_REGIME2_V2`, for ANY cross-order edge `{u, v}` (`u.1 = c0`, `v.1 = c1`, `h.H u v ≠ 0`) and
ANY Alice gate `g ∈ ctx.G`, EITHER `{u, v}` is inactive in `g` (`∀ O, siteBlock (mgMat g O) u v = 0`),
OR `{u, v}` is 100% decoupled from `{u, v}ᶜ` in `mgMat g O` for ALL `O`! -/
theorem c2_cross_order_decoupling
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (hu0 : u.1 = c0) (hv1 : v.1 = c1) (huv : h.H u v ≠ 0) :
    (∀ O : QMat, siteBlock (mgMat g O) u v = 0) ∨
    (∀ (O : QMat) (w : Bus B), w ≠ u → w ≠ v →
      siteBlock (mgMat g O) w u = 0 ∧ siteBlock (mgMat g O) u w = 0 ∧
      siteBlock (mgMat g O) w v = 0 ∧ siteBlock (mgMat g O) v w = 0) := by
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have huv_ne : u ≠ v := fun eq => hc01 (hu0.symm.trans ((congrArg Prod.fst eq).trans hv1))
  have hvu : h.H v u ≠ 0 := by
    have hEq := congrFun (congrFun h.hermitian.eq v) u
    simp only [Matrix.conjTranspose_apply] at hEq
    rw [← hEq]; exact star_ne_zero.mpr huv
  by_cases hInact : ∀ O : QMat, siteBlock (mgMat g O) u v = 0
  · exact Or.inl hInact
  · right
    push_neg at hInact
    obtain ⟨O2, hO2ne⟩ := hInact
    -- Helper: for any `w ∉ {u, v}`, `h.H w v = 0` and `h.H w u = 0` and `siteBlock w v = 0`.
    have hNonEdgeV (w : Bus B) (hwu : w ≠ u) (hwv : w ≠ v) :
        h.H w v = 0 ∧ h.H v w = 0 ∧ h.H w u = 0 ∧ h.H u w = 0 := by
      have hvw0 : h.H v w = 0 := c2_matching_unique_neighbor h huv hwu
      have hwv0 : h.H w v = 0 := by
        have hEq := congrFun (congrFun h.hermitian.eq w) v
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [← hEq, hvw0, star_zero]
      have huw0 : h.H u w = 0 := c2_matching_unique_neighbor h hvu hwv
      have hwu0 : h.H w u = 0 := by
        have hEq := congrFun (congrFun h.hermitian.eq w) u
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [← hEq, huw0, star_zero]
      exact ⟨hwv0, hvw0, hwu0, huw0⟩
    have hWVzero (O : QMat) (w : Bus B) (hwu : w ≠ u) (hwv : w ≠ v) :
        siteBlock (mgMat g O) w v = 0 ∧ siteBlock (mgMat g O) v w = 0 := by
      obtain ⟨hwv0, hvw0, _, _⟩ := hNonEdgeV w hwu hwv
      by_cases hw1 : w.1 = c1
      · exact ⟨c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O w v hw1 hv1 hwv hwv0,
               c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O v w hv1 hw1 hwv.symm hvw0⟩
      · have hw0 : w.1 = c0 := q_ne_of_eq_other hc01.symm hw1
        exact ⟨c2_zeroCrossOff ctx h c0 hPc0 g hg O w v (by rw [hw0, hv1]; exact hc01) hwv0,
               c2_zeroCrossOff ctx h c0 hPc0 g hg O v w (by rw [hw0, hv1]; exact hc01.symm) hvw0⟩
    have hWUzero (O : QMat) (w : Bus B) (hwu : w ≠ u) (hwv : w ≠ v) :
        siteBlock (mgMat g O) w u = 0 := by
      obtain ⟨hwv0, _, hwu0, _⟩ := hNonEdgeV w hwu hwv
      by_cases hw0 : w.1 = c0
      · -- Multiplicativity `mgMat g (O * O2) = mgMat g O * mgMat g O2` at `(w, v)`:
        have hMul : mgMat g (O * O2) = mgMat g O * mgMat g O2 := by
          simp only [mgMat]
          calc gᴴ * ((O * O2) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
              = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O2 ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
            _ = gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
                  (O2 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
                  rw [mul_eq_one_comm.mp hgL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        -- Extract the `(w, v)` siteBlock of `mgMat g (O * O2) = 0`:
        have hProd0 : siteBlock (mgMat g O) w u * siteBlock (mgMat g O2) u v = 0 := by
          have hZeroLHS : siteBlock (mgMat g (O * O2)) w v = 0 := (hWVzero (O * O2) w hwu hwv).1
          ext a b
          have hEntry : (∑ k : Bus B, ∑ q : Qubit,
              mgMat g O (a, w) (q, k) * mgMat g O2 (q, k) (b, v)) = 0 := by
            have h1 := congrFun (congrFun hZeroLHS a) b
            rw [siteBlock, hMul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h1
            exact h1
          have hSumEq : (∑ k : Bus B, ∑ q : Qubit,
              mgMat g O (a, w) (q, k) * mgMat g O2 (q, k) (b, v)) =
              ∑ q : Qubit, mgMat g O (a, w) (q, u) * mgMat g O2 (q, u) (b, v) := by
            rw [Finset.sum_eq_single u]
            · intro k _ hku
              by_cases hkv : k = v
              · subst hkv
                refine Finset.sum_eq_zero fun q _ => ?_
                have h0 := congrFun (congrFun (hWVzero O w hwu hwv).1 a) q
                simp only [siteBlock, Matrix.zero_apply] at h0
                rw [h0, zero_mul]
              · refine Finset.sum_eq_zero fun q _ => ?_
                have h0 := congrFun (congrFun (hWVzero O2 k hku hkv).1 q) b
                simp only [siteBlock, Matrix.zero_apply] at h0
                rw [h0, mul_zero]
            · intro hu; exact (hu (Finset.mem_univ u)).elim
          simpa only [Matrix.mul_apply, siteBlock, Matrix.zero_apply] using hSumEq.symm.trans hEntry
        -- Since `h.H w u = 0` (`w ≠ u`), `siteBlock (mgMat g O) w u = Δg g O w u • pauliZ`!
        have hCne : compOf h.H h.hermitian w ≠ compOf h.H h.hermitian u := by
          intro hEq
          rcases small_component_vertices h.H h.hermitian (compOf h.H h.hermitian u)
              (h.small _) with ⟨x, hx⟩ | ⟨x, y, hxy, hHxy, hCxy⟩
          · have hwM : w ∈ ({x} : Finset (Bus B)) := hx ▸ (by simp [compSet, hEq])
            have huM : u ∈ ({x} : Finset (Bus B)) := hx ▸ (by simp [compSet])
            simp only [Finset.mem_singleton] at hwM huM
            exact hwu (hwM.trans huM.symm)
          · have hvIn : v ∈ compSet h.H h.hermitian (compOf h.H h.hermitian u) := by
              simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ((compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv_ne, huv⟩)).symm
            have huIn : u ∈ compSet h.H h.hermitian (compOf h.H h.hermitian u) := by simp [compSet]
            have hwIn : w ∈ compSet h.H h.hermitian (compOf h.H h.hermitian u) := by simp [compSet, hEq]
            have hSub : ({u, v, w} : Finset (Bus B)) ⊆ compSet h.H h.hermitian (compOf h.H h.hermitian u) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hCard3 : ({u, v, w} : Finset (Bus B)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
              simp [huv_ne, hwu.symm]
            have hCard2 : (compSet h.H h.hermitian (compOf h.H h.hermitian u)).card = 2 := by
              rw [hCxy, Finset.card_pair hxy]
            have := hCard3 ▸ Finset.card_le_card hSub; omega
        have hL := c4_S_M01_M10_in_strictB2L ctx h g hg O
        have h01 : mgMat g O (0, w) (1, u) = 0 := inStrictB2L_off_comp_zero h hL.2.1 hCne
        have h10 : mgMat g O (1, w) (0, u) = 0 := inStrictB2L_off_comp_zero h hL.2.2 hCne
        have hS0 : Sg g O w u = 0 := inStrictB2L_off_comp_zero h hL.1 hCne
        have hZForm : siteBlock (mgMat g O) w u = Δg g O w u • pauliZ := by
          have hSum : mgMat g O (0, w) (0, u) + mgMat g O (1, w) (1, u) = 0 := by
            simp only [Sg, gBlk, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hS0
            exact (mul_eq_zero.mp hS0).resolve_left (by norm_num)
          ext a b
          rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
          · simp only [siteBlock, Δg, gBlk, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliZ,
              Matrix.of_apply, Matrix.cons_val_zero, mul_one]
            linear_combination hSum / 2
          · simp [siteBlock, pauliZ, h01]
          · simp [siteBlock, pauliZ, h10]
          · simp only [siteBlock, Δg, gBlk, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliZ,
              Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
            linear_combination hSum / 2
        rw [hZForm, Matrix.smul_mul] at hProd0
        have hZProd : Δg g O w u • siteBlock (mgMat g O2) u v = 0 := by
          have h1 := congrArg (fun M => pauliZ * M) hProd0
          simp only [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq', Matrix.one_mul, Matrix.mul_zero] at h1
          exact h1
        have hDelta0 : Δg g O w u = 0 := (smul_eq_zero.mp hZProd).resolve_right hO2ne
        rw [hZForm, hDelta0, zero_smul]
      · exact c2_zeroCrossOff ctx h c0 hPc0 g hg O w u (by rw [hu0]; exact hw0) hwu0
    intro O w hwu hwv
    have h1 := hWUzero O w hwu hwv
    have h2 : siteBlock (mgMat g O) u w = 0 := by
      have hAdj := hWUzero Oᴴ w hwu hwv
      ext a b
      have hEntry := congrFun (congrFun hAdj b) a
      have hConj : (mgMat g O) (a, u) (b, w) = star ((mgMat g Oᴴ) (b, w) (a, u)) := by
        have hM : (mgMat g Oᴴ)ᴴ = mgMat g O := by
          simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM (a, u)) (b, w)).symm
      simpa [siteBlock, hConj] using congrArg star hEntry
    exact ⟨h1, h2, (hWVzero O w hwu hwv).1, (hWVzero O w hwu hwv).2⟩

/-- **UNCONDITIONAL `hAllZ` VANISHING ON `ord c1` (ZERO `ZeroOffPhaseOnOrder c0`!):**
In `C2_REGIME2_V2`, under `hAllZ`, EVERY vertex `v ∈ ord c1` (`¬ ClockP c1`) has
`siteBlock (mgMat g O) v w = 0` and `siteBlock (mgMat g O) w v = 0` for ALL `g ∈ ctx.G`,
ALL `O : QMat`, and ALL `w ≠ v` (edges AND non-edges alike)! -/
theorem c2_hAllZ_ord_notP_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (v w : Bus B) (hv1 : v.1 = c1) (hvw : v ≠ w) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w = 0 ∧
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w v = 0 := by
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases q_eq c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  have hR01 : ∀ z : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ z • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  by_cases hH : h.H v w = 0
  · have hHwv : h.H w v = 0 := by
      have hEq := congrFun (congrFun h.hermitian.eq w) v
      simp only [Matrix.conjTranspose_apply] at hEq
      rw [← hEq, hH, star_zero]
    by_cases hw1 : w.1 = c1
    · exact ⟨c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O v w hv1 hw1 hvw hH,
             c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O w v hw1 hv1 hvw.symm hHwv⟩
    · have hw0 : w.1 = c0 := q_ne_of_eq_other hc01.symm hw1
      exact ⟨c2_zeroCrossOff ctx h c0 hPc0 g hg O v w (by rw [hv1, hw0]; exact hc01.symm) hH,
             c2_zeroCrossOff ctx h c0 hPc0 g hg O w v (by rw [hv1, hw0]; exact hc01) hHwv⟩
  · have hHwv : h.H w v ≠ 0 := by
      have hEq := congrFun (congrFun h.hermitian.eq w) v
      simp only [Matrix.conjTranspose_apply] at hEq
      rw [← hEq]; exact star_ne_zero.mpr hH
    by_cases hw1 : w.1 = c1
    · -- Same-order `c1`-edge `{v, w}`: `hSym` + `hAllZ` kills both directions!
      have hSymVW : ∀ O' : QMat,
          h.H v w • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w v =
          h.H w v • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w :=
        fun O' => eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h g hg O' v w hH
          (hv1.trans hw1.symm) (by rw [hv1]; exact hNotPc1)
      -- Wait: `eq_tilted_all_Z_block_symmetric_edge_zero` only uses `ZeroOffPhaseA` on non-edges
      -- touching `{v, w}` — here we prove it directly from `hSymVW` + `hAllZ` + `c2_zeroOffPhase_notP`!
      -- Even cleaner: `hAllZ` gives `siteBlock(v, w) = z • Z` and `siteBlock(w, v) = z' • Z`;
      -- by `hSymVW` on `O = Oᴴ` and `O = i • O`, wait: `siteBlock(O)_{v,w} = z • Z` for ALL `O`
      -- AND `hSymVW` gives `H_{vw} * (siteBlock O w v) = H_{wv} * (siteBlock O v w)`.
      -- Using `gᴴ (O₁ * O₂ ⊗ 1) g` on `(v, w)` with ALL `k ≠ v, w` having `siteBlock(v, k) = 0`!
      have hZeroOut (k : Bus B) (hkv : k ≠ v) (hkw : k ≠ w) (O' : QMat) :
          siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v k = 0 ∧
          siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) k w = 0 := by
        have hvk0 : h.H v k = 0 := c2_matching_unique_neighbor h hHwv hkw
        have hkw0 : h.H k w = 0 := by
          have hwk0 : h.H w k = 0 := c2_matching_unique_neighbor h hH hkv
          have hEq := congrFun (congrFun h.hermitian.eq k) w
          simp only [Matrix.conjTranspose_apply] at hEq
          rw [← hEq, hwk0, star_zero]
        by_cases hk1 : k.1 = c1
        · exact ⟨c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O' v k hv1 hk1 hkv.symm hvk0,
                 c2_zeroOffPhase_notP ctx h c1 hNotPc1 g hg O' k w hk1 hw1 hkw hkw0⟩
        · have hk0 : k.1 = c0 := q_ne_of_eq_other hc01.symm hk1
          exact ⟨c2_zeroCrossOff ctx h c0 hPc0 g hg O' v k (by rw [hv1, hk0]; exact hc01.symm) hvk0,
                 c2_zeroCrossOff ctx h c0 hPc0 g hg O' k w (by rw [hw1, hk0]; exact hc01) hkw0⟩
      -- From `hSymVW`: `H_{vw} • siteBlock O w v = H_{wv} • siteBlock O v w`.
      -- Apply `eq_tilted_all_Z_block_symmetric_edge_zero`? Check if we can prove directly in 15 lines!
      -- Wait: `(gᴴ * (O ⊗ 1) * g)` restricted to `{v, w}` is a `*`-homomorphism `M₂(ℂ) → M₄(ℂ)`
      -- because `hZeroOut` decouples `{v, w}` from `{v, w}ᶜ`!
      -- For `O₁, O₂`: `P(O₁ O₂)_{v,w} = P(O₁)_{v,v} P(O₂)_{v,w} + P(O₁)_{v,w} P(O₂)_{w,w}`,
      -- and `P(O)_{v,w} = ψ(O) • Z`, while `P(O)_{w,v} = (H_{wv}/H_{vw}) ψ(O) • Z`!
      -- Wait: `P(Oᴴ)_{w,v} = (P(O)_{v,w})ᴴ = star(ψ(O)) • Z`, so `ψ(Oᴴ) = (H_{vw}/H_{wv}) star(ψ(O))`!
      -- Let `α := H_{vw} / H_{wv}` (`|α| = 1`), and choose `η` with `η^2 = α`? No: even simpler:
      -- For `O = Oᴴ`, `ψ(O) = α * star(ψ(O))` means `ψ(O) ∈ ℝ • η` (`1`-real-dim!) on all Hermitian `O`,
      -- so `ψ : M₂(ℂ) → ℂ` has `ψ(I) = 0` AND `ker(ψ)` closed under adjoint!
      -- If `ψ ≠ 0`, then `c4b_m2_mul_ker_rank1` gives `ψ(O) = c * Tr(|ep⟩⟨em| O)` (rank-1 nilpotent `em ⊥ ep`),
      -- so `ψ(|em⟩⟨ep|) ≠ 0` while `ψ(|ep⟩⟨em|) = 0`, contradicting `ψ(Oᴴ) = α * star(ψ(O))`!!
      have hMulVW (O₁ O₂ : QMat) :
          siteBlock (gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w =
          siteBlock (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v v *
            siteBlock (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w +
          siteBlock (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w *
            siteBlock (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w w := by
        have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hM : gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g =
            (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
            (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
          calc gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
              = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
            _ = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
                  (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
                  rw [mul_eq_one_comm.mp hgL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        ext a b
        rw [siteBlock, hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_add v w hvw]
        · simp only [Matrix.add_apply, Matrix.mul_apply, siteBlock]
        · intro k _ hkv
          refine Finset.sum_eq_zero fun q _ => ?_
          have h0 := congrFun (congrFun (hZeroOut k hkv.1 hkv.2 O₁).1 a) q
          simp only [siteBlock, Matrix.zero_apply] at h0
          rw [h0, zero_mul]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      let ψ : QMat → ℂ := fun O' => (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, v) (0, w)
      have hSB_eq (O' : QMat) :
          siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w = ψ O' • pauliZ := by
        obtain ⟨z, hz⟩ := hAllZ g O' v w hg hvw
        have h00 := congrFun (congrFun hz 0) 0
        simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, mul_one] at h00
        rw [hz]; congr 1; exact h00.symm
      have hψZero : ∀ O' : QMat, ψ O' = 0 := by
        by_contra hNe
        push_neg at hNe
        obtain ⟨O₀, hO₀⟩ := hNe
        have hψAdd : ∀ O₁ O₂, ψ (O₁ + O₂) = ψ O₁ + ψ O₂ := by
          intro O₁ O₂; simp only [ψ, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        have hψSmul : ∀ c O', ψ (c • O') = c * ψ O' := by
          intro c O'; simp only [ψ, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_apply, smul_eq_mul]
        have hψOne : ψ 1 = 0 := by
          have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
          simp only [ψ, Matrix.one_kronecker_one, Matrix.mul_one, hgL, Matrix.one_apply]
          simp [hvw]
        have hψKerMul : ∀ O₁ O₂, ψ O₁ = 0 → ψ O₂ = 0 → ψ (O₁ * O₂) = 0 := by
          intro O₁ O₂ h1 h2
          have hM := hMulVW O₁ O₂
          rw [hSB_eq O₁, hSB_eq O₂, hSB_eq (O₁ * O₂), h1, h2, zero_smul, Matrix.mul_zero,
            Matrix.zero_mul, add_zero] at hM
          have h00 := congrFun (congrFun hM 0) 0
          simpa [pauliZ] using h00
        obtain ⟨em, ep, c, hem, hep, hOrth, hcNe, hRepr⟩ :=
          c4b_m2_mul_ker_rank1 ψ hψAdd hψSmul hψOne hψKerMul ⟨O₀, hO₀⟩
        let E : QMat := fun a b => em a * star (ep b)
        have hψE : ψ E ≠ 0 := by
          rw [hRepr E]
          have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b) = 1 := by
            calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b
                = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (ep b) * ep b) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
              _ = 1 := by rw [hem, hep, mul_one]
          rw [hSum, mul_one]; exact hcNe
        have hψEH : ψ Eᴴ = 0 := by
          rw [hRepr Eᴴ]
          have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b) = 0 := by
            have hOrth' : ∑ a : Qubit, star (ep a) * em a = 0 := by
              have h1 := congrArg star hOrth
              simpa [star_sum, star_mul', star_star, mul_comm] using h1
            calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b
                = (∑ a : Qubit, star (em a) * ep a) * (∑ b : Qubit, star (em b) * ep b) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
                      simp only [E, Matrix.conjTranspose_apply, star_mul', star_star]; ring
              _ = 0 := by rw [hOrth, mul_zero]
          rw [hSum, mul_zero]
        -- Yet by `hSymVW`, `H_{vw} * star(ψ E) = H_{wv} * ψ Eᴴ = 0`, contradicting `ψ E ≠ 0`!
        have hSym := congrFun (congrFun (hSymVW Eᴴ) 0) 0
        have hConj : (gᴴ * (Eᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, w) (0, v) = star (ψ E) := by
          have hM : (gᴴ * (E ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ =
              gᴴ * (Eᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
          simpa [ψ, Matrix.conjTranspose_apply] using (congrFun (congrFun hM (0, w)) (0, v)).symm
        simp only [Matrix.smul_apply, smul_eq_mul, siteBlock, hConj] at hSym
        change h.H v w * star (ψ E) = h.H w v * ψ Eᴴ at hSym
        rw [hψEH, mul_zero] at hSym
        exact hψE (star_eq_zero.mp ((mul_eq_zero.mp hSym).resolve_left hH))
      have hVW0 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w = 0 := by
        rw [hSB_eq O, hψZero O, zero_smul]
      have hWV0 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w v = 0 := by
        have hSym := hSymVW O
        rw [hVW0, smul_zero] at hSym
        exact (smul_eq_zero.mp hSym).resolve_left hH
      exact ⟨hVW0, hWV0⟩
    · -- Cross-order edge `{v, w}` (`v.1 = c1, w.1 = c0`): use `c2_cross_order_decoupling` +
      -- `c4b_m2_mul_ker_rank1` + `m2_hAnn_g_DR_Xanti` (ZERO `ZeroOffPhaseOnOrder c0` needed)!
      have hw0 : w.1 = c0 := q_ne_of_eq_other hc01.symm hw1
      have hAllWV0 : ∀ O' : QMat, siteBlock (mgMat g O') w v = 0 := by
        rcases c2_cross_order_decoupling ctx h c0 c1 hc01 hPc0 hNotPc1 g hg w v hw0 hv1 hHwv with
          hInact | hDecouple
        · exact hInact
        · by_contra hNe
          push_neg at hNe
          obtain ⟨O₀, hO₀⟩ := hNe
          have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
          have hMulWV (O₁ O₂ : QMat) :
              siteBlock (mgMat g (O₁ * O₂)) w v =
              siteBlock (mgMat g O₁) w w * siteBlock (mgMat g O₂) w v +
              siteBlock (mgMat g O₁) w v * siteBlock (mgMat g O₂) v v := by
            have hM : mgMat g (O₁ * O₂) = mgMat g O₁ * mgMat g O₂ := by
              simp only [mgMat]
              calc gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
                  = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
                      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
                _ = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
                      (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
                      rw [mul_eq_one_comm.mp hgL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
            ext a b
            rw [siteBlock, hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
            rw [Finset.sum_eq_add w v hvw.symm]
            · simp only [Matrix.add_apply, Matrix.mul_apply, siteBlock]
            · intro k _ hkw
              refine Finset.sum_eq_zero fun q _ => ?_
              have h0 := congrFun (congrFun (hDecouple O₁ k hkw.1 hkw.2).2.1 a) q
              simp only [siteBlock, Matrix.zero_apply] at h0
              rw [h0, zero_mul]
            · intro hw'; exact (hw' (Finset.mem_univ w)).elim
            · intro hv'; exact (hv' (Finset.mem_univ v)).elim
          let ψ : QMat → ℂ := fun O' => (mgMat g O') (0, w) (0, v)
          have hSB_eq (O' : QMat) : siteBlock (mgMat g O') w v = ψ O' • pauliZ := by
            obtain ⟨z, hz⟩ := hAllZ g O' w v hg hvw.symm
            have h00 := congrFun (congrFun hz 0) 0
            simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
              Matrix.cons_val_zero, mul_one] at h00
            change siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w v = ψ O' • pauliZ
            rw [hz]; congr 1; exact h00.symm
          have hψ0 : ψ O₀ ≠ 0 := by
            intro h0; apply hO₀; rw [hSB_eq O₀, h0, zero_smul]
          have hψAdd : ∀ O₁ O₂, ψ (O₁ + O₂) = ψ O₁ + ψ O₂ := by
            intro O₁ O₂; simp only [ψ, mgMat, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
          have hψSmul : ∀ c O', ψ (c • O') = c * ψ O' := by
            intro c O'; simp only [ψ, mgMat, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.smul_apply, smul_eq_mul]
          have hψOne : ψ 1 = 0 := by
            simp only [ψ, mgMat, Matrix.one_kronecker_one, Matrix.mul_one, hgL, Matrix.one_apply]
            simp [hvw.symm]
          have hψKerMul : ∀ O₁ O₂, ψ O₁ = 0 → ψ O₂ = 0 → ψ (O₁ * O₂) = 0 := by
            intro O₁ O₂ h1 h2
            have hM := hMulWV O₁ O₂
            rw [hSB_eq O₁, hSB_eq O₂, hSB_eq (O₁ * O₂), h1, h2, zero_smul, Matrix.mul_zero,
              Matrix.zero_mul, add_zero] at hM
            have h00 := congrFun (congrFun hM 0) 0
            simpa [pauliZ] using h00
          obtain ⟨em, ep, c, hem, hep, hOrth, hcNe, hRepr⟩ :=
            c4b_m2_mul_ker_rank1 ψ hψAdd hψSmul hψOne hψKerMul ⟨O₀, hψ0⟩
          let E : QMat := fun a b => em a * star (ep b)
          have hψE : ψ E = c := by
            rw [hRepr E]
            have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b) = 1 := by
              calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b
                  = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (ep b) * ep b) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                _ = 1 := by rw [hem, hep, mul_one]
            rw [hSum, mul_one]
          have hψEH : ψ Eᴴ = 0 := by
            rw [hRepr Eᴴ]
            have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b) = 0 := by
              calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b
                  = (∑ a : Qubit, star (em a) * ep a) * (∑ b : Qubit, star (em b) * ep b) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
                        simp only [E, Matrix.conjTranspose_apply, star_mul', star_star]; ring
                _ = 0 := by rw [hOrth, mul_zero]
            rw [hSum, mul_zero]
          have hSB_wv : siteBlock (mgMat g E) w v = c • pauliZ := by rw [hSB_eq E, hψE]
          have hSB_vw : siteBlock (mgMat g E) v w = 0 := by
            have hEH0 : siteBlock (mgMat g Eᴴ) w v = 0 := by rw [hSB_eq Eᴴ, hψEH, zero_smul]
            ext a b
            have hM : (mgMat g Eᴴ)ᴴ = mgMat g E := by
              simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
            have hConj : (mgMat g E) (a, v) (b, w) = star ((mgMat g Eᴴ) (b, w) (a, v)) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM (a, v)) (b, w)).symm
            have h0 := congrFun (congrFun hEH0 b) a
            simp only [siteBlock, Matrix.zero_apply] at h0 ⊢
            rw [hConj, h0, star_zero]
          -- Apply `m2_hAnn_g_DR_Xanti` to `g * D ∈ ctx.G` at `OA = E`:
          have hGD : localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
            ctx.hG_mul _ hg _ ctx.hD_mem
          have hR10 : ∀ z : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ z • pauliZ := by
            intro z hz; apply hR01 (star z)
            have hAdj := congrArg Matrix.conjTranspose hz
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_smul, pauliZ_herm', Matrix.mul_assoc] at hAdj
            simpa only [Matrix.mul_assoc] using hAdj
          rcases q_eq c0 with rfl | rfl
          · have hc1 : c1 = 1 := q_ne_of_eq_other (by decide : (0 : Qubit) ≠ 1) hc01.symm
            subst hc1
            have hEq := m2_hAnn_g_DR_Xanti ctx h g w v hw0 hv1 ctx.LA ctx.LB hGD E
            change h.H w v • (ctx.LB 0 * sliceB ctx ((ctx.LA 1)ᴴ * siteBlock (mgMat g E) v w * ctx.LA 0) * (ctx.LB 1)ᴴ) =
              h.H v w • (ctx.LB 1 * sliceB ctx ((ctx.LA 0)ᴴ * siteBlock (mgMat g E) w v * ctx.LA 1) * (ctx.LB 0)ᴴ) at hEq
            rw [hSB_vw, Matrix.mul_zero, Matrix.zero_mul, hSB_wv, Matrix.mul_smul, Matrix.smul_mul,
              sliceB_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hEq
            have hSl0 : sliceB ctx (0 : QMat) = 0 := by ext i j; simp [sliceB, sliceA_r3]
            rw [hSl0, Matrix.mul_zero, Matrix.zero_mul, smul_zero] at hEq
            have hZero1 : ctx.LB 1 * sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * (ctx.LB 0)ᴴ = 0 :=
              (smul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hH hcNe)
            have hSlZero : sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) = 0 := by
              calc sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1)
                  = (ctx.LB 1)ᴴ * (ctx.LB 1 * sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * (ctx.LB 0)ᴴ) * ctx.LB 0 := by
                      calc sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1)
                          = ((ctx.LB 1)ᴴ * ctx.LB 1) * sliceB ctx ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
                              rw [(ctx.hLB_unit 1).1, (ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
                        _ = _ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hZero1, Matrix.mul_zero, Matrix.zero_mul]
            obtain ⟨z, hz⟩ := (sliceB_eq_zero_iff ctx h _).mp hSlZero
            exact hR01 z hz
          · have hc1 : c1 = 0 := q_ne_of_eq_other (by decide : (1 : Qubit) ≠ 0) hc01.symm
            subst hc1
            have hEq := m2_hAnn_g_DR_Xanti ctx h g v w hv1 hw0 ctx.LA ctx.LB hGD E
            change h.H v w • (ctx.LB 0 * sliceB ctx ((ctx.LA 1)ᴴ * siteBlock (mgMat g E) w v * ctx.LA 0) * (ctx.LB 1)ᴴ) =
              h.H w v • (ctx.LB 1 * sliceB ctx ((ctx.LA 0)ᴴ * siteBlock (mgMat g E) v w * ctx.LA 1) * (ctx.LB 0)ᴴ) at hEq
            rw [hSB_vw, Matrix.mul_zero, Matrix.zero_mul, hSB_wv, Matrix.mul_smul, Matrix.smul_mul,
              sliceB_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hEq
            have hSl0 : sliceB ctx (0 : QMat) = 0 := by ext i j; simp [sliceB, sliceA_r3]
            rw [hSl0, Matrix.mul_zero, Matrix.zero_mul, smul_zero] at hEq
            have hZero1 : ctx.LB 0 * sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) * (ctx.LB 1)ᴴ = 0 :=
              (smul_eq_zero.mp hEq).resolve_left (mul_ne_zero hH hcNe)
            have hSlZero : sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) = 0 := by
              calc sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0)
                  = (ctx.LB 0)ᴴ * (ctx.LB 0 * sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) * (ctx.LB 1)ᴴ) * ctx.LB 1 := by
                      calc sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0)
                          = ((ctx.LB 0)ᴴ * ctx.LB 0) * sliceB ctx ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) * ((ctx.LB 1)ᴴ * ctx.LB 1) := by
                              rw [(ctx.hLB_unit 0).1, (ctx.hLB_unit 1).1, Matrix.one_mul, Matrix.mul_one]
                        _ = _ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hZero1, Matrix.mul_zero, Matrix.zero_mul]
            obtain ⟨z, hz⟩ := (sliceB_eq_zero_iff ctx h _).mp hSlZero
            exact hR10 z hz
      have hWV0 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) w v = 0 := hAllWV0 O
      have hVW0 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v w = 0 := by
        have hAdj := hAllWV0 Oᴴ
        ext a b
        have hM : (mgMat g Oᴴ)ᴴ = mgMat g O := by
          simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
        have hConj : (mgMat g O) (a, v) (b, w) = star ((mgMat g Oᴴ) (b, w) (a, v)) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM (a, v)) (b, w)).symm
        have h0 := congrFun (congrFun hAdj b) a
        simp only [siteBlock, Matrix.zero_apply] at h0 ⊢
        change (mgMat g O) (a, v) (b, w) = 0
        rw [hConj, h0, star_zero]
      exact ⟨hVW0, hWV0⟩

/-- **UNCONDITIONAL `hAllZ` BARE-VERTEX TRANSPORT OF `ord c1` (`2 ≤ h.edgeCount`, ZERO `ZeroOffPhaseOnOrder c0`!):**
Under `hAllZ` and `2 ≤ h.edgeCount` in `C2_REGIME2_V2`, EVERY `g ∈ ctx.G` maps every single vertex
`v ∈ ord c1` to a single bare vertex `siteSupport {w}`! -/
theorem c2_hAllZ_ord_notP_vertex_bare
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (v : Bus B) (hv1 : v.1 = c1) :
    ∃ w : Bus B, g * siteSupport ({v} : Finset (Bus B)) * gᴴ = siteSupport ({w} : Finset (Bus B)) := by
  have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ ({v} : Finset (Bus B)) ∧ m2 ∉ ({v} : Finset (Bus B)) ∨
       m1 ∉ ({v} : Finset (Bus B)) ∧ m2 ∈ ({v} : Finset (Bus B))) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0 := by
    intro O m1 m2 hSide
    rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.mem_singleton] at h1 h2; subst h1
      exact (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ g hg O m1 m2 hv1 (Ne.symm h2)).1
    · rw [Finset.mem_singleton] at h1 h2; subst h2
      exact (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ g hg O m2 m1 hv1 (Ne.symm h1)).2
  obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h g hg ({v} : Finset (Bus B)) hCut
  rw [Finset.card_singleton] at hQT
  have hLt : (1 : ℕ) < h.edgeCount := by omega
  have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm 1 hQT hLt
  obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI (by simpa [ht0] using hQForm) 1 hQT
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hSc
  exact ⟨w, by simpa only [hSeq] using hQmap⟩

/-- Under `ZeroOffPhaseOnOrder c0`, `hAllZ`, and NO `c0`-edges in `C2_REGIME2_V2`, EVERY Alice gate
`g ∈ ctx.G` satisfies `HasDiagonalMediatorOrbit g` (hence `IsPureChoiA h.H g`). -/
theorem c2_hAllZ_no_c0_edges_diag
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hNoC0Edges : ∀ u v : Bus B, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0))
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    HasDiagonalMediatorOrbit g := by
  intro O a b u v huv
  by_cases hu1 : u.1 = c1
  · exact congrFun (congrFun (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ g hg O u v hu1 huv).1 a) b
  · have hu0 : u.1 = c0 := q_ne_of_eq_other hc01.symm hu1
    by_cases hv1 : v.1 = c1
    · exact congrFun (congrFun (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ g hg O v u hv1 huv.symm).2 a) b
    · have hv0 : v.1 = c0 := q_ne_of_eq_other hc01.symm hv1
      have hOff : h.H u v = 0 := by by_contra hne; exact hNoC0Edges u v hne ⟨hu0, hv0⟩
      exact congrFun (congrFun (hZeroOnC0 g hg O u v hu0 hv0 huv hOff) a) b

end Section1UnconditionalC2

/-! ## Section 2: Unconditional `ZeroOffPhaseOnOrder c0` Closure Without `c0`-Edges (ALL `1 ≤ edgeCount ≤ 16`) -/

section Section2ZeroOnPNoC0Edges

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **REGIME-2 STAGE 3 CLOCK CONTRADICTION (`C2_REGIME2_V2`):**
Generalizes `m2_stage3_clock_contradiction` from `¬ ClockP 0` to `ClockP c0 ∧ ¬ ClockP c1`:
when `c0 = 1, c1 = 0`, invokes `m2_stage3_clock_contradiction` directly; when `c0 = 0, c1 = 1`,
`D1 * LA 0 * pauliZ = w1 • LA 1` (`D1` diagonal, `w1 ≠ 0`) transports `ClockP 0` to `ClockP 1`,
contradicting `¬ ClockP 1`! -/
private lemma m2_stage3_clock_contradiction_c2
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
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
  rcases q_eq c0 with rfl | rfl
  · have hc1 : c1 = 1 := q_ne_of_eq_other (by decide : (0 : Qubit) ≠ 1) hc01.symm
    subst hc1
    obtain ⟨u0, hu0⟩ := hPc0
    -- Indent verified Case 3A + Case 3B(fwd) from `Cell1Close.lean`:
    have hGoal : False := by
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
        · -- `p1 ≠ 0`: `D1` is diagonal with `D1ᴴ * Z * D1 = (p1^2 + q1^2) • Z` and `D1 * LA 0 * Z = w1 • LA 1` (`w1 ≠ 0`),
          -- so `ClockP 0` forces `ClockP 1`, contradicting `hNotPc1`!
          let D1 := (p1 : ℂ) • (1 : QMat) + (Complex.I * (q1 : ℂ)) • pauliZ
          have hD1H : D1ᴴ * D1 = ((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) • (1 : QMat) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, D1, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
                smul_eq_mul, star_add, star_mul', Complex.star_def, map_one, map_zero, map_neg,
                Complex.conj_I, Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg]
            · push_cast; linear_combination -(q1 : ℂ) ^ 2 * Complex.I_mul_I
            · push_cast; linear_combination -(q1 : ℂ) ^ 2 * Complex.I_mul_I
          have hD1ZD1 : D1ᴴ * pauliZ * D1 = ((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) • pauliZ := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, D1, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
                smul_eq_mul, star_add, star_mul', Complex.star_def, map_one, map_zero, map_neg,
                Complex.conj_I, Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero, zero_add,
                mul_neg, neg_mul, neg_neg, neg_zero]
            · push_cast; linear_combination -(q1 : ℂ) ^ 2 * Complex.I_mul_I
            · push_cast; linear_combination (q1 : ℂ) ^ 2 * Complex.I_mul_I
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
          -- From `hFwd`: `D1 * LA 0 * pauliZ = w1 • LA 1`.
          have hLA1_1 : D1 * ctx.LA 0 * pauliZ = w1 • ctx.LA 1 := by
            calc D1 * ctx.LA 0 * pauliZ = ctx.LA 1 * ((ctx.LA 1)ᴴ * D1 * ctx.LA 0) * pauliZ := by
                  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ,
                    (ctx.hLA_unit 1).2, Matrix.one_mul]
              _ = w1 • ctx.LA 1 := by rw [hFwd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
          have hProd : (star w1 * w1) • ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) =
              (((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) * u0) • pauliZ := by
            calc (star w1 * w1) • ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1)
                = (w1 • ctx.LA 1)ᴴ * pauliZ * (w1 • ctx.LA 1) := by
                    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                      mul_comm w1 (star w1)]
              _ = (D1 * ctx.LA 0 * pauliZ)ᴴ * pauliZ * (D1 * ctx.LA 0 * pauliZ) := by rw [← hLA1_1]
              _ = pauliZ * (ctx.LA 0)ᴴ * (D1ᴴ * pauliZ * D1) * ctx.LA 0 * pauliZ := by
                    simp only [Matrix.conjTranspose_mul, pauliZ_conjTranspose, Matrix.mul_assoc]
              _ = ((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) • (pauliZ * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * pauliZ) := by
                    rw [hD1ZD1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
              _ = (((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) * u0) • pauliZ := by
                    rw [hu0]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pauliZ_sq,
                      Matrix.one_mul]
          have hSwNe : star w1 * w1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hw1Ne) hw1Ne
          apply hNotPc1 ((((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) * u0) / (star w1 * w1))
          calc (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1
              = (star w1 * w1)⁻¹ • ((star w1 * w1) • ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1)) := by
                  rw [smul_smul, inv_mul_cancel₀ hSwNe, one_smul]
            _ = ((((p1 ^ 2 + q1 ^ 2 : ℝ) : ℂ) * u0) / (star w1 * w1)) • pauliZ := by
                  rw [hProd, smul_smul, div_eq_inv_mul]
    exact hGoal
  · have hc1 : c1 = 0 := q_ne_of_eq_other (by decide : (1 : Qubit) ≠ 0) hc01.symm
    subst hc1
    exact m2_stage3_clock_contradiction ctx h hNotPc1 hR01 M10 hHermFwd hHermBwd hStage2

/-- **REGIME-2 `edgeCount = 1` CROSS-ORDER EDGE SYMMETRY UNDER `ZeroOffPhaseOnOrder c0` ALONE:**
Ports Stage 1 + Stage 2 of `eq_tilted_c1_edge1_crossOrder_sym` with `ZeroOffPhaseOnOrder c0`
(upgraded to `ZeroOffPhaseA` via `eq_tilted_regime2_zeroOffPhase_of_P_order`) and closes Stage 3
via `m2_stage3_clock_contradiction_c2`! -/
theorem c2_edge1_crossOrder_sym_of_zeroOnP
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) :
    ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg (hZeroOnC0 g hg)
  -- Reduce WLOG to `u.1 = 0 ∧ v.1 = 1`:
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
    exact m2_stage3_clock_contradiction_c2 ctx h c0 c1 hc01 hPc0 hNotPc1 hR01 (M10_of_blocks A B' C D) hHermFwd hHermBwd hStage2

end Section2ZeroOnPNoC0Edges

/-! ## Section 3: Full `ZeroOffPhaseOnOrder c0` Closure Across ALL `2 ≤ edgeCount ≤ 16` (Including `c0`-Edges!) -/

section Section3ZeroOnPWithC0Edges

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Extract `c2 = 1 / 2` directly from the `m1_split_branch_table` equations by evaluating
`hKForm` at `x = y = 1 / √2` (`Qᴴ Z Q = M0`, `Qᴴ M0 Q = Z`) and checking `(K * Z).trace` / `(K * M0).trace`. -/
private lemma c2_m1_c2_eq_half
    (U0r U1r U0s U1s M0 M1 M1p : QMat) (c2 : ℝ)
    (hU0r : U0rᴴ * U0r = 1) (hU1r : U1rᴴ * U1r = 1)
    (hU0s : U0sᴴ * U0s = 1) (hU1s : U1sᴴ * U1s = 1)
    (hDich :
      (U0r 0 1 = 0 ∧ U0r 1 0 = 0 ∧ U1s 0 1 = 0 ∧ U1s 1 0 = 0 ∧
        U1r 0 0 = 0 ∧ U1r 1 1 = 0 ∧ U0s 0 0 = 0 ∧ U0s 1 1 = 0 ∧
        U0r 1 1 ^ 2 = -(U0r 0 0 ^ 2)) ∨
      (U0r 0 0 = 0 ∧ U0r 1 1 = 0 ∧ U1s 0 0 = 0 ∧ U1s 1 1 = 0 ∧
        U1r 0 1 = 0 ∧ U1r 1 0 = 0 ∧ U0s 0 1 = 0 ∧ U0s 1 0 = 0 ∧
        U1r 1 1 ^ 2 = -(U1r 0 0 ^ 2)))
    (hc2Lo : 0 ≤ c2) (hc2Hi : c2 ≤ 1)
    (hM1H : M1ᴴ = M1) (hM1Sq : M1 * M1 = 1)
    (hM1AntiZ : M1 * pauliZ = -(pauliZ * M1))
    (hM0Def : M0 = Complex.I • (pauliZ * M1))
    (hDiff0 : ∀ O : QMat, (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 0 1 = ((O * M1).trace) * M1p 0 1 ∧
                 (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 1 0 = ((O * M1).trace) * M1p 1 0 ∧
                 (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 0 0 + (U0rᴴ * O * U0r - U0sᴴ * O * U0s) 1 1 = 0)
    (hDiff1 : ∀ O : QMat, (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 0 1 = ((O * M1).trace) * M1p 0 1 ∧
                 (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 1 0 = ((O * M1).trace) * M1p 1 0 ∧
                 (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 0 0 + (U1rᴴ * O * U1r - U1sᴴ * O * U1s) 1 1 = 0)
    (hKForm : ∀ (x y : ℝ) (Q : QMat),
      Q = Complex.I • ((x : ℂ) • pauliZ + (y : ℂ) • M0) → x ^ 2 + y ^ 2 = 1 →
      let A0 := pauliZ
      let A1 := Qᴴ * pauliZ * Q
      let K : QMat := (U0rᴴ * A0 * U0r + U1rᴴ * A1 * U1r) + Q * (U0sᴴ * A0 * U0s + U1sᴴ * A1 * U1s) * Qᴴ
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        K = ((sgn * 4 * y ^ 2 : ℝ) : ℂ) •
          (((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * y : ℝ) : ℂ) • M0)) :
    c2 = 1 / 2 := by
  have hM100 : M1 0 0 = 0 ∧ M1 1 1 = 0 := by
    have h00 := congrFun (congrFun hM1AntiZ 0) 0
    have h11 := congrFun (congrFun hM1AntiZ 1) 1
    simp only [Matrix.mul_apply, Matrix.neg_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_mul,
      zero_add, mul_neg, neg_mul, one_mul, neg_neg] at h00 h11
    exact ⟨by linear_combination h00 / 2, by linear_combination -h11 / 2⟩
  let v : ℂ := M1 0 1
  have hM110 : M1 1 0 = star v := by
    simpa [v, Matrix.conjTranspose_apply] using (congrFun (congrFun hM1H 1) 0).symm
  have hvNorm : v * star v = 1 := by
    have h1 := congrFun (congrFun hM1Sq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, zero_mul, zero_add, hM110,
      Matrix.one_apply_eq] at h1
    exact h1
  have hvNe : v ≠ 0 := fun h0 => by rw [h0, zero_mul] at hvNorm; exact zero_ne_one hvNorm
  have hM0_00 : M0 0 0 = 0 := by
    rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM100.1]; ring
  have hM0_11 : M0 1 1 = 0 := by
    rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM100.2]; ring
  have hM0_01 : M0 0 1 = Complex.I * v := by
    rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, v]; ring
  have hM0_10 : M0 1 0 = -Complex.I * star v := by
    rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hM110]; ring
  have hM0H : M0ᴴ = M0 := by
    rw [hM0Def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H, pauliZ_conjTranspose,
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
  have hTrZM0 : (pauliZ * M0).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hM0_00, hM0_11]
    ring
  have hTrM0Z : (M0 * pauliZ).trace = 0 := by rw [Matrix.trace_mul_comm]; exact hTrZM0
  have hTrM0M1 : (M0 * M1).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hM0_00, hM0_11, hM0_01, hM0_10, hM100.1, hM100.2, hM110, zero_mul, add_zero, zero_add]
    change (Complex.I * v) * star v + (-Complex.I * star v) * v = 0; ring
  have hTrM1M1 : (M1 * M1).trace = 2 := by rw [hM1Sq]; simp [Matrix.trace]
  have hTrZZ : (pauliZ * pauliZ).trace = 2 := by rw [pauliZ_sq]; simp [Matrix.trace]
  have hTrM0M0 : (M0 * M0).trace = 2 := by rw [hM0Sq]; simp [Matrix.trace]
  -- Evaluate `hKForm` at `x = y = 1 / √2`:
  let x : ℝ := 1 / Real.sqrt 2
  have hxSq : x ^ 2 = 1 / 2 := by
    dsimp only [x]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hxy : x ^ 2 + x ^ 2 = 1 := by linarith
  let Q : QMat := Complex.I • ((x : ℂ) • pauliZ + (x : ℂ) • M0)
  have hQH : Qᴴ = -Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, pauliZ_conjTranspose, hM0H, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, neg_smul]
  have hxSqC : (x : ℂ) ^ 2 = 1 / 2 := by rw [← Complex.ofReal_pow, hxSq]; push_cast; rfl
  have hQZQ : Qᴴ * pauliZ * Q = M0 := by
    have hZM0Z : pauliZ * M0 * pauliZ = -M0 := by
      rw [Matrix.mul_assoc, hM0AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
    rw [hQH]; dsimp only [Q]
    have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; norm_num
    calc -(Complex.I • ((x : ℂ) • pauliZ + (x : ℂ) • M0)) * pauliZ *
          (Complex.I • ((x : ℂ) • pauliZ + (x : ℂ) • M0))
        = (-(Complex.I * Complex.I)) • (((x : ℂ) • pauliZ + (x : ℂ) • M0) * pauliZ *
            ((x : ℂ) • pauliZ + (x : ℂ) • M0)) := by
          simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, smul_neg]
      _ = (((x : ℂ) • (1 : QMat) - (x : ℂ) • (pauliZ * M0)) * ((x : ℂ) • pauliZ + (x : ℂ) • M0)) := by
          rw [hI, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, pauliZ_sq,
            hM0AntiZ, smul_neg, sub_eq_add_neg]
      _ = M0 := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            hZM0Z, Matrix.mul_assoc pauliZ M0 M0, hM0Sq, Matrix.mul_one]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination 2 * M0 i j * hxSqC
  have hQM0Q : Qᴴ * M0 * Q = pauliZ := by
    rw [hQH]; dsimp only [Q]
    have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; norm_num
    calc -(Complex.I • ((x : ℂ) • pauliZ + (x : ℂ) • M0)) * M0 *
          (Complex.I • ((x : ℂ) • pauliZ + (x : ℂ) • M0))
        = (-(Complex.I * Complex.I)) • (((x : ℂ) • pauliZ + (x : ℂ) • M0) * M0 *
            ((x : ℂ) • pauliZ + (x : ℂ) • M0)) := by
          simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, smul_neg]
      _ = (((x : ℂ) • (pauliZ * M0) + (x : ℂ) • (1 : QMat)) * ((x : ℂ) • pauliZ + (x : ℂ) • M0)) := by
          rw [hI, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hM0Sq]
      _ = pauliZ := by
          have hZM0Z : pauliZ * M0 * pauliZ = -M0 := by
            rw [Matrix.mul_assoc, hM0AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            hZM0Z, Matrix.mul_assoc pauliZ M0 M0, hM0Sq, Matrix.mul_one]
          ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination 2 * pauliZ i j * hxSqC
  obtain ⟨sgn, hsgn, hK⟩ := hKForm x x Q rfl hxy
  have hDiagConj (U : QMat) (hU : Uᴴ * U = 1) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) :
      star (U 0 0) * U 0 0 = 1 ∧ star (U 1 1) * U 1 1 = 1 ∧
      Uᴴ * pauliZ * U = pauliZ ∧ U * pauliZ * Uᴴ = pauliZ ∧
      ∀ O : QMat, (Uᴴ * O * U) 0 1 = (star (U 0 0) * U 1 1) * O 0 1 ∧
                  (Uᴴ * O * U) 1 0 = (star (U 1 1) * U 0 0) * O 1 0 := by
    have h00 := congrFun (congrFun hU 0) 0
    have h11 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10,
      star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h00 h11
    refine ⟨h00, h11, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, h10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul]
      · exact h00
      · linear_combination -h11
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, h10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul]
      · linear_combination h00
      · linear_combination -h11
    · intro O; constructor <;>
        (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]; ring)
  have hOffConj (U : QMat) (hU : Uᴴ * U = 1) (h00 : U 0 0 = 0) (h11 : U 1 1 = 0) :
      star (U 1 0) * U 1 0 = 1 ∧ star (U 0 1) * U 0 1 = 1 ∧
      Uᴴ * pauliZ * U = -pauliZ ∧ U * pauliZ * Uᴴ = -pauliZ ∧
      ∀ O : QMat, (Uᴴ * O * U) 0 1 = (star (U 1 0) * U 0 1) * O 1 0 ∧
                  (Uᴴ * O * U) 1 0 = (star (U 0 1) * U 1 0) * O 0 1 := by
    have h0 := congrFun (congrFun hU 0) 0
    have h1 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11,
      star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h0 h1
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
          Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_zero, neg_neg]
      · linear_combination -h0
      · linear_combination h1
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
          Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_zero, neg_neg]
      · linear_combination -h1
      · linear_combination h0
    · intro O; constructor <;>
        (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]; ring)
  have hDiagM0Tr (U : QMat) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0)
      (hAnti : star (U 0 0) * U 1 1 + star (U 1 1) * U 0 0 = 0) :
      ((Uᴴ * M0 * U) * M0).trace = 0 := by
    let N : QMat := Uᴴ * M0 * U
    have h0 : N 0 0 = 0 := by
      simp [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10, hM0_00]
    have h1 : N 1 1 = 0 := by
      simp [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, hM0_11]
    have h01' : N 0 1 = (star (U 0 0) * U 1 1) * M0 0 1 := by
      simp only [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10,
        star_zero, mul_zero, zero_mul, add_zero, zero_add]; ring
    have h10' : N 1 0 = (star (U 1 1) * U 0 0) * M0 1 0 := by
      simp only [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10,
        star_zero, mul_zero, zero_mul, add_zero, zero_add]; ring
    change (N * M0).trace = 0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      h0, h1, h01', h10', hM0_00, hM0_11]
    linear_combination (M0 0 1 * M0 1 0) * hAnti
  have hSPhaseAnti (a b : ℂ) (ha : star a * a = 1) (hb : star b * b = 1) (hSq : b ^ 2 = -(a ^ 2)) :
      star a * b + star b * a = 0 := by
    let α := star a * b
    have hα2 : α ^ 2 = -1 := by
      calc α ^ 2 = (star a) ^ 2 * b ^ 2 := by dsimp only [α]; ring
        _ = -((star a * a) ^ 2) := by rw [hSq]; ring
        _ = -1 := by rw [ha]; norm_num
    have hαu : star α * α = 1 := by
      calc star α * α = (star a * a) * (star b * b) := by simp only [α, star_mul', star_star]; ring
        _ = 1 := by rw [ha, hb, mul_one]
    have hEq : star α = -α := by
      calc star α = star α * (-(α ^ 2)) := by rw [hα2, neg_neg, mul_one]
        _ = -((star α * α) * α) := by ring
        _ = -α := by rw [hαu, one_mul]
    have : star α = star b * a := by simp only [α, star_mul', star_star]; ring
    linear_combination this.symm.trans hEq
  rcases hDich with
    ⟨hU0r01, hU0r10, hU1s01, hU1s10, hU1r00, hU1r11, hU0s00, hU0s11, hSp⟩ |
    ⟨hU0r00, hU0r11, hU1s00, hU1s11, hU1r01, hU1r10, hU0s01, hU0s10, hSp⟩
  · -- Branch 1: compute `(K * pauliZ).trace = 2`!
    obtain ⟨n0r0, n0r1, h0rZ, _, h0rC⟩ := hDiagConj U0r hU0r hU0r01 hU0r10
    obtain ⟨_, _, _, _, h1sC⟩ := hDiagConj U1s hU1s hU1s01 hU1s10
    obtain ⟨_, _, _, h1rZH, h1rC⟩ := hOffConj U1r hU1r hU1r00 hU1r11
    obtain ⟨_, _, h0sZ, _, h0sC⟩ := hOffConj U0s hU0s hU0s00 hU0s11
    let α := star (U0r 0 0) * U0r 1 1
    let α1s := star (U1s 0 0) * U1s 1 1
    let β0s := star (U0s 1 0) * U0s 0 1
    let β1r := star (U1r 1 0) * U1r 0 1
    have hαAnti : α + star (U0r 1 1) * U0r 0 0 = 0 := hSPhaseAnti _ _ n0r0 n0r1 hSp
    have hD0_M0 := (hDiff0 M0).1
    have hD0_M1 := (hDiff0 M1).1
    have hD1_M0 := (hDiff1 M0).1
    have hD1_M1 := (hDiff1 M1).1
    simp only [Matrix.sub_apply, (h0rC M0).1, (h0sC M0).1, (h0rC M1).1, (h0sC M1).1,
      (h1rC M0).1, (h1sC M0).1, (h1rC M1).1, (h1sC M1).1,
      hTrM0M1, hTrM1M1, zero_mul, hM0_01, hM0_10, hM110] at hD0_M0 hD0_M1 hD1_M0 hD1_M1
    change α * (Complex.I * v) - β0s * (-Complex.I * star v) = 0 at hD0_M0
    change α * v - β0s * star v = 2 * M1p 0 1 at hD0_M1
    change β1r * (-Complex.I * star v) - α1s * (Complex.I * v) = 0 at hD1_M0
    change β1r * star v - α1s * v = 2 * M1p 0 1 at hD1_M1
    have hβ0s : β0s * star v = -(α * v) := by
      have h1 : Complex.I * (α * v + β0s * star v) = 0 := by linear_combination hD0_M0
      linear_combination (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    have hβ1r : β1r * star v = -(α1s * v) := by
      have h1 : (-Complex.I) * (β1r * star v + α1s * v) = 0 := by linear_combination hD1_M0
      linear_combination (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hα1sEq : α1s = -α := by
      have h1 : 2 * (α1s + α) * v = 0 := by linear_combination hD0_M1 - hD1_M1 + hβ0s + hβ1r
      have h2 : α1s + α = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hvNe)).resolve_left (by norm_num)
      linear_combination h2
    have hα1sAnti : star (U1s 0 0) * U1s 1 1 + star (U1s 1 1) * U1s 0 0 = 0 := by
      have hSt : star (U1s 1 1) * U1s 0 0 = star α1s := by simp only [α1s, star_mul', star_star]; ring
      have hSt0 : star (U0r 1 1) * U0r 0 0 = star α := by simp only [α, star_mul', star_star]; ring
      change α1s + star (U1s 1 1) * U1s 0 0 = 0
      rw [hSt, hα1sEq, star_neg, ← hSt0]; linear_combination -hαAnti
    have hTr1s : ((U1sᴴ * M0 * U1s) * M0).trace = 0 := hDiagM0Tr U1s hU1s01 hU1s10 hα1sAnti
    have hTrLHS : (((U0rᴴ * pauliZ * U0r + U1rᴴ * (Qᴴ * pauliZ * Q) * U1r) +
        Q * (U0sᴴ * pauliZ * U0s + U1sᴴ * (Qᴴ * pauliZ * Q) * U1s) * Qᴴ) * pauliZ).trace = 2 := by
      rw [hQZQ, h0rZ, h0sZ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hTrZZ]
      have hT1 : ((U1rᴴ * M0 * U1r) * pauliZ).trace = 0 := by
        calc ((U1rᴴ * M0 * U1r) * pauliZ).trace = (M0 * (U1r * pauliZ * U1rᴴ)).trace := by
              rw [Matrix.mul_assoc U1rᴴ M0 U1r, Matrix.mul_assoc U1rᴴ, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h1rZH, Matrix.mul_neg, Matrix.trace_neg, hTrM0Z, neg_zero]
      have hT2 : (Q * (-pauliZ) * Qᴴ * pauliZ).trace = 0 := by
        calc (Q * (-pauliZ) * Qᴴ * pauliZ).trace = (-(pauliZ * (Qᴴ * pauliZ * Q))).trace := by
              rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg]
              congr 1
              rw [Matrix.mul_assoc Q pauliZ Qᴴ, Matrix.mul_assoc Q, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQZQ, Matrix.trace_neg, hTrZM0, neg_zero]
      have hT3 : (Q * (U1sᴴ * M0 * U1s) * Qᴴ * pauliZ).trace = 0 := by
        calc (Q * (U1sᴴ * M0 * U1s) * Qᴴ * pauliZ).trace
            = ((U1sᴴ * M0 * U1s) * (Qᴴ * pauliZ * Q)).trace := by
              rw [Matrix.mul_assoc Q (U1sᴴ * M0 * U1s) Qᴴ, Matrix.mul_assoc Q, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQZQ, hTr1s]
      rw [hT1, hT2, hT3]; norm_num
    have hTrRHS : ((((sgn * 4 * x ^ 2 : ℝ) : ℂ) •
        (((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * x : ℝ) : ℂ) • M0)) * pauliZ).trace =
        ((sgn * 4 * (1 - c2) : ℝ) : ℂ) := by
      simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
        hTrZZ, hTrM0Z, smul_eq_mul, mul_zero, sub_zero]
      push_cast; rw [hxSqC]; ring
    have hEqC : ((sgn * 4 * (1 - c2) : ℝ) : ℂ) = 2 := by
      rw [← hTrRHS, ← hK]; exact hTrLHS
    have hEqR : sgn * 4 * (1 - c2) = 2 := by exact_mod_cast hEqC
    rcases hsgn with rfl | rfl <;> linarith
  · -- Branch 2: compute `(K * M0).trace = 2`!
    obtain ⟨_, _, h0rZ, _, _⟩ := hOffConj U0r hU0r hU0r00 hU0r11
    obtain ⟨_, _, _, h1sZH, _⟩ := hOffConj U1s hU1s hU1s00 hU1s11
    obtain ⟨n1r0, n1r1, _, _, _⟩ := hDiagConj U1r hU1r hU1r01 hU1r10
    obtain ⟨_, _, h0sZ, _, _⟩ := hDiagConj U0s hU0s hU0s01 hU0s10
    have hTr1r : ((U1rᴴ * M0 * U1r) * M0).trace = 0 :=
      hDiagM0Tr U1r hU1r01 hU1r10 (hSPhaseAnti _ _ n1r0 n1r1 hSp)
    have hTrLHS : (((U0rᴴ * pauliZ * U0r + U1rᴴ * (Qᴴ * pauliZ * Q) * U1r) +
        Q * (U0sᴴ * pauliZ * U0s + U1sᴴ * (Qᴴ * pauliZ * Q) * U1s) * Qᴴ) * M0).trace = 2 := by
      rw [hQZQ, h0rZ, h0sZ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg,
        hTrZM0, neg_zero, hTr1r]
      have hT2 : (Q * pauliZ * Qᴴ * M0).trace = 2 := by
        calc (Q * pauliZ * Qᴴ * M0).trace = (pauliZ * (Qᴴ * M0 * Q)).trace := by
              rw [Matrix.mul_assoc Q pauliZ Qᴴ, Matrix.mul_assoc Q, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = 2 := by rw [hQM0Q, hTrZZ]
      have hT3 : (Q * (U1sᴴ * M0 * U1s) * Qᴴ * M0).trace = 0 := by
        calc (Q * (U1sᴴ * M0 * U1s) * Qᴴ * M0).trace
            = ((U1sᴴ * M0 * U1s) * (Qᴴ * M0 * Q)).trace := by
              rw [Matrix.mul_assoc Q (U1sᴴ * M0 * U1s) Qᴴ, Matrix.mul_assoc Q, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = (M0 * (U1s * pauliZ * U1sᴴ)).trace := by
              rw [hQM0Q, Matrix.mul_assoc U1sᴴ M0 U1s, Matrix.mul_assoc U1sᴴ, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h1sZH, Matrix.mul_neg, Matrix.trace_neg, hTrM0Z, neg_zero]
      rw [hT2, hT3]; norm_num
    have hTrRHS : ((((sgn * 4 * x ^ 2 : ℝ) : ℂ) •
        (((1 - 2 * c2 * x ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * x * x : ℝ) : ℂ) • M0)) * M0).trace =
        -((sgn * 4 * c2 : ℝ) : ℂ) := by
      simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
        hTrZM0, hTrM0M0, smul_eq_mul, mul_zero, zero_sub]
      push_cast; ring_nf
      rw [show (x : ℂ) ^ 4 = ((x : ℂ) ^ 2) ^ 2 by ring, hxSqC]; ring
    have hEqC : -((sgn * 4 * c2 : ℝ) : ℂ) = 2 := by
      rw [← hTrRHS, ← hK]; exact hTrLHS
    have hEqR : -(sgn * 4 * c2) = 2 := by exact_mod_cast hEqC
    rcases hsgn with rfl | rfl <;> linarith

/-- **REGIME-2 PURE-ALICE FOUR-CASE CONTRADICTION (`c2 = 1/2`):**
Generalizes `m1_pure_alice_four_case_false` from `¬ ClockP 0 ∧ ¬ ClockP 1` to
`(ClockP 0 ∧ ¬ ClockP 1) ∨ (¬ ClockP 0 ∧ ClockP 1)` using `c2 = 1 / 2`! -/
private lemma c2_m1_pure_alice_false
    (LA0 LA1 UA M0 M1 : QMat)
    (hL0L : LA0ᴴ * LA0 = 1) (hL0R : LA0 * LA0ᴴ = 1)
    (hL1L : LA1ᴴ * LA1 = 1) (hL1R : LA1 * LA1ᴴ = 1)
    (hUL : UAᴴ * UA = 1) (hUR : UA * UAᴴ = 1)
    (hSim : LA1 = UA * LA0 * UAᴴ)
    (hReg2 :
      ((∃ w : ℂ, LA0ᴴ * pauliZ * LA0 = w • pauliZ) ∧ (∀ w : ℂ, LA1ᴴ * pauliZ * LA1 ≠ w • pauliZ)) ∨
      ((∀ w : ℂ, LA0ᴴ * pauliZ * LA0 ≠ w • pauliZ) ∧ (∃ w : ℂ, LA1ᴴ * pauliZ * LA1 = w • pauliZ)))
    (hM1H : M1ᴴ = M1) (hM1Sq : M1 * M1 = 1)
    (hM1AntiZ : M1 * pauliZ = -(pauliZ * M1))
    (hM0Def : M0 = Complex.I • (pauliZ * M1))
    (hS1 : LA0 * M1 * LA0ᴴ = -(LA1 * M1 * LA1ᴴ))
    (hSm1 : LA0ᴴ * M1 * LA0 = -(LA1ᴴ * M1 * LA1))
    (c2 : ℝ) (hc2Half : c2 = 1 / 2)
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
    rw [hM0Def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H, pauliZ_conjTranspose,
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
          pauliZ_conjTranspose, hM0H]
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
    · -- Case (0, 0): `LA0ᴴ * LA1 = (I * xt) • Z` (`xt^2 = 1`) forces `ClockP00 ↔ ClockP11`, contradicting `hReg2`!
      have hxt : xt ^ 2 = 1 := by nlinarith [hNormT, hyt]
      have hLA1Eq : LA1 = (Complex.I * (xt : ℂ)) • (LA0 * pauliZ) := by
        calc LA1 = LA0 * (LA0ᴴ * LA1) := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
          _ = LA0 * (Complex.I • ((xt : ℂ) • pauliZ + ((0 : ℝ) : ℂ) • M0)) := by rw [hQForm, hyt]
          _ = (Complex.I * (xt : ℂ)) • (LA0 * pauliZ) := by
                simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_smul, smul_smul]
      have hConjZ : LA1ᴴ * pauliZ * LA1 = pauliZ * (LA0ᴴ * pauliZ * LA0) * pauliZ := by
        have hNormC : star (Complex.I * (xt : ℂ)) * (Complex.I * (xt : ℂ)) = 1 := by
          simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
          have hxtC : (xt : ℂ) ^ 2 = 1 := by exact_mod_cast hxt
          linear_combination -(xt : ℂ) ^ 2 * Complex.I_mul_I + hxtC
        rw [hLA1Eq]
        calc ((Complex.I * (xt : ℂ)) • (LA0 * pauliZ))ᴴ * pauliZ * ((Complex.I * (xt : ℂ)) • (LA0 * pauliZ))
            = (star (Complex.I * (xt : ℂ)) * (Complex.I * (xt : ℂ))) •
                (pauliZ * (LA0ᴴ * pauliZ * LA0) * pauliZ) := by
                simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, pauliZ_conjTranspose,
                  Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Complex.I * (xt : ℂ)),
                  Matrix.mul_assoc]
          _ = pauliZ * (LA0ᴴ * pauliZ * LA0) * pauliZ := by rw [hNormC, one_smul]
      rcases hReg2 with ⟨⟨w, hw⟩, h11⟩ | ⟨h00, ⟨w, hw⟩⟩
      · apply h11 w
        rw [hConjZ, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
      · apply h00 w
        calc LA0ᴴ * pauliZ * LA0 = pauliZ * (pauliZ * (LA0ᴴ * pauliZ * LA0) * pauliZ) * pauliZ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc pauliZ pauliZ, pauliZ_sq, Matrix.one_mul, Matrix.mul_one]
          _ = pauliZ * (w • pauliZ) * pauliZ := by rw [← hConjZ, hw]
          _ = w • pauliZ := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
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
        have hC0 : ∃ u : ℂ, LA0ᴴ * pauliZ * LA0 = u • pauliZ := by
          refine ⟨-1, ?_⟩
          rw [hL0β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, mul_comm β (star β), hβNorm, one_smul, hM1AntiZ,
            Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one, neg_one_smul]
        have hL0Z : LA0 * pauliZ * LA0ᴴ = -pauliZ := by
          rw [hL0β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, hβNorm, one_smul, hM1AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one]
        have hL0M0 : LA0 * M0 * LA0ᴴ = -M0 := by
          rw [hL0β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, hβNorm, one_smul]
          have hM1M0 : M1 * M0 = -(M0 * M1) := by rw [hM0AntiM1, neg_neg]
          rw [hM1M0, Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one]
        have hKfwd01 : (LA0 * Kfwd * LA0ᴴ) 0 1 = 0 := h01
        dsimp only [Kfwd] at hKfwd01
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hL0Z, hL0M0, hc2Half] at hKfwd01
        have hM001_ne : M0 0 1 ≠ 0 := by
          have h1 : M0 0 1 = Complex.I * M1 0 1 := by
            rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
          have hM101 : M1 0 1 ≠ 0 := by
            intro h0
            have h10 : M1 1 0 = 0 := by
              have := congrFun (congrFun hM1H 1) 0; simp [Matrix.conjTranspose_apply, h0] at this; exact this.symm
            have hsq := congrFun (congrFun hM1Sq 0) 0
            simp [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, h0, h10] at hsq
          rw [h1]; exact mul_ne_zero Complex.I_ne_zero hM101
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_zero, mul_zero, zero_sub, mul_neg, neg_neg] at hKfwd01
        have hxtC : (xt : ℂ) * (yt : ℂ) = 0 := by
          have h1 : ((xt : ℂ) * (yt : ℂ)) * M0 0 1 = 0 := by push_cast at hKfwd01; linear_combination hKfwd01
          exact (mul_eq_zero.mp h1).resolve_right hM001_ne
        have hxt0 : xt = 0 := by
          have h1 := (mul_eq_zero.mp hxtC).resolve_right (Complex.ofReal_ne_zero.mpr hyt)
          exact Complex.ofReal_eq_zero.mp h1
        have hyt2 : yt ^ 2 = 1 := by nlinarith [hNormT, hxt0]
        have hLA1Z : LA1 = (β * (yt : ℂ)) • pauliZ := by
          have hM1M0 : M1 * M0 = (-Complex.I) • pauliZ := by
            calc M1 * M0 = -(M0 * M1) := by rw [hM0AntiM1, neg_neg]
              _ = (-Complex.I) • pauliZ := by rw [hM0M1, neg_smul]
          calc LA1 = LA0 * (LA0ᴴ * LA1) := by rw [← Matrix.mul_assoc, hL0R, Matrix.one_mul]
            _ = (β • M1) * (Complex.I • (((0 : ℝ) : ℂ) • pauliZ + (yt : ℂ) • M0)) := by rw [hQForm, hxt0, hL0β]
            _ = (β * Complex.I * (yt : ℂ)) • (M1 * M0) := by
                  simp only [Complex.ofReal_zero, zero_smul, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                  ring_nf
            _ = (β * (yt : ℂ)) • pauliZ := by
                  rw [hM1M0, smul_smul]; congr 1
                  linear_combination -(β * (yt : ℂ)) * Complex.I_mul_I
        have hC1 : ∃ u : ℂ, LA1ᴴ * pauliZ * LA1 = u • pauliZ := by
          refine ⟨1, ?_⟩
          have hNorm : star (β * (yt : ℂ)) * (β * (yt : ℂ)) = 1 := by
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            have hytC : (yt : ℂ) ^ 2 = 1 := by exact_mod_cast hyt2
            calc star β * (yt : ℂ) * (β * (yt : ℂ)) = (star β * β) * (yt : ℂ) ^ 2 := by ring
              _ = 1 := by rw [hβNorm, hytC, mul_one]
          rw [hLA1Z, Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, mul_comm (β * (yt : ℂ)), hNorm, one_smul, pauliZ_sq,
            Matrix.one_mul, one_smul]
        rcases hReg2 with ⟨_, h11⟩ | ⟨h00, _⟩
        · obtain ⟨u, hu⟩ := hC1; exact h11 u hu
        · obtain ⟨u, hu⟩ := hC0; exact h00 u hu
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
        have hC1 : ∃ u : ℂ, LA1ᴴ * pauliZ * LA1 = u • pauliZ := by
          refine ⟨-1, ?_⟩
          rw [hL1β, Matrix.conjTranspose_smul, hM1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, mul_comm β (star β), hβNorm, one_smul, hM1AntiZ,
            Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one, neg_one_smul]
        let Pm : QMat := LA1 * LA0ᴴ
        have hPmH : Pmᴴ = -Pm := by
          dsimp only [Pm]; rw [hPForm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, pauliZ_conjTranspose, hM0H,
            Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_smul]
        have hL0Eq : LA0 = β • (M1 * Pm) := by
          have hP1 : Pm * M1 = -(M1 * Pm) := hPAnti
          calc LA0 = Pmᴴ * LA1 := by dsimp only [Pm]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hL1L, Matrix.mul_one]
            _ = (-Pm) * (β • M1) := by rw [hPmH, hL1β]
            _ = β • (-(Pm * M1)) := by simp only [Matrix.neg_mul, Matrix.mul_smul, smul_neg]
            _ = β • (M1 * Pm) := by rw [hP1, neg_neg]
        have hPmZPm : Pmᴴ * pauliZ * Pm =
            ((xs ^ 2 - ys ^ 2 : ℝ) : ℂ) • pauliZ + ((2 * xs * ys : ℝ) : ℂ) • M0 := by
          have hZM0Z : pauliZ * M0 * pauliZ = -M0 := by
            rw [Matrix.mul_assoc, hM0AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
          have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; norm_num
          rw [hPmH]; dsimp only [Pm]; rw [hPForm]
          calc -(Complex.I • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) * pauliZ *
                (Complex.I • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0))
              = (-(Complex.I * Complex.I)) • (((xs : ℂ) • pauliZ + (ys : ℂ) • M0) * pauliZ *
                  ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) := by
                simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, smul_neg]
            _ = (((xs : ℂ) • (1 : QMat) - (ys : ℂ) • (pauliZ * M0)) * ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) := by
                rw [hI, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, pauliZ_sq,
                  hM0AntiZ, smul_neg, sub_eq_add_neg]
            _ = _ := by
                simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                  hZM0Z, Matrix.mul_assoc pauliZ M0 M0, hM0Sq, Matrix.mul_one]
                ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
                push_cast; ring
        have hPmM0Pm : Pmᴴ * M0 * Pm =
            ((2 * xs * ys : ℝ) : ℂ) • pauliZ + ((ys ^ 2 - xs ^ 2 : ℝ) : ℂ) • M0 := by
          have hZM0Z : pauliZ * M0 * pauliZ = -M0 := by
            rw [Matrix.mul_assoc, hM0AntiZ, Matrix.mul_neg, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
          have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; norm_num
          rw [hPmH]; dsimp only [Pm]; rw [hPForm]
          calc -(Complex.I • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) * M0 *
                (Complex.I • ((xs : ℂ) • pauliZ + (ys : ℂ) • M0))
              = (-(Complex.I * Complex.I)) • (((xs : ℂ) • pauliZ + (ys : ℂ) • M0) * M0 *
                  ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) := by
                simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, smul_neg]
            _ = (((xs : ℂ) • (pauliZ * M0) + (ys : ℂ) • (1 : QMat)) * ((xs : ℂ) • pauliZ + (ys : ℂ) • M0)) := by
                rw [hI, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hM0Sq]
            _ = _ := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                  hZM0Z, Matrix.mul_assoc pauliZ M0 M0, hM0Sq, Matrix.mul_one]
                ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
                push_cast; ring
        have hM1ZM1 : M1 * pauliZ * M1 = -pauliZ := by
          rw [hM1AntiZ, Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one]
        have hM1M0M1 : M1 * M0 * M1 = -M0 := by
          have h1 : M1 * M0 = -(M0 * M1) := by rw [hM0AntiM1, neg_neg]
          rw [h1, Matrix.neg_mul, Matrix.mul_assoc, hM1Sq, Matrix.mul_one]
        have hL0HZ : LA0ᴴ * pauliZ * LA0 = -(Pmᴴ * pauliZ * Pm) := by
          rw [hL0Eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H]
          calc (star β • (Pmᴴ * M1)) * pauliZ * (β • (M1 * Pm))
              = (star β * β) • (Pmᴴ * (M1 * pauliZ * M1) * Pm) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm β (star β), Matrix.mul_assoc]
            _ = -(Pmᴴ * pauliZ * Pm) := by
                  rw [hβNorm, one_smul, hM1ZM1, Matrix.mul_neg, Matrix.neg_mul]
        have hL0HM0 : LA0ᴴ * M0 * LA0 = -(Pmᴴ * M0 * Pm) := by
          rw [hL0Eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H]
          calc (star β • (Pmᴴ * M1)) * M0 * (β • (M1 * Pm))
              = (star β * β) • (Pmᴴ * (M1 * M0 * M1) * Pm) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm β (star β), Matrix.mul_assoc]
            _ = -(Pmᴴ * M0 * Pm) := by
                  rw [hβNorm, one_smul, hM1M0M1, Matrix.mul_neg, Matrix.neg_mul]
        let Kbwd : QMat := ((1 - 2 * c2 * xs ^ 2 : ℝ) : ℂ) • pauliZ - ((2 * c2 * xs * ys : ℝ) : ℂ) • M0
        have hBwd01 : (LA0ᴴ * Kbwd * LA0) 0 1 = 0 := (hBwdDiag xs ys hPForm hNormS hys).1
        dsimp only [Kbwd] at hBwd01
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hL0HZ, hL0HM0, hPmZPm, hPmM0Pm, hc2Half] at hBwd01
        have hM001_ne : M0 0 1 ≠ 0 := by
          have h1 : M0 0 1 = Complex.I * M1 0 1 := by
            rw [hM0Def]; simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
          have hM101 : M1 0 1 ≠ 0 := by
            intro h0
            have h10 : M1 1 0 = 0 := by
              have := congrFun (congrFun hM1H 1) 0; simp [Matrix.conjTranspose_apply, h0] at this; exact this.symm
            have hsq := congrFun (congrFun hM1Sq 0) 0
            simp [Matrix.mul_apply, Fin.sum_univ_two, hM100.1, h0, h10] at hsq
          rw [h1]; exact mul_ne_zero Complex.I_ne_zero hM101
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add] at hBwd01
        have hNormSC : (xs : ℂ) ^ 2 + (ys : ℂ) ^ 2 = 1 := by exact_mod_cast hNormS
        have hxsC : (xs : ℂ) * (ys : ℂ) = 0 := by
          have h1 : -((xs : ℂ) * (ys : ℂ)) * M0 0 1 = 0 := by
            push_cast at hBwd01
            linear_combination hBwd01 - (xs : ℂ) * (ys : ℂ) * M0 0 1 * hNormSC
          exact neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hM001_ne)
        have hxs0 : xs = 0 := by
          have h1 := (mul_eq_zero.mp hxsC).resolve_right (Complex.ofReal_ne_zero.mpr hys)
          exact Complex.ofReal_eq_zero.mp h1
        have hys2 : ys ^ 2 = 1 := by nlinarith [hNormS, hxs0]
        have hLA0Z : LA0 = (β * (ys : ℂ)) • pauliZ := by
          have hM1M0 : M1 * M0 = (-Complex.I) • pauliZ := by
            calc M1 * M0 = -(M0 * M1) := by rw [hM0AntiM1, neg_neg]
              _ = (-Complex.I) • pauliZ := by rw [hM0M1, neg_smul]
          calc LA0 = β • (M1 * Pm) := hL0Eq
            _ = β • (M1 * (Complex.I • (((0 : ℝ) : ℂ) • pauliZ + (ys : ℂ) • M0))) := by
                  dsimp only [Pm]; rw [hPForm, hxs0]
            _ = (β * Complex.I * (ys : ℂ)) • (M1 * M0) := by
                  simp only [Complex.ofReal_zero, zero_smul, zero_add, Matrix.mul_smul, smul_smul]; ring_nf
            _ = (β * (ys : ℂ)) • pauliZ := by
                  rw [hM1M0, smul_smul]; congr 1
                  linear_combination -(β * (ys : ℂ)) * Complex.I_mul_I
        have hC0 : ∃ u : ℂ, LA0ᴴ * pauliZ * LA0 = u • pauliZ := by
          refine ⟨1, ?_⟩
          have hNorm : star (β * (ys : ℂ)) * (β * (ys : ℂ)) = 1 := by
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            have hysC : (ys : ℂ) ^ 2 = 1 := by exact_mod_cast hys2
            calc star β * (ys : ℂ) * (β * (ys : ℂ)) = (star β * β) * (ys : ℂ) ^ 2 := by ring
              _ = 1 := by rw [hβNorm, hysC, mul_one]
          rw [hLA0Z, Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, mul_comm (β * (ys : ℂ)), hNorm, one_smul, pauliZ_sq,
            Matrix.one_mul, one_smul]
        rcases hReg2 with ⟨_, h11⟩ | ⟨h00, _⟩
        · obtain ⟨u, hu⟩ := hC1; exact h11 u hu
        · obtain ⟨u, hu⟩ := hC0; exact h00 u hu

/-- **REGIME-2 SPLIT-ORDER `edgeCount = 2` NO-SPLIT CLOSURE (`False`!):**
When `e ⊆ ord 0`, `f ⊆ ord 1`, and `(ClockP00 ∧ ¬ ClockP11) ∨ (¬ ClockP00 ∧ ClockP11)`,
NO splitting gate `g` (`tP, tQ, tR ≠ 0`, `ZeroOffPhaseA ctx h (g * g)`) can exist! -/
private theorem c2_edge2_split_order_no_split
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroGG : ZeroOffPhaseA ctx h (g * g))
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (hReg2 :
      ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
        (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
      ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
        (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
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
      rw [hM0Def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM1H, pauliZ_conjTranspose,
        Complex.star_def, Complex.conj_I, hM1AntiZ, smul_neg, neg_smul, neg_neg]
    have hPmH : Pmᴴ = -Pm := by
      dsimp only [Pm]
      rw [hPm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, pauliZ_conjTranspose, hM0H, Complex.star_def, Complex.conj_I,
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
  have hc2Half : c2 = 1 / 2 :=
    c2_m1_c2_eq_half U0r U1r U0s U1s M0 M1 M1p c2 hU0r hU1r hU0s hU1s hDich hc2Lo hc2Hi
      hM1H hM1Sq hM1AntiZ hM0Def hDiff0 hDiff1 hKForm
  exact c2_m1_pure_alice_false (ctx.LA 0) (ctx.LA 1) UA M0 M1
    (ctx.hLA_unit 0).1 (ctx.hLA_unit 0).2 (ctx.hLA_unit 1).1 (ctx.hLA_unit 1).2
    hUL hUR hSim hReg2 hM1H hM1Sq hM1AntiZ hM0Def hLink3a.1 hLink3b.1
    c2 hc2Half hFwdDiag hBwdDiag

/-- Generic `edgeCount = 2` `ZeroOffPhaseA` + `hBareAll` + `hBranch` → `False` (zero clock restriction!). -/
private theorem c2_edge2_bare_false_of_branch
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian c).card ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)
    (hBranch :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) :
    False := by
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  by_cases hActB : ∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB
  · obtain ⟨gB, hgB, hAct⟩ := hActB
    have hLetters : ∀ l ∈ wordLetters, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWordMem l hl
      cases l with
      | siteA gA =>
        have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hMem).1
        have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
        have hgAH : localLiftA gAᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hMem
        have hSiteInter (S₁ S₂ : Finset (Bus B)) :
            siteSupport S₁ * siteSupport S₂ = siteSupport (S₁ ∩ S₂) := by
          simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
            Matrix.diagonal_mul_diagonal]
          congr 2; funext k; by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]
        have hSiteTr (S : Finset (Bus B)) : (siteSupport S).trace = (2 : ℂ) * (S.card : ℂ) := by
          simp only [siteSupport, Matrix.trace_kronecker, mediatorSupportProj, Matrix.trace_diagonal,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [show (1 : QMat).trace = 2 by simp [Matrix.trace]]
        have hTwoEdge (c : GraphComp h.H h.hermitian) (hc2 : (compSet h.H h.hermitian c).card = 2) :
            ∃ d : GraphComp h.H h.hermitian, (compSet h.H h.hermitian d).card = 2 ∧
              gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport (compSet h.H h.hermitian d) := by
          obtain ⟨S, hScard, hSmap⟩ := hBareAll gA hMem c
          rw [hc2] at hScard
          obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hScard
          by_cases hHuv : h.H u v ≠ 0
          · let d := compOf h.H h.hermitian u
            have huD : u ∈ compSet h.H h.hermitian d := by simp [d, compSet]
            have hvD : v ∈ compSet h.H h.hermitian d := by
              have hEq := (compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv, hHuv⟩)
              simp [compSet, d, hEq.symm]
            have hSub : S ⊆ compSet h.H h.hermitian d := by
              intro x hx; rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hLe := Finset.card_le_card hSub; have hSm := h.small d
            have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
            exact ⟨d, hd2, (Finset.eq_of_subset_of_card_le hSub (by omega)) ▸ hSmap⟩
          · push_neg at hHuv; exfalso
            let du := compOf h.H h.hermitian u; let dv := compOf h.H h.hermitian v
            have hdu_ne_dv : du ≠ dv := by
              intro hEq
              have hvDu : v ∈ compSet h.H h.hermitian du := by simp [compSet, du, hEq, dv]
              have huDu : u ∈ compSet h.H h.hermitian du := by simp [compSet, du]
              rcases small_component_vertices h.H h.hermitian du (h.small du) with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
              · exact huv ((by simpa [hw] using huDu : u = w).trans (by simpa [hw] using hvDu : v = w).symm)
              · have hu1 : u = a ∨ u = b := by simpa [hCab] using huDu
                have hv1 : v = a ∨ v = b := by simpa [hCab] using hvDu
                rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
                · exact huv rfl
                · exact hHab hHuv
                · have hSym : h.H u v = star (h.H v u) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq u) v).symm
                  rw [hSym, star_eq_zero] at hHuv; exact hHab hHuv
                · exact huv rfl
            have hInterU : S ∩ compSet h.H h.hermitian du = {u} := by
              ext x; simp only [Finset.mem_inter, hSuv, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · rfl
                · exact (hdu_ne_dv (Finset.mem_filter.mp hx).2.symm).elim
              · rintro rfl; exact ⟨Or.inl rfl, by simp [du, compSet]⟩
            have hInterV : S ∩ compSet h.H h.hermitian dv = {v} := by
              ext x; simp only [Finset.mem_inter, hSuv, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · exact (hdu_ne_dv (Finset.mem_filter.mp hx).2).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp [dv, compSet]⟩
            obtain ⟨Tu, _, hTu⟩ := hBareAll gAᴴ hgAH du
            obtain ⟨Tv, _, hTv⟩ := hBareAll gAᴴ hgAH dv
            have hConjSub (d : GraphComp h.H h.hermitian) (Td : Finset (Bus B))
                (hTd : gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA = siteSupport Td) :
                gAᴴ * siteSupport (S ∩ compSet h.H h.hermitian d) * gA =
                  siteSupport (compSet h.H h.hermitian c ∩ Td) := by
              calc
                gAᴴ * siteSupport (S ∩ compSet h.H h.hermitian d) * gA
                    = (gAᴴ * siteSupport S * gA) * (gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA) := by
                      rw [← hSiteInter]; simp only [Matrix.mul_assoc]
                      rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
                _ = siteSupport (compSet h.H h.hermitian c) * siteSupport Td := by
                      rw [← hSmap, hTd]; simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
                      rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
                _ = siteSupport (compSet h.H h.hermitian c ∩ Td) := hSiteInter _ _
            have hBackU := hConjSub du Tu (by simpa [Matrix.conjTranspose_conjTranspose] using hTu)
            rw [hInterU] at hBackU
            have hBackV := hConjSub dv Tv (by simpa [Matrix.conjTranspose_conjTranspose] using hTv)
            rw [hInterV] at hBackV
            have hCardU : (compSet h.H h.hermitian c ∩ Tu).card = 1 := by
              have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tu)).trace =
                  (siteSupport ({u} : Finset (Bus B))).trace := by
                rw [← hBackU, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
              rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
              have hEqC : ((compSet h.H h.hermitian c ∩ Tu).card : ℂ) = (1 : ℂ) :=
                mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
              exact_mod_cast hEqC
            have hCardV : (compSet h.H h.hermitian c ∩ Tv).card = 1 := by
              have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tv)).trace =
                  (siteSupport ({v} : Finset (Bus B))).trace := by
                rw [← hBackV, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
              rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
              have hEqC : ((compSet h.H h.hermitian c ∩ Tv).card : ℂ) = (1 : ℂ) :=
                mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
              exact_mod_cast hEqC
            obtain ⟨iu, hiuEq⟩ := Finset.card_eq_one.mp hCardU
            obtain ⟨iv, hivEq⟩ := Finset.card_eq_one.mp hCardV
            rw [hiuEq] at hBackU; rw [hivEq] at hBackV
            have hiuC : iu ∈ compSet h.H h.hermitian c := (Finset.mem_inter.mp (by rw [hiuEq]; simp)).1
            have hivC : iv ∈ compSet h.H h.hermitian c := (Finset.mem_inter.mp (by rw [hivEq]; simp)).1
            have hiu_ne_iv : iu ≠ iv := by
              intro hEq; subst hEq
              have hEqSite : siteSupport ({u} : Finset (Bus B)) = siteSupport ({v} : Finset (Bus B)) := by
                calc
                  siteSupport ({u} : Finset (Bus B))
                      = gA * (gAᴴ * siteSupport ({u} : Finset (Bus B)) * gA) * gAᴴ := by
                        simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                        rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
                  _ = gA * (gAᴴ * siteSupport ({v} : Finset (Bus B)) * gA) * gAᴴ := by rw [hBackU, ← hBackV]
                  _ = siteSupport ({v} : Finset (Bus B)) := by
                        simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                        rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
              have hu0 := congrFun (congrFun hEqSite (0, u)) (0, u)
              simp [siteSupport, mediatorSupportProj, huv] at hu0
            have hHiuiv : h.H iu iv ≠ 0 := by
              rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
              · rw [hw, Finset.card_singleton] at hc2; omega
              · have h1 : iu = a ∨ iu = b := by simpa [hCab] using hiuC
                have h2 : iv = a ∨ iv = b := by simpa [hCab] using hivC
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact (hiu_ne_iv rfl).elim
                · exact hHab
                · have hSym : h.H iu iv = star (h.H iv iu) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq iu) iv).symm
                  rw [hSym]; exact star_ne_zero.mpr hHab
                · exact (hiu_ne_iv rfl).elim
            obtain ⟨hColU, hUuL⟩ := siteSupport_singleton_eq_implies_monomial_column gAᴴ
              (by simpa using hgAR) u iu (by simpa [Matrix.conjTranspose_conjTranspose] using hBackU)
            let Uu : QMat := fun a b => gAᴴ (a, iu) (b, u)
            obtain ⟨hColV, hUvL⟩ := siteSupport_singleton_eq_implies_monomial_column gAᴴ
              (by simpa using hgAR) v iv (by simpa [Matrix.conjTranspose_conjTranspose] using hBackV)
            let Uv : QMat := fun a b => gAᴴ (a, iv) (b, v)
            have hSwapSwap : ctx.swap.swap = ctx := by cases ctx; rfl
            have hgAH_B : localLiftB gAᴴ ∈ ctx.swap.G := by
              apply (liftA_mem_swap_iff ctx.swap gAᴴ).mp; simpa only [hSwapSwap] using hgAH
            exact r3_opposite_two_column_preserves_active_edge ctx.swap h.H h.hermitian
              h.diagonal_zero h.nonzero hKswap h.lamB h.hloB h.hhiB h.sliceB
              gB gAᴴ ((liftA_mem_swap_iff ctx gB).mpr hgB) hgAH_B hAct
              u v iu iv Uu Uv hUuL hUvL hColU hColV hHiuiv hHuv
        let V2 := {c : GraphComp h.H h.hermitian // (compSet h.H h.hermitian c).card = 2}
        have hChoice : ∀ c : V2, ∃ d : V2,
            gA * siteSupport (compSet h.H h.hermitian c.1) * gAᴴ = siteSupport (compSet h.H h.hermitian d.1) := by
          intro c; obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c.1 c.2; exact ⟨⟨d, hd2⟩, hdMap⟩
        choose fV hfV using hChoice
        have hfV_inj : Function.Injective fV := by
          intro c₁ c₂ hEq
          have hEqConj : gA * siteSupport (compSet h.H h.hermitian c₁.1) * gAᴴ =
              gA * siteSupport (compSet h.H h.hermitian c₂.1) * gAᴴ := by rw [hfV c₁, hEq, ← hfV c₂]
          have hSetEq := support_injective gA hgAU hEqConj
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (compSet h.H h.hermitian c₁.1).card by omega)
          have hw2 : w ∈ compSet h.H h.hermitian c₂.1 := hSetEq ▸ hw
          exact Subtype.ext ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw2).2)
        have hfV_surj : Function.Surjective fV := Finite.injective_iff_surjective.mp hfV_inj
        intro c
        rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
        · obtain ⟨S, hScard, hSmap⟩ := hBareAll gA hMem c
          rw [hw, Finset.card_singleton] at hScard
          obtain ⟨z, hSz⟩ := Finset.card_eq_one.mp hScard
          let d := compOf h.H h.hermitian z
          have hdCard : (compSet h.H h.hermitian d).card = 1 := by
            have hPos : 0 < (compSet h.H h.hermitian d).card := Finset.card_pos.mpr ⟨z, by simp [d, compSet]⟩
            have hLe := h.small d
            by_contra hNe1
            have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
            obtain ⟨c', hc'⟩ := hfV_surj ⟨d, hd2⟩
            have hCne : c ≠ c'.1 := by
              intro hEq; have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
              rw [hEq, c'.2] at hc1; omega
            have hProd0 : siteSupport (compSet h.H h.hermitian c) *
                siteSupport (compSet h.H h.hermitian c'.1) = 0 := by
              rw [hSiteInter]
              have hDisj : compSet h.H h.hermitian c ∩ compSet h.H h.hermitian c'.1 = ∅ := by
                ext k; simp only [Finset.mem_inter, compSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.notMem_empty, iff_false, not_and]
                intro h1 h2; exact hCne (h1.symm.trans h2)
              rw [hDisj]; ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [siteSupport, mediatorSupportProj]
            have hConj0 : siteSupport S * siteSupport (compSet h.H h.hermitian d) = 0 := by
              have hEqD : gA * siteSupport (compSet h.H h.hermitian c'.1) * gAᴴ =
                  siteSupport (compSet h.H h.hermitian d) := by simpa only [hc'] using hfV c'
              rw [← hSmap, ← hEqD]
              calc
                gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ *
                    (gA * siteSupport (compSet h.H h.hermitian c'.1) * gAᴴ)
                    = gA * (siteSupport (compSet h.H h.hermitian c) *
                        ((gAᴴ * gA) * siteSupport (compSet h.H h.hermitian c'.1))) * gAᴴ := by
                      simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hgAU, Matrix.one_mul, hProd0, Matrix.mul_zero, Matrix.zero_mul]
            have hzEntry := congrFun (congrFun hConj0 (0, z)) (0, z)
            have hzS : z ∈ S := by rw [hSz]; simp
            have hzD : z ∈ compSet h.H h.hermitian d := by simp [d, compSet]
            simp only [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
              Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
              Matrix.diagonal_apply_eq, hzS, hzD, ↓reduceIte, mul_one, Matrix.zero_apply] at hzEntry
            exact one_ne_zero hzEntry
          have hSd : S = compSet h.H h.hermitian d :=
            Finset.eq_of_subset_of_card_le (fun k hk => by rw [hSz, Finset.mem_singleton] at hk; subst hk; simp [d, compSet])
              (by rw [hdCard, hSz, Finset.card_singleton])
          exact ⟨d, by rw [hdCard, hw, Finset.card_singleton], by rw [← hSd]; exact hSmap⟩
        · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
          obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c hc2
          exact ⟨d, hd2.trans hc2.symm, hdMap⟩
      | siteB gB' =>
        exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
          hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
          gB ((liftA_mem_swap_iff ctx gB).mpr hgB) hAct gB' ((liftA_mem_swap_iff ctx gB').mpr hMem)
    have hTperm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian c') := by
      intro c
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
      exact ⟨d, by rwa [← hWordT]⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hTperm
  · push_neg at hActB
    rcases hBranch with ⟨gB, hgB, hAct⟩ | ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ | hAllA
    · exact (hAct (hActB gB hgB)).elim
    · have hEdgeNonZ := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2
      have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
          siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 :=
        fun i j hij h0 => hEdgeNonZ i j hij 0 (by simpa using h0)
      obtain ⟨c1, c2, hc12, hE2eq⟩ := Finset.card_eq_two.mp (show (EdgeComponents h.H h.hermitian).card = 2 from hTwo)
      have hc1_2 : (compSet h.H h.hermitian c1).card = 2 :=
        (Finset.mem_filter.mp (show c1 ∈ EdgeComponents h.H h.hermitian by rw [hE2eq]; simp)).2
      have hc2_2 : (compSet h.H h.hermitian c2).card = 2 :=
        (Finset.mem_filter.mp (show c2 ∈ EdgeComponents h.H h.hermitian by rw [hE2eq]; simp)).2
      obtain ⟨p1, hp1c⟩ := phasePair_of_card_two h.H h.hermitian c1 hc1_2
      obtain ⟨p2, hp2c⟩ := phasePair_of_card_two h.H h.hermitian c2 hc2_2
      have hDiffComp : compOf h.H h.hermitian (PhasePair.u p1) ≠ compOf h.H h.hermitian (PhasePair.u p2) := by
        have h1 : PhasePair.u p1 ∈ compSet h.H h.hermitian (PhasePair.comp p1) := by rw [PhasePair.vertices p1]; simp
        have h2 : PhasePair.u p2 ∈ compSet h.H h.hermitian (PhasePair.comp p2) := by rw [PhasePair.vertices p2]; simp
        rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hp1c, hp2c]
        exact hc12
      have hLetters : ∀ l ∈ wordLetters, match l with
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
          exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem
            O hEdgeNz (hRegime1 (gA₀ * gAᴴ) hProdMem) (hBareAll gA hMem)
            (fun d => by
              obtain ⟨T, hTcard, hTmap⟩ := hBareAll gAᴴ hgAH d
              exact ⟨T, hTcard, by simpa only [Matrix.conjTranspose_conjTranspose] using hTmap⟩)
        | siteB gB =>
          have hMemS : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hMemS).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              (PhasePair.u p1) (PhasePair.v p1) (PhasePair.u p2) (PhasePair.v p2)
              (PhasePair.edge p1) (PhasePair.edge p2) hDiffComp gB hMemS (hActB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
      have hTperm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
          ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
            wholeCompProj (compSet h.H h.hermitian c') := by
        intro c
        obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
        exact ⟨d, by rwa [← hWordT]⟩
      exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small A f hWeighted hTperm
    · exact false_of_eq_tilted_ge2_both_inactive ctx h (by omega) wordLetters hWordMem hWordT
        hAllA hActB

/-- **REGIME-2 `edgeCount = 2` SPLIT-ORDER (`1` `c0`-edge + `1` `c1`-edge) CLOSURE UNDER `ZeroOffPhaseA + hBranch`:** -/
theorem c2_edge2_split_order_false_of_branch
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hExOrd0 : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 = 0)
    (hExOrd1 : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 = 1)
    (hReg2 :
      ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
        (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
      ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
        (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hBranch :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) :
    False := by
  have hEdgeOrd (e : PhasePair h.H h.hermitian) :
      ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = (PhasePair.u e).1 := by
    intro z hz
    rw [PhasePair.vertices e] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact (hAllSame _ _ (PhasePair.edge e)).symm
  have hOppOrd (e1 e2 : PhasePair h.H h.hermitian) (he12 : PhasePair.comp e1 ≠ PhasePair.comp e2) :
      (PhasePair.u e1).1 ≠ (PhasePair.u e2).1 := by
    intro hEq
    have hE2eq : EdgeComponents h.H h.hermitian = {PhasePair.comp e1, PhasePair.comp e2} := by
      have hSub : ({PhasePair.comp e1, PhasePair.comp e2} : Finset (GraphComp h.H h.hermitian)) ⊆
          EdgeComponents h.H h.hermitian := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        simp only [EdgeComponents, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with rfl | rfl
        · rw [PhasePair.vertices e1, Finset.card_pair (PhasePair.distinct e1)]
        · rw [PhasePair.vertices e2, Finset.card_pair (PhasePair.distinct e2)]
      exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair he12]; exact hTwo.le)).symm
    have hAllSameOrd (x y : Bus B) (hxy : h.H x y ≠ 0) : x.1 = (PhasePair.u e1).1 := by
      let cx := compOf h.H h.hermitian x
      have hne : x ≠ y := fun h0 => hxy (h0 ▸ h.diagonal_zero x)
      have hx2 : (compSet h.H h.hermitian cx).card = 2 := by
        have hSub : ({x, y} : Finset (Bus B)) ⊆ compSet h.H h.hermitian cx := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · simp [cx, compSet]
          · simp [cx, compSet, (compOf_eq_iff h.H h.hermitian z x).mpr
              (Relation.ReflTransGen.single ⟨hne.symm, by
                have := congrFun (congrFun h.hermitian z) x
                simp only [Matrix.conjTranspose_apply] at this; rw [← this]; exact star_ne_zero.mpr hxy⟩)]
        have hLe := Finset.card_le_card hSub; rw [Finset.card_pair hne] at hLe
        have hSm := h.small cx; omega
      have hIn : cx ∈ EdgeComponents h.H h.hermitian := by
        simp [EdgeComponents, hx2]
      rw [hE2eq, Finset.mem_insert, Finset.mem_singleton] at hIn
      have hxMem : x ∈ compSet h.H h.hermitian cx := by simp [cx, compSet]
      rcases hIn with h1 | h2
      · rw [h1] at hxMem; exact hEdgeOrd e1 x hxMem
      · rw [h2] at hxMem; exact (hEdgeOrd e2 x hxMem).trans hEq.symm
    obtain ⟨a0, b0, h0, ha0⟩ := hExOrd0
    obtain ⟨a1, b1, h1, ha1⟩ := hExOrd1
    have h01 : (0 : Qubit) = 1 := ha0.symm.trans ((hAllSameOrd a0 b0 h0).trans ((hAllSameOrd a1 b1 h1).symm.trans ha1))
    exact absurd h01 (by decide)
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
    have hOpp := hOppOrd e1 e2 he12
    rcases qubit_eq_zero_or_one (PhasePair.u e1).1 with hu1 | hu1 <;>
      rcases qubit_eq_zero_or_one (PhasePair.u e2).1 with hu2 | hu2
    · exact (hOpp (hu1.trans hu2.symm)).elim
    · exact c2_edge2_split_order_no_split ctx h g hg hZeroGG e1 e2 he12
        (fun z hz => (hEdgeOrd e1 z hz).trans hu1) (fun z hz => (hEdgeOrd e2 z hz).trans hu2)
        hReg2 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
        hPForm hQForm hRForm
    · -- Swap `e1` (order 1) ↔ `e2` (order 0):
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
      exact c2_edge2_split_order_no_split ctx h g hg hZeroGG e2 e1 he12.symm
        (fun z hz => (hEdgeOrd e2 z hz).trans hu2) (fun z hz => (hEdgeOrd e1 z hz).trans hu1)
        hReg2 P2 R Q hP2H hP2I hRH hRI hRT hQH hQI hQT hP2Map hR hQ
        dP2 dR dQ (-tP) tR tQ (neg_ne_zero.mpr htP) htR htQ hP2Form hRForm hQForm
    · exact (hOpp (hu1.trans hu2.symm)).elim
  exact c2_edge2_bare_false_of_branch ctx h wordLetters hWordMem hWordT A f hWeighted hTwo
    hZeroAll hBareAll hBranch

/-- **SINGLETON PRESERVATION ON `2 ≤ edgeCount` UNDER `ZeroOffPhaseA` + (`Active Bob ∨ hNonZ`):**
ZERO `no_split` needed! Every `gA ∈ ctx.G` maps every isolated vertex `x` to an isolated vertex `y`! -/
private lemma c2_zeroOff_ge2_alice_singleton_stays_singleton
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hActOrNonZ :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ))
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (x : Bus B) (hxIso : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1) :
    ∃ y : Bus B, (compSet h.H h.hermitian (compOf h.H h.hermitian y)).card = 1 ∧
      gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ = siteSupport ({y} : Finset (Bus B)) := by
  have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hxIso
    have hxIn : x ∈ ({w} : Finset (Bus B)) := hw ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
    rw [Finset.mem_singleton] at hxIn; rw [hw, hxIn]
  obtain ⟨y, hyMap⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA (hZeroAll gA hgA)
    (compOf h.H h.hermitian x) hxIso
  rw [hxSet] at hyMap
  have hgAL : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAL
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  have hxNoEdge : ∀ w : Bus B, h.H x w = 0 := by
    intro w; by_contra hne
    have hxw : x ≠ w := fun eq => hne (eq ▸ h.diagonal_zero x)
    have hEq : compOf h.H h.hermitian w = compOf h.H h.hermitian x :=
      (compOf_eq_iff h.H h.hermitian w x).mpr (Relation.ReflTransGen.single ⟨hxw.symm, by
        have := congrFun (congrFun h.hermitian w) x
        simp only [Matrix.conjTranspose_apply] at this; rw [← this]; exact star_ne_zero.mpr hne⟩)
    have hwIn : w ∈ ({x} : Finset (Bus B)) := hxSet ▸ (by simp [compSet, hEq])
    rw [Finset.mem_singleton] at hwIn; exact hxw hwIn.symm
  refine ⟨y, ?_, hyMap⟩
  by_contra hNotIso
  have hyPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian y)).card :=
    Finset.card_pos.mpr ⟨y, by simp [compSet]⟩
  have hySm := h.small (compOf h.H h.hermitian y)
  have hyCard2 : (compSet h.H h.hermitian (compOf h.H h.hermitian y)).card = 2 := by omega
  rcases small_component_vertices h.H h.hermitian (compOf h.H h.hermitian y) hySm with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
  · rw [hw, Finset.card_singleton] at hyCard2; omega
  have hyIn : y ∈ ({a, b} : Finset (Bus B)) := hCab ▸ (by simp [compSet])
  have ⟨z, hyz, hHyz, hSyz⟩ : ∃ z : Bus B, y ≠ z ∧ h.H y z ≠ 0 ∧
      compSet h.H h.hermitian (compOf h.H h.hermitian y) = {y, z} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyIn
    rcases hyIn with rfl | rfl
    · exact ⟨b, hab, hHab, hCab⟩
    · refine ⟨a, hab.symm, ?_, by rw [Finset.pair_comm]; exact hCab⟩
      have := congrFun (congrFun h.hermitian y) a
      simp only [Matrix.conjTranspose_apply] at this; rw [← this]; exact star_ne_zero.mpr hHab
  rcases hActOrNonZ with ⟨kB, hkB, hActB⟩ | ⟨gA₀, O, u₀, v₀, hgA₀, huv₀, hNotZ⟩
  · -- Active Bob: `gAᴴ * siteSupport {y, z} * gA = onSite Q`, subtract `siteSupport {x}` → trace 1 < 2 → bare `{w}` → contradicts `r3_opposite_two_column_preserves_active_edge`!
    have hCutYZ : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ ({y, z} : Finset (Bus B)) ∧ m2 ∉ ({y, z} : Finset (Bus B)) ∨
         m1 ∉ ({y, z} : Finset (Bus B)) ∧ m2 ∈ ({y, z} : Finset (Bus B))) →
        siteBlock (gAᴴᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) m1 m2 = 0 := by
      intro O m1 m2 hSide
      have hne : m1 ≠ m2 := by
        rintro rfl
        rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 h1
        · exact h1 h2
      have hOff : h.H m1 m2 = 0 := by
        by_contra hneH
        rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hm1C : m1 ∈ compSet h.H h.hermitian (compOf h.H h.hermitian y) := by rw [hSyz]; exact h1
          have hm2Eq : compOf h.H h.hermitian m2 = compOf h.H h.hermitian m1 :=
            (compOf_eq_iff h.H h.hermitian m2 m1).mpr (Relation.ReflTransGen.single ⟨hne.symm, by
              have := congrFun (congrFun h.hermitian m2) m1
              simp only [Matrix.conjTranspose_apply] at this; rw [← this]; exact star_ne_zero.mpr hneH⟩)
          have hm2C : m2 ∈ compSet h.H h.hermitian (compOf h.H h.hermitian y) := by
            simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm1C ⊢
            exact hm2Eq.trans hm1C
          rw [hSyz] at hm2C; exact h2 hm2C
        · have hm2C : m2 ∈ compSet h.H h.hermitian (compOf h.H h.hermitian y) := by rw [hSyz]; exact h2
          have hm1Eq : compOf h.H h.hermitian m1 = compOf h.H h.hermitian m2 :=
            (compOf_eq_iff h.H h.hermitian m1 m2).mpr (Relation.ReflTransGen.single ⟨hne, hneH⟩)
          have hm1C : m1 ∈ compSet h.H h.hermitian (compOf h.H h.hermitian y) := by
            simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm2C ⊢
            exact hm1Eq.trans hm2C
          rw [hSyz] at hm1C; exact h1 hm1C
      exact hZeroAll gAᴴ hgAH O m1 m2 hne hOff
    obtain ⟨Q, dQ, tQ, hQH, hQI, hQT, hQMap, hQForm⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gAᴴ hgAH ({y, z} : Finset (Bus B)) hCutYZ
    rw [Matrix.conjTranspose_conjTranspose] at hQMap
    rw [Finset.card_pair hyz] at hQT
    have hBackY : gAᴴ * siteSupport ({y} : Finset (Bus B)) * gA = siteSupport ({x} : Finset (Bus B)) := by
      calc gAᴴ * siteSupport ({y} : Finset (Bus B)) * gA
          = gAᴴ * (gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ) * gA := by rw [hyMap]
        _ = (gAᴴ * gA) * siteSupport ({x} : Finset (Bus B)) * (gAᴴ * gA) := by simp only [Matrix.mul_assoc]
        _ = siteSupport ({x} : Finset (Bus B)) := by rw [hgAL, Matrix.one_mul, Matrix.mul_one]
    have hDiffSup : siteSupport ({z} : Finset (Bus B)) =
        siteSupport ({y, z} : Finset (Bus B)) - siteSupport ({y} : Finset (Bus B)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases hm : m1 = m2
      · subst hm
        by_cases ha : a1 = a2
        · subst ha
          by_cases h1 : m1 = y
          · subst h1; simp [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.kroneckerMap_apply, hyz]
          · by_cases h2 : m1 = z
            · subst h2; simp [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.kroneckerMap_apply, h1]
            · simp [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.kroneckerMap_apply, h1, h2]
        · simp [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.kroneckerMap_apply, ha]
      · simp [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.kroneckerMap_apply, hm]
    let Px : CMatrix (Bus B) (Bus B) := mediatorSupportProj ({x} : Finset (Bus B))
    let Q' : CMatrix (Bus B) (Bus B) := Q - Px
    have hQ'Map : gAᴴ * siteSupport ({z} : Finset (Bus B)) * gA = onSite Q' := by
      rw [hDiffSup, Matrix.mul_sub, Matrix.sub_mul, hQMap, hBackY]
      simp only [Q', Px, siteSupport, onSite, kronecker_sub]
    have hQ'H : Q'.IsHermitian := by
      show (Q - Px)ᴴ = Q - Px
      rw [Matrix.conjTranspose_sub, hQH.eq]
      congr 1; ext i j; by_cases hij : i = j <;> simp [Px, mediatorSupportProj, hij, Ne.symm]
    have hQ'I : Q' * Q' = Q' := by
      have hOn : onSite (Q' * Q') = onSite Q' := by
        have hSupSq : siteSupport ({z} : Finset (Bus B)) * siteSupport ({z} : Finset (Bus B)) =
            siteSupport ({z} : Finset (Bus B)) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
            Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases hz : m1 = z <;> simp [ha, hm, hz]
        calc onSite (Q' * Q') = onSite Q' * onSite Q' := by simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = (gAᴴ * siteSupport ({z} : Finset (Bus B)) * gA) *
              (gAᴴ * siteSupport ({z} : Finset (Bus B)) * gA) := by rw [hQ'Map]
          _ = gAᴴ * siteSupport ({z} : Finset (Bus B)) * (gA * gAᴴ) *
              siteSupport ({z} : Finset (Bus B)) * gA := by simp only [Matrix.mul_assoc]
          _ = gAᴴ * (siteSupport ({z} : Finset (Bus B)) * siteSupport ({z} : Finset (Bus B))) * gA := by
              rw [hgAR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = onSite Q' := by rw [hSupSq, hQ'Map]
      exact kron_one_left_injective hOn
    have hPxTr : Px.trace = 1 := by
      simp [Px, mediatorSupportProj, Matrix.trace_diagonal]
    have hQ'T : Q'.trace = (1 : ℕ) := by
      simp only [Q', Matrix.trace_sub, hQT, hPxTr]; norm_num
    let dQ' : Bus B → ℝ := fun i => dQ i - if i = x then 1 else 0
    have hQ'Form : Q' = Matrix.diagonal (fun i => (dQ' i : ℂ)) + (tQ : ℂ) • h.H := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Q', Px, dQ', hQForm, mediatorSupportProj, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero,
          Finset.mem_singleton]
        split_ifs <;> push_cast <;> ring
      · simp only [Q', Px, hQForm, mediatorSupportProj, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, zero_add, sub_zero]
    have htQ0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q' dQ' tQ hQ'H hQ'I hQ'Form 1 hQ'T (by omega)
    obtain ⟨S', hS'c, hS'eq⟩ := diag_proj_eq_mediatorSupportProj Q' dQ' hQ'I (by simpa [htQ0] using hQ'Form) 1 hQ'T
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hS'c
    have hFwdW : gA * siteSupport ({w} : Finset (Bus B)) * gAᴴ = siteSupport ({z} : Finset (Bus B)) := by
      have hBackZ : gAᴴ * siteSupport ({z} : Finset (Bus B)) * gA = siteSupport ({w} : Finset (Bus B)) := by
        simpa [siteSupport, onSite, hS'eq] using hQ'Map
      calc gA * siteSupport ({w} : Finset (Bus B)) * gAᴴ
          = gA * (gAᴴ * siteSupport ({z} : Finset (Bus B)) * gA) * gAᴴ := by rw [hBackZ]
        _ = (gA * gAᴴ) * siteSupport ({z} : Finset (Bus B)) * (gA * gAᴴ) := by simp only [Matrix.mul_assoc]
        _ = siteSupport ({z} : Finset (Bus B)) := by rw [hgAR, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨hColX, hUxL⟩ := siteSupport_singleton_eq_implies_monomial_column gA hgAL x y hyMap
    let Ux : QMat := fun a b => gA (a, y) (b, x)
    obtain ⟨hColW, hUwL⟩ := siteSupport_singleton_eq_implies_monomial_column gA hgAL w z hFwdW
    let Uw : QMat := fun a b => gA (a, z) (b, w)
    have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 := fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hSwapSwap : ctx.swap.swap = ctx := by cases ctx; rfl
    have hgA_B : localLiftB gA ∈ ctx.swap.G := by
      apply (liftA_mem_swap_iff ctx.swap gA).mp; simpa only [hSwapSwap] using hgA
    have hHxw := r3_opposite_two_column_preserves_active_edge ctx.swap h.H h.hermitian
      h.diagonal_zero h.nonzero hKswap h.lamB h.hloB h.hhiB h.sliceB
      kB gA ((liftA_mem_swap_iff ctx kB).mpr hkB) hgA_B hActB
      x w y z Ux Uw hUxL hUwL hColX hColW hHyz
    exact hHxw (hxNoEdge w)
  · -- Non-`Z` Alice: `mgMat (gA₀ * gA) O = gAᴴ * mgMat gA₀ O * gA` commutes with `siteSupport {x}`,
    -- so `mgMat gA₀ O` commutes with `siteSupport {y}`, contradicting `(mgMat gA₀ O)_{y,z} ≠ 0`!
    have hEvery := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u₀ v₀ huv₀ hNotZ).2
    have hYzNe : siteBlock (mgMat gA₀ O) y z ≠ 0 := fun h0 => hEvery y z hHyz 0 (by simpa using h0)
    have hProdMem : localLiftA (gA₀ * gA) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₀ _ hgA
    have hCommX : mgMat (gA₀ * gA) O * siteSupport ({x} : Finset (Bus B)) =
        siteSupport ({x} : Finset (Bus B)) * mgMat (gA₀ * gA) O := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      have hL : (mgMat (gA₀ * gA) O * siteSupport ({x} : Finset (Bus B))) (a1, m1) (a2, m2) =
          if m2 = x then mgMat (gA₀ * gA) O (a1, m1) (a2, x) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single m2]
          · by_cases h2 : m2 = x <;> simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, h2]
          · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro p _ hp; exact Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      have hR : (siteSupport ({x} : Finset (Bus B)) * mgMat (gA₀ * gA) O) (a1, m1) (a2, m2) =
          if m1 = x then mgMat (gA₀ * gA) O (a1, x) (a2, m2) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]
          · by_cases h1 : m1 = x <;> simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, h1]
          · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro p _ hp; exact Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      rw [hL, hR]
      by_cases h1 : m1 = x <;> by_cases h2 : m2 = x
      · subst h1; subst h2; simp
      · subst h1; simp only [↓reduceIte, h2]
        exact (congrFun (congrFun (hZeroAll (gA₀ * gA) hProdMem O m1 m2 (Ne.symm h2) (hxNoEdge m2)) a1) a2).symm
      · subst h2; simp only [↓reduceIte, h1]
        have hHm1x : h.H m1 m2 = 0 := by
          have := congrFun (congrFun h.hermitian m1) m2
          simp only [Matrix.conjTranspose_apply] at this; rw [← this, hxNoEdge m1, star_zero]
        exact congrFun (congrFun (hZeroAll (gA₀ * gA) hProdMem O m1 m2 h1 hHm1x) a1) a2
      · simp [h1, h2]
    have hCommY : mgMat gA₀ O * siteSupport ({y} : Finset (Bus B)) =
        siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O := by
      have hConj : gA * mgMat (gA₀ * gA) O * gAᴴ = mgMat gA₀ O := by
        calc gA * mgMat (gA₀ * gA) O * gAᴴ
            = (gA * gAᴴ) * (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) * (gA * gAᴴ) := by
                simp only [mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = mgMat gA₀ O := by rw [hgAR, Matrix.one_mul, Matrix.mul_one]; rfl
      calc mgMat gA₀ O * siteSupport ({y} : Finset (Bus B))
          = (gA * mgMat (gA₀ * gA) O * gAᴴ) * (gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ) := by
              rw [hConj, hyMap]
        _ = gA * (mgMat (gA₀ * gA) O * siteSupport ({x} : Finset (Bus B))) * gAᴴ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gAᴴ gA, hgAL, Matrix.one_mul]
        _ = gA * (siteSupport ({x} : Finset (Bus B)) * mgMat (gA₀ * gA) O) * gAᴴ := by rw [hCommX]
        _ = (gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ) * (gA * mgMat (gA₀ * gA) O * gAᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gAᴴ gA, hgAL, Matrix.one_mul]
        _ = siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O := by rw [hyMap, hConj]
    apply hYzNe
    ext a b
    have hE := congrFun (congrFun hCommY (a, y)) (b, z)
    have hL : (mgMat gA₀ O * siteSupport ({y} : Finset (Bus B))) (a, y) (b, z) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkz : k = z
      · subst hkz; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hyz.symm]
      · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hkz]
    have hR : (siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O) (a, y) (b, z) = mgMat gA₀ O (a, y) (b, z) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single y]
        · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro p _ hp; exact Finset.sum_eq_zero fun k _ => by
          simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    rw [hL, hR] at hE; exact hE.symm

/-- **REGIME-2 `edgeCount = 2` BOTH EDGES IN `ord c0` CLOSURE UNDER `ZeroOffPhaseA + hBranch`:**
ZERO `no_split` needed! Every vertex of `ord c1` is isolated, and under `Active Bob ∨ hNonZ`
EVERY letter of `wordLetters` maps isolated subsets to isolated subsets → `ctx.T` maps `ord c1`
(and hence `ord 0`) to a bare subset → `false_of_strict_b2_orderProj0_bare_bus_image` → `False`! -/
theorem c2_edge2_both_c0_false_of_branch
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hTwo : h.edgeCount = 2)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hAllInC0 : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hBranch :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) :
    False := by
  rcases hBranch with hActB | hNonZ | hAllDiagA
  case inr.inr =>
    have hPureA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsPureChoiA h.H g := by
      intro g hg O a1 a2
      refine ⟨fun k => (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, k) (a2, k), 0, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, zero_smul, Matrix.zero_apply]
        exact hAllDiagA g hg O a1 a2 i j hij
    exact eq_tilted_pureChoiA_ge2_impossible ctx h (by omega) hPureA wordLetters hWordMem hWordT
  all_goals
    have hActOrNonZ :
        (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
        (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
          localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
          ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) := by
      first | exact Or.inl hActB | exact Or.inr hNonZ
    have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 := fun X => (swap_kernel ctx X).trans (h.kernel X)
    let IsIso : Bus B → Prop := fun x => (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
    have hStepLetter : ∀ l ∈ wordLetters, ∀ S : Finset (Bus B), (∀ x ∈ S, IsIso x) →
        ∃ S' : Finset (Bus B), (∀ y ∈ S', IsIso y) ∧
          l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S' := by
      intro l hl S hSiso
      have hMem := hWordMem l hl
      have hSumProj (T : Finset (Bus B)) :
          wholeCompProj T = ∑ x ∈ T, wholeCompProj ({x} : Finset (Bus B)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [wholeCompProj, mediatorSupportProj, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton]
        by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
        · subst hp; subst hm; simp
        · simp [hm]
        · simp [hp]
        · simp [hp]
      have hEach (x : Bus B) (hx : IsIso x) :
          ∃ y : Bus B, IsIso y ∧
            l.toMatrix * wholeCompProj ({x} : Finset (Bus B)) * l.toMatrixᴴ =
              wholeCompProj ({y} : Finset (Bus B)) := by
        cases l with
        | siteA gA =>
          obtain ⟨y, hyIso, hyMap⟩ := c2_zeroOff_ge2_alice_singleton_stays_singleton ctx h (by omega)
            hZeroAll hActOrNonZ gA hMem x hx
          refine ⟨y, hyIso, ?_⟩
          have hLift (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
              simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
                Matrix.kroneckerMap_apply, ha, hb, hm]
          change localLiftA gA * wholeCompProj ({x} : Finset (Bus B)) * (localLiftA gA)ᴴ =
            wholeCompProj ({y} : Finset (Bus B))
          rw [hLift, hLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
            HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hyMap]
        | siteB gB =>
          have hMoveB : MovesMatchingComponents h.hermitian gB := by
            by_cases hAB : ∃ kB : SiteGate B, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB
            · obtain ⟨kB, hkB, hAct⟩ := hAB
              exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
                hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
                kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct gB ((liftA_mem_swap_iff ctx gB).mpr hMem)
            · push_neg at hAB
              rcases hActOrNonZ with ⟨kB, hkB, hAct⟩ | ⟨gA₀, O, u₀, v₀, hgA₀, huv₀, hNotZ⟩
              · exact (hAct (hAB kB hkB)).elim
              · obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian (by omega : 2 ≤ h.edgeCount)
                have hMemS : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
                have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hMemS).1
                obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
                  (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
                    i1 j1 i2 j2 he1 he2 hDiff gB hMemS (hAB gB hMem))
                exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
                  O u₀ v₀ huv₀ hNotZ π U hU hForm).2
          obtain ⟨d, hdCard, hdMap⟩ := hMoveB (compOf h.H h.hermitian x)
          have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hx
            have hxIn : x ∈ ({w} : Finset (Bus B)) := hw ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
            rw [Finset.mem_singleton] at hxIn; rw [hw, hxIn]
          have hd1 : (compSet h.H h.hermitian d).card = 1 := hdCard.trans hx
          obtain ⟨y, hySet⟩ := Finset.card_eq_one.mp hd1
          have hyComp : compOf h.H h.hermitian y = d := by
            have hyIn : y ∈ compSet h.H h.hermitian d := by rw [hySet]; simp
            exact (Finset.mem_filter.mp hyIn).2
          refine ⟨y, by dsimp only [IsIso]; rw [hyComp]; exact hd1, ?_⟩
          rw [hxSet, hySet] at hdMap
          have hLiftB (T : Finset (Bus B)) : wholeCompProj T = localLiftB (siteSupport T) := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
              simp [wholeCompProj, localLiftB, bgLayout, siteSupport, mediatorSupportProj,
                Matrix.kroneckerMap_apply, ha, hb, hm]
          change localLiftB gB * wholeCompProj ({x} : Finset (Bus B)) * (localLiftB gB)ᴴ =
            wholeCompProj ({y} : Finset (Bus B))
          rw [hLiftB, hLiftB, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
            HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hdMap]
      choose fIso hfIso using fun x : S => hEach x.1 (hSiso x.1 x.2)
      let S' : Finset (Bus B) := S.attach.image fIso
      have hInj : Function.Injective fIso := by
        intro x1 x2 hEq
        have hEqProj : l.toMatrix * wholeCompProj ({x1.1} : Finset (Bus B)) * l.toMatrixᴴ =
            l.toMatrix * wholeCompProj ({x2.1} : Finset (Bus B)) * l.toMatrixᴴ := by
          rw [(hfIso x1).2, hEq, ← (hfIso x2).2]
        have hUL : l.toMatrixᴴ * l.toMatrix = 1 := (ctx.hG_unit _ hMem).1
        have hSup : wholeCompProj ({x1.1} : Finset (Bus B)) = wholeCompProj ({x2.1} : Finset (Bus B)) := by
          calc wholeCompProj ({x1.1} : Finset (Bus B))
              = l.toMatrixᴴ * (l.toMatrix * wholeCompProj ({x1.1} : Finset (Bus B)) * l.toMatrixᴴ) * l.toMatrix := by
                  simp only [Matrix.mul_assoc, hUL, Matrix.mul_one, ← Matrix.mul_assoc l.toMatrixᴴ l.toMatrix, Matrix.one_mul]
            _ = l.toMatrixᴴ * (l.toMatrix * wholeCompProj ({x2.1} : Finset (Bus B)) * l.toMatrixᴴ) * l.toMatrix := by rw [hEqProj]
            _ = wholeCompProj ({x2.1} : Finset (Bus B)) := by
                  simp only [Matrix.mul_assoc, hUL, Matrix.mul_one, ← Matrix.mul_assoc l.toMatrixᴴ l.toMatrix, Matrix.one_mul]
        have hE := congrFun (congrFun hSup ((0, 0), x1.1)) ((0, 0), x1.1)
        simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, Finset.mem_singleton, ↓reduceIte, one_mul] at hE
        apply Subtype.ext
        by_contra hne; rw [if_neg hne] at hE; exact one_ne_zero hE
      refine ⟨S', ?_, ?_⟩
      · intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact (hfIso x).1
      · rw [hSumProj S, ← Finset.sum_attach S, Matrix.mul_sum, Matrix.sum_mul]
        have h1 : (∑ x ∈ S.attach, l.toMatrix * wholeCompProj ({x.1} : Finset (Bus B)) * l.toMatrixᴴ) =
            ∑ x ∈ S.attach, wholeCompProj ({fIso x} : Finset (Bus B)) :=
          Finset.sum_congr rfl fun x _ => (hfIso x).2
        rw [h1, hSumProj S', Finset.sum_image (fun a _ b _ h => hInj h)]
    have hWordIso : ∀ (ws : List (LocalLetter B)),
        (∀ l ∈ ws, ∀ S : Finset (Bus B), (∀ x ∈ S, IsIso x) →
          ∃ S' : Finset (Bus B), (∀ y ∈ S', IsIso y) ∧
            l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') →
        ∀ S : Finset (Bus B), (∀ x ∈ S, IsIso x) →
          ∃ S' : Finset (Bus B), (∀ y ∈ S', IsIso y) ∧
            localCircuit ws * wholeCompProj S * (localCircuit ws)ᴴ = wholeCompProj S' := by
      intro ws; induction ws with
      | nil => intro _ S hS; exact ⟨S, hS, by simp [localCircuit]⟩
      | cons l tl ih =>
        intro hM S hS
        obtain ⟨S1, hS1, hE1⟩ := hM l (List.mem_cons_self ..) S hS
        obtain ⟨S2, hS2, hE2⟩ := ih (fun x hx => hM x (List.mem_cons_of_mem l hx)) S1 hS1
        refine ⟨S2, hS2, ?_⟩
        calc localCircuit (l :: tl) * wholeCompProj S * (localCircuit (l :: tl))ᴴ
            = localCircuit tl * (l.toMatrix * wholeCompProj S * l.toMatrixᴴ) * (localCircuit tl)ᴴ := by
                simp only [localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = wholeCompProj S2 := by rw [hE1, hE2]
    let ordC1 : Finset (Bus B) := Finset.univ.filter (fun x : Bus B => x.1 = c1)
    have hOrdC1Iso : ∀ x ∈ ordC1, IsIso x := by
      intro x hx
      have hx1 : x.1 = c1 := (Finset.mem_filter.mp hx).2
      have hEq : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
        rcases small_component_vertices h.H h.hermitian (compOf h.H h.hermitian x) (h.small _) with
          ⟨w, hw⟩ | ⟨a, b, _, hHab, hCab⟩
        · have hxIn : x ∈ ({w} : Finset (Bus B)) := hw ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
          rw [Finset.mem_singleton] at hxIn; rw [hw, hxIn]
        · exfalso
          have hxIn : x ∈ ({a, b} : Finset (Bus B)) := hCab ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
          rcases hxIn with rfl | rfl
          · exact hc01 ((hAllInC0 x b hHab).1.symm.trans hx1)
          · exact hc01 ((hAllInC0 a x hHab).2.symm.trans hx1)
      show (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
      rw [hEq, Finset.card_singleton]
    obtain ⟨S1, _, hTS1⟩ := hWordIso wordLetters hStepLetter ordC1 hOrdC1Iso
    rw [hWordT] at hTS1
    rcases q_eq c1 with rfl | rfl
    · have hOrd0 : ordC1 = orderZeroSet B := by ext x; simp [ordC1, orderZeroSet]
      rw [hOrd0] at hTS1
      exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel S1 hTS1
    · have hComp : wholeCompProj (orderZeroSet B) = 1 - wholeCompProj ordC1 := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
          Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, orderZeroSet, ordC1,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
        · subst hp; subst hm
          rcases q_eq m1.1 with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp [hm]
        · simp [hp]
        · simp [hp]
      have hCompS1 : 1 - wholeCompProj S1 = wholeCompProj S1ᶜ := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
          Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, Finset.mem_compl]
        by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
        · subst hp; subst hm; by_cases hs : m1 ∈ S1 <;> simp [hs]
        · simp [hm]
        · simp [hp]
        · simp [hp]
      have hT0 : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj S1ᶜ := by
        have hTR : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit _ ctx.hT_mem).2
        rw [hComp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTR, hTS1, hCompS1]
      exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel S1ᶜ hT0

end Section3ZeroOnPWithC0Edges

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Close

/-! ## Section 4: Exported Top-Level `C2_REGIME2_V2` Closures & Master Two-Callback Reduction -/

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedCell2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private unique_edge_data from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

/-- **UNCONDITIONAL `C2_REGIME2_V2` NO-`c0`-EDGES CLOSURE UNDER `ZeroOffPhaseOnOrder c0` ALONE:**
Closes 100% of `EqTiltedCell_C2_REGIME2_V2 ctx h` across ALL `1 ≤ h.edgeCount ≤ 16` whenever no
matching edge lies inside `ord c0` and `ZeroOffPhaseOnOrder c0` holds (ZERO `hBranch`, ZERO `hAllZ`,
ZERO `Active Bob`), including native full-cone `IsPPT` closure on `edgeCount = 1` cross-order! -/
theorem eq_tilted_c2_no_c0_edges_zeroOnP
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
      EqTiltedCell_C2_REGIME2_V2 ctx h →
      ∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∀ u v : Qubit × Fin rest, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0)) →
        (∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters _temporalLetters h hLayout hω hWmem _hTmem hWT _hTD hCirc hOut hC2
    c0 c1 hc01 hPc0 hNotPc1 hNoC0Edges hZeroOnC0
  have hPos : 1 ≤ h.edgeCount := hC2.1
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases qubit_eq_zero_or_one c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  have hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  by_cases hGe3 : 3 ≤ h.edgeCount
  · exact (false_of_eq_tilted_regime2_ge3_no_P_order_edges_of_zeroOnP ctx h wordLetters hWmem hWT
      (K * ctx.ω.matrix) f hCompare hGe3 c0 c1 hc01 hPc0 hNotPc1 hNoC0Edges hZeroOnC0).elim
  · by_cases hTwo : h.edgeCount = 2
    · by_cases hExCross : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 ≠ v.1
      · exact (false_of_eq_tilted_regime2_edge2_exists_crossOrder_no_P_order_edges_of_zeroOnP
          ctx h wordLetters hWmem hWT (K * ctx.ω.matrix) f hCompare hTwo hExCross
          c0 c1 hc01 hPc0 hNotPc1 hNoC0Edges hZeroOnC0).elim
      · push_neg at hExCross
        have hInC1 : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = c1 ∧ j.1 = c1 := by
          intro i j hij
          have hEq : i.1 = j.1 := hExCross i j hij
          have hiNot0 : i.1 ≠ c0 := fun hi0 => hNoC0Edges i j hij ⟨hi0, hEq.symm.trans hi0⟩
          have hi1 : i.1 = c1 := by
            rcases qubit_eq_zero_or_one c0 with rfl | rfl <;>
              rcases qubit_eq_zero_or_one c1 with rfl | rfl <;>
              rcases qubit_eq_zero_or_one i.1 with hi | hi <;>
              first | exact (hc01 rfl).elim | exact (hiNot0 hi).elim | exact hi
          exact ⟨hi1, hEq.symm.trans hi1⟩
        have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
          fun g hg => eq_tilted_regime2_edges_in_notP_order_isPureChoiA_of_zeroOnP
            ctx h c0 c1 hc01 hPc0 hNotPc1 hInC1 g hg (hZeroOnC0 g hg)
        exact (eq_tilted_pureChoiA_ge2_impossible ctx h (by omega) hPureA wordLetters hWmem hWT).elim
    · have hOne : h.edgeCount = 1 := by omega
      by_cases hAllSame : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = j.1
      · have hInC1 : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = c1 ∧ j.1 = c1 := by
          intro i j hij
          have hEq : i.1 = j.1 := hAllSame i j hij
          have hiNot0 : i.1 ≠ c0 := fun hi0 => hNoC0Edges i j hij ⟨hi0, hEq.symm.trans hi0⟩
          have hi1 : i.1 = c1 := by
            rcases qubit_eq_zero_or_one c0 with rfl | rfl <;>
              rcases qubit_eq_zero_or_one c1 with rfl | rfl <;>
              rcases qubit_eq_zero_or_one i.1 with hi | hi <;>
              first | exact (hc01 rfl).elim | exact (hiNot0 hi).elim | exact hi
          exact ⟨hi1, hEq.symm.trans hi1⟩
        have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
          fun g hg => eq_tilted_regime2_edges_in_notP_order_isPureChoiA_of_zeroOnP
            ctx h c0 c1 hc01 hPc0 hNotPc1 hInC1 g hg (hZeroOnC0 g hg)
        exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
          wordLetters hWmem hWT).elim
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
        have hSymAll := c2_edge1_crossOrder_sym_of_zeroOnP ctx h hOne hAllCross
          c0 c1 hc01 hPc0 hNotPc1 hR01 hZeroOnC0
        have hZeroAll : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
          fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg (hZeroOnC0 g hg)
        have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
          fun g hg => eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA ctx h hOne g hg (hZeroAll g hg)
            (fun O u v huv => hSymAll g O u v hg huv)
        apply not_gie_of_ppt_return m
        rw [← hOut]
        exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
          wordLetters hWmem hWT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive

/-- **FULL `2 ≤ h.edgeCount ≤ 16` `C2_REGIME2_V2` CLOSURE UNDER `ZeroOffPhaseOnOrder c0 + hBranch`:**
Closes 100% of `2 ≤ h.edgeCount ≤ 16` across ALL edge configurations (including `c0`-edges: `≥ 3`,
`= 2` cross-order, `= 2` split-order, `= 2` both in `c0`, `= 2` both in `c1`) whenever
`ZeroOffPhaseOnOrder c0` AND `(Active Bob ∨ hNonZ ∨ ∀ gA HasDiagonalMediatorOrbit)` hold! -/
theorem eq_tilted_c2_ge2_zeroOnP_branch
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
      EqTiltedCell_C2_REGIME2_V2 ctx h →
      2 ≤ h.edgeCount →
      ∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) →
        ((∃ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
         (∃ (gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
            (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
            localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
            ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA₀) u v ≠ z • pauliZ) ∨
         (∀ gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) →
        False := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters _temporalLetters h hLayout hω hWmem _hTmem hWT _hTD hCirc _hOut hC2
    hGe2 c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 hBranch
  have hZeroAll : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
      localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg (hZeroOnC0 g hg)
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  by_cases hGe3 : 3 ≤ h.edgeCount
  · exact false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
      hWmem hWT (K * ctx.ω.matrix) f hCompare hGe3 hZeroAll hBranch
  · have hTwo : h.edgeCount = 2 := by omega
    by_cases hExCross : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 ≠ v.1
    · exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hCompare hTwo hExCross hZeroAll hBranch
    · push_neg at hExCross
      by_cases hEx0 : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 = 0
      · by_cases hEx1 : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 = 1
        · have hReg2 :
              ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
                (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
              ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
                (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) := by
            rcases hC2.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact Or.inl ⟨h0, fun w hw => h1 ⟨w, hw⟩⟩
            · exact Or.inr ⟨fun w hw => h0 ⟨w, hw⟩, h1⟩
          exact c2_edge2_split_order_false_of_branch ctx h wordLetters hWmem hWT
            (K * ctx.ω.matrix) f hCompare hTwo hExCross hEx0 hEx1 hReg2 hZeroAll hBranch
        · push_neg at hEx1
          have hAllIn0 : ∀ u v : Qubit × Fin rest, h.H u v ≠ 0 → u.1 = 0 ∧ v.1 = 0 := by
            intro u v huv
            have hu0 : u.1 = 0 := (qubit_eq_zero_or_one u.1).resolve_right (hEx1 u v huv)
            exact ⟨hu0, (hExCross u v huv).symm.trans hu0⟩
          rcases qubit_eq_zero_or_one c0 with rfl | rfl
          · exact c2_edge2_both_c0_false_of_branch ctx h wordLetters hWmem hWT hTwo 0 c1 hc01 hAllIn0 hZeroAll hBranch
          · have hc1 : c1 = 0 := by
              rcases qubit_eq_zero_or_one c1 with rfl | rfl
              · rfl
              · exact (hc01 rfl).elim
            subst hc1
            have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
                localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
              fun g hg => eq_tilted_regime2_edges_in_notP_order_isPureChoiA_of_zeroOnP
                ctx h 1 0 hc01 hPc0 hNotPc1 hAllIn0 g hg (hZeroOnC0 g hg)
            exact eq_tilted_pureChoiA_ge2_impossible ctx h (by omega) hPureA wordLetters hWmem hWT
      · push_neg at hEx0
        have hAllIn1 : ∀ u v : Qubit × Fin rest, h.H u v ≠ 0 → u.1 = 1 ∧ v.1 = 1 := by
          intro u v huv
          have hu1 : u.1 = 1 := (qubit_eq_zero_or_one u.1).resolve_left (hEx0 u v huv)
          exact ⟨hu1, (hExCross u v huv).symm.trans hu1⟩
        rcases qubit_eq_zero_or_one c0 with rfl | rfl
        · have hc1 : c1 = 1 := by
            rcases qubit_eq_zero_or_one c1 with rfl | rfl
            · exact (hc01 rfl).elim
            · rfl
          subst hc1
          have hPureA : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
              localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
            fun g hg => eq_tilted_regime2_edges_in_notP_order_isPureChoiA_of_zeroOnP
              ctx h 0 1 hc01 hPc0 hNotPc1 hAllIn1 g hg (hZeroOnC0 g hg)
          exact eq_tilted_pureChoiA_ge2_impossible ctx h (by omega) hPureA wordLetters hWmem hWT
        · exact c2_edge2_both_c0_false_of_branch ctx h wordLetters hWmem hWT hTwo 1 c1 hc01 hAllIn1 hZeroAll hBranch

/-- **MASTER `C2_REGIME2_V2` TWO-CALLBACK REDUCTION (`eq_tilted_c2_reduction`):**
Reduces 100% of the exact `hC2` obligation of frozen `eq_tilted_edge_regime_4cell_partition` /
`eq_tilted_v2_2cells_remaining` cleanly to two exact, disjoint minimal callbacks for Launch `2/3`:
1. `hC2_ZeroOnP_C0Edge_Adv`: `ZeroOffPhaseOnOrder c0` holds AND `∃ c0-edge` AND either
   (`2 ≤ h.edgeCount ∧ Inactive Bob ∧ hAllZ ∧ ∃ active gA`) or (`h.edgeCount = 1 ∧ ∃ non-PureChoiA gA`),
2. `hC2_NonZeroOnP`: `∃ gA₀, localLiftA gA₀ ∈ ctx.G ∧ ¬ ZeroOffPhaseOnOrder ctx h c0 gA₀`. -/
theorem eq_tilted_c2_reduction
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
      EqTiltedCell_C2_REGIME2_V2 ctx h →
      (∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) →
        (∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 = c0 ∧ v.1 = c0) →
        ((2 ≤ h.edgeCount ∧
          (∀ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) ∧
          (∀ (gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
             (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
            localLiftA gA ∈ ctx.G → u ≠ v →
            ∃ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA) u v = z • pauliZ) ∧
          (∃ gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA gA₀ ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gA₀)) ∨
         (h.edgeCount = 1 ∧
          ∃ gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA gA₀ ∈ ctx.G ∧ ¬ IsPureChoiA h.H gA₀)) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) →
      (∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∃ gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA gA₀ ∈ ctx.G ∧ ¬ ZeroOffPhaseOnOrder ctx h c0 gA₀) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
    hC2_ZeroOnP_C0Edge_Adv hC2_NonZeroOnP
  obtain ⟨c0, c1, hc01, hPc0, hNotPc1, _, _⟩ := c2_extract_orders ctx h hC2
  by_cases hZeroOnC0 : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
      localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g
  · by_cases hNoC0 : ∀ u v : Qubit × Fin rest, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0)
    · exact eq_tilted_c2_no_c0_edges_zeroOnP kappa m hBase hShadow hBg rest hrest
        e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
        c0 c1 hc01 hPc0 hNotPc1 hNoC0 hZeroOnC0
    · push_neg at hNoC0
      obtain ⟨u0, v0, hH0, hu0, hv0⟩ := hNoC0
      by_cases hGe2 : 2 ≤ h.edgeCount
      · by_cases hActB : ∃ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB
        · exact (eq_tilted_c2_ge2_zeroOnP_branch kappa m hBase hShadow hBg rest hrest
            e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
            hGe2 c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 (Or.inl hActB)).elim
        · push_neg at hActB
          by_cases hNonZ :
              ∃ (gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
                (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
                localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
                ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA₀) u v ≠ z • pauliZ
          · exact (eq_tilted_c2_ge2_zeroOnP_branch kappa m hBase hShadow hBg rest hrest
              e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
              hGe2 c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 (Or.inr (Or.inl hNonZ))).elim
          · push_neg at hNonZ
            by_cases hAllDiagA : ∀ gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
                localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA
            · exact (eq_tilted_c2_ge2_zeroOnP_branch kappa m hBase hShadow hBg rest hrest
                e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
                hGe2 c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 (Or.inr (Or.inr hAllDiagA))).elim
            · push_neg at hAllDiagA
              exact hC2_ZeroOnP_C0Edge_Adv c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 ⟨u0, v0, hH0, hu0, hv0⟩
                (Or.inl ⟨hGe2, hActB, hNonZ, hAllDiagA⟩)
      · have hOne : h.edgeCount = 1 := by have := hC2.1; omega
        by_cases hPureA : ∀ gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftA gA ∈ ctx.G → IsPureChoiA h.H gA
        · have hAllSame : ∀ i j : Qubit × Fin rest, h.H i j ≠ 0 → i.1 = j.1 := by
            obtain ⟨a, b, _, _, _, hOnly⟩ := unique_edge_data h hOne
            rcases hOnly u0 v0 hH0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hu0.trans hv0.symm
              · exact hv0.trans hu0.symm
            · intro i j hij; rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hv0.trans hu0.symm
              · exact hu0.trans hv0.symm
          exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
            wordLetters hWmem hWT).elim
        · push_neg at hPureA
          exact hC2_ZeroOnP_C0Edge_Adv c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 ⟨u0, v0, hH0, hu0, hv0⟩
            (Or.inr ⟨hOne, hPureA⟩)
  · push_neg at hZeroOnC0
    exact hC2_NonZeroOnP c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0

end SixBirdsQGGR.Verdict
