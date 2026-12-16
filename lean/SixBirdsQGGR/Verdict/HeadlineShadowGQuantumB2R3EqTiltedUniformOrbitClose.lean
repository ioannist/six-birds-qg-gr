import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose

/-!
# Two-Clock `Z`-Conjugation Dichotomy, Universal `D * gA` Non-Edge Equivariance,
Unconditional Regime-1 `edgeCount ≥ 3` Closure (Zero Side Premises), `hClockB`-Free &
Mixed-Order `edgeCount = 2` Closure, and Regime-2 Same-Order `orderProj 0` Closure for
`V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202C-EQTILTED-UNIFORM-SIGNED-ORBIT-NEON`

Strictly additive thin child module importing frozen Module #168
(`HeadlineShadowGQuantumB2R3EqTiltedLetterListClose.lean`) ONLY, across arbitrary finite nonempty
bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream modules,
ZERO extra axioms:

1. **Section 1 — Two-Clock `Z`-Conjugation Dichotomy, Regime-1/2/3 Off-Edge Vanishing, Universal
   `D * gA` Non-Edge `orderProj 0` Equivariance Law, & Regime-2 Same-Order `orderProj 0` Closure:**
   - `two_clock_not_both_same_and_cross_Z`: from `ctx.hTO_not_prop.1` alone, same-order `Z`
     preservation `(ctx.LA c)ᴴ * pauliZ * ctx.LA c ∈ ℂ • pauliZ` and cross-order `Z` preservation
     `(ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ∈ ℂ • pauliZ` are mutually exclusive.
   - `eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z`, `regime1_implies_zeroOffPhaseA`,
     `regime2_cross_order_off_edge_zero`, `regime3_same_order_off_edge_zero`: exact off-edge
     vanishing laws across all three clock regimes (ZERO `PureChoiA` assumption).
   - `eq_tilted_non_edge_orderProj0_clock_equivariance`: universal `D * localLiftA gA` identity on
     every non-edge `(i, j)` (`i ≠ j, h.H i j = 0`) across ALL three regimes (ZERO `ZeroOffPhaseA`).
   - `regime2_same_order_edges_localA_preserves_orderProj0`: in Regime 2 with all edges same-order
     (even with arbitrary `Z_g ≠ 0` on same-order non-edges!), every admitted `gA` conjugates
     `siteSupport (orderZeroSet B)` to a bare bus projection `onSite Q₀` with `InStrictB2L h.H Q₀`.

2. **Section 2 — Exact All-`Z`-Block Rigidity & Single-Edge `X_anti` Clock Transport
   (Eliminating the 4-Way `hBranch` Side Premise Completely!):**
   - `single_edge_anti_ker`: `h.H u v • Matrix.single u v 1 - h.H v u • Matrix.single v u 1 ∈ ker`
     for every edge `(u, v)` (`edgeCount ≥ 1`).
   - `all_Z_block_bare_subset_edge_forces_monomial_of_clock_not_Z`: proves that whenever `2 ≤ edgeCount`,
     every admitted Alice gate maps components to bare subsets and is all-`Z`-block, and every
     matching edge satisfies `(ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ∉ ℂ • pauliZ`, then EVERY admitted
     Alice gate satisfies `HasDiagonalMediatorOrbit gA` (combining `φ, ψ` non-proportionality +
     `W = localLiftA gA * D` on `X_anti` for `v ≠ 0`, and `V₀ O V₀ᴴ - V₁ O V₁ᴴ ∈ ℂ • Z ⇒ V₁ = ζ V₀`
     + `X_d` population readout for `v = 0`).
   - `false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z` & `false_of_eq_tilted_regime1_ge3`:
     closes ALL Regime-1 `edgeCount ≥ 3` instances unconditionally to `False` with **ZERO**
     `ZeroOffPhaseA`, **ZERO** `activeBob`, **ZERO** non-`Z` Alice, and **ZERO** inactive-Alice
     side premises!

3. **Section 3 — `hClockB`-Free & Mixed-Order `edgeCount = 2` Closure:**
   - `eq_tilted_unitary_product_fixes_omega_forces_diag`: from `(UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ = ω`
     alone (`det(M_A) = det(M_B) = +1` on `{1, |0⟩⟨1|, |1⟩⟨0|}`), BOTH `UB` and `UA` are diagonal
     (even when `LB 0 * ω_B * LB 0ᴴ = LB 1 * ω_B * LB 1ᴴ`!).
   - `eq_tilted_zeroOffPhase_edge2_exists_crossOrder_maps_bare_subsets`: applies `W = D * localLiftA gA`
     AND `W = D * localLiftA gAᴴ` on a **SINGLE** cross-order edge `src` (`∃ u v, h.H u v ≠ 0 ∧ u.1 ≠ v.1`)
     to force `s.U0 = μ₀ • (r.U0 * pauliZ)` and `r.U1 = ν₀ • (pauliZ * r.U0)`, contradicting `gA`
     matter readout on `X_d` via `‖Z B Z - 2 B‖² = 2 + 8 (‖B 0 1‖² + ‖B 1 0‖²)`.
   - `false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder` &
     `false_of_eq_tilted_regime1_edge2_exists_crossOrder`: eliminates BOTH `hClockB` (`reducedB_r4`)
     AND `hCross`-on-both-edges (and in Regime 1, eliminates `ZeroOffPhaseA` and `hBranch` too!).

4. **Section 4 — Unified Round-5 Consumer (`quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`):**
   - Composes Sections 1–3 with frozen Module #168 (`quantum_strict_b2_r3_eq_tilted_letter_list_not_gie`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  word_moves_whole_supports siteSupport diagonal_projector_is_support
  siteBlock liftB_monomial_mediatorEntry B_monomial_sandwich_entry
  liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective
  three_edges_have_two support_injective moveSupport_of_monomial
  diagonalOrbit_of_moves_singletons from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private EdgeComponents PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices pairProj onSite phasePair_of_card_two
  conjugation_preserves_product cross_component_rays_in_shadow pairProj_mul_of_distinct rayOuter
  tilted_same_site_moves_two_edges inverse_singleton_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private siteSupport_singleton_eq_implies_monomial_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private unitary_qubit_orthonormal_eigenbasis sharedTemporalOp_entry
  eq_tilted_annihilator_mem_span_pauliZ posSemidef_conj_eq_of_sq_conj_eq
  split_projector_pair_ray_r4 component_scalar_commutes_r4 two_ray_transport_factor_r4
  localLiftA_conj_kron_bus from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Local Elementary `2 × 2` Pauli & Unitary Algebra Helpers -/

section PauliHelpers

private def pauliX5 : QMat := !![(0 : ℂ), 1; 1, 0]
private def pauliY5 : QMat := !![(0 : ℂ), -Complex.I; Complex.I, 0]

private theorem pauliZ_sq5 : pauliZ * pauliZ = (1 : QMat) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]

private theorem pauliZ_herm5 : pauliZᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]

private theorem pauliX_herm5 : pauliX5ᴴ = pauliX5 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX5]

private theorem pauliY_herm5 : pauliY5ᴴ = pauliY5 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY5]

private theorem pauliX_sq5 : pauliX5 * pauliX5 = (1 : QMat) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX5]

private theorem pauliY_sq5 : pauliY5 * pauliY5 = (1 : QMat) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliY5]

private theorem pauliZ_mul_X_mul_Z : pauliZ * pauliX5 * pauliZ = -pauliX5 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, pauliX5]

private theorem pauliZ_mul_Y_mul_Z : pauliZ * pauliY5 * pauliZ = -pauliY5 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, pauliY5]

private theorem pauliX_mul_Y_ne_Y_mul_X : pauliX5 * pauliY5 ≠ pauliY5 * pauliX5 := by
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX5, pauliY5] at h00
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h00
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2I

private theorem qmat_decomp_pauli (O : QMat) :
    ∃ a b c d : ℂ, O = a • (1 : QMat) + b • pauliX5 + c • pauliY5 + d • pauliZ := by
  refine ⟨(O 0 0 + O 1 1) / 2, (O 0 1 + O 1 0) / 2, Complex.I * (O 0 1 - O 1 0) / 2,
    (O 0 0 - O 1 1) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX5, pauliY5, pauliZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem pauliZ_mul_pauliZ_trace : (pauliZ * pauliZ).trace = (2 : ℂ) := by
  rw [pauliZ_sq5]; simp [Matrix.trace]

private theorem sliceA_pauliZ_trace_zero (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (OB : QMat) :
    (pauliZ * sliceA_r3 ctx.ω.matrix OB).trace = 0 := by
  have hEq : sliceA_r3 ctx.ω.matrix OB 0 0 = sliceA_r3 ctx.ω.matrix OB 1 1 :=
    (h.sliceA _).mp ⟨OB, rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero, zero_add, one_mul, neg_mul]
  linear_combination hEq

private theorem one_mem_sliceSubspaceA (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ OB : QMat, sliceA_r3 ctx.ω.matrix OB = (1 : QMat) :=
  (h.sliceA (1 : QMat)).mpr (by simp)

private theorem pauliX_mem_sliceSubspaceA (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ OB : QMat, sliceA_r3 ctx.ω.matrix OB = pauliX5 :=
  (h.sliceA pauliX5).mpr (by simp [pauliX5])

private theorem pauliY_mem_sliceSubspaceA (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ OB : QMat, sliceA_r3 ctx.ω.matrix OB = pauliY5 :=
  (h.sliceA pauliY5).mpr (by simp [pauliY5])

private theorem trace_pauli_commutator (x y z : ℂ) :
    (y • pauliX5 - x • pauliY5) * (z • pauliX5 - x • pauliZ) -
    (z • pauliX5 - x • pauliZ) * (y • pauliX5 - x • pauliY5) =
    (2 * Complex.I * x) • (x • pauliX5 + y • pauliY5 + z • pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX5, pauliY5, pauliZ] <;>
    ring_nf <;> simp [Complex.I_sq]

omit [DecidableEq B] [Nonempty B] in
/-- Entrywise formula for `(localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ P) * localLiftA g`. -/
private theorem localLiftA_conj_kron_bus5 (g : SiteGate B) (OA OB : QMat)
    (P : CMatrix (Bus B) (Bus B)) (a1 b1 a2 b2 : Qubit) (i j : Bus B) :
    ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ P) * localLiftA g) ((a1, b1), i) ((a2, b2), j) =
    (gᴴ * (OA ⊗ₖ P) * g) (a1, i) (a2, j) * OB b1 b2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hIn (x : Path) (k : Bus B) :
      ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ P)) ((a1, b1), i) (x, k) =
      (gᴴ * (OA ⊗ₖ P)) (a1, i) (x.1, k) * OB b1 x.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ y : Path, ∑ m : Bus B,
          (localLiftA g)ᴴ ((a1, b1), i) (y, m) * ((OA ⊗ₖ OB) ⊗ₖ P) (y, m) (x, k)) =
        ∑ ya : Qubit, ∑ m : Bus B,
          star (g (ya, m) (a1, i)) * (OA ya x.1 * OB b1 x.2 * P m k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ya _ => ?_
      rw [Finset.sum_eq_single b1]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro yb _ hyb
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [Matrix.conjTranspose_apply, hyb]
      · intro h; exact (h (Finset.mem_univ b1)).elim
    rw [hL]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ya _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]; ring
  simp_rw [hIn]
  rw [Fintype.sum_prod_type]
  have hOut :
      (∑ xa : Qubit, ∑ xb : Qubit, ∑ k : Bus B,
        (gᴴ * (OA ⊗ₖ P)) (a1, i) (xa, k) * OB b1 xb * localLiftA g ((xa, xb), k) ((a2, b2), j)) =
      ∑ xa : Qubit, ∑ k : Bus B,
        (gᴴ * (OA ⊗ₖ P)) (a1, i) (xa, k) * OB b1 b2 * g (xa, k) (a2, j) := by
    refine Finset.sum_congr rfl fun xa _ => ?_
    rw [Finset.sum_eq_single b2]
    · refine Finset.sum_congr rfl fun k _ => by simp
    · intro xb _ hxb
      refine Finset.sum_eq_zero fun k _ => by simp [hxb]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  rw [hOut, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xa _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

omit [Nonempty B] in
/-- Reusable helper: if `M : SiteGate B` commutes with `O ⊗ₖ 1` for all `O : QMat`, then
`M = onSite (fun x y => M (0, x) (0, y))`. -/
private theorem siteGate_comm_qubit_eq_onSite (M : SiteGate B)
    (hComm : ∀ O : QMat, (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M =
      M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) :
    M = onSite (fun x y => M (0, x) (0, y)) := by
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  have hEnt (p q r s : Qubit) :
      (if r = p then M (q, m1) (s, m2) else 0) = (if q = s then M (r, m1) (p, m2) else 0) := by
    have h0 := congrFun (congrFun (hComm (Matrix.single p q (1 : ℂ))) (r, m1)) (s, m2)
    have hL0 :
        (((Matrix.single p q (1 : ℂ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M) (r, m1) (s, m2) =
        if r = p then M (q, m1) (s, m2) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single m1]
        · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply_eq, mul_one,
            and_true]
          by_cases h : r = p
          · subst h; simp
          · simp [h, Ne.symm h]
        · intro m _ hm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun m _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ q)).elim
    have hR0 :
        (M * ((Matrix.single p q (1 : ℂ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (r, m1) (s, m2) =
        if q = s then M (r, m1) (p, m2) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single m2]
        · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply_eq, mul_one,
            true_and]
          by_cases h : q = s <;> simp [h]
        · intro m _ hm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun m _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hL0, hR0] at h0; exact h0
  simp only [onSite, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a1 = a2
  · subst ha
    have h1 := hEnt 0 a1 0 a1
    simp only [↓reduceIte] at h1
    simpa only [↓reduceIte, one_mul] using h1
  · have h1 := hEnt a1 a1 a1 a2
    simp only [↓reduceIte, if_neg ha] at h1
    simpa only [if_neg ha, zero_mul] using h1

omit [Nonempty B] in
/-- Reusable trace pullback identity for `localLiftA g` on `M ⊗ₖ Matrix.single j i 1`. -/
private theorem trace_liftA_single_eq_siteBlock_sliceA (M : Matter) (g : SiteGate B)
    (OA OB : QMat) (j i : Bus B) :
    ((OA ⊗ₖ OB) * partialTraceRight (localLiftA g *
      (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
    (siteBlock (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j * sliceA_r3 M OB).trace := by
  have hPtr (N : Gate (Bus B)) :
      ((OA ⊗ₖ OB) * partialTraceRight N).trace =
      (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * N).trace := by
    rw [Matrix.trace]
    conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single m]
    · simp [Matrix.kroneckerMap_apply]
    · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm)]
    · intro h; exact (h (Finset.mem_univ m)).elim
  rw [hPtr]
  have hCyc :
      (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
      (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
        (M ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by
    calc
      (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace
          = ((localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) *
              ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))).trace := Matrix.trace_mul_comm _ _
      _ = ((localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ))) *
            ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
            (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)))).trace := Matrix.trace_mul_comm _ _
      _ = (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
            (M ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by simp only [Matrix.mul_assoc]
  rw [hCyc, Matrix.trace, Fintype.sum_prod_type]
  have hCollapse :
      (∑ p : Path, ∑ m : Bus B,
        (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          (M ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m) (p, m)) =
      ∑ p : Path, ∑ q : Path,
        ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) (p, i) (q, j) * M q p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro m _ hmi
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hmi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [Matrix.diag_apply]
  rw [hCollapse]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [localLiftA_conj_kron_bus5 g OA OB (1 : CMatrix (Bus B) (Bus B))]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, siteBlock, sliceA_r3,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  refine Finset.sum_congr rfl fun b2 _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end PauliHelpers

/-! ## Section 1: Two-Clock `Z`-Conjugation Dichotomy, Regime Off-Edge Vanishing, Universal
`D * gA` Non-Edge Equivariance Law, & Regime-2 Same-Order `orderProj 0` Closure -/

section TwoClockAndEquivariance

/-- **Exact Two-Clock `Z`-Conjugation Dichotomy (ZERO `hLA_sim` needed):**
From `ctx.hTO_not_prop.1` alone, it is impossible for BOTH a same-order clock conjugation
`(ctx.LA c)ᴴ * pauliZ * ctx.LA c` AND the cross-order clock conjugation
`(ctx.LA 0)ᴴ * pauliZ * ctx.LA 1` to lie in `ℂ • pauliZ`. -/
theorem two_clock_not_both_same_and_cross_Z (ctx : QuantumContext B) (c : Qubit) (w₁ w₂ : ℂ)
    (hSame : (ctx.LA c)ᴴ * pauliZ * ctx.LA c = w₁ • pauliZ)
    (hCross : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w₂ • pauliZ) : False := by
  have hw₁ : w₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hSame
    have hZ : pauliZ = 0 := by
      calc
        pauliZ = ctx.LA c * ((ctx.LA c)ᴴ * pauliZ * ctx.LA c) * (ctx.LA c)ᴴ := by
          simp only [Matrix.mul_assoc, (ctx.hLA_unit c).2, Matrix.mul_one]
          rw [← Matrix.mul_assoc (ctx.LA c) (ctx.LA c)ᴴ, (ctx.hLA_unit c).2, Matrix.one_mul]
        _ = 0 := by rw [hSame, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun hZ 0) 0; simp [pauliZ] at h00
  have hw₂ : w₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hCross
    have hZ : pauliZ = 0 := by
      calc
        pauliZ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * (ctx.LA 1)ᴴ := by
          simp only [Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.mul_one]
          rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul]
        _ = 0 := by rw [hCross, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun hZ 0) 0; simp [pauliZ] at h00
  rcases qubit_eq_zero_or_one c with rfl | rfl
  · have hEq : ctx.LA 0 = (w₁ / w₂) • ctx.LA 1 := by
      have h1 : pauliZ * ctx.LA 0 = w₁ • (ctx.LA 0 * pauliZ) := by
        calc
          pauliZ * ctx.LA 0 = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul]
          _ = w₁ • (ctx.LA 0 * pauliZ) := by rw [hSame, Matrix.mul_smul]
      have h2 : pauliZ * ctx.LA 1 = w₂ • (ctx.LA 0 * pauliZ) := by
        calc
          pauliZ * ctx.LA 1 = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul]
          _ = w₂ • (ctx.LA 0 * pauliZ) := by rw [hCross, Matrix.mul_smul]
      have h3 : pauliZ * ctx.LA 0 = (w₁ / w₂) • (pauliZ * ctx.LA 1) := by
        rw [h1, h2, smul_smul, div_mul_cancel₀ _ hw₂]
      calc
        ctx.LA 0 = pauliZ * (pauliZ * ctx.LA 0) := by
          rw [← Matrix.mul_assoc, pauliZ_sq5, Matrix.one_mul]
        _ = (w₁ / w₂) • (pauliZ * (pauliZ * ctx.LA 1)) := by rw [h3, Matrix.mul_smul]
        _ = (w₁ / w₂) • ctx.LA 1 := by rw [← Matrix.mul_assoc, pauliZ_sq5, Matrix.one_mul]
    exact ctx.hTO_not_prop.1 (w₁ / w₂) hEq
  · have hCross10 : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = (star w₂) • pauliZ := by
      have hH := congrArg Matrix.conjTranspose hCross
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm5, Matrix.mul_assoc] using hH
    have hEq : ctx.LA 0 = (star w₂ / w₁) • ctx.LA 1 := by
      have h1 : pauliZ * ctx.LA 1 = w₁ • (ctx.LA 1 * pauliZ) := by
        calc
          pauliZ * ctx.LA 1 = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ, (ctx.hLA_unit 1).2, Matrix.one_mul]
          _ = w₁ • (ctx.LA 1 * pauliZ) := by rw [hSame, Matrix.mul_smul]
      have h2 : pauliZ * ctx.LA 0 = (star w₂) • (ctx.LA 1 * pauliZ) := by
        calc
          pauliZ * ctx.LA 0 = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ, (ctx.hLA_unit 1).2, Matrix.one_mul]
          _ = (star w₂) • (ctx.LA 1 * pauliZ) := by rw [hCross10, Matrix.mul_smul]
      have h3 : pauliZ * ctx.LA 0 = (star w₂ / w₁) • (pauliZ * ctx.LA 1) := by
        rw [h1, h2, smul_smul, div_mul_cancel₀ _ hw₁]
      calc
        ctx.LA 0 = pauliZ * (pauliZ * ctx.LA 0) := by
          rw [← Matrix.mul_assoc, pauliZ_sq5, Matrix.one_mul]
        _ = (star w₂ / w₁) • (pauliZ * (pauliZ * ctx.LA 1)) := by rw [h3, Matrix.mul_smul]
        _ = (star w₂ / w₁) • ctx.LA 1 := by rw [← Matrix.mul_assoc, pauliZ_sq5, Matrix.one_mul]
    exact ctx.hTO_not_prop.1 (star w₂ / w₁) hEq

/-- **Exact Off-Edge Vanishing From Clock Non-`Z` Guard:**
Whenever `(i, j)` is a non-edge (`i ≠ j, h.H i j = 0`) and
`∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ`, the `(i, j)` Heisenberg block of
`gᴴ * (O ⊗ₖ 1) * g` vanishes identically for EVERY admitted Alice gate `g` and EVERY `O : QMat`. -/
theorem eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNotZ : ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  have hAnnG : partialTraceRight (localLiftA g *
      (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) = 0 :=
    (ctx.hAnn _ hg _ hKer).1
  have hOrth : ∀ S : QMat, S ∈ sliceSubspaceA_r3 ctx.ω.matrix →
      (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j * S).trace = 0 := by
    rintro S ⟨OB, rfl⟩
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight (localLiftA g *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace = 0 := by
      rw [hAnnG, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_liftA_single_eq_siteBlock_sliceA] at hTr0
    exact hTr0
  obtain ⟨z, hz⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth
  have hMem : pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx :=
    eq_tilted_clock_captures_Z_offPhase ctx h i j hij hOff hNotZ
  have hOrthZ := eq_tilted_mixedWordAliceSpan_orth_localA_pullback ctx g hg O _ hMem
  have hCalc :
      ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * (pauliZ ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
      (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j * pauliZ).trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    conv_rhs => rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_rhs => rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply, siteBlock]
      · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro m _ hmi
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hmi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hCalc, hz, Matrix.smul_mul, Matrix.trace_smul, pauliZ_mul_pauliZ_trace, smul_eq_mul] at hOrthZ
  have hz0 : z = 0 := (mul_eq_zero.mp hOrthZ).resolve_right (by norm_num)
  rw [hz, hz0, zero_smul]

/-- **Regime 1 Implies `ZeroOffPhaseA` Automatically:**
Whenever NONE of `(LA 0)ᴴ Z (LA 0)`, `(LA 1)ᴴ Z (LA 1)`, `(LA 0)ᴴ Z (LA 1)` lies in `ℂ • pauliZ`,
`ZeroOffPhaseA ctx h g` holds unconditionally for EVERY admitted Alice gate `g ∈ ctx.G`. -/
theorem regime1_implies_zeroOffPhaseA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ZeroOffPhaseA ctx h g := by
  intro O i j hij hOff
  have hNotZ : ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · simpa only [hi, hj] using hR00
    · simpa only [hi, hj] using hR01
    · intro w hw
      rw [hi, hj] at hw
      have hH := congrArg Matrix.conjTranspose hw
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm5] at hH
      rw [← Matrix.mul_assoc] at hH
      exact hR01 (star w) hH
    · simpa only [hi, hj] using hR11
  exact eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hij hOff hNotZ

/-- **Regime 2 Cross-Order Non-Edge Vanishing (ZERO `ZeroOffPhaseA`!):**
Whenever `(LA 0)ᴴ Z (LA 0) ∈ ℂ • Z` OR `(LA 1)ᴴ Z (LA 1) ∈ ℂ • Z`, every admitted Alice gate `g`
has ZERO Heisenberg block on EVERY cross-order non-edge `(i, j)` (`i.1 ≠ j.1, h.H i j = 0`). -/
theorem regime2_cross_order_off_edge_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hReg2 : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  have hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := by
    intro w hw
    rcases hReg2 with ⟨w₁, h1⟩ | ⟨w₁, h1⟩
    · exact two_clock_not_both_same_and_cross_Z ctx 0 w₁ w h1 hw
    · exact two_clock_not_both_same_and_cross_Z ctx 1 w₁ w h1 hw
  have hNotZ : ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · exact (hCross (hi.trans hj.symm)).elim
    · simpa only [hi, hj] using hR01
    · intro w hw
      rw [hi, hj] at hw
      have hH := congrArg Matrix.conjTranspose hw
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm5] at hH
      rw [← Matrix.mul_assoc] at hH
      exact hR01 (star w) hH
    · exact (hCross (hi.trans hj.symm)).elim
  have hij : i ≠ j := fun hEq => hCross (congrArg Prod.fst hEq)
  exact eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hij hOff hNotZ

/-- **Regime 3 Same-Order Non-Edge Vanishing (ZERO `ZeroOffPhaseA`!):**
Whenever `(LA 0)ᴴ Z (LA 0) ∉ ℂ • Z` AND `(LA 1)ᴴ Z (LA 1) ∉ ℂ • Z`, every admitted Alice gate `g`
has ZERO Heisenberg block on EVERY same-order non-edge `(i, j)` (`i ≠ j, i.1 = j.1, h.H i j = 0`). -/
theorem regime3_same_order_off_edge_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (i j : Bus B) (hij : i ≠ j) (hSame : i.1 = j.1) (hOff : h.H i j = 0) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  have hNotZ : ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    rw [← hSame]
    rcases qubit_eq_zero_or_one i.1 with hi | hi
    · simpa only [hi] using hR00
    · simpa only [hi] using hR11
  exact eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hij hOff hNotZ

/-- **Universal `D * gA` Non-Edge `orderProj 0` Equivariance Law (ALL 3 Regimes, ZERO `ZeroOffPhaseA`!):**
For EVERY admitted Alice gate `g`, EVERY non-edge `(i, j)` (`i ≠ j, h.H i j = 0`), and ALL
`OA OB : QMat`, the `orderProj 0` pullback block satisfies the exact clock-equivariance identity
under `UA_c := (ctx.LA 1)ᴴ * ctx.LA 0` and `UB_c := (ctx.LB 1)ᴴ * ctx.LB 0`. -/
theorem eq_tilted_non_edge_orderProj0_clock_equivariance
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (OA OB : QMat) :
    (siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) i j * sliceA_r3 ctx.ω.matrix OB).trace =
    (siteBlock (gᴴ * (((ctx.LA 1)ᴴ * ctx.LA 0 * OA * (ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ
        orderProj (B := B) 0) * g) i j *
      sliceA_r3 ctx.ω.matrix ((ctx.LB 1)ᴴ * ctx.LB 0 * OB * (ctx.LB 0)ᴴ * ctx.LB 1)).trace := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := D * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem _ hg
  have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ) = 0 :=
    (ctx.hAnn W hWmem _ hKer).1
  let OA0 : QMat := ctx.LA 0 * OA * (ctx.LA 0)ᴴ
  let OB0 : QMat := ctx.LB 0 * OB * (ctx.LB 0)ᴴ
  have hTr0 : ((OA0 ⊗ₖ OB0) * partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace = 0 := by
    rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
  -- Compute `Dᴴ * ((OA0 ⊗ OB0) ⊗ 1) * D` = `((LA 0ᴴ OA0 LA 0 ⊗ LB 0ᴴ OB0 LB 0) ⊗ P0) + ((LA 1ᴴ OA0 LA 1 ⊗ LB 1ᴴ OB0 LB 1) ⊗ P1)`!
  let OA1 : QMat := (ctx.LA 1)ᴴ * ctx.LA 0 * OA * (ctx.LA 0)ᴴ * ctx.LA 1
  let OB1 : QMat := (ctx.LB 1)ᴴ * ctx.LB 0 * OB * (ctx.LB 0)ᴴ * ctx.LB 1
  have hLA0 : (ctx.LA 0)ᴴ * OA0 * ctx.LA 0 = OA := by
    simp only [OA0, Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.mul_one]
    rw [← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0), (ctx.hLA_unit 0).1, Matrix.one_mul]
  have hLB0 : (ctx.LB 0)ᴴ * OB0 * ctx.LB 0 = OB := by
    simp only [OB0, Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.mul_one]
    rw [← Matrix.mul_assoc (ctx.LB 0)ᴴ (ctx.LB 0), (ctx.hLB_unit 0).1, Matrix.one_mul]
  have hLA1 : (ctx.LA 1)ᴴ * OA0 * ctx.LA 1 = OA1 := by
    simp only [OA0, OA1, Matrix.mul_assoc]
  have hLB1 : (ctx.LB 1)ᴴ * OB0 * ctx.LB 1 = OB1 := by
    simp only [OB0, OB1, Matrix.mul_assoc]
  have hDconj :
      Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      (OA ⊗ₖ OB) ⊗ₖ orderProj (B := B) 0 + (OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1 := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hDent (x y : Whole (Bus B)) :
        D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
      rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
      simpa only [D] using sharedTemporalOp_entry ctx.LA ctx.LB (xa, xb) (ya, yb) xm ym
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m2]
    · have hIn (p : Path) :
          (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
          if m1 = m2 then
            ∑ q : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) (a1, b1) q * (OA0 ⊗ₖ OB0) q p
          else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single m2]
        · by_cases hm : m1 = m2
          · subst hm
            simp only [↓reduceIte, Matrix.conjTranspose_apply, hDent, Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, mul_one, star_mul']
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hm), star_zero, zero_mul]
        · intro k _ hkm
          refine Finset.sum_eq_zero fun q _ => by
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkm, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      simp_rw [hIn]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte, hDent, Matrix.add_apply, Matrix.kroneckerMap_apply,
          orderProj, Matrix.diagonal_apply_eq]
        have hBlock :
            (∑ x : Path, (∑ q : Path, ((ctx.LA m1.1)ᴴ a1 q.1 * (ctx.LB m1.1)ᴴ b1 q.2) *
              (OA0 q.1 x.1 * OB0 q.2 x.2)) * (ctx.LA m1.1 x.1 a2 * ctx.LB m1.1 x.2 b2)) =
            (((ctx.LA m1.1)ᴴ * OA0 * ctx.LA m1.1) a1 a2) * (((ctx.LB m1.1)ᴴ * OB0 * ctx.LB m1.1) b1 b2) := by
          have hMul :
              (((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) * (OA0 ⊗ₖ OB0) * (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1))
                (a1, b1) (a2, b2) =
              (((ctx.LA m1.1)ᴴ * OA0 * ctx.LA m1.1) ⊗ₖ ((ctx.LB m1.1)ᴴ * OB0 * ctx.LB m1.1))
                (a1, b1) (a2, b2) := by
            simp only [← Matrix.mul_kronecker_mul]
          simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply] using hMul
        rw [hBlock]
        rcases qubit_eq_zero_or_one m1.1 with h0 | h1
        · simp [h0, hLA0, hLB0]
        · simp [h1, hLA1, hLB1]
      · simp only [hm, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm, mul_zero, add_zero]
    · intro k _ hkm
      refine Finset.sum_eq_zero fun p _ => by simp only [hDent, if_neg hkm, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m2)).elim
  -- Pull trace back: `Tr((OA0 ⊗ OB0) * ptr(D * g * (ω ⊗ |j><i|) * gᴴ * Dᴴ))`
  --   `= Tr( (gᴴ * Dᴴ * ((OA0 ⊗ OB0) ⊗ 1) * D * g) * (ω ⊗ |j><i|) )`!
  have hPtrTr (M : Gate (Bus B)) :
      ((OA0 ⊗ₖ OB0) * partialTraceRight M).trace =
      (((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M).trace := by
    rw [Matrix.trace]
    conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single m]
    · simp [Matrix.kroneckerMap_apply]
    · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm)]
    · intro h; exact (h (Finset.mem_univ m)).elim
  rw [hPtrTr] at hTr0
  have hCyc :
      (((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace =
      (((localLiftA g)ᴴ * (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by
    simp only [W, Matrix.conjTranspose_mul]
    calc
      (((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (D * localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) *
            ((localLiftA g)ᴴ * Dᴴ))).trace
          = ((D * localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * ((localLiftA g)ᴴ * Dᴴ)) *
              ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))).trace := Matrix.trace_mul_comm _ _
      _ = ((D * (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)) *
            (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
            (D * (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) *
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) *
            (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) *
            ((localLiftA g)ᴴ * (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((localLiftA g)ᴴ * (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D)) *
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((localLiftA g)ᴴ * (Dᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) *
            localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by simp only [Matrix.mul_assoc]
  rw [hCyc, hDconj, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add] at hTr0
  have hTerm (MA MB : QMat) (P : CMatrix (Bus B) (Bus B)) :
      (((localLiftA g)ᴴ * ((MA ⊗ₖ MB) ⊗ₖ P) * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
      (siteBlock (gᴴ * (MA ⊗ₖ P) * g) i j * sliceA_r3 ctx.ω.matrix MB).trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply]
    have hCollapse :
        (∑ p : Path, ∑ m : Bus B,
          (((localLiftA g)ᴴ * ((MA ⊗ₖ MB) ⊗ₖ P) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m) (p, m)) =
        ∑ p : Path, ∑ q : Path,
          ((localLiftA g)ᴴ * ((MA ⊗ₖ MB) ⊗ₖ P) * localLiftA g) (p, i) (q, j) * ctx.ω.matrix q p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Ne.symm hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro m _ hmi
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hmi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hCollapse]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [localLiftA_conj_kron_bus5 g MA MB P]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, siteBlock, sliceA_r3,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    refine Finset.sum_congr rfl fun b2 _ => ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hTerm OA OB (orderProj (B := B) 0), hTerm OA1 OB1 (orderProj (B := B) 1)] at hTr0
  -- Use `orderProj 0 + orderProj 1 = 1` and `siteBlock (gᴴ * (OA1 ⊗ 1) * g) i j ∈ ℂ • pauliZ`!
  have hP01 : orderProj (B := B) 0 + orderProj (B := B) 1 = (1 : CMatrix (Bus B) (Bus B)) := by
    ext m1 m2
    by_cases hm : m1 = m2
    · subst hm
      rcases qubit_eq_zero_or_one m1.1 with h0 | h1
      · simp [orderProj, h0]
      · simp [orderProj, h1]
    · simp [orderProj, hm]
  have hSplit :
      siteBlock (gᴴ * (OA1 ⊗ₖ orderProj (B := B) 0) * g) i j +
      siteBlock (gᴴ * (OA1 ⊗ₖ orderProj (B := B) 1) * g) i j =
      siteBlock (gᴴ * (OA1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j := by
    ext a b
    have hKron :
        OA1 ⊗ₖ orderProj (B := B) 0 + OA1 ⊗ₖ orderProj (B := B) 1 =
        OA1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) := by
      rw [← hP01]
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    have hM :
        gᴴ * (OA1 ⊗ₖ orderProj (B := B) 0) * g + gᴴ * (OA1 ⊗ₖ orderProj (B := B) 1) * g =
        gᴴ * (OA1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
      rw [← hKron, Matrix.mul_add, Matrix.add_mul]
    have hE := congrFun (congrFun hM (a, i)) (b, j)
    simpa only [siteBlock, Matrix.add_apply] using hE
  have hAnnG1 : partialTraceRight (localLiftA g *
      (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) = 0 :=
    (ctx.hAnn _ hg _ hKer).1
  have hOrth1 : ∀ S : QMat, S ∈ sliceSubspaceA_r3 ctx.ω.matrix →
      (siteBlock (gᴴ * (OA1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j * S).trace = 0 := by
    rintro S ⟨OB', rfl⟩
    have h0 : ((OA1 ⊗ₖ OB') * partialTraceRight (localLiftA g *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace = 0 := by
      rw [hAnnG1, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_liftA_single_eq_siteBlock_sliceA] at h0
    exact h0
  have hSumZero :
      (siteBlock (gᴴ * (OA1 ⊗ₖ orderProj (B := B) 0) * g) i j * sliceA_r3 ctx.ω.matrix OB1).trace +
      (siteBlock (gᴴ * (OA1 ⊗ₖ orderProj (B := B) 1) * g) i j * sliceA_r3 ctx.ω.matrix OB1).trace = 0 := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, hSplit]
    exact hOrth1 _ ⟨OB1, rfl⟩
  linear_combination hTr0 - hSumZero

/-- **Regime-2 Same-Order-Edges `orderProj 0` Bare-Projection Theorem (Allowing Arbitrary `Z_g ≠ 0`
on Same-Order Non-Edges!):**
In Regime 2 (`(LA 0)ᴴ Z (LA 0) ∈ ℂ • Z` OR `(LA 1)ᴴ Z (LA 1) ∈ ℂ • Z`) with all matching edges
same-order (`∀ u v, h.H u v ≠ 0 → u.1 = v.1`), EVERY admitted Alice gate `g ∈ ctx.G` conjugates
`siteSupport (orderZeroSet B)` to a bare Hermitian bus projection `onSite Q₀` with
`InStrictB2L h.H Q₀`! -/
theorem regime2_same_order_edges_localA_preserves_orderProj0
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hReg2 : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ Q₀ : CMatrix (Bus B) (Bus B),
      Q₀.IsHermitian ∧ Q₀ * Q₀ = Q₀ ∧ InStrictB2L h.H Q₀ ∧
      g * siteSupport (orderZeroSet B) * gᴴ = onSite Q₀ := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  -- Step 1: For EVERY `O : QMat`, `gᴴ * (O ⊗ₖ 1) * g` commutes with `siteSupport (orderZeroSet B)`!
  have hCommPull (O : QMat) :
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * siteSupport (orderZeroSet B) =
      siteSupport (orderZeroSet B) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have hSup (x y : Qubit × Bus B) :
        siteSupport (orderZeroSet B) x y =
        if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2.1 = 0 then (1 : ℂ) else 0 := by
      rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
      simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, orderZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : ax = ay <;> by_cases hm : mx = my <;> by_cases h0 : mx.1 = 0 <;>
        simp [ha, hm, h0]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : Qubit, ∑ m : Bus B,
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a, m) *
            siteSupport (orderZeroSet B) (a, m) (a2, m2)) =
        if m2.1 = 0 then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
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
          siteSupport (orderZeroSet B) (a1, m1) (a, m) *
            (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, m) (a2, m2)) =
        if m1.1 = 0 then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [Ne.symm ha]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1.1 = 0 <;> by_cases h2 : m2.1 = 0
    · simp [h1, h2]
    · have hCross : m1.1 ≠ m2.1 := fun eq => h2 (eq ▸ h1)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact hCross (hAllSame m1 m2 hne)
      have hBlk := regime2_cross_order_off_edge_zero ctx h hReg2 g hg O m1 m2 hCross hOff
      have h0 := congrFun (congrFun hBlk a1) a2
      simp only [siteBlock, Matrix.zero_apply] at h0
      simp [h1, h2, h0]
    · have hCross : m1.1 ≠ m2.1 := fun eq => h1 (eq.trans h2)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact hCross (hAllSame m1 m2 hne)
      have hBlk := regime2_cross_order_off_edge_zero ctx h hReg2 g hg O m1 m2 hCross hOff
      have h0 := congrFun (congrFun hBlk a1) a2
      simp only [siteBlock, Matrix.zero_apply] at h0
      simp [h1, h2, h0]
    · simp [h1, h2]
  -- Step 2: Therefore `M := g * siteSupport (orderZeroSet B) * gᴴ` commutes with `O ⊗ₖ 1` for ALL `O`,
  -- hence `M = 1 ⊗ₖ Q₀ = onSite Q₀`!
  let M : SiteGate B := g * siteSupport (orderZeroSet B) * gᴴ
  have hCommM (O : QMat) :
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have hC := congrArg (fun X => g * X * gᴴ) (hCommPull O)
    dsimp only at hC
    have hL : g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
        siteSupport (orderZeroSet B)) * gᴴ = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
      simp only [M, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
    have hR : g * (siteSupport (orderZeroSet B) *
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ =
        M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      simp only [M, Matrix.mul_assoc, hgR, Matrix.mul_one]
    rw [hL, hR] at hC
    exact hC
  let Q₀ : CMatrix (Bus B) (Bus B) := fun i j => M (0, i) (0, j)
  have hM_eq : M = onSite Q₀ := siteGate_comm_qubit_eq_onSite M hCommM
  -- Step 3: `Q₀` is Hermitian and idempotent (inherited from `siteSupport (orderZeroSet B)`)!
  have hSupH : (siteSupport (orderZeroSet B)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, siteSupport, mediatorSupportProj,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases h0 : m1 ∈ orderZeroSet B <;>
      simp_all [eq_comm]
  have hSupI : siteSupport (orderZeroSet B) * siteSupport (orderZeroSet B) =
      siteSupport (orderZeroSet B) := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext k; by_cases hk : k ∈ orderZeroSet B <;> simp [hk]
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hSupH.eq, Matrix.mul_assoc]
  have hMI : M * M = M := by
    calc
      M * M = g * (siteSupport (orderZeroSet B) * ((gᴴ * g) * siteSupport (orderZeroSet B))) * gᴴ := by
        simp only [M, Matrix.mul_assoc]
      _ = M := by rw [hgU, Matrix.one_mul, hSupI]
  have hQ0H : Q₀.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have h0 := congrFun (congrFun hMH.eq (0, i)) (0, j)
    simpa [Q₀, Matrix.conjTranspose_apply] using h0
  have hQ0I : Q₀ * Q₀ = Q₀ := by
    apply kron_one_left_injective
    have h1 : (onSite Q₀) * (onSite Q₀) = onSite Q₀ := by rwa [← hM_eq]
    simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using h1
  -- Step 4: `InStrictB2L h.H Q₀` from `hAnn` population readout of `gᴴ` summed over `orderZeroSet B`!
  have hQ0L : InStrictB2L h.H Q₀ := by
    have hOrthKer : ∀ X : CMatrix (Bus B) (Bus B),
        InQuantumShadowKernel ctx.ω.matrix ctx.T X → (Q₀ * X).trace = 0 := by
      intro X hX
      have hPop := (ctx.hAnn (localLiftA gᴴ) hgH X hX).2
      have hSum0 : (∑ j ∈ orderZeroSet B,
          (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = 0 :=
        Finset.sum_eq_zero fun j _ => hPop j
      have hSumEq :
          (∑ j ∈ orderZeroSet B,
            (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) =
          (Q₀ * X).trace := by
        have hEach (j : Bus B) :
            (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace =
            ∑ p : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, j) (p, j) := by
          rw [compressedEffect_trace_eq_diag_sum]
        simp_rw [hEach]
        have hTrPull :
            (∑ j ∈ orderZeroSet B, ∑ p : Path,
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, j) (p, j)) =
            (((1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B)) *
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace := by
          conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type]
          have hFilt :
              (∑ j : Bus B, ∑ p : Path,
                (((1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B)) *
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (p, j) (p, j)) =
              ∑ j : Bus B, if j ∈ orderZeroSet B then
                ∑ p : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, j) (p, j)
              else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hIn (p : Path) :
                (((1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B)) *
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (p, j) (p, j) =
                if j ∈ orderZeroSet B then
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, j) (p, j)
                else 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
              · rw [Finset.sum_eq_single j]
                · by_cases hj : j ∈ orderZeroSet B <;>
                    simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
                · intro k _ hkj; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hkj]
                · intro h; exact (h (Finset.mem_univ j)).elim
              · intro q _ hqp
                refine Finset.sum_eq_zero fun k _ => by
                  simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqp)]
              · intro h; exact (h (Finset.mem_univ p)).elim
            simp_rw [hIn]
            by_cases hj : j ∈ orderZeroSet B <;> simp [hj]
          have hSwap :
              (∑ p : Path, ∑ j : Bus B,
                (((1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B)) *
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (p, j) (p, j)) =
              ∑ j ∈ orderZeroSet B, ∑ p : Path,
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, j) (p, j) := by
            rw [Finset.sum_comm, hFilt, Finset.sum_ite_mem, Finset.univ_inter]
          simpa only [Matrix.diag_apply] using hSwap.symm
        rw [hTrPull]
        have hLiftSup : localLiftA (siteSupport (orderZeroSet B)) =
            (1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B) := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [siteSupport, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
        have hLiftQ : localLiftA (onSite Q₀) = (1 : Matter) ⊗ₖ Q₀ := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
        have hCycQ :
            (((1 : Matter) ⊗ₖ mediatorSupportProj (orderZeroSet B)) *
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace =
            (localLiftA (g * siteSupport (orderZeroSet B) * gᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
          rw [← hLiftSup]
          conv_rhs => rw [← HeadlineShadowGQFTExclusion.localLiftA_mul,
            ← HeadlineShadowGQFTExclusion.localLiftA_mul]
          calc
            (localLiftA (siteSupport (orderZeroSet B)) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace
                = ((localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) *
                    localLiftA (siteSupport (orderZeroSet B))).trace := Matrix.trace_mul_comm _ _
            _ = ((localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) *
                  ((localLiftA gᴴ)ᴴ * localLiftA (siteSupport (orderZeroSet B)))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (((localLiftA gᴴ)ᴴ * localLiftA (siteSupport (orderZeroSet B))) *
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X))).trace := Matrix.trace_mul_comm _ _
            _ = ((localLiftA gᴴ)ᴴ * localLiftA (siteSupport (orderZeroSet B)) *
                  localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)).trace := by simp only [Matrix.mul_assoc]
            _ = (localLiftA g * localLiftA (siteSupport (orderZeroSet B)) *
                  localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)).trace := by
                  rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hCycQ, show g * siteSupport (orderZeroSet B) * gᴴ = onSite Q₀ from hM_eq, hLiftQ,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
          ctx.ω.trace_one, one_mul]
      rw [hSumEq] at hSum0
      exact hSum0
    -- Every `Q₀` orthogonal to `ker(H)` lies in `InStrictB2L h.H Q₀`:
    obtain ⟨u0, v0, huv0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
      by_contra hc; push_neg at hc
      exact h.nonzero (Matrix.ext hc)
    let c : ℂ := Q₀ v0 u0 / h.H v0 u0
    have hHvu0 : h.H v0 u0 ≠ 0 := by
      have hSym : h.H v0 u0 = star (h.H u0 v0) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v0) u0).symm
      rw [hSym]; exact star_ne_zero.mpr huv0
    refine ⟨fun k => Q₀ k k, c, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp [h.diagonal_zero i]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hHij : h.H i j = 0
      · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
          apply (h.kernel _).mpr
          refine ⟨fun k => ?_, ?_⟩
          · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
            simp [hne]
          · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
        have h0 := hOrthKer _ hKer
        simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h0
        rw [h0, hHij, mul_zero]
      · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T
            (h.H v0 u0 • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single u0 v0 (1 : ℂ)) := by
          apply (h.kernel _).mpr
          refine ⟨fun k => ?_, ?_⟩
          · have hne1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
            have huv_ne : u0 ≠ v0 := fun eq => huv0 (eq ▸ h.diagonal_zero u0)
            have hne2 : ¬ (u0 = k ∧ v0 = k) := fun ⟨a, b⟩ => huv_ne (a.trans b.symm)
            simp [hne1, hne2]
          · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]
            ring
        have h0 := hOrthKer _ hKer
        simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one] at h0
        have hEq : h.H v0 u0 * Q₀ i j = h.H i j * Q₀ v0 u0 := sub_eq_zero.mp h0
        dsimp only [c]
        field_simp [hHvu0]
        linear_combination hEq
  exact ⟨Q₀, hQ0H, hQ0I, hQ0L, hM_eq⟩

end TwoClockAndEquivariance

/-! ## Section 2: Exact All-`Z`-Block Rigidity & Single-Edge `X_anti` Clock Transport
(Eliminating the 4-Way `hBranch` Side Premise Completely!) -/

section AllZBlockRigidity

/-- **Single-Edge Antisymmetric Kernel Element (`edgeCount ≥ 1`):**
For ANY edge `(u, v)` (`h.H u v ≠ 0`), `h.H u v • Matrix.single u v 1 - h.H v u • Matrix.single v u 1`
always lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
theorem single_edge_anti_ker (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (u v : Bus B) (huv : h.H u v ≠ 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T
      (h.H u v • Matrix.single u v (1 : ℂ) - h.H v u • Matrix.single v u (1 : ℂ)) := by
  have hne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  apply (h.kernel _).mpr
  refine ⟨fun k => ?_, ?_⟩
  · have h1 : ¬ (u = k ∧ v = k) := fun ⟨a, b⟩ => hne (a.trans b.symm)
    have h2 : ¬ (v = k ∧ u = k) := fun ⟨a, b⟩ => hne (b.trans a.symm)
    simp [h1, h2]
  · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]
    ring

/-- If two `2 × 2` unitaries `V₀, V₁` satisfy `∀ O, ∃ z, V₀ * O * V₀ᴴ - V₁ * O * V₁ᴴ = z • pauliZ`,
then `V₁ = ζ • V₀` for some nonzero scalar `ζ : ℂ`. -/
private theorem unitary_diff_conj_in_span_pauliZ_forces_prop (V₀ V₁ : QMat)
    (hV₀ : V₀ᴴ * V₀ = 1) (hV₁ : V₁ᴴ * V₁ = 1)
    (hDiff : ∀ O : QMat, ∃ z : ℂ, V₀ * O * V₀ᴴ - V₁ * O * V₁ᴴ = z • pauliZ) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ V₁ = ζ • V₀ := by
  have hV₀R : V₀ * V₀ᴴ = 1 := mul_eq_one_comm.mp hV₀
  let W : QMat := V₀ᴴ * V₁
  have hWL : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₀ V₀ᴴ, hV₀R, Matrix.one_mul, hV₁]
  have hWR : W * Wᴴ = 1 := mul_eq_one_comm.mp hWL
  by_cases hSc : ∃ μ : ℂ, W = μ • (1 : QMat)
  · obtain ⟨μ, hW_eq⟩ := hSc
    have hμNe : μ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hW_eq
      have h1 := hWL; rw [hW_eq, Matrix.mul_zero] at h1
      exact zero_ne_one (congrFun (congrFun h1 0) 0)
    refine ⟨μ, hμNe, ?_⟩
    calc
      V₁ = V₀ * (V₀ᴴ * V₁) := by rw [← Matrix.mul_assoc, hV₀R, Matrix.one_mul]
      _ = μ • V₀ := by change V₀ * W = _; rw [hW_eq, Matrix.mul_smul, Matrix.mul_one]
  · push_neg at hSc
    obtain ⟨μ, v, hμNe, hμNorm, horth, hWeig⟩ := unitary_qubit_orthonormal_eigenbasis W hWL hSc
    let u0 := v 0; let u1 := v 1; let lam0 := μ 0; let lam1 := μ 1
    have hu0 : (∑ b : Qubit, star (u0 b) * u0 b) = 1 := by simpa [u0] using horth 0 0
    have hu1 : (∑ b : Qubit, star (u1 b) * u1 b) = 1 := by simpa [u1] using horth 1 1
    have horth01 : (∑ b : Qubit, star (u0 b) * u1 b) = 0 := by simpa [u0, u1] using horth 0 1
    have hW0 : W.mulVec u0 = lam0 • u0 := hWeig 0
    have hW1 : W.mulVec u1 = lam1 • u1 := hWeig 1
    let Q : QMat := fun a b => if b = 0 then u0 a else u1 a
    have hQL : Qᴴ * Q = 1 := by
      ext i j
      rcases qubit_eq_zero_or_one i with rfl | rfl <;> rcases qubit_eq_zero_or_one j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply, Q, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide,
          show (1 : Qubit) ≠ 0 by decide]
      · simpa [Fin.sum_univ_two] using hu0
      · simpa [Fin.sum_univ_two] using horth01
      · have hS := congrArg star horth01
        simpa [Fin.sum_univ_two, star_sum, star_mul', mul_comm] using hS
      · simpa [Fin.sum_univ_two] using hu1
    have hQR : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQL
    have hWQ : W * Q = Q * Matrix.diagonal ![lam0, lam1] := by
      ext a b
      rcases qubit_eq_zero_or_one b with rfl | rfl
      · have h0 := congrFun hW0 a
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Q, Matrix.diagonal_apply, ↓reduceIte,
          show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero,
          Matrix.cons_val_zero]
        linear_combination h0
      · have h1 := congrFun hW1 a
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Q, Matrix.diagonal_apply, ↓reduceIte,
          show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_add,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination h1
    have hQWQ : Qᴴ * W * Q = Matrix.diagonal ![lam0, lam1] := by
      rw [Matrix.mul_assoc, hWQ, ← Matrix.mul_assoc, hQL, Matrix.one_mul]
    have hNorm1 : lam1 * star lam1 = 1 := by simpa [lam1, mul_comm] using hμNorm 1
    exfalso
    let E01 : QMat := Matrix.single 0 1 (1 : ℂ)
    let E10 : QMat := Matrix.single 1 0 (1 : ℂ)
    obtain ⟨z1, hz1⟩ := hDiff (Q * E01 * Qᴴ)
    obtain ⟨z2, hz2⟩ := hDiff (Q * E10 * Qᴴ)
    let M : QMat := Qᴴ * V₀ᴴ * pauliZ * V₀ * Q
    have hPull (E : QMat) (z : ℂ) (hz : V₀ * (Q * E * Qᴴ) * V₀ᴴ - V₁ * (Q * E * Qᴴ) * V₁ᴴ = z • pauliZ) :
        E - Matrix.diagonal ![lam0, lam1] * E * (Matrix.diagonal ![lam0, lam1])ᴴ = z • M := by
      have hCong := congrArg (fun X => Qᴴ * V₀ᴴ * X * V₀ * Q) hz
      dsimp only at hCong
      have hL1 : Qᴴ * V₀ᴴ * (V₀ * (Q * E * Qᴴ) * V₀ᴴ) * V₀ * Q = E := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V₀ᴴ V₀, hV₀, Matrix.one_mul, ← Matrix.mul_assoc Qᴴ Q, hQL,
          Matrix.one_mul, ← Matrix.mul_assoc V₀ᴴ V₀, hV₀, Matrix.one_mul, hQL, Matrix.mul_one]
      have hL2 : Qᴴ * V₀ᴴ * (V₁ * (Q * E * Qᴴ) * V₁ᴴ) * V₀ * Q =
          Matrix.diagonal ![lam0, lam1] * E * (Matrix.diagonal ![lam0, lam1])ᴴ := by
        have hV01 : V₀ᴴ * V₁ = W := rfl
        have hV10 : V₁ᴴ * V₀ = Wᴴ := by simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc
          Qᴴ * V₀ᴴ * (V₁ * (Q * E * Qᴴ) * V₁ᴴ) * V₀ * Q
              = (Qᴴ * (V₀ᴴ * V₁) * Q) * E * (Qᴴ * (V₁ᴴ * V₀) * Q) := by simp only [Matrix.mul_assoc]
          _ = (Qᴴ * W * Q) * E * (Qᴴ * W * Q)ᴴ := by
                rw [hV01, hV10]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = Matrix.diagonal ![lam0, lam1] * E * (Matrix.diagonal ![lam0, lam1])ᴴ := by rw [hQWQ]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hL1, hL2] at hCong
      simpa only [M, Matrix.mul_smul, Matrix.smul_mul] using hCong
    have h1 := hPull E01 z1 hz1
    have h2 := hPull E10 z2 hz2
    have h1_01 := congrFun (congrFun h1 0) 1
    have h1_10 := congrFun (congrFun h1 1) 0
    have h2_01 := congrFun (congrFun h2 0) 1
    have h2_10 := congrFun (congrFun h2 1) 0
    simp only [E01, E10, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide,
      show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_self, and_false, false_and,
      sub_zero] at h1_01 h1_10 h2_01 h2_10
    have hFactorNe : 1 - lam0 * star lam1 ≠ 0 := by
      intro h0
      have hEq : lam0 * star lam1 = 1 := (sub_eq_zero.mp h0).symm
      have hEq2 : lam0 = lam1 := by
        calc
          lam0 = lam0 * (star lam1 * lam1) := by rw [mul_comm (star lam1), hNorm1, mul_one]
          _ = (lam0 * star lam1) * lam1 := by ring
          _ = lam1 := by rw [hEq, one_mul]
      exact hμNe hEq2
    have hz1_ne : z1 ≠ 0 := by
      intro hz0; rw [hz0, zero_mul] at h1_01; exact hFactorNe (by linear_combination h1_01)
    have hM10 : M 1 0 = 0 := (mul_eq_zero.mp h1_10.symm).resolve_left hz1_ne
    rw [hM10, mul_zero] at h2_10
    have hConj := congrArg star h2_10
    simp only [star_sub, star_one, star_mul', star_star, star_zero] at hConj
    exact hFactorNe (by linear_combination hConj)

/-- **Exact All-`Z`-Block Rigidity & Single-Edge `X_anti` Clock Transport Theorem:**
Whenever `2 ≤ h.edgeCount`, EVERY admitted Alice gate maps components to bare subsets (`hBareAll`)
and is all-`Z`-block (`hAllZ`), and every matching edge satisfies the clock non-`Z` guard
`∀ i j, h.H i j ≠ 0 → ∀ w, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ`,
then EVERY admitted Alice gate satisfies `HasDiagonalMediatorOrbit gA`! -/
theorem all_Z_block_bare_subset_edge_forces_monomial_of_clock_not_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian c).card ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)
    (hAllZ : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ (O : QMat) (u v : Bus B), u ≠ v →
        ∃ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v = z • pauliZ)
    (hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ) :
    ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA := by
  intro gA hgA
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  have hSiteInter (S₁ S₂ : Finset (Bus B)) :
      siteSupport S₁ * siteSupport S₂ = siteSupport (S₁ ∩ S₂) := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext k; by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]
  have hSiteTr (S : Finset (Bus B)) : (siteSupport S).trace = (2 : ℂ) * (S.card : ℂ) := by
    simp only [siteSupport, Matrix.trace_kronecker, mediatorSupportProj, Matrix.trace_diagonal,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [hT1]
  -- Prove `gA` maps EVERY singleton `{k}` to a singleton `{z}`, then invoke `diagonalOrbit_of_moves_singletons`!
  apply diagonalOrbit_of_moves_singletons gA hgAR
  intro k
  let c := compOf h.H h.hermitian k
  have hkC : k ∈ compSet h.H h.hermitian c := by simp [c, compSet]
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨iu, iv, hne_uv, hHiuiv, hCuv⟩
  · -- Singleton component `{w}` (`k = w`): `hBareAll` immediately gives singleton image!
    have hkw : k = w := by simpa [hw] using hkC
    subst hkw
    obtain ⟨S, hScard, hSmap⟩ := hBareAll gA hgA c
    rw [hw, Finset.card_singleton] at hScard
    obtain ⟨z, hSz⟩ := Finset.card_eq_one.mp hScard
    exact ⟨z, by rw [← hw, ← hSz]; exact hSmap⟩
  · -- 2-vertex edge component `c = {iu, iv}` mapped to `S = {u, v}`!
    have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair hne_uv]
    obtain ⟨S, hScard, hSmap⟩ := hBareAll gA hgA c
    rw [hc2] at hScard
    obtain ⟨u, v, huv_ne, hSuv⟩ := Finset.card_eq_two.mp hScard
    by_cases hHuv : h.H u v = 0
    · -- Non-edge image `S = {u, v}` (`h.H u v = 0`): intersection `S ∩ du = {u}`, `S ∩ dv = {v}` splits `{iu, iv}`!
      let du := compOf h.H h.hermitian u
      let dv := compOf h.H h.hermitian v
      have hdu_ne_dv : du ≠ dv := by
        intro hEq
        have hvDu : v ∈ compSet h.H h.hermitian du := by simp [compSet, du, hEq, dv]
        have huDu : u ∈ compSet h.H h.hermitian du := by simp [compSet, du]
        rcases small_component_vertices h.H h.hermitian du (h.small du) with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
        · exact huv_ne ((by simpa [hw] using huDu : u = w).trans (by simpa [hw] using hvDu : v = w).symm)
        · have hu1 : u = a ∨ u = b := by simpa [hCab] using huDu
          have hv1 : v = a ∨ v = b := by simpa [hCab] using hvDu
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact huv_ne rfl
          · exact hHab hHuv
          · have hSym : h.H u v = star (h.H v u) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq u) v).symm
            rw [hSym, star_eq_zero] at hHuv; exact hHab hHuv
          · exact huv_ne rfl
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
              = gAᴴ * (siteSupport S * siteSupport (compSet h.H h.hermitian d)) * gA := by rw [hSiteInter]
          _ = (gAᴴ * siteSupport S * gA) * (gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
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
        have h1 : ((compSet h.H h.hermitian c ∩ Tu).card : ℂ) = 1 :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
        exact_mod_cast h1
      have hCardV : (compSet h.H h.hermitian c ∩ Tv).card = 1 := by
        have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tv)).trace =
            (siteSupport ({v} : Finset (Bus B))).trace := by
          rw [← hBackV, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
        rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
        have h1 : ((compSet h.H h.hermitian c ∩ Tv).card : ℂ) = 1 :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
        exact_mod_cast h1
      obtain ⟨ku, hkuEq⟩ := Finset.card_eq_one.mp hCardU
      obtain ⟨kv, hkvEq⟩ := Finset.card_eq_one.mp hCardV
      rw [hkuEq] at hBackU; rw [hkvEq] at hBackV
      have hkuC : ku ∈ compSet h.H h.hermitian c := (Finset.mem_inter.mp (by rw [hkuEq]; simp)).1
      have hkvC : kv ∈ compSet h.H h.hermitian c := (Finset.mem_inter.mp (by rw [hkvEq]; simp)).1
      have hku_ne_kv : ku ≠ kv := by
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
        simp [siteSupport, mediatorSupportProj, huv_ne] at hu0
      have hEither : k = ku ∨ k = kv := by
        have h1 : ku = iu ∨ ku = iv := by simpa [hCuv] using hkuC
        have h2 : kv = iu ∨ kv = iv := by simpa [hCuv] using hkvC
        have hk1 : k = iu ∨ k = iv := by simpa [hCuv] using hkC
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hku_ne_kv rfl).elim
        · exact hk1
        · exact hk1.symm
        · exact (hku_ne_kv rfl).elim
      rcases hEither with hkk | hkk
      · rw [hkk]; refine ⟨u, ?_⟩
        calc
          gA * siteSupport ({ku} : Finset (Bus B)) * gAᴴ
              = gA * (gAᴴ * siteSupport ({u} : Finset (Bus B)) * gA) * gAᴴ := by rw [hBackU]
          _ = siteSupport ({u} : Finset (Bus B)) := by
                simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
      · rw [hkk]; refine ⟨v, ?_⟩
        calc
          gA * siteSupport ({kv} : Finset (Bus B)) * gAᴴ
              = gA * (gAᴴ * siteSupport ({v} : Finset (Bus B)) * gA) * gAᴴ := by rw [hBackV]
          _ = siteSupport ({v} : Finset (Bus B)) := by
                simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
    · -- Edge image `S = {u, v}` (`h.H u v ≠ 0`):
      -- Step A: Show `∀ O : QMat, siteBlock (gAᴴ * (O ⊗ₖ 1) * gA) iu iv = 0`!
      have hF_block_diag (O : QMat) (m1 m2 : Bus B)
          (hm1 : m1 ∈ compSet h.H h.hermitian c) (hm2 : m2 ∉ compSet h.H h.hermitian c) :
          siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0 := by
        -- Since `gA * siteSupport (compSet c) * gAᴴ = siteSupport S`, `siteSupport (compSet c)` commutes with `gAᴴ (O ⊗ 1) gA`!
        have hCommC :
            (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) * siteSupport (compSet h.H h.hermitian c) =
            siteSupport (compSet h.H h.hermitian c) * (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) := by
          have hSiteComm : (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * siteSupport S =
              siteSupport S * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
            simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          calc
            (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) * siteSupport (compSet h.H h.hermitian c)
                = gAᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ)) * gA := by
                  simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
            _ = gAᴴ * (siteSupport S * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * gA := by
                  rw [hSmap, hSiteComm]
            _ = (gAᴴ * siteSupport S * gA) * (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
            _ = siteSupport (compSet h.H h.hermitian c) * (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) := by
                  rw [← hSmap]; simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
        ext a1 a2
        have h0 := congrFun (congrFun hCommC (a1, m1)) (a2, m2)
        have hEntryL :
            ((gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) * siteSupport (compSet h.H h.hermitian c))
              (a1, m1) (a2, m2) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => ?_
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.diagonal_apply]
          by_cases hm : m = m2
          · subst hm; simp [hm2]
          · simp [hm]
        have hEntryR :
            (siteSupport (compSet h.H h.hermitian c) * (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA))
              (a1, m1) (a2, m2) =
            (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, m1) (a2, m2) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single m1]
            · simp [siteSupport, mediatorSupportProj, hm1]
            · intro m _ hm; simp [siteSupport, mediatorSupportProj, Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by
              simp [siteSupport, mediatorSupportProj, Ne.symm ha]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        rw [hEntryL, hEntryR] at h0
        simpa only [siteBlock, Matrix.zero_apply] using h0.symm
      have hZeroV : ∀ O : QMat,
          siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iu iv = 0 := by
        by_contra hNotZero
        push_neg at hNotZero
        obtain ⟨O₀, hO₀⟩ := hNotZero
        let φ : QMat → ℂ := fun O =>
          (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iu iv) 0 0
        let ψ : QMat → ℂ := fun O =>
          (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iv iu) 0 0
        have hPhiBlk (O : QMat) :
            siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iu iv = φ O • pauliZ := by
          obtain ⟨z, hz⟩ := hAllZ gA hgA O iu iv hne_uv
          have hz0 : φ O = z := by
            dsimp only [φ]; rw [hz]; simp [pauliZ]
          rw [hz0]; exact hz
        have hPsiBlk (O : QMat) :
            siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iv iu = ψ O • pauliZ := by
          obtain ⟨z, hz⟩ := hAllZ gA hgA O iv iu hne_uv.symm
          have hz0 : ψ O = z := by
            dsimp only [ψ]; rw [hz]; simp [pauliZ]
          rw [hz0]; exact hz
        have hPhiAdd (A1 A2 : QMat) : φ (A1 + A2) = φ A1 + φ A2 := by
          simp only [φ, siteBlock, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        have hPhiSmul (s : ℂ) (A1 : QMat) : φ (s • A1) = s * φ A1 := by
          simp only [φ, siteBlock, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_apply, smul_eq_mul]
        have hPsiAdd (A1 A2 : QMat) : ψ (A1 + A2) = ψ A1 + ψ A2 := by
          simp only [ψ, siteBlock, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        have hPsiSmul (s : ℂ) (A1 : QMat) : ψ (s • A1) = s * ψ A1 := by
          simp only [ψ, siteBlock, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_apply, smul_eq_mul]
        have hPhiOne : φ (1 : QMat) = 0 := by
          have hI : gAᴴ * ((1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA = 1 := by
            rw [Matrix.one_kronecker_one, Matrix.mul_one, hgAU]
          have hne : ((0 : Qubit), iu) ≠ ((0 : Qubit), iv) := fun eq => hne_uv (congrArg Prod.snd eq)
          dsimp only [φ, siteBlock]; rw [hI]; exact Matrix.one_apply_ne hne
        have hPhiAdj (O : QMat) : φ Oᴴ = star (ψ O) := by
          have hH : (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)ᴴ =
              gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
          have h0 := congrFun (congrFun hH (0, iu)) (0, iv)
          simpa only [φ, ψ, siteBlock, Matrix.conjTranspose_apply] using h0.symm
        have hPhiO₀ : φ O₀ ≠ 0 := by
          intro h0; apply hO₀; rw [hPhiBlk, h0, zero_smul]
        -- Show `∃ Op, φ Op ≠ 0 ∧ ψ Op = 0`!
        have hExistsOp : ∃ Op : QMat, φ Op ≠ 0 ∧ ψ Op = 0 := by
          by_contra hNo
          push_neg at hNo
          have hNo' : ∀ Op : QMat, ψ Op = 0 → φ Op = 0 := fun Op hψ => by
            by_contra hφ; exact hNo Op hφ hψ
          have hPsiO₀ : ψ O₀ ≠ 0 := fun h0 => hPhiO₀ (hNo' O₀ h0)
          let lam : ℂ := φ O₀ / ψ O₀
          have hLamNe : lam ≠ 0 := div_ne_zero hPhiO₀ hPsiO₀
          have hProp (O : QMat) : φ O = lam * ψ O := by
            have hK : ψ (ψ O₀ • O - ψ O • O₀) = 0 := by
              rw [sub_eq_add_neg, hPsiAdd, hPsiSmul, ← neg_one_smul ℂ, hPsiSmul, hPsiSmul]
              ring
            have h0 := hNo' _ hK
            rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul] at h0
            dsimp only [lam]
            field_simp [hPsiO₀]
            linear_combination h0
          -- Look at `(x, y, z) := (φ pauliX5, φ pauliY5, φ pauliZ)`:
          let x : ℂ := φ pauliX5
          let y : ℂ := φ pauliY5
          let z : ℂ := φ pauliZ
          have hNotAll0 : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
            by_contra hAll; push_neg at hAll
            obtain ⟨a, b, c0, d, hDecomp⟩ := qmat_decomp_pauli O₀
            have h0 : φ O₀ = 0 := by
              rw [hDecomp, hPhiAdd, hPhiAdd, hPhiAdd, hPhiSmul, hPhiSmul, hPhiSmul, hPhiSmul,
                hPhiOne]
              simp only [x, y, z] at hAll
              rw [hAll.1, hAll.2.1, hAll.2.2]; ring
            exact hPhiO₀ h0
          -- For every Hermitian `O`, `φ O = lam * star (φ O)`!
          have hRealRel (O : QMat) (hO : Oᴴ = O) : φ O = lam * star (φ O) := by
            have h1 := hPhiAdj O; rw [hO] at h1
            have h2 := congrArg star h1; simp only [star_star] at h2
            calc
              φ O = lam * ψ O := hProp O
              _ = lam * star (φ O) := by rw [← h2]
          have hxR := hRealRel pauliX5 pauliX_herm5
          have hyR := hRealRel pauliY5 pauliY_herm5
          have hzR := hRealRel pauliZ pauliZ_herm5
          -- Helper: if `φ A = 0` and `φ B = 0`, then `φ (A * B - B * A) = 0`!
          have hCommZero (A1 A2 : QMat) (hA1 : φ A1 = 0) (hA2 : φ A2 = 0) :
              φ (A1 * A2 - A2 * A1) = 0 := by
            have hPsi1 : ψ A1 = 0 := (mul_eq_zero.mp (by rw [← hProp A1, hA1])).resolve_left hLamNe
            have hPsi2 : ψ A2 = 0 := (mul_eq_zero.mp (by rw [← hProp A2, hA2])).resolve_left hLamNe
            have hDiagOnC (A : QMat) (hφ : φ A = 0) (hψ : ψ A = 0) (m1 m2 : Bus B)
                (hm1 : m1 ∈ compSet h.H h.hermitian c) (hm12 : m1 ≠ m2) :
                siteBlock (gAᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0 := by
              by_cases hm2 : m2 ∈ compSet h.H h.hermitian c
              · have h1 : m1 = iu ∨ m1 = iv := by simpa [hCuv] using hm1
                have h2 : m2 = iu ∨ m2 = iv := by simpa [hCuv] using hm2
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact (hm12 rfl).elim
                · rw [hPhiBlk, hφ, zero_smul]
                · rw [hPsiBlk, hψ, zero_smul]
                · exact (hm12 rfl).elim
              · exact hF_block_diag A m1 m2 hm1 hm2
            have hProdZero (P1 P2 : QMat)
                (hP1 : ∀ m1 m2, m1 ∈ compSet h.H h.hermitian c → m1 ≠ m2 →
                  siteBlock (gAᴴ * (P1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0)
                (hP2 : ∀ m1 m2, m1 ∈ compSet h.H h.hermitian c → m1 ≠ m2 →
                  siteBlock (gAᴴ * (P2 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0) :
                φ (P1 * P2) = 0 := by
              have hFmul : gAᴴ * ((P1 * P2) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA =
                  (gAᴴ * (P1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
                  (gAᴴ * (P2 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) := by
                have hKr : (P1 * P2) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
                    (P1 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (P2 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
                rw [hKr]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
              dsimp only [φ, siteBlock]
              rw [hFmul, Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => ?_
              by_cases hm : m = iu
              · rw [hm]
                have h2 := congrFun (congrFun (hP2 iu iv (by rw [hCuv]; simp) hne_uv) a) 0
                simp only [siteBlock, Matrix.zero_apply] at h2
                rw [h2, mul_zero]
              · have h1 := congrFun (congrFun (hP1 iu m (by rw [hCuv]; simp) (Ne.symm hm)) 0) a
                simp only [siteBlock, Matrix.zero_apply] at h1
                rw [h1, zero_mul]
            rw [sub_eq_add_neg, hPhiAdd, ← neg_one_smul ℂ, hPhiSmul,
              hProdZero A1 A2 (hDiagOnC A1 hA1 hPsi1) (hDiagOnC A2 hA2 hPsi2),
              hProdZero A2 A1 (hDiagOnC A2 hA2 hPsi2) (hDiagOnC A1 hA1 hPsi1)]
            ring
          -- Helper: `x² + y² + z² ≠ 0` because `x, y, z` are real multiples of one nonzero `ζ`!
          have hSumSqNe : x * x + y * y + z * z ≠ 0 := by
            have hRatioReal (u v : ℂ) (hv : v ≠ 0) (hu : u = lam * star u) (hv' : v = lam * star v) :
                star (u / v) = u / v := by
              have h1 : u / v = (lam * star u) / (lam * star v) := by
                conv_lhs => rw [hu, hv']
              rw [mul_div_mul_left _ _ hLamNe] at h1
              simpa only [Complex.star_def, map_div₀] using h1.symm
            have hSqPos (r1 r2 : ℂ) (hr1 : star r1 = r1) (hr2 : star r2 = r2) :
                1 + r1 * r1 + r2 * r2 ≠ 0 := by
              have h1 : r1.im = 0 := by
                have := congrArg Complex.im hr1; simp at this; linarith
              have h2 : r2.im = 0 := by
                have := congrArg Complex.im hr2; simp at this; linarith
              intro h0
              have hre := congrArg Complex.re h0
              simp [h1, h2] at hre
              nlinarith
            rcases hNotAll0 with hx | hy | hz
            · have h1 := hSqPos (y / x) (z / x) (hRatioReal y x hx hyR hxR) (hRatioReal z x hx hzR hxR)
              intro h0; apply h1
              have hMul : x * x * (1 + (y / x) * (y / x) + (z / x) * (z / x)) = x * x + y * y + z * z := by
                field_simp [hx]
              rw [h0] at hMul
              exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hx hx)
            · have h1 := hSqPos (x / y) (z / y) (hRatioReal x y hy hxR hyR) (hRatioReal z y hy hzR hyR)
              intro h0; apply h1
              have hMul : y * y * (1 + (x / y) * (x / y) + (z / y) * (z / y)) = x * x + y * y + z * z := by
                field_simp [hy]; ring
              rw [h0] at hMul
              exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hy hy)
            · have h1 := hSqPos (x / z) (y / z) (hRatioReal x z hz hxR hzR) (hRatioReal y z hz hyR hzR)
              intro h0; apply h1
              have hMul : z * z * (1 + (x / z) * (x / z) + (y / z) * (y / z)) = x * x + y * y + z * z := by
                field_simp [hz]; ring
              rw [h0] at hMul
              exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hz hz)
          -- Apply `hCommZero` to the two `ker(φ)` elements!
          rcases hNotAll0 with hx | hy | hz
          · have hA1 : φ (y • pauliX5 - x • pauliY5) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hA2 : φ (z • pauliX5 - x • pauliZ) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hC0 := hCommZero _ _ hA1 hA2
            rw [trace_pauli_commutator, hPhiSmul, hPhiAdd, hPhiAdd, hPhiSmul, hPhiSmul, hPhiSmul] at hC0
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx) hSumSqNe hC0
          · have hA1 : φ (x • pauliY5 - y • pauliX5) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hA2 : φ (z • pauliY5 - y • pauliZ) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hC0 := hCommZero _ _ hA1 hA2
            have hCommY :
                (x • pauliY5 - y • pauliX5) * (z • pauliY5 - y • pauliZ) -
                (z • pauliY5 - y • pauliZ) * (x • pauliY5 - y • pauliX5) =
                (-2 * Complex.I * y) • (x • pauliX5 + y • pauliY5 + z • pauliZ) := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [pauliX5, pauliY5, pauliZ] <;>
                ring_nf <;> (simp [Complex.I_sq]; try ring)
            rw [hCommY, hPhiSmul, hPhiAdd, hPhiAdd, hPhiSmul, hPhiSmul, hPhiSmul] at hC0
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hy) hSumSqNe hC0
          · have hA1 : φ (x • pauliZ - z • pauliX5) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hA2 : φ (y • pauliZ - z • pauliY5) = 0 := by
              rw [sub_eq_add_neg, hPhiAdd, hPhiSmul, ← neg_one_smul ℂ, hPhiSmul, hPhiSmul]; ring
            have hC0 := hCommZero _ _ hA1 hA2
            have hCommZ :
                (x • pauliZ - z • pauliX5) * (y • pauliZ - z • pauliY5) -
                (y • pauliZ - z • pauliY5) * (x • pauliZ - z • pauliX5) =
                (2 * Complex.I * z) • (x • pauliX5 + y • pauliY5 + z • pauliZ) := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [pauliX5, pauliY5, pauliZ] <;>
                ring_nf <;> simp [Complex.I_sq]
            rw [hCommZ, hPhiSmul, hPhiAdd, hPhiAdd, hPhiSmul, hPhiSmul, hPhiSmul] at hC0
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz) hSumSqNe hC0
        -- Now apply `W := localLiftA gA * D ∈ ctx.G` to `X_anti ∈ ker` and pair with `Op ⊗ₖ OB`!
        obtain ⟨Op, hPhiOp, hPsiOp⟩ := hExistsOp
        let X_anti : CMatrix (Bus B) (Bus B) :=
          h.H iu iv • Matrix.single iu iv (1 : ℂ) - h.H iv iu • Matrix.single iv iu (1 : ℂ)
        have hXker := single_edge_anti_ker ctx h iu iv hHiuiv
        let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
        let W : Gate (Bus B) := localLiftA gA * D
        have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgA D ctx.hD_mem
        have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X_anti) * Wᴴ) = 0 :=
          (ctx.hAnn W hWmem X_anti hXker).1
        -- Compute `D * (ω ⊗ X_anti) * Dᴴ`:
        have hD_single (a b : Bus B) :
            D * (ctx.ω.matrix ⊗ₖ Matrix.single a b (1 : ℂ)) * Dᴴ =
            ((ctx.LA a.1 ⊗ₖ ctx.LB a.1) * ctx.ω.matrix * (ctx.LA b.1 ⊗ₖ ctx.LB b.1)ᴴ) ⊗ₖ
              Matrix.single a b (1 : ℂ) := by
          ext ⟨p1, m1⟩ ⟨p2, m2⟩
          have hDent (x y : Whole (Bus B)) :
              D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
            rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
            simpa only [D] using sharedTemporalOp_entry ctx.LA ctx.LB (xa, xb) (ya, yb) xm ym
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single m2]
          · have hIn (x : Path) :
                (D * (ctx.ω.matrix ⊗ₖ Matrix.single a b (1 : ℂ))) (p1, m1) (x, m2) =
                if m1 = a ∧ m2 = b then
                  ∑ y : Path, (ctx.LA a.1 ⊗ₖ ctx.LB a.1) p1 y * ctx.ω.matrix y x
                else 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single m1]
              · by_cases hm : m1 = a ∧ m2 = b
                · rcases hm with ⟨rfl, rfl⟩
                  simp only [and_self, ↓reduceIte, hDent, Matrix.kroneckerMap_apply,
                    Matrix.single_apply, mul_one]
                · simp only [hm, ↓reduceIte]
                  refine Finset.sum_eq_zero fun y _ => by
                    have hhm : ¬ (a = m1 ∧ b = m2) := fun ⟨h1, h2⟩ => hm ⟨h1.symm, h2.symm⟩
                    have hSing : Matrix.single a b (1 : ℂ) m1 m2 = 0 := by
                      simp [hhm]
                    simp [hDent, Matrix.kroneckerMap_apply, hSing]
              · intro k _ hkm
                refine Finset.sum_eq_zero fun y _ => by simp only [hDent, if_neg (Ne.symm hkm), zero_mul]
              · intro hm; exact (hm (Finset.mem_univ m1)).elim
            simp_rw [hIn]
            by_cases hm : m1 = a ∧ m2 = b
            · rcases hm with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte, Matrix.conjTranspose_apply, hDent,
                Matrix.kroneckerMap_apply, Matrix.single_apply, mul_one, Matrix.mul_apply]
            · have hhm : ¬ (a = m1 ∧ b = m2) := fun ⟨h1, h2⟩ => hm ⟨h1.symm, h2.symm⟩
              simp [hm, hhm, Matrix.kroneckerMap_apply]
          · intro k _ hkm
            refine Finset.sum_eq_zero fun x _ => by
              simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hkm), star_zero, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ m2)).elim
        have hOrthClock : ∀ S : QMat, S ∈ sliceSubspaceA_r3 ctx.ω.matrix →
            (((ctx.LA iu.1)ᴴ * pauliZ * ctx.LA iv.1) * S).trace = 0 := by
          rintro S ⟨OB', rfl⟩
          change (((ctx.LA iu.1)ᴴ * pauliZ * ctx.LA iv.1) * sliceA_r3 ctx.ω.matrix OB').trace = 0
          let OB : QMat := ctx.LB iu.1 * OB' * (ctx.LB iv.1)ᴴ
          have hTr0 : ((Op ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X_anti) * Wᴴ)).trace = 0 := by
            rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
          have hWexp :
              W * (ctx.ω.matrix ⊗ₖ X_anti) * Wᴴ =
              h.H iu iv • (localLiftA gA * (((ctx.LA iu.1 ⊗ₖ ctx.LB iu.1) * ctx.ω.matrix *
                (ctx.LA iv.1 ⊗ₖ ctx.LB iv.1)ᴴ) ⊗ₖ Matrix.single iu iv (1 : ℂ)) * (localLiftA gA)ᴴ) -
              h.H iv iu • (localLiftA gA * (((ctx.LA iv.1 ⊗ₖ ctx.LB iv.1) * ctx.ω.matrix *
                (ctx.LA iu.1 ⊗ₖ ctx.LB iu.1)ᴴ) ⊗ₖ Matrix.single iv iu (1 : ℂ)) * (localLiftA gA)ᴴ) := by
            have hKr : ctx.ω.matrix ⊗ₖ X_anti =
                h.H iu iv • (ctx.ω.matrix ⊗ₖ Matrix.single iu iv (1 : ℂ)) -
                h.H iv iu • (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) := by
              ext ⟨p1, m1⟩ ⟨p2, m2⟩
              simp only [X_anti, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul]; ring
            have h1 := hD_single iu iv
            have h2 := hD_single iv iu
            calc
              W * (ctx.ω.matrix ⊗ₖ X_anti) * Wᴴ
                  = localLiftA gA * (D * (ctx.ω.matrix ⊗ₖ X_anti) * Dᴴ) * (localLiftA gA)ᴴ := by
                    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = localLiftA gA * (h.H iu iv • (D * (ctx.ω.matrix ⊗ₖ Matrix.single iu iv (1 : ℂ)) * Dᴴ) -
                    h.H iv iu • (D * (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) * Dᴴ)) * (localLiftA gA)ᴴ := by
                    rw [hKr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                      Matrix.mul_smul, Matrix.smul_mul]
              _ = _ := by
                    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                      Matrix.mul_smul, Matrix.smul_mul]
          have hPtrLinSub (M1 M2 : Gate (Bus B)) :
              partialTraceRight (M1 - M2) = partialTraceRight M1 - partialTraceRight M2 := by
            ext p q; simp [partialTraceRight, Finset.sum_sub_distrib]
          have hPtrLinSmul (c0 : ℂ) (M1 : Gate (Bus B)) :
              partialTraceRight (c0 • M1) = c0 • partialTraceRight M1 := by
            ext p q; simp [partialTraceRight, Finset.mul_sum]
          rw [hWexp, hPtrLinSub, hPtrLinSmul, hPtrLinSmul, Matrix.mul_sub, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
            trace_liftA_single_eq_siteBlock_sliceA _ gA Op OB iu iv,
            trace_liftA_single_eq_siteBlock_sliceA _ gA Op OB iv iu,
            hPsiBlk Op, hPsiOp, zero_smul, Matrix.zero_mul, Matrix.trace_zero, smul_eq_mul,
            mul_zero, zero_sub, neg_eq_zero, smul_eq_mul] at hTr0
          have hHiviu : h.H iv iu ≠ 0 := by
            have hSym : h.H iv iu = star (h.H iu iv) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq iv) iu).symm
            rw [hSym]; exact star_ne_zero.mpr hHiuiv
          have hTr2 := (mul_eq_zero.mp hTr0).resolve_left hHiviu
          have hSliceConj :
              sliceA_r3 ((ctx.LA iv.1 ⊗ₖ ctx.LB iv.1) * ctx.ω.matrix * (ctx.LA iu.1 ⊗ₖ ctx.LB iu.1)ᴴ) OB =
              ctx.LA iv.1 * sliceA_r3 ctx.ω.matrix ((ctx.LB iu.1)ᴴ * OB * ctx.LB iv.1) * (ctx.LA iu.1)ᴴ := by
            ext a1 a2
            simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']
            ring
          have hOB_simp : (ctx.LB iu.1)ᴴ * OB * ctx.LB iv.1 = OB' := by
            simp only [OB, Matrix.mul_assoc, (ctx.hLB_unit iv.1).1, Matrix.mul_one]
            rw [← Matrix.mul_assoc (ctx.LB iu.1)ᴴ (ctx.LB iu.1), (ctx.hLB_unit iu.1).1, Matrix.one_mul]
          rw [hPhiBlk Op, hSliceConj, hOB_simp, Matrix.smul_mul, Matrix.trace_smul,
            smul_eq_mul] at hTr2
          have hTr3 := (mul_eq_zero.mp hTr2).resolve_left hPhiOp
          have hCyc :
              (pauliZ * (ctx.LA iv.1 * sliceA_r3 ctx.ω.matrix OB' * (ctx.LA iu.1)ᴴ)).trace =
              (((ctx.LA iu.1)ᴴ * pauliZ * ctx.LA iv.1) * sliceA_r3 ctx.ω.matrix OB').trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          rw [← hCyc]; exact hTr3
        obtain ⟨w, hw⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrthClock
        exact hEdgeClock iu iv hHiuiv w hw
      -- Step B: Now `∀ O, siteBlock (gAᴴ * (O ⊗ₖ 1) * gA) iu iv = 0` (and by adjoint `(iv, iu)` too)!
      have hZeroV_sym (O : QMat) :
          siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iv iu = 0 := by
        have hH : siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iv iu =
            (siteBlock (gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) iu iv)ᴴ := by
          ext a b
          have hEq : (gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)ᴴ =
              gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
          have h0 := congrFun (congrFun hEq (a, iv)) (b, iu)
          simpa only [siteBlock, Matrix.conjTranspose_apply] using h0.symm
        rw [hH, hZeroV Oᴴ, Matrix.conjTranspose_zero]
      -- Hence `gAᴴ * (O ⊗ₖ 1) * gA` commutes with `siteSupport {iu}` and `siteSupport {iv}`!
      have hCommSingle (m0 : Bus B) (hm0 : m0 ∈ compSet h.H h.hermitian c) (O : QMat) :
          (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) * siteSupport ({m0} : Finset (Bus B)) =
          siteSupport ({m0} : Finset (Bus B)) * (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) := by
        have hZeroOff (m2 : Bus B) (hNe : m0 ≠ m2) :
            siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m0 m2 = 0 := by
          by_cases hm2 : m2 ∈ compSet h.H h.hermitian c
          · have h1 : m0 = iu ∨ m0 = iv := by simpa [hCuv] using hm0
            have h2 : m2 = iu ∨ m2 = iv := by simpa [hCuv] using hm2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hNe rfl).elim
            · exact hZeroV O
            · exact hZeroV_sym O
            · exact (hNe rfl).elim
          · exact hF_block_diag O m0 m2 hm0 hm2
        have hZeroOffL (m1 : Bus B) (hNe : m1 ≠ m0) :
            siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m0 = 0 := by
          have hH : siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m0 =
              (siteBlock (gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m0 m1)ᴴ := by
            ext a b
            have hEq : (gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)ᴴ =
                gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
            have h0 := congrFun (congrFun hEq (a, m1)) (b, m0)
            simpa only [siteBlock, Matrix.conjTranspose_apply] using h0.symm
          rw [hH]
          have h2 : siteBlock (gAᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m0 m1 = 0 := by
            by_cases hm1 : m1 ∈ compSet h.H h.hermitian c
            · have h1 : m0 = iu ∨ m0 = iv := by simpa [hCuv] using hm0
              have h2' : m1 = iu ∨ m1 = iv := by simpa [hCuv] using hm1
              rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl
              · exact (hNe rfl).elim
              · exact hZeroV Oᴴ
              · exact hZeroV_sym Oᴴ
              · exact (hNe rfl).elim
            · exact hF_block_diag Oᴴ m0 m1 hm0 hm1
          rw [h2, Matrix.conjTranspose_zero]
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hL :
            (∑ a : Qubit, ∑ m : Bus B,
              (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, m1) (a, m) *
                siteSupport ({m0} : Finset (Bus B)) (a, m) (a2, m2)) =
            if m2 = m0 then (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, m1) (a2, m2) else 0 := by
          rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single m2]
            · simp [siteSupport, mediatorSupportProj]
            · intro m _ hm; simp [siteSupport, mediatorSupportProj, hm]
            · intro h; exact (h (Finset.mem_univ m2)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by
              simp [siteSupport, mediatorSupportProj, ha]
          · intro h; exact (h (Finset.mem_univ a2)).elim
        rw [hL]
        conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hR :
            (∑ a : Qubit, ∑ m : Bus B,
              siteSupport ({m0} : Finset (Bus B)) (a1, m1) (a, m) *
                (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a, m) (a2, m2)) =
            if m1 = m0 then (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a1, m1) (a2, m2) else 0 := by
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single m1]
            · simp [siteSupport, mediatorSupportProj]
            · intro m _ hm; simp [siteSupport, mediatorSupportProj, Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by
              simp [siteSupport, mediatorSupportProj, Ne.symm ha]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        rw [hR]
        by_cases h1 : m1 = m0 <;> by_cases h2 : m2 = m0
        · simp [h1, h2]
        · subst h1
          have h0 := congrFun (congrFun (hZeroOff m2 (Ne.symm h2)) a1) a2
          simp only [siteBlock, Matrix.zero_apply] at h0; simp [h2, h0]
        · subst h2
          have h0 := congrFun (congrFun (hZeroOffL m1 h1) a1) a2
          simp only [siteBlock, Matrix.zero_apply] at h0; simp [h1, h0]
        · simp [h1, h2]
      -- Step C: So `gA * siteSupport {iu} * gAᴴ = onSite P0` and `gA * siteSupport {iv} * gAᴴ = onSite P1`,
      -- both rank-1 projectors supported inside `S = {u, v}`!
      have hBareSingle (m0 : Bus B) (hm0 : m0 ∈ compSet h.H h.hermitian c) :
          ∃ (P : CMatrix (Bus B) (Bus B)) (w : Bus B → ℂ) (V : QMat),
            (∀ x, x ∉ S → w x = 0) ∧
            (∑ x : Bus B, star (w x) * w x) = 1 ∧
            Vᴴ * V = 1 ∧
            P = rayOuter w w ∧
            gA * siteSupport ({m0} : Finset (Bus B)) * gAᴴ = onSite P ∧
            gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) =
              V ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ)) := by
        let M : SiteGate B := gA * siteSupport ({m0} : Finset (Bus B)) * gAᴴ
        have hCommM (O : QMat) :
            (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
          have hC := congrArg (fun X => gA * X * gAᴴ) (hCommSingle m0 hm0 O)
          dsimp only at hC
          have hL : gA * ((gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) *
              siteSupport ({m0} : Finset (Bus B))) * gAᴴ = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
            simp only [M, Matrix.mul_assoc]; rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
          have hR : gA * (siteSupport ({m0} : Finset (Bus B)) *
              (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA)) * gAᴴ =
              M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
            simp only [M, Matrix.mul_assoc, hgAR, Matrix.mul_one]
          rw [hL, hR] at hC; exact hC
        let P : CMatrix (Bus B) (Bus B) := fun x y => M (0, x) (0, y)
        have hM_eq : M = onSite P := siteGate_comm_qubit_eq_onSite M hCommM
        have hSupSub : siteSupport ({m0} : Finset (Bus B)) * siteSupport (compSet h.H h.hermitian c) =
            siteSupport ({m0} : Finset (Bus B)) := by
          rw [hSiteInter]
          have hEq : ({m0} : Finset (Bus B)) ∩ compSet h.H h.hermitian c = {m0} := by
            ext x; simp [hm0]
          rw [hEq]
        have hPS : P * mediatorSupportProj S = P := by
          apply kron_one_left_injective
          have h1 : M * siteSupport S = M := by
            rw [← hSmap]
            calc
              (gA * siteSupport ({m0} : Finset (Bus B)) * gAᴴ) *
                  (gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ)
                  = gA * (siteSupport ({m0} : Finset (Bus B)) * ((gAᴴ * gA) *
                      siteSupport (compSet h.H h.hermitian c))) * gAᴴ := by simp only [Matrix.mul_assoc]
              _ = M := by rw [hgAU, Matrix.one_mul, hSupSub]
          simpa only [hM_eq, onSite, siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using h1
        have hPH : P.IsHermitian := by
          have hMH : M.IsHermitian := by
            have hS1H : (siteSupport ({m0} : Finset (Bus B))).IsHermitian := by
              rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
              simp only [Matrix.conjTranspose_apply, siteSupport, mediatorSupportProj,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
              by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases h0 : m1 = m0 <;>
                simp_all [eq_comm]
            rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hS1H.eq, Matrix.mul_assoc]
          rw [Matrix.IsHermitian]; ext i j
          simpa [P, Matrix.conjTranspose_apply] using congrFun (congrFun hMH.eq (0, i)) (0, j)
        have hPI : P * P = P := by
          have hMI : M * M = M := by
            have hS1I : siteSupport ({m0} : Finset (Bus B)) * siteSupport ({m0} : Finset (Bus B)) =
                siteSupport ({m0} : Finset (Bus B)) := by rw [hSiteInter, Finset.inter_self]
            calc
              M * M = gA * (siteSupport ({m0} : Finset (Bus B)) * ((gAᴴ * gA) *
                  siteSupport ({m0} : Finset (Bus B)))) * gAᴴ := by simp only [M, Matrix.mul_assoc]
              _ = M := by rw [hgAU, Matrix.one_mul, hS1I]
          apply kron_one_left_injective
          simpa only [hM_eq, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hMI
        have hPTr : P.trace = 1 := by
          have hMTr : M.trace = 2 := by
            rw [show M = gA * siteSupport ({m0} : Finset (Bus B)) * gAᴴ from rfl,
              Matrix.trace_mul_cycle, hgAU, Matrix.one_mul, hSiteTr, Finset.card_singleton]
            ring
          rw [hM_eq, onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace]] at hMTr
          exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hMTr)
        -- Construct unit vector `w` with `P = rayOuter w w` supported inside `S = {u, v}`!
        have hPzero (x y : Bus B) (hy : y ∉ S) : P x y = 0 := by
          have h0 := congrFun (congrFun hPS x) y
          simpa [mediatorSupportProj, Matrix.mul_diagonal, hy] using h0.symm
        have hPzeroL (x y : Bus B) (hx : x ∉ S) : P x y = 0 := by
          have hSym : P x y = star (P y x) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPH.eq x) y).symm
          rw [hSym, hPzero y x hx, star_zero]
        have hSumDiag : P u u + P v v = 1 := by
          have hTr : P.trace = ∑ x ∈ S, P x x := by
            simp only [Matrix.trace, Matrix.diag_apply]
            rw [Finset.sum_subset (Finset.subset_univ S)]
            intro x _ hx; exact hPzero x x hx
          rw [hTr, hSuv, Finset.sum_pair huv_ne] at hPTr; exact hPTr
        -- Since `P u u + P v v = 1`, pick `x0 ∈ {u, v}` with `P x0 x0 ≠ 0` (`P x0 x0 > 0` real!):
        have hDiagNonneg (x : Bus B) : (P x x).im = 0 ∧ 0 ≤ (P x x).re := by
          have h1 : P x x = ∑ y : Bus B, star (P y x) * P y x := by
            have h0 := congrFun (congrFun hPI x) x
            rw [Matrix.mul_apply] at h0
            rw [← h0]; refine Finset.sum_congr rfl fun y _ => ?_
            have hSym : P x y = star (P y x) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPH.eq x) y).symm
            rw [hSym]
          rw [h1]
          refine ⟨?_, ?_⟩
          · rw [Complex.im_sum]; refine Finset.sum_eq_zero fun y _ => by
              have : star (P y x) * P y x = ((Complex.normSq (P y x) : ℝ) : ℂ) := by
                simpa only [Complex.star_def, mul_comm] using Complex.mul_conj (P y x)
              rw [this, Complex.ofReal_im]
          · rw [Complex.re_sum]; refine Finset.sum_nonneg fun y _ => ?_
            have : star (P y x) * P y x = ((Complex.normSq (P y x) : ℝ) : ℂ) := by
              simpa only [Complex.star_def, mul_comm] using Complex.mul_conj (P y x)
            rw [this, Complex.ofReal_re]; exact Complex.normSq_nonneg _
        have hExistsX0 : ∃ x0 ∈ S, 0 < (P x0 x0).re := by
          by_contra hc; push_neg at hc
          have hu0 : (P u u).re = 0 := le_antisymm (hc u (by rw [hSuv]; simp)) (hDiagNonneg u).2
          have hv0 : (P v v).re = 0 := le_antisymm (hc v (by rw [hSuv]; simp)) (hDiagNonneg v).2
          have hRe := congrArg Complex.re hSumDiag
          simp [hu0, hv0] at hRe
        obtain ⟨x0, hx0S, hx0Pos⟩ := hExistsX0
        have hx0Ne : P x0 x0 ≠ 0 := fun h0 => ne_of_gt hx0Pos (by rw [h0]; simp)
        let r : ℝ := Real.sqrt (P x0 x0).re
        have hrPos : 0 < r := Real.sqrt_pos.mpr hx0Pos
        have hrSq : (r : ℂ) * (r : ℂ) = P x0 x0 := by
          have hReEq : ((P x0 x0).re : ℂ) = P x0 x0 := Complex.ext rfl (by simp [(hDiagNonneg x0).1])
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hx0Pos), hReEq]
        let w : Bus B → ℂ := fun y => P y x0 / (r : ℂ)
        have hwSupp (y : Bus B) (hy : y ∉ S) : w y = 0 := by simp [w, hPzeroL y x0 hy]
        have hwNorm : (∑ y : Bus B, star (w y) * w y) = 1 := by
          have h1 : (∑ y : Bus B, star (P y x0) * P y x0) = P x0 x0 := by
            have h0 := congrFun (congrFun hPI x0) x0
            rw [Matrix.mul_apply] at h0; rw [← h0]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hSym : P x0 y = star (P y x0) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPH.eq x0) y).symm
            rw [hSym]
          have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
          have hS : (∑ y : Bus B, star (w y) * w y) = (∑ y : Bus B, star (P y x0) * P y x0) / ((r : ℂ) * (r : ℂ)) := by
            simp only [w, map_div₀, Complex.star_def, Complex.conj_ofReal, Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [hS, h1, hrSq, div_self hx0Ne]
        have hP_ray : P = rayOuter w w := by
          have hDet : P u u * P v v - P u v * P v u = 0 := by
            have hPuu := congrFun (congrFun hPI u) u
            rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => by rw [hPzero u y hy, zero_mul]),
              hSuv, Finset.sum_pair huv_ne] at hPuu
            linear_combination P u u * hSumDiag - hPuu
          ext a b
          simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, w]
          have hSymB : star (P b x0) = P x0 b := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPH.eq x0) b
          have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
          have hRhs : (P a x0 / (r : ℂ)) * star (P b x0 / (r : ℂ)) = (P a x0 * P x0 b) / P x0 x0 := by
            simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
            rw [← hrSq, ← Complex.star_def, hSymB]; ring
          rw [hRhs]
          by_cases ha : a ∈ S
          · by_cases hb : b ∈ S
            · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at ha hb hx0S
              rcases hx0S with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · field_simp [hx0Ne]
              · field_simp [hx0Ne]
              · field_simp [hx0Ne]
              · field_simp [hx0Ne]; linear_combination hDet
              · field_simp [hx0Ne]; linear_combination hDet
              · field_simp [hx0Ne]
              · field_simp [hx0Ne]
              · field_simp [hx0Ne]
            · rw [hPzero a b hb, hPzero x0 b hb, mul_zero, zero_div]
          · rw [hPzeroL a b ha, hPzeroL a x0 ha, zero_mul, zero_div]
        -- Extract unitary `V` via `two_ray_transport_factor_r4`:
        have hSingleRay : siteSupport ({m0} : Finset (Bus B)) =
            onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [siteSupport, onSite, mediatorSupportProj, rayOuter, Matrix.vecMulVec_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Pi.star_apply,
            Pi.single_apply, Finset.mem_singleton]
          by_cases h1 : m1 = m0
          · by_cases h2 : m2 = m0
            · rw [h1, h2]; by_cases ha : a1 = a2 <;> simp [ha]
            · rw [h1]; simp [h2, Ne.symm h2]
          · by_cases h2 : m2 = m0
            · rw [h2]; simp [h1]
            · by_cases hm : m1 = m2
              · rw [hm]; simp [h2]
              · simp [h1, h2, hm]
        have hNV : (∑ x : Bus B, star ((Pi.single m0 (1 : ℂ) : Bus B → ℂ) x) *
            (Pi.single m0 (1 : ℂ) : Bus B → ℂ) x) = 1 := by
          rw [Finset.sum_eq_single m0]
          · simp
          · intro x _ hx; simp [Pi.single_eq_of_ne hx]
          · intro h; exact (h (Finset.mem_univ m0)).elim
        have hConjRay : gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) * gAᴴ =
            onSite (rayOuter w w) := by rw [← hSingleRay, ← hP_ray]; exact hM_eq
        obtain ⟨V, hVU, hGateV⟩ :=
          two_ray_transport_factor_r4 gA hgAU (Pi.single m0 (1 : ℂ)) w hNV hwNorm hConjRay
        exact ⟨P, w, V, hwSupp, hwNorm, hVU, hP_ray, hM_eq, hGateV⟩
      obtain ⟨P0, w0, V0, hw0Supp, hw0Norm, hV0U, hP0Ray, hM0Eq, hGate0⟩ :=
        hBareSingle iu (by rw [hCuv]; simp)
      obtain ⟨P1, w1, V1, hw1Supp, hw1Norm, hV1U, hP1Ray, hM1Eq, hGate1⟩ :=
        hBareSingle iv (by rw [hCuv]; simp)
      -- Orthogonality `w0 ⊥ w1` and `P0 + P1 = mediatorSupportProj S`:
      have hP01Sum : P0 + P1 = mediatorSupportProj S := by
        apply kron_one_left_injective
        have hCsplit : siteSupport ({iu} : Finset (Bus B)) + siteSupport ({iv} : Finset (Bus B)) =
            siteSupport (compSet h.H h.hermitian c) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [siteSupport, mediatorSupportProj, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply, hCuv, Finset.mem_insert, Finset.mem_singleton]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm
            by_cases h1 : m1 = iu <;> by_cases h2 : m1 = iv
            · exact (hne_uv (h1.symm.trans h2)).elim
            · subst h1; simp [hne_uv]
            · subst h2; simp [hne_uv.symm]
            · simp [h1, h2]
          · simp [ha, hm]
          · simp [ha, hm]
          · simp [ha, hm]
        have h1 : onSite P0 + onSite P1 = siteSupport S := by
          rw [← hM0Eq, ← hM1Eq, ← Matrix.add_mul, ← Matrix.mul_add, hCsplit, hSmap]
        have hK : (1 : QMat) ⊗ₖ (P0 + P1) = (1 : QMat) ⊗ₖ P0 + (1 : QMat) ⊗ₖ P1 := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
        simpa only [onSite, siteSupport, hK] using h1
      -- Show `w0 u = 0 ∨ w0 v = 0` (so `P0` and `P1` are singleton bare subsets `{u}` and `{v}`!):
      have hW0_mono : w0 u = 0 ∨ w0 v = 0 := by
        by_contra hBoth
        push_neg at hBoth
        obtain ⟨hw0u, hw0v⟩ := hBoth
        -- From `P0 + P1 = mediatorSupportProj S`, `w1 u * star (w1 v) = -(w0 u * star (w0 v))`!
        have hOffSum : w0 u * star (w0 v) + w1 u * star (w1 v) = 0 := by
          have h0 := congrFun (congrFun hP01Sum u) v
          simpa [hP0Ray, hP1Ray, rayOuter, Matrix.vecMulVec_apply, mediatorSupportProj, huv_ne] using h0
        have hw1u_ne : w1 u ≠ 0 := by
          intro h0; rw [h0, zero_mul, add_zero] at hOffSum
          exact mul_ne_zero hw0u (star_ne_zero.mpr hw0v) hOffSum
        -- Compute `siteBlock (gA * (O ⊗ₖ 1) * gAᴴ) u v = (w0 u * star (w0 v)) • (V0 * O * V0ᴴ - V1 * O * V1ᴴ)`!
        have hAdjBlock (O : QMat) :
            siteBlock (gA * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) u v =
            (w0 u * star (w0 v)) • (V0 * O * V0ᴴ - V1 * O * V1ᴴ) := by
          have hSupO : siteSupport S * (gA * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) * siteSupport S =
              (V0 * O * V0ᴴ) ⊗ₖ rayOuter w0 w0 + (V1 * O * V1ᴴ) ⊗ₖ rayOuter w1 w1 := by
            have hIdC : siteSupport (compSet h.H h.hermitian c) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                siteSupport (compSet h.H h.hermitian c) =
                (O ⊗ₖ rayOuter (Pi.single iu (1 : ℂ)) (Pi.single iu (1 : ℂ))) +
                (O ⊗ₖ rayOuter (Pi.single iv (1 : ℂ)) (Pi.single iv (1 : ℂ))) := by
              ext ⟨a1, m1⟩ ⟨a2, m2⟩
              have hEntry (m : Bus B) (hm : m ∈ compSet h.H h.hermitian c) :
                  (siteSupport (compSet h.H h.hermitian c) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                    siteSupport (compSet h.H h.hermitian c)) (a1, m) (a2, m2) =
                  if m = m2 then O a1 a2 else 0 := by
                simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                  mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply,
                  Matrix.diagonal_apply, hm, ↓reduceIte, mul_one]
                by_cases h12 : m = m2 <;> simp [h12]
              by_cases hm1 : m1 ∈ compSet h.H h.hermitian c
              · rw [hEntry m1 hm1]
                have h1 : m1 = iu ∨ m1 = iv := by simpa [hCuv] using hm1
                rcases h1 with rfl | rfl
                · simp [rayOuter, Matrix.vecMulVec_apply, Pi.single_apply, hne_uv]
                  by_cases h2 : m1 = m2 <;> simp [eq_comm]
                · simp [rayOuter, Matrix.vecMulVec_apply, Pi.single_apply, hne_uv.symm]
                  by_cases h2 : m1 = m2 <;> simp [eq_comm]
              · simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                  mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply,
                  Matrix.diagonal_apply, hm1, ↓reduceIte, mul_zero, Matrix.add_apply, rayOuter,
                  Matrix.vecMulVec_apply, Pi.single_apply]
                have h1 : m1 ≠ iu := fun eq => hm1 (eq ▸ by rw [hCuv]; simp)
                have h2 : m1 ≠ iv := fun eq => hm1 (eq ▸ by rw [hCuv]; simp)
                simp [h1, h2]
            have hTerm (m0 : Bus B) (w : Bus B → ℂ) (V : QMat)
                (hGate : gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) =
                  V ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ))) :
                gA * (O ⊗ₖ rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) * gAᴴ =
                (V * O * Vᴴ) ⊗ₖ rayOuter w w := by
              have hRaySq : rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)) =
                  rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)) *
                  rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)) *
                  (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)))ᴴ := by
                ext x y
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
                  Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
                rw [Finset.sum_eq_single m0]
                · rw [Finset.sum_eq_single m0]
                  · by_cases hx : x = m0 <;> by_cases hy : y = m0 <;> simp [hx, hy]
                  · intro k _ hk; simp [hk]
                  · intro h; exact (h (Finset.mem_univ m0)).elim
                · intro k _ hk; simp [hk]
                · intro h; exact (h (Finset.mem_univ m0)).elim
              have hRayW :
                  rayOuter w (Pi.single m0 (1 : ℂ)) *
                  rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)) *
                  (rayOuter w (Pi.single m0 (1 : ℂ)))ᴴ = rayOuter w w := by
                ext x y
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
                  Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
                rw [Finset.sum_eq_single m0]
                · rw [Finset.sum_eq_single m0]
                  · simp
                  · intro k _ hk; simp [hk]
                  · intro h; exact (h (Finset.mem_univ m0)).elim
                · intro k _ hk; simp [hk]
                · intro h; exact (h (Finset.mem_univ m0)).elim
              calc
                gA * (O ⊗ₖ rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) * gAᴴ
                    = (gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)))) *
                        (O ⊗ₖ rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) *
                        (gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))))ᴴ := by
                      simp only [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                        Matrix.conjTranspose_one, Matrix.mul_assoc]
                      rw [← Matrix.mul_assoc (1 ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                        ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hRaySq]
                _ = (V * O * Vᴴ) ⊗ₖ rayOuter w w := by
                      rw [hGate]
                      simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRayW]
            calc
              siteSupport S * (gA * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) * siteSupport S
                  = gA * (siteSupport (compSet h.H h.hermitian c) *
                      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                      siteSupport (compSet h.H h.hermitian c)) * gAᴴ := by
                    rw [← hSmap]; simp only [Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul,
                      ← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
              _ = (V0 * O * V0ᴴ) ⊗ₖ rayOuter w0 w0 + (V1 * O * V1ᴴ) ⊗ₖ rayOuter w1 w1 := by
                    rw [hIdC, Matrix.mul_add, Matrix.add_mul, hTerm iu w0 V0 hGate0,
                      hTerm iv w1 V1 hGate1]
          ext a b
          have h0 := congrFun (congrFun hSupO (a, u)) (b, v)
          have huS : u ∈ S := by rw [hSuv]; simp
          have hvS : v ∈ S := by rw [hSuv]; simp
          have hLHS :
              (siteSupport S * (gA * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) * siteSupport S)
                (a, u) (b, v) = (gA * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gAᴴ) (a, u) (b, v) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single v]
              · simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
                  Matrix.one_apply_eq, Matrix.diagonal_apply_eq, hvS, ↓reduceIte, mul_one]
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single u]
                  · simp [huS]
                  · intro m _ hm; simp [Ne.symm hm]
                  · intro h; exact (h (Finset.mem_univ u)).elim
                · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by
                    simp [Ne.symm hx]
                · intro h; exact (h (Finset.mem_univ a)).elim
              · intro m _ hm; simp [siteSupport, mediatorSupportProj, hm]
              · intro h; exact (h (Finset.mem_univ v)).elim
            · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by
                simp [siteSupport, mediatorSupportProj, hx]
            · intro h; exact (h (Finset.mem_univ b)).elim
          rw [hLHS] at h0
          have hW1 : w1 u * star (w1 v) = -(w0 u * star (w0 v)) := by linear_combination hOffSum
          simp only [siteBlock, h0, Matrix.add_apply, Matrix.kroneckerMap_apply, rayOuter,
            Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          linear_combination ((V1 * O * V1ᴴ) a b) * hW1
        -- Since `gAᴴ ∈ ctx.G` is all-`Z`-block, `V0 * O * V0ᴴ - V1 * O * V1ᴴ ∈ ℂ • pauliZ` for all `O`!
        have hDiffZ (O : QMat) : ∃ z : ℂ, V0 * O * V0ᴴ - V1 * O * V1ᴴ = z • pauliZ := by
          obtain ⟨z, hz⟩ := hAllZ gAᴴ hgAH O u v huv_ne
          rw [Matrix.conjTranspose_conjTranspose, hAdjBlock O] at hz
          have hCne : w0 u * star (w0 v) ≠ 0 := mul_ne_zero hw0u (star_ne_zero.mpr hw0v)
          refine ⟨z / (w0 u * star (w0 v)), ?_⟩
          have h1 := congrArg (fun X => (w0 u * star (w0 v))⁻¹ • X) hz
          simpa only [smul_smul, inv_mul_cancel₀ hCne, one_smul, div_eq_inv_mul] using h1
        obtain ⟨ζ, hζNe, hV1Eq⟩ := unitary_diff_conj_in_span_pauliZ_forces_prop V0 V1 hV0U hV1U hDiffZ
        -- Now pick a second edge `oth ≠ c` (`2 ≤ h.edgeCount`) and apply `hAnn` population readout of `gA` on `X_d` at `u`!
        have hOneLt : 1 < (EdgeComponents h.H h.hermitian).card := by
          simpa only [EquatorialTiltedMatchingContext.edgeCount] using hCount2
        have hcMemE : c ∈ EdgeComponents h.H h.hermitian :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
        obtain ⟨othC, hothMemE, hothNe⟩ := Finset.exists_mem_ne hOneLt c
        have hoth2 : (compSet h.H h.hermitian othC).card = 2 := (Finset.mem_filter.mp hothMemE).2
        obtain ⟨oth, hothComp⟩ := phasePair_of_card_two h.H h.hermitian othC hoth2
        let Xd : CMatrix (Bus B) (Bus B) :=
          h.H (PhasePair.u oth) (PhasePair.v oth) • Matrix.single iv iu (1 : ℂ) -
          h.H iu iv • Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)
        have hXdKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
          apply (h.kernel _).mpr
          refine ⟨fun m => ?_, ?_⟩
          · have h1 : ¬ (iv = m ∧ iu = m) := fun ⟨a, b⟩ => hne_uv (b.trans a.symm)
            have h2 : ¬ (PhasePair.v oth = m ∧ PhasePair.u oth = m) :=
              fun ⟨a, b⟩ => PhasePair.distinct oth (b.trans a.symm)
            simp [Xd, h1, h2]
          · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]; ring
        have hPopU := (ctx.hAnn (localLiftA gA) hgA Xd hXdKer).2 u
        rw [compressedEffect_trace_eq_diag_sum] at hPopU
        -- Evaluate the two terms of `localLiftA gA * (ω ⊗ Xd) * (localLiftA gA)ᴴ` at `(p, u)`:
        -- Term 2 (`oth`) vanishes at `u ∈ S` because `gA` maps `compSet oth` to `S_oth` disjoint from `S`!
        obtain ⟨S_oth, _, hSothMap⟩ := hBareAll gA hgA othC
        have huNotSoth : u ∉ S_oth := by
          intro huIn
          have hDisjC : compSet h.H h.hermitian c ∩ compSet h.H h.hermitian othC = ∅ := by
            ext x; simp only [Finset.mem_inter, compSet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.notMem_empty, iff_false, not_and]
            intro h1 h2; exact hothNe (h2.symm.trans h1)
          have hProd0 : siteSupport S * siteSupport S_oth = 0 := by
            rw [← hSmap, ← hSothMap]
            calc
              (gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ) *
                  (gA * siteSupport (compSet h.H h.hermitian othC) * gAᴴ)
                  = gA * (siteSupport (compSet h.H h.hermitian c) * ((gAᴴ * gA) *
                      siteSupport (compSet h.H h.hermitian othC))) * gAᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hgAU, Matrix.one_mul, hSiteInter, hDisjC]
                    have hEmp : siteSupport (∅ : Finset (Bus B)) = 0 := by
                      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [siteSupport, mediatorSupportProj]
                    rw [hEmp, Matrix.mul_zero, Matrix.zero_mul]
          rw [hSiteInter] at hProd0
          have h0 := congrFun (congrFun hProd0 (0, u)) (0, u)
          have huS : u ∈ S := by rw [hSuv]; simp
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Finset.mem_inter, huS, huIn, and_self,
            ↓reduceIte, mul_one, Matrix.zero_apply] at h0
          exact (one_ne_zero : (1 : ℂ) ≠ 0) h0
        have hOthZero (p : Path) :
            (localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) *
              (localLiftA gA)ᴴ) (p, u) (p, u) = 0 := by
          have hWrap :
              localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) *
                (localLiftA gA)ᴴ =
              ((1 : Matter) ⊗ₖ mediatorSupportProj S_oth) *
                (localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) *
                  (localLiftA gA)ᴴ) := by
            have hLiftSoth : localLiftA (siteSupport S_oth) = (1 : Matter) ⊗ₖ mediatorSupportProj S_oth := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [siteSupport, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            have hLiftOth : localLiftA (siteSupport (compSet h.H h.hermitian othC)) =
                (1 : Matter) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian othC) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [siteSupport, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            have hvOth : PhasePair.v oth ∈ compSet h.H h.hermitian othC := by
              rw [← hothComp, PhasePair.vertices oth]; simp
            have hFix : mediatorSupportProj (compSet h.H h.hermitian othC) *
                Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ) =
                Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ) := by
              ext x y
              simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.single_apply]
              by_cases hxy : PhasePair.v oth = x ∧ PhasePair.u oth = y
              · rcases hxy with ⟨rfl, rfl⟩; simp [hvOth]
              · simp [hxy]
            conv_rhs =>
              rw [← hLiftSoth, ← hSothMap, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
                ← HeadlineShadowGQFTExclusion.localLiftA_mul,
                ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (localLiftA gA)ᴴ (localLiftA gA), (ctx.hG_unit _ hgA).1,
                Matrix.one_mul, hLiftOth, ← Matrix.mul_assoc ((1 : Matter) ⊗ₖ _),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, hFix]
            simp only [Matrix.mul_assoc]
          rw [hWrap, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mediatorSupportProj,
            Matrix.diagonal_apply]
          by_cases hm : u = m
          · subst hm; simp [huNotSoth]
          · simp [hm]
        -- Term 1 (`Matrix.single iv iu 1`): `gA * (ω ⊗ |iv><iu|) * gAᴴ = ((V1 ⊗ 1) ω (V0 ⊗ 1)ᴴ) ⊗ rayOuter w1 w0`!
        have hTerm1 :
            localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) * (localLiftA gA)ᴴ =
            ((V1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (V0 ⊗ₖ (1 : QMat))ᴴ) ⊗ₖ rayOuter w1 w0 := by
          have hLiftGate (m0 : Bus B) (w : Bus B → ℂ) (V : QMat)
              (hG : gA * onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) =
                V ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ))) :
              localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ))) =
              (V ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ)) := by
            have hL1 : localLiftA (onSite (rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)))) =
                (1 : Matter) ⊗ₖ rayOuter (Pi.single m0 (1 : ℂ)) (Pi.single m0 (1 : ℂ)) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            have hL2 : localLiftA (V ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ))) =
                (V ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w (Pi.single m0 (1 : ℂ)) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply]
              by_cases hb : b1 = b2 <;> simp [hb]
            rw [← hL1, ← hL2, HeadlineShadowGQFTExclusion.localLiftA_mul, hG]
          have hRayMid :
              Matrix.single iv iu (1 : ℂ) =
              rayOuter (Pi.single iv (1 : ℂ)) (Pi.single iv (1 : ℂ)) *
              Matrix.single iv iu (1 : ℂ) *
              (rayOuter (Pi.single iu (1 : ℂ)) (Pi.single iu (1 : ℂ)))ᴴ := by
            ext x y
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
              Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single iu]
            · rw [Finset.sum_eq_single iv]
              · by_cases hx : iv = x <;> by_cases hy : iu = y <;> simp [hx, hy, eq_comm]
              · intro k _ hk; simp [hk]
              · intro h; exact (h (Finset.mem_univ iv)).elim
            · intro k _ hk; simp [hk]
            · intro h; exact (h (Finset.mem_univ iu)).elim
          have hRayEnd :
              rayOuter w1 (Pi.single iv (1 : ℂ)) * Matrix.single iv iu (1 : ℂ) *
              (rayOuter w0 (Pi.single iu (1 : ℂ)))ᴴ = rayOuter w1 w0 := by
            ext x y
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
              Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single iu]
            · rw [Finset.sum_eq_single iv]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact (h (Finset.mem_univ iv)).elim
            · intro k _ hk; simp [hk]
            · intro h; exact (h (Finset.mem_univ iu)).elim
          calc
            localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) * (localLiftA gA)ᴴ
                = (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter (Pi.single iv (1 : ℂ)) (Pi.single iv (1 : ℂ)))) *
                    (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) *
                    (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter (Pi.single iu (1 : ℂ)) (Pi.single iu (1 : ℂ))))ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                    Matrix.conjTranspose_one, Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc ((1 : Matter) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                    ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hRayMid]
            _ = ((V1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (V0 ⊗ₖ (1 : QMat))ᴴ) ⊗ₖ rayOuter w1 w0 := by
                  rw [hLiftGate iv w1 V1 hGate1, hLiftGate iu w0 V0 hGate0]
                  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRayEnd]
        have hKrXd : ctx.ω.matrix ⊗ₖ Xd =
            h.H (PhasePair.u oth) (PhasePair.v oth) • (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) -
            h.H iu iv • (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) := by
          ext ⟨p1, m1⟩ ⟨p2, m2⟩
          simp only [Xd, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hKrXd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul] at hPopU
        have hPopSimp :
            (∑ p : Path,
              (h.H (PhasePair.u oth) (PhasePair.v oth) •
                (localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single iv iu (1 : ℂ)) * (localLiftA gA)ᴴ) -
               h.H iu iv •
                (localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) *
                  (localLiftA gA)ᴴ)) (p, u) (p, u)) =
            h.H (PhasePair.u oth) (PhasePair.v oth) *
              (((V1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (V0 ⊗ₖ (1 : QMat))ᴴ).trace) *
              (w1 u * star (w0 u)) := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hOthZero, mul_zero,
            sub_zero, hTerm1, Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply,
            Pi.star_apply, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hPopSimp] at hPopU
        have hTrV : ((V1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (V0 ⊗ₖ (1 : QMat))ᴴ).trace = ζ := by
          rw [hV1Eq, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
            Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, hV0U, Matrix.one_mul, Matrix.one_kronecker_one,
            Matrix.one_mul, ctx.ω.trace_one, smul_eq_mul, mul_one]
        rw [hTrV] at hPopU
        exact mul_ne_zero (mul_ne_zero (PhasePair.edge oth) hζNe)
          (mul_ne_zero hw1u_ne (star_ne_zero.mpr hw0u)) hPopU
      -- Now `w0 u = 0 ∨ w0 v = 0`: so `P0` and `P1` are singleton bare projectors `{u}` and `{v}`!
      have hP0_single : P0 = mediatorSupportProj ({u} : Finset (Bus B)) ∨
          P0 = mediatorSupportProj ({v} : Finset (Bus B)) := by
        rcases hW0_mono with hu0 | hv0
        · right
          have hv1 : star (w0 v) * w0 v = 1 := by
            have hSub : (∑ x ∈ S, star (w0 x) * w0 x) = ∑ x : Bus B, star (w0 x) * w0 x :=
              Finset.sum_subset (Finset.subset_univ S)
                (fun x _ hx => by rw [hw0Supp x hx, star_zero, zero_mul])
            rw [hw0Norm, hSuv, Finset.sum_pair huv_ne, hu0, star_zero, zero_mul, zero_add] at hSub
            exact hSub
          ext x y
          simp only [hP0Ray, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, mediatorSupportProj,
            Matrix.diagonal_apply, Finset.mem_singleton]
          by_cases hx : x = v <;> by_cases hy : y = v
          · subst hx; subst hy
            simp only [↓reduceIte]; rw [mul_comm]; exact hv1
          · subst hx
            have hwy : w0 y = 0 := by
              by_cases hyS : y ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hyS
                rcases hyS with rfl | rfl
                · exact hu0
                · exact (hy rfl).elim
              · exact hw0Supp y hyS
            simp [Ne.symm hy, hwy]
          · have hwx : w0 x = 0 := by
              by_cases hxS : x ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hxS with rfl | rfl
                · exact hu0
                · exact (hx rfl).elim
              · exact hw0Supp x hxS
            rw [hwx, zero_mul]
            by_cases hxy : x = y
            · subst hxy; simp [hx]
            · simp [hxy]
          · have hwx : w0 x = 0 := by
              by_cases hxS : x ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hxS with rfl | rfl
                · exact hu0
                · exact (hx rfl).elim
              · exact hw0Supp x hxS
            rw [hwx, zero_mul]
            by_cases hxy : x = y
            · subst hxy; simp [hx]
            · simp [hxy]
        · left
          have hu1 : star (w0 u) * w0 u = 1 := by
            have hSub : (∑ x ∈ S, star (w0 x) * w0 x) = ∑ x : Bus B, star (w0 x) * w0 x :=
              Finset.sum_subset (Finset.subset_univ S)
                (fun x _ hx => by rw [hw0Supp x hx, star_zero, zero_mul])
            rw [hw0Norm, hSuv, Finset.sum_pair huv_ne, hv0, star_zero, zero_mul, add_zero] at hSub
            exact hSub
          ext x y
          simp only [hP0Ray, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, mediatorSupportProj,
            Matrix.diagonal_apply, Finset.mem_singleton]
          by_cases hx : x = u <;> by_cases hy : y = u
          · subst hx; subst hy
            simp only [↓reduceIte]; rw [mul_comm]; exact hu1
          · subst hx
            have hwy : w0 y = 0 := by
              by_cases hyS : y ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hyS
                rcases hyS with rfl | rfl
                · exact (hy rfl).elim
                · exact hv0
              · exact hw0Supp y hyS
            simp [Ne.symm hy, hwy]
          · have hwx : w0 x = 0 := by
              by_cases hxS : x ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hxS with rfl | rfl
                · exact (hx rfl).elim
                · exact hv0
              · exact hw0Supp x hxS
            rw [hwx, zero_mul]
            by_cases hxy : x = y
            · subst hxy; simp [hx]
            · simp [hxy]
          · have hwx : w0 x = 0 := by
              by_cases hxS : x ∈ S
              · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hxS with rfl | rfl
                · exact (hx rfl).elim
                · exact hv0
              · exact hw0Supp x hxS
            rw [hwx, zero_mul]
            by_cases hxy : x = y
            · subst hxy; simp [hx]
            · simp [hxy]
      have hk_in : k = iu ∨ k = iv := by simpa [hCuv] using hkC
      rcases hP0_single with hP0u | hP0v
      · have hP1v : P1 = mediatorSupportProj ({v} : Finset (Bus B)) := by
          ext x y
          have h0 := congrFun (congrFun hP01Sum x) y
          simp only [Matrix.add_apply, hP0u, mediatorSupportProj, Matrix.diagonal_apply,
            hSuv, Finset.mem_insert, Finset.mem_singleton] at h0 ⊢
          by_cases hxy : x = y
          · subst hxy
            by_cases h1 : x = u <;> by_cases h2 : x = v
            · exact (huv_ne (h1.symm.trans h2)).elim
            · subst h1; simp [huv_ne] at h0 ⊢; linear_combination h0
            · subst h2; simp [huv_ne.symm] at h0 ⊢; linear_combination h0
            · simp [h1, h2] at h0 ⊢; linear_combination h0
          · simp [hxy] at h0 ⊢; exact h0
        rcases hk_in with rfl | rfl
        · exact ⟨u, by simpa only [onSite, siteSupport] using hP0u ▸ hM0Eq⟩
        · exact ⟨v, by simpa only [onSite, siteSupport] using hP1v ▸ hM1Eq⟩
      · have hP1u : P1 = mediatorSupportProj ({u} : Finset (Bus B)) := by
          ext x y
          have h0 := congrFun (congrFun hP01Sum x) y
          simp only [Matrix.add_apply, hP0v, mediatorSupportProj, Matrix.diagonal_apply,
            hSuv, Finset.mem_insert, Finset.mem_singleton] at h0 ⊢
          by_cases hxy : x = y
          · subst hxy
            by_cases h1 : x = u <;> by_cases h2 : x = v
            · exact (huv_ne (h1.symm.trans h2)).elim
            · subst h1; simp [huv_ne] at h0 ⊢; linear_combination h0
            · subst h2; simp [huv_ne.symm] at h0 ⊢; linear_combination h0
            · simp [h1, h2] at h0 ⊢; linear_combination h0
          · simp [hxy] at h0 ⊢; exact h0
        rcases hk_in with rfl | rfl
        · exact ⟨v, by simpa only [onSite, siteSupport] using hP0v ▸ hM0Eq⟩
        · exact ⟨u, by simpa only [onSite, siteSupport] using hP1u ▸ hM1Eq⟩

/-- **UNCONDITIONAL `ZeroOffPhaseA` `edgeCount ≥ 3` CLOSURE WITH EDGE CLOCK GUARD (ZERO `hBranch`!):**
Eliminates the entire 4-way `hBranch` (`activeBob ∨ non-Z Alice ∨ inactive Alice`) side premise! -/
theorem false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount3 : 3 ≤ h.edgeCount)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ) :
    False := by
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · exact false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
      hWordMem hWordT A f hWeighted hCount3 hRegime1 (Or.inr (Or.inl hNonZ))
  · push_neg at hNonZ
    have hBareAll (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
        ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
          S.card = (compSet h.H h.hermitian c).card ∧
          gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
      exact eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets ctx h hCount3 gA hgA
        (hRegime1 gA hgA)
    have hAllMonoA : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA :=
      all_Z_block_bare_subset_edge_forces_monomial_of_clock_not_Z ctx h (by omega)
        hBareAll (fun gA hgA O u v huv => hNonZ gA O u v hgA huv) hEdgeClock
    exact false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
      hWordMem hWordT A f hWeighted hCount3 hRegime1 (Or.inr (Or.inr hAllMonoA))

/-- **100% UNCONDITIONAL REGIME-1 `edgeCount ≥ 3` CLOSURE (`False`, ZERO SIDE PREMISES!):**
In ANY `EquatorialTiltedMatchingContext ctx` with `3 ≤ h.edgeCount` and Regime-1 clocks
(`¬ P00 ∧ ¬ P11 ∧ ¬ P01`), the instance is unconditionally `False` — ZERO `ZeroOffPhaseA`,
ZERO `activeBob`, ZERO non-`Z` Alice, ZERO inactive-Alice side premises! -/
theorem false_of_eq_tilted_regime1_ge3
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount3 : 3 ≤ h.edgeCount)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) :
    False := by
  have hReg1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  have hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    intro i j _ w hw
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · rw [hi, hj] at hw; exact hR00 w hw
    · rw [hi, hj] at hw; exact hR01 w hw
    · rw [hi, hj] at hw
      have hH := congrArg Matrix.conjTranspose hw
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm5] at hH
      rw [← Matrix.mul_assoc] at hH
      exact hR01 (star w) hH
    · rw [hi, hj] at hw; exact hR11 w hw
  exact false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWordMem hWordT
    A f hWeighted hCount3 hReg1 hEdgeClock

end AllZBlockRigidity

/-! ## Section 3: Complete `hClockB`-Free & Mixed-Order `edgeCount = 2` Closure -/

section Edge2HClockBFreeAndMixedOrder

/-- **`3 × 3` Determinant Rigidity for `EqTilted` Product Symmetries (ZERO `hClockB`!):**
In ANY `EquatorialTiltedMatchingContext ctx`, if unitaries `UA, UB : QMat` satisfy
`(UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ = ctx.ω.matrix`, then BOTH `UB` AND `UA` are diagonal! -/
theorem eq_tilted_unitary_product_fixes_omega_forces_diag
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (UA UB : QMat) (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (hFix : (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ = ctx.ω.matrix) :
    (UB 0 1 = 0 ∧ UB 1 0 = 0) ∧ (UA 0 1 = 0 ∧ UA 1 0 = 0) := by
  have hUAR : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA
  have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB
  -- Exact slice equivariance identities:
  have hSliceA_back (OB : QMat) :
      UA * sliceA_r3 ctx.ω.matrix (UBᴴ * OB * UB) * UAᴴ = sliceA_r3 ctx.ω.matrix OB := by
    have h1 : sliceA_r3 ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) OB =
        UA * sliceA_r3 ctx.ω.matrix (UBᴴ * OB * UB) * UAᴴ := by
      ext a1 a2
      simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']
      ring
    rw [← h1, hFix]
  have hSliceA_fwd (OB : QMat) :
      UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ = sliceA_r3 ctx.ω.matrix (UB * OB * UBᴴ) := by
    have h1 := hSliceA_back (UB * OB * UBᴴ)
    have hUBc : UBᴴ * (UB * OB * UBᴴ) * UB = OB := by
      simp only [Matrix.mul_assoc, hUB, Matrix.mul_one]
      rw [← Matrix.mul_assoc UBᴴ UB, hUB, Matrix.one_mul]
    rw [hUBc] at h1
    exact h1
  have hSliceB_back (OA : QMat) :
      UB * sliceA_r3 ctx.swap.ω.matrix (UAᴴ * OA * UA) * UBᴴ = sliceA_r3 ctx.swap.ω.matrix OA := by
    have hSwapFix : (UB ⊗ₖ UA) * ctx.swap.ω.matrix * (UB ⊗ₖ UA)ᴴ = ctx.swap.ω.matrix := by
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      have h0 := congrFun (congrFun hFix (a1, b1)) (a2, b2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', QuantumContext.swap,
        Density.reindex, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk] at h0 ⊢
      linear_combination h0
    have h1 : sliceA_r3 ((UB ⊗ₖ UA) * ctx.swap.ω.matrix * (UB ⊗ₖ UA)ᴴ) OA =
        UB * sliceA_r3 ctx.swap.ω.matrix (UAᴴ * OA * UA) * UBᴴ := by
      ext b1 b2
      simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']
      ring
    rw [← h1, hSwapFix]
  have hSliceB_fwd (OA : QMat) :
      UB * sliceA_r3 ctx.swap.ω.matrix OA * UBᴴ = sliceA_r3 ctx.swap.ω.matrix (UA * OA * UAᴴ) := by
    have h1 := hSliceB_back (UA * OA * UAᴴ)
    have hUAc : UAᴴ * (UA * OA * UAᴴ) * UA = OA := by
      simp only [Matrix.mul_assoc, hUA, Matrix.mul_one]
      rw [← Matrix.mul_assoc UAᴴ UA, hUA, Matrix.one_mul]
    rw [hUAc] at h1
    exact h1
  -- Step 1: `UB` preserves `sliceSubspaceA_r3 ctx.swap.ω.matrix = {M | M 0 0 + lamB * M 1 1 = 0}`, hence `UB` is diagonal!
  let DB : QMat := Matrix.diagonal ![1, (h.lamB : ℂ)]
  have hTraceDB (S : QMat) : (S * DB).trace = S 0 0 + (h.lamB : ℂ) * S 1 1 := by
    simp only [DB, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide,
      show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero, zero_add, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hUB_diag : UB 0 1 = 0 ∧ UB 1 0 = 0 := by
    have hMB_orth (S : QMat) (hS : (S * DB).trace = 0) : (S * (UBᴴ * DB * UB)).trace = 0 := by
      have hMem : S ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := (h.sliceB S).mpr (by rwa [← hTraceDB])
      rcases hMem with ⟨OA, rfl⟩
      have hMem2 : UB * sliceA_r3 ctx.swap.ω.matrix OA * UBᴴ ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix :=
        ⟨UA * OA * UAᴴ, (hSliceB_fwd OA).symm⟩
      have h0 : ((UB * sliceA_r3 ctx.swap.ω.matrix OA * UBᴴ) * DB).trace = 0 := by
        rw [hTraceDB]; exact (h.sliceB _).mp hMem2
      have hCyc : ((UB * sliceA_r3 ctx.swap.ω.matrix OA * UBᴴ) * DB).trace =
          (sliceA_r3 ctx.swap.ω.matrix OA * (UBᴴ * DB * UB)).trace := by
        calc
          ((UB * sliceA_r3 ctx.swap.ω.matrix OA * UBᴴ) * DB).trace
              = (UB * (sliceA_r3 ctx.swap.ω.matrix OA * (UBᴴ * DB))).trace := by simp only [Matrix.mul_assoc]
          _ = ((sliceA_r3 ctx.swap.ω.matrix OA * (UBᴴ * DB)) * UB).trace := Matrix.trace_mul_comm _ _
          _ = (sliceA_r3 ctx.swap.ω.matrix OA * (UBᴴ * DB * UB)).trace := by simp only [Matrix.mul_assoc]
      change (sliceA_r3 ctx.swap.ω.matrix OA * (UBᴴ * DB * UB)).trace = 0
      rw [← hCyc]; exact h0
    let MB : QMat := UBᴴ * DB * UB
    have hMB10 : MB 1 0 = 0 := by
      have h0 := hMB_orth (Matrix.single 0 1 (1 : ℂ)) (by
        simp [DB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two])
      simpa [MB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h0
    have hMB01 : MB 0 1 = 0 := by
      have h0 := hMB_orth (Matrix.single 1 0 (1 : ℂ)) (by
        simp [DB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two])
      simpa [MB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h0
    have hMBdiag : -(h.lamB : ℂ) * MB 0 0 + MB 1 1 = 0 := by
      have h0 := hMB_orth (Matrix.diagonal ![-(h.lamB : ℂ), 1]) (by
        simp [DB, Matrix.trace, Fin.sum_univ_two])
      simpa [MB, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using h0
    have hMBtr : MB 0 0 + MB 1 1 = 1 + (h.lamB : ℂ) := by
      have hT : MB.trace = DB.trace := by
        dsimp only [MB]; rw [Matrix.trace_mul_cycle, hUBR, Matrix.one_mul]
      simpa [DB, Matrix.trace, Fin.sum_univ_two] using hT
    have hOnePlusNe : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
      intro h0
      have hRe := congrArg Complex.re h0
      simp at hRe; linarith [h.hloB]
    have hMB00 : MB 0 0 = 1 := by
      have hEq : (1 + (h.lamB : ℂ)) * MB 0 0 = (1 + (h.lamB : ℂ)) * 1 := by
        linear_combination hMBtr - hMBdiag
      exact mul_left_cancel₀ hOnePlusNe hEq
    have hMB11 : MB 1 1 = (h.lamB : ℂ) := by linear_combination hMBdiag + (h.lamB : ℂ) * hMB00
    have hMB_eq : UBᴴ * DB * UB = DB := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MB, DB, hMB00, hMB01, hMB10, hMB11]
    have hCommDB : DB * UB = UB * DB := by
      calc
        DB * UB = (UB * UBᴴ) * DB * UB := by rw [hUBR, Matrix.one_mul]
        _ = UB * (UBᴴ * DB * UB) := by simp only [Matrix.mul_assoc]
        _ = UB * DB := by rw [hMB_eq]
    have hOneSubNe : (1 : ℂ) - (h.lamB : ℂ) ≠ 0 := by
      intro h0
      have hRe := congrArg Complex.re h0
      simp at hRe; linarith [h.hhiB]
    constructor
    · have h01 := congrFun (congrFun hCommDB 0) 1
      simp only [DB, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte,
        show (0 : Qubit) ≠ 1 by decide, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      have hEq : (1 - (h.lamB : ℂ)) * UB 0 1 = 0 := by linear_combination h01
      exact (mul_eq_zero.mp hEq).resolve_left hOneSubNe
    · have h10 := congrFun (congrFun hCommDB 1) 0
      simp only [DB, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte,
        show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
      have hEq : (1 - (h.lamB : ℂ)) * UB 1 0 = 0 := by linear_combination -h10
      exact (mul_eq_zero.mp hEq).resolve_left hOneSubNe
  -- Step 2: `UA` preserves `sliceSubspaceA_r3 ctx.ω.matrix = {M | M 0 0 = M 1 1}`, hence `UAᴴ * Z * UA = ± Z`!
  have hUA_Z : ∃ c : ℂ, UAᴴ * pauliZ * UA = c • pauliZ := by
    apply eq_tilted_annihilator_mem_span_pauliZ ctx h
    rintro S ⟨OB, rfl⟩
    have hMem : UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
      ⟨UB * OB * UBᴴ, (hSliceA_fwd OB).symm⟩
    have hEqDiag : (UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ) 0 0 =
        (UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ) 1 1 := (h.sliceA _).mp hMem
    have h0 : ((UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ) * pauliZ).trace = 0 := by
      let K : QMat := UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ
      change (K * pauliZ).trace = 0
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        add_zero, zero_add, mul_one, mul_neg]
      linear_combination hEqDiag
    have hCyc : ((UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ) * pauliZ).trace =
        ((UAᴴ * pauliZ * UA) * sliceA_r3 ctx.ω.matrix OB).trace := by
      calc
        ((UA * sliceA_r3 ctx.ω.matrix OB * UAᴴ) * pauliZ).trace
            = ((UA * sliceA_r3 ctx.ω.matrix OB) * (UAᴴ * pauliZ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((UAᴴ * pauliZ) * (UA * sliceA_r3 ctx.ω.matrix OB)).trace := Matrix.trace_mul_comm _ _
        _ = ((UAᴴ * pauliZ * UA) * sliceA_r3 ctx.ω.matrix OB).trace := by simp only [Matrix.mul_assoc]
    change ((UAᴴ * pauliZ * UA) * sliceA_r3 ctx.ω.matrix OB).trace = 0
    rw [← hCyc]; exact h0
  obtain ⟨c, hc⟩ := hUA_Z
  have hcSq : c * c = 1 := by
    have hSq : (UAᴴ * pauliZ * UA) * (UAᴴ * pauliZ * UA) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UA UAᴴ, hUAR, Matrix.one_mul, ← Matrix.mul_assoc pauliZ pauliZ,
        pauliZ_sq5, Matrix.one_mul, hUA]
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, pauliZ_sq5, smul_smul] at hSq
    have h00 := congrFun (congrFun hSq 0) 0
    simpa using h00
  have hcPm : c = 1 ∨ c = -1 := by
    have h1 : (c - 1) * (c + 1) = 0 := by linear_combination hcSq
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hcPm with rfl | rfl
  · -- `c = 1`: `pauliZ * UA = UA * pauliZ` ⇒ `UA` is diagonal!
    have hCommZ : pauliZ * UA = UA * pauliZ := by
      calc
        pauliZ * UA = UA * (UAᴴ * pauliZ * UA) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA UAᴴ, hUAR, Matrix.one_mul]
        _ = UA * pauliZ := by rw [hc, one_smul]
    refine ⟨hUB_diag, ?_, ?_⟩
    · have h01 := congrFun (congrFun hCommZ 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_neg, mul_one] at h01
      have h2 : (2 : ℂ) * UA 0 1 = 0 := by linear_combination h01
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have h10 := congrFun (congrFun hCommZ 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add,
        neg_mul, one_mul, mul_one] at h10
      have h2 : (2 : ℂ) * UA 1 0 = 0 := by linear_combination -h10
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · -- `c = -1`: `UA` is anti-diagonal (`UA 0 0 = 0 ∧ UA 1 1 = 0`), contradicting `det(MA) = det(MB)`!
    exfalso
    have hAntiZ : pauliZ * UA = -(UA * pauliZ) := by
      calc
        pauliZ * UA = UA * (UAᴴ * pauliZ * UA) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA UAᴴ, hUAR, Matrix.one_mul]
        _ = -(UA * pauliZ) := by rw [hc, neg_one_smul, Matrix.mul_neg]
    have hUA00 : UA 0 0 = 0 := by
      have h00 := congrFun (congrFun hAntiZ 0) 0
      simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, one_mul, mul_one] at h00
      have h2 : (2 : ℂ) * UA 0 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hUA11 : UA 1 1 = 0 := by
      have h11 := congrFun (congrFun hAntiZ 1) 1
      simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        zero_add, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at h11
      have h2 : (2 : ℂ) * UA 1 1 = 0 := by linear_combination -h11
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    let e : Fin 3 → QMat := ![(1 : QMat), Matrix.single 0 1 (1 : ℂ), Matrix.single 1 0 (1 : ℂ)]
    let coordA : QMat → Fin 3 → ℂ := fun X => ![X 0 0, X 0 1, X 1 0]
    let Tω : Matrix (Fin 3) (Fin 3) ℂ := fun i j => coordA (sliceA_r3 ctx.ω.matrix (e j)) i
    let MA : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![(1 : ℂ), 0, 0],
        ![0, 0, UA 0 1 * star (UA 1 0)],
        ![0, UA 1 0 * star (UA 0 1), 0]]
    let MB : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![(1 : ℂ), 0, 0],
        ![0, UB 0 0 * star (UB 1 1), 0],
        ![0, 0, UB 1 1 * star (UB 0 0)]]
    -- Step 3a: `Tω` is invertible (`Tω.det ≠ 0`)!
    have hTdet : Tω.det ≠ 0 := by
      intro hDet0
      obtain ⟨v, hvNe, hvZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
      let OB : QMat := v 0 • e 0 + v 1 • e 1 + v 2 • e 2
      have hSl0 : sliceA_r3 ctx.ω.matrix OB = 0 := by
        have hLin : sliceA_r3 ctx.ω.matrix OB =
            v 0 • sliceA_r3 ctx.ω.matrix (e 0) +
            v 1 • sliceA_r3 ctx.ω.matrix (e 1) +
            v 2 • sliceA_r3 ctx.ω.matrix (e 2) := by
          ext a1 a2
          simp only [OB, sliceA_r3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.sum_univ_two]
          ring
        have h0 := congrFun hvZero 0
        have h1 := congrFun hvZero 1
        have h2 := congrFun hvZero 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Tω, coordA,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
        have hEqDiag (k : Fin 3) : sliceA_r3 ctx.ω.matrix (e k) 1 1 =
            sliceA_r3 ctx.ω.matrix (e k) 0 0 := ((h.sliceA _).mp ⟨e k, rfl⟩).symm
        ext a b
        rw [hLin]
        rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        · linear_combination h0
        · linear_combination h1
        · linear_combination h2
        · rw [hEqDiag 0, hEqDiag 1, hEqDiag 2]; linear_combination h0
      -- `sliceA(OB) = 0` implies `Tr(OB * S) = 0` for all `S ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix`!
      have hOB_orth (S : QMat) (hS : (S * DB).trace = 0) : (OB * S).trace = 0 := by
        obtain ⟨OA, rfl⟩ := (h.sliceB S).mpr (by rwa [← hTraceDB])
        have hAdj : (OB * sliceA_r3 ctx.swap.ω.matrix OA).trace = (OA * sliceA_r3 ctx.ω.matrix OB).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3,
            QuantumContext.swap, Density.reindex, Matrix.submatrix_apply,
            Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two]
          ring
        change (OB * sliceA_r3 ctx.swap.ω.matrix OA).trace = 0
        rw [hAdj, hSl0, Matrix.mul_zero, Matrix.trace_zero]
      have hOB10 : OB 1 0 = 0 := by
        have h0 := hOB_orth (Matrix.single 0 1 (1 : ℂ)) (by
          simp [DB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two])
        simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h0
      have hOB01 : OB 0 1 = 0 := by
        have h0 := hOB_orth (Matrix.single 1 0 (1 : ℂ)) (by
          simp [DB, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two])
        simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h0
      have hOBdiag : -(h.lamB : ℂ) * OB 0 0 + OB 1 1 = 0 := by
        have h0 := hOB_orth (Matrix.diagonal ![-(h.lamB : ℂ), 1]) (by
          simp [DB, Matrix.trace, Fin.sum_univ_two])
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide,
          show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero, zero_add, mul_one,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linear_combination h0
      have hv1 : v 1 = 0 := by
        simpa [OB, e, Matrix.single_apply] using hOB01
      have hv2 : v 2 = 0 := by
        simpa [OB, e, Matrix.single_apply] using hOB10
      have hv0 : v 0 = 0 := by
        have h00 : OB 0 0 = v 0 := by simp [OB, e]
        have h11 : OB 1 1 = v 0 := by simp [OB, e]
        rw [h00, h11] at hOBdiag
        have h1 : (1 - (h.lamB : ℂ)) * v 0 = 0 := by linear_combination hOBdiag
        have hOneSubNe : (1 : ℂ) - (h.lamB : ℂ) ≠ 0 := by
          intro h0; have hRe := congrArg Complex.re h0; simp at hRe; linarith [h.hhiB]
        exact (mul_eq_zero.mp h1).resolve_left hOneSubNe
      apply hvNe
      funext i; fin_cases i <;> simp [hv0, hv1, hv2]
    -- Step 3b: `MA * Tω = Tω * MB`!
    have hMatEq : MA * Tω = Tω * MB := by
      have hUA01_norm : UA 0 1 * star (UA 0 1) = 1 := by
        have h00 := congrFun (congrFun hUAR 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA00] using h00
      have hUA10_norm : UA 1 0 * star (UA 1 0) = 1 := by
        have h11 := congrFun (congrFun hUAR 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA11] using h11
      have hUB00_norm : UB 0 0 * star (UB 0 0) = 1 := by
        have h00 := congrFun (congrFun hUBR 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUB_diag.1] using h00
      have hUB11_norm : UB 1 1 * star (UB 1 1) = 1 := by
        have h11 := congrFun (congrFun hUBR 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUB_diag.2] using h11
      have hEqDiag (k : Fin 3) : sliceA_r3 ctx.ω.matrix (e k) 1 1 =
          sliceA_r3 ctx.ω.matrix (e k) 0 0 := ((h.sliceA _).mp ⟨e k, rfl⟩).symm
      have hCol (j : Fin 3) :
          (fun i => (MA * Tω) i j) = (fun i => (Tω * MB) i j) := by
        have hUB_e : UB * e j * UBᴴ =
            if j = 0 then e 0
            else if j = 1 then (UB 0 0 * star (UB 1 1)) • e 1
            else (UB 1 1 * star (UB 0 0)) • e 2 := by
          fin_cases j
          · simp [e, hUBR]
          · ext a b; fin_cases a <;> fin_cases b <;>
              simp [e, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
                Matrix.single_apply, hUB_diag.1, hUB_diag.2]
          · ext a b; fin_cases a <;> fin_cases b <;>
              simp [e, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
                Matrix.single_apply, hUB_diag.1, hUB_diag.2]
        have hFwd := hSliceA_fwd (e j)
        rw [hUB_e] at hFwd
        have hSliceSmul (s : ℂ) (X : QMat) :
            sliceA_r3 ctx.ω.matrix (s • X) = s • sliceA_r3 ctx.ω.matrix X := by
          ext a b; simp [sliceA_r3, Fin.sum_univ_two]; ring
        have hFin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        funext i
        rcases hFin3 i with rfl | rfl | rfl <;> rcases hFin3 j with rfl | rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_three, MA, MB, Tω, coordA,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
        · have h0 := congrFun (congrFun hFwd 0) 0
          simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hSliceSmul, Matrix.smul_apply,
            smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            hUA00, star_zero, zero_mul, mul_zero, zero_add] at h0
          rw [hEqDiag 1] at h0
          linear_combination h0 - sliceA_r3 ctx.ω.matrix (e 1) 0 0 * hUA01_norm
        · have h0 := congrFun (congrFun hFwd 0) 0
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
            hSliceSmul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA00, star_zero, zero_mul,
            mul_zero, zero_add] at h0
          rw [hEqDiag 2] at h0
          linear_combination h0 - sliceA_r3 ctx.ω.matrix (e 2) 0 0 * hUA01_norm
        · have h0 := congrFun (congrFun hFwd 0) 1
          simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            hUA00, hUA11, star_zero, zero_mul, mul_zero, zero_add, add_zero] at h0
          linear_combination h0
        · have h0 := congrFun (congrFun hFwd 0) 1
          simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hSliceSmul, Matrix.smul_apply,
            smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            hUA00, hUA11, star_zero, zero_mul, mul_zero, zero_add, add_zero] at h0
          linear_combination h0
        · have h0 := congrFun (congrFun hFwd 0) 1
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
            hSliceSmul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA00, hUA11, star_zero, zero_mul,
            mul_zero, zero_add, add_zero] at h0
          linear_combination h0
        · have h0 := congrFun (congrFun hFwd 1) 0
          simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            hUA00, hUA11, star_zero, zero_mul, mul_zero, zero_add, add_zero] at h0
          linear_combination h0
        · have h0 := congrFun (congrFun hFwd 1) 0
          simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hSliceSmul, Matrix.smul_apply,
            smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            hUA00, hUA11, star_zero, zero_mul, mul_zero, zero_add, add_zero] at h0
          linear_combination h0
        · have h0 := congrFun (congrFun hFwd 1) 0
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
            hSliceSmul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA00, hUA11, star_zero, zero_mul,
            mul_zero, zero_add, add_zero] at h0
          linear_combination h0
      ext i j; exact congrFun (hCol j) i
    -- Step 3c: `MA.det = -1` and `MB.det = 1`, contradicting `MA.det * Tω.det = Tω.det * MB.det`!
    have hUA01_norm : UA 0 1 * star (UA 0 1) = 1 := by
      have h00 := congrFun (congrFun hUAR 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA00] using h00
    have hUA10_norm : UA 1 0 * star (UA 1 0) = 1 := by
      have h11 := congrFun (congrFun hUAR 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA11] using h11
    have hUB00_norm : UB 0 0 * star (UB 0 0) = 1 := by
      have h00 := congrFun (congrFun hUBR 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUB_diag.1] using h00
    have hUB11_norm : UB 1 1 * star (UB 1 1) = 1 := by
      have h11 := congrFun (congrFun hUBR 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUB_diag.2] using h11
    have hDetMA : MA.det = -1 := by
      rw [Matrix.det_fin_three]
      simp only [MA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hProd : (UA 0 1 * star (UA 0 1)) * (UA 1 0 * star (UA 1 0)) = 1 := by
        rw [hUA01_norm, hUA10_norm, mul_one]
      linear_combination -hProd
    have hDetMB : MB.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [MB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hProd : (UB 0 0 * star (UB 0 0)) * (UB 1 1 * star (UB 1 1)) = 1 := by
        rw [hUB00_norm, hUB11_norm, mul_one]
      linear_combination hProd
    have hDetEq := congrArg Matrix.det hMatEq
    rw [Matrix.det_mul, Matrix.det_mul, hDetMA, hDetMB] at hDetEq
    have h2 : (2 : ℂ) * Tω.det = 0 := by linear_combination -hDetEq
    exact hTdet ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- **Single Cross-Order Edge `D * g` Ray-Ratio Rigidity (ZERO `hClockB`!):**
Given ONE cross-order edge `src` (`src.u.1 ≠ src.v.1`), an admitted gate `g` (`localLiftA g ∈ ctx.G`),
and two rays `vs, vr` with `rayOuter vs vr ∈ ker` transported by `g` into orthogonal rays `ws, wr`
inside `compSet src` (`ws src.u ≠ 0`, `wr src.u ≠ 0`), `W = D * localLiftA g` + `g` population readout
unconditionally force `∃ μ : ℂ, μ * star μ = 1 ∧ Us = μ • (Ur * pauliZ)`! -/
private theorem eq_tilted_crossOrder_pair_forces_Z_ratio
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (src : PhasePair h.H h.hermitian)
    (hCrossSrc : (PhasePair.u src).1 ≠ (PhasePair.v src).1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (vs vr ws wr : Bus B → ℂ) (Us Ur : QMat)
    (hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter vs vr))
    (hwsSupp : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp src) → ws k = 0)
    (_hwrSupp : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp src) → wr k = 0)
    (hnvs : (∑ k, star (vs k) * vs k) = 1) (hnvr : (∑ k, star (vr k) * vr k) = 1)
    (hOrthW : (∑ k, star (ws k) * wr k) = 0)
    (hwsNe : ws (PhasePair.u src) ≠ 0) (hwrNe : wr (PhasePair.u src) ≠ 0)
    (hUs : Usᴴ * Us = 1) (hUr : Urᴴ * Ur = 1)
    (hGateS : g * onSite (rayOuter vs vs) = Us ⊗ₖ rayOuter ws vs)
    (hGateR : g * onSite (rayOuter vr vr) = Ur ⊗ₖ rayOuter wr vr) :
    ∃ μ : ℂ, μ * star μ = 1 ∧ Us = μ • (Ur * pauliZ) := by
  -- Step 1: Compute `localLiftA g * (ω ⊗ rayOuter vs vr) * (localLiftA g)ᴴ`!
  let Mω : Matter := (Us ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (Ur ⊗ₖ (1 : QMat))ᴴ
  have hLiftStep :
      localLiftA g * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * (localLiftA g)ᴴ =
      Mω ⊗ₖ rayOuter ws wr := by
    have hFac (v w : Bus B → ℂ) (U : QMat)
        (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
        localLiftA g * ((1 : Matter) ⊗ₖ rayOuter v v) = (U ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w v := by
      have hL1 : localLiftA (onSite (rayOuter v v)) = (1 : Matter) ⊗ₖ rayOuter v v := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
      have hL2 : localLiftA (U ⊗ₖ rayOuter w v) = (U ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w v := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hb : b1 = b2 <;> simp [hb]
      rw [← hL1, ← hL2, HeadlineShadowGQFTExclusion.localLiftA_mul, hG]
    have hRayId : rayOuter vs vr = rayOuter vs vs * rayOuter vs vr * (rayOuter vr vr)ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      have h1 :
          (∑ k : Bus B, (∑ m : Bus B, vs i * star (vs m) * (vs m * star (vr k))) *
            (star (vr j) * vr k)) =
          vs i * (∑ m : Bus B, star (vs m) * vs m) *
            (∑ k : Bus B, star (vr k) * vr k) * star (vr j) := by
        have hIn (k : Bus B) :
            (∑ m : Bus B, vs i * star (vs m) * (vs m * star (vr k))) =
            (vs i * ∑ m : Bus B, star (vs m) * vs m) * star (vr k) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hIn]
        let cs : ℂ := vs i * ∑ m : Bus B, star (vs m) * vs m
        change (∑ k : Bus B, cs * star (vr k) * (star (vr j) * vr k)) =
          cs * (∑ k : Bus B, star (vr k) * vr k) * star (vr j)
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hnvs, hnvr, mul_one, mul_one]
    have hRayOut : rayOuter ws vs * rayOuter vs vr * (rayOuter wr vr)ᴴ = rayOuter ws wr := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      have h1 :
          (∑ k : Bus B, (∑ m : Bus B, ws i * star (vs m) * (vs m * star (vr k))) *
            (star (wr j) * vr k)) =
          ws i * (∑ m : Bus B, star (vs m) * vs m) *
            (∑ k : Bus B, star (vr k) * vr k) * star (wr j) := by
        have hIn (k : Bus B) :
            (∑ m : Bus B, ws i * star (vs m) * (vs m * star (vr k))) =
            (ws i * ∑ m : Bus B, star (vs m) * vs m) * star (vr k) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hIn]
        let cs : ℂ := ws i * ∑ m : Bus B, star (vs m) * vs m
        change (∑ k : Bus B, cs * star (vr k) * (star (wr j) * vr k)) =
          cs * (∑ k : Bus B, star (vr k) * vr k) * star (wr j)
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hnvs, hnvr, mul_one, mul_one]
    calc
      localLiftA g * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * (localLiftA g)ᴴ
          = (localLiftA g * ((1 : Matter) ⊗ₖ rayOuter vs vs)) *
              (ctx.ω.matrix ⊗ₖ rayOuter vs vr) *
              (localLiftA g * ((1 : Matter) ⊗ₖ rayOuter vr vr))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : Matter) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
              ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hRayId]
      _ = Mω ⊗ₖ rayOuter ws wr := by
            rw [hFac vs ws Us hGateS, hFac vr wr Ur hGateR]
            simp only [Mω, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRayOut]
  -- Step 2: `hAnn` on `W = D * localLiftA g` gives `(UA ⊗ UB) ω (VA ⊗ UB)ᴴ = ω` AND `(UA ⊗ UB) ω (UA ⊗ UB)ᴴ = ω`!
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := D * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem _ hg
  have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * Wᴴ) = 0 :=
    (ctx.hAnn W hWmem _ hXker).1
  have hPtrD :
      partialTraceRight (D * (Mω ⊗ₖ rayOuter ws wr) * Dᴴ) =
      ∑ k : Bus B, (ws k * star (wr k)) •
        ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ) := by
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hDent (x y : Whole (Bus B)) :
        D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
      rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
      simpa only [D] using sharedTemporalOp_entry ctx.LA ctx.LB (xa, xb) (ya, yb) xm ym
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
    · have hIn (x : Path) :
          (D * (Mω ⊗ₖ rayOuter ws wr)) (p, k) (x, k) =
          (∑ y : Path, (ctx.LA k.1 ⊗ₖ ctx.LB k.1) p y * Mω y x) * (ws k * star (wr k)) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
        · simp only [hDent, ↓reduceIte, Matrix.kroneckerMap_apply, rayOuter,
            Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul, mul_assoc]
        · intro m _ hmk; refine Finset.sum_eq_zero fun y _ => by rw [hDent]; simp [Ne.symm hmk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      simp_rw [hIn]
      simp only [Matrix.conjTranspose_apply, hDent, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · intro m _ hmk
      refine Finset.sum_eq_zero fun x _ => by
        simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hmk), star_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hAnnM :
      (∑ k : Bus B, (ws k * star (wr k)) •
        ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ)) = 0 := by
    have hW' : W * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * Wᴴ = D * (Mω ⊗ₖ rayOuter ws wr) * Dᴴ := by
      calc
        W * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * Wᴴ
            = D * (localLiftA g * (ctx.ω.matrix ⊗ₖ rayOuter vs vr) * (localLiftA g)ᴴ) * Dᴴ := by
              simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = D * (Mω ⊗ₖ rayOuter ws wr) * Dᴴ := by rw [hLiftStep]
    rw [hW', hPtrD] at hAnnW; exact hAnnW
  have hSum2 :
      (ws (PhasePair.u src) * star (wr (PhasePair.u src))) •
        ((ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1) * Mω *
          (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1)ᴴ) +
      (ws (PhasePair.v src) * star (wr (PhasePair.v src))) •
        ((ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1) * Mω *
          (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1)ᴴ) = 0 := by
    have hSub :
        (∑ k ∈ ({PhasePair.u src, PhasePair.v src} : Finset (Bus B)),
          (ws k * star (wr k)) •
            ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ)) = 0 := by
      rw [← PhasePair.vertices src, Finset.sum_subset (Finset.subset_univ _)]
      · exact hAnnM
      · intro k _ hk; rw [hwsSupp k hk, zero_mul, zero_smul]
    rwa [Finset.sum_pair (PhasePair.distinct src)] at hSub
  have hOrth2 :
      ws (PhasePair.v src) * star (wr (PhasePair.v src)) =
      -(ws (PhasePair.u src) * star (wr (PhasePair.u src))) := by
    have hS : (∑ k ∈ ({PhasePair.u src, PhasePair.v src} : Finset (Bus B)),
        star (ws k) * wr k) = 0 := by
      rw [← PhasePair.vertices src, Finset.sum_subset (Finset.subset_univ _)]
      · exact hOrthW
      · intro k _ hk; rw [hwsSupp k hk, star_zero, zero_mul]
    rw [Finset.sum_pair (PhasePair.distinct src)] at hS
    have hStar := congrArg star hS
    simp only [star_add, star_mul', star_star, star_zero] at hStar
    linear_combination hStar
  rw [hOrth2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSum2
  have hCoeffNe : ws (PhasePair.u src) * star (wr (PhasePair.u src)) ≠ 0 :=
    mul_ne_zero hwsNe (star_ne_zero.mpr hwrNe)
  have hMatEq0 :
      (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1) * Mω *
        (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1)ᴴ =
      (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1) * Mω *
        (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1)ᴴ := by
    apply sub_eq_zero.mp; ext a b
    have h0 := congrFun (congrFun hSum2 a) b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left hCoeffNe
  have hEq01 :
      (ctx.LA 0 ⊗ₖ ctx.LB 0) * Mω * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
      (ctx.LA 1 ⊗ₖ ctx.LB 1) * Mω * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ := by
    rcases qubit_eq_zero_or_one (PhasePair.u src).1 with hu | hu <;>
      rcases qubit_eq_zero_or_one (PhasePair.v src).1 with hv | hv
    · exact (hCrossSrc (hu.trans hv.symm)).elim
    · simpa only [hu, hv] using hMatEq0
    · simpa only [hu, hv] using hMatEq0.symm
    · exact (hCrossSrc (hu.trans hv.symm)).elim
  let UA : QMat := Usᴴ * (ctx.LA 0)ᴴ * ctx.LA 1 * Us
  let VA : QMat := Urᴴ * (ctx.LA 0)ᴴ * ctx.LA 1 * Ur
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUAL : UAᴴ * UA = 1 := by
    simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Us Usᴴ, mul_eq_one_comm.mp hUs, Matrix.one_mul,
      ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul,
      ← Matrix.mul_assoc (ctx.LA 1)ᴴ (ctx.LA 1), (ctx.hLA_unit 1).1, Matrix.one_mul, hUs]
  have hVAL : VAᴴ * VA = 1 := by
    simp only [VA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ur Urᴴ, mul_eq_one_comm.mp hUr, Matrix.one_mul,
      ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul,
      ← Matrix.mul_assoc (ctx.LA 1)ᴴ (ctx.LA 1), (ctx.hLA_unit 1).1, Matrix.one_mul, hUr]
  have hUBL : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul,
      (ctx.hLB_unit 1).1]
  have hΩ_eq : (UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ = ctx.ω.matrix := by
    have hCong := congrArg (fun X : Matter =>
      ((Usᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) * X * ((ctx.LA 0 * Ur) ⊗ₖ ctx.LB 0)) hEq01
    dsimp only at hCong
    have hLsimp :
        ((Usᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) *
          ((ctx.LA 0 ⊗ₖ ctx.LB 0) * Mω * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
          ((ctx.LA 0 * Ur) ⊗ₖ ctx.LB 0) = ctx.ω.matrix := by
      simp only [Mω, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((Usᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ), ← Matrix.mul_kronecker_mul,
        Matrix.mul_assoc Usᴴ, (ctx.hLA_unit 0).1, Matrix.mul_one, (ctx.hLB_unit 0).1,
        ← Matrix.mul_assoc (Usᴴ ⊗ₖ (1 : QMat)), ← Matrix.mul_kronecker_mul, hUs, Matrix.one_mul,
        Matrix.one_kronecker_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0), (ctx.hLA_unit 0).1,
        Matrix.one_mul, hUr, Matrix.one_mul, (ctx.hLB_unit 0).1, Matrix.one_kronecker_one,
        Matrix.mul_one]
    have hRsimp :
        ((Usᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) *
          ((ctx.LA 1 ⊗ₖ ctx.LB 1) * Mω * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
          ((ctx.LA 0 * Ur) ⊗ₖ ctx.LB 0) = (UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ := by
      simp only [Mω, UA, VA, UB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((Usᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ), ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_assoc ((Usᴴ * (ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [hLsimp, hRsimp] at hCong; exact hCong.symm
  have hUAB_L : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAL, hUBL, Matrix.one_kronecker_one]
  have hUAB_R : (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := mul_eq_one_comm.mp hUAB_L
  have hVAB_L : (VA ⊗ₖ UB)ᴴ * (VA ⊗ₖ UB) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVAL, hUBL, Matrix.one_kronecker_one]
  have hSqConj : (UA ⊗ₖ UB) * (ctx.ω.matrix * ctx.ω.matrix) * (UA ⊗ₖ UB)ᴴ =
      ctx.ω.matrix * ctx.ω.matrix := by
    have hωH : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.isHermitian.eq
    calc
      (UA ⊗ₖ UB) * (ctx.ω.matrix * ctx.ω.matrix) * (UA ⊗ₖ UB)ᴴ
          = ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ) *
              ((VA ⊗ₖ UB) * ctx.ω.matrixᴴ * (UA ⊗ₖ UB)ᴴ) := by
            rw [hωH]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (VA ⊗ₖ UB)ᴴ (VA ⊗ₖ UB), hVAB_L, Matrix.one_mul]
      _ = ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ) *
            ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ctx.ω.matrix * ctx.ω.matrix := by rw [hΩ_eq, hωH]
  have hCommΩ : (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ = ctx.ω.matrix :=
    posSemidef_conj_eq_of_sq_conj_eq ctx.ω.matrix (UA ⊗ₖ UB) ctx.ω.positive hUAB_L hUAB_R hSqConj
  -- Step 3: Subtract `hΩ_eq` and `hCommΩ`, apply `1 ∈ sliceSubspaceA` ⇒ `VA = UA`!
  have hVA_eq_UA : VA = UA := by
    have hProd0 : ctx.ω.matrix * ((VA - UA)ᴴ ⊗ₖ (1 : QMat)) = 0 := by
      have hSub : (UA ⊗ₖ UB) * ctx.ω.matrix * ((VA - UA)ᴴ ⊗ₖ UBᴴ) = 0 := by
        have hSubKr : (VA - UA)ᴴ ⊗ₖ UBᴴ = (VA ⊗ₖ UB)ᴴ - (UA ⊗ₖ UB)ᴴ := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            star_sub, star_mul']
          ring
        rw [hSubKr, Matrix.mul_sub, hΩ_eq, hCommΩ, sub_self]
      have hCong := congrArg (fun X => (UA ⊗ₖ UB)ᴴ * X * ((1 : QMat) ⊗ₖ UB)) hSub
      dsimp only at hCong
      rw [Matrix.mul_zero, Matrix.zero_mul] at hCong
      have hL : (UA ⊗ₖ UB)ᴴ * ((UA ⊗ₖ UB) * ctx.ω.matrix * ((VA - UA)ᴴ ⊗ₖ UBᴴ)) *
          ((1 : QMat) ⊗ₖ UB) = ctx.ω.matrix * ((VA - UA)ᴴ ⊗ₖ (1 : QMat)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (UA ⊗ₖ UB)ᴴ (UA ⊗ₖ UB), hUAB_L, Matrix.one_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUBL]
      rw [hL] at hCong; exact hCong
    obtain ⟨OB1, hOB1⟩ := one_mem_sliceSubspaceA ctx h
    have hSl0 : sliceA_r3 ctx.ω.matrix OB1 * (VA - UA)ᴴ = 0 := by
      ext a1 a2
      have hEntry : (sliceA_r3 (ctx.ω.matrix * ((VA - UA)ᴴ ⊗ₖ (1 : QMat))) OB1) a1 a2 =
          (sliceA_r3 ctx.ω.matrix OB1 * (VA - UA)ᴴ) a1 a2 := by
        simp only [sliceA_r3, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide,
          show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero, zero_add, mul_one]
        ring
      rw [← hEntry, hProd0]
      simp [sliceA_r3]
    rw [hOB1, Matrix.one_mul] at hSl0
    have hSub0 : VA - UA = 0 := by
      have hH := congrArg Matrix.conjTranspose hSl0
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using hH
    exact sub_eq_zero.mp hSub0
  -- Step 4: By `eq_tilted_unitary_product_fixes_omega_forces_diag`, `UA` is diagonal (and non-scalar)!
  have hUA_diag : UA 0 1 = 0 ∧ UA 1 0 = 0 :=
    (eq_tilted_unitary_product_fixes_omega_forces_diag ctx h UA UB hUAL hUBL hCommΩ).2
  have hUA_ne : UA 0 0 ≠ UA 1 1 := by
    intro hEq
    have hUA_sc : UA = UA 0 0 • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hUA_diag.1, hUA_diag.2, hEq]
    have hLA_eq : ctx.LA 0 = (star (UA 0 0)) • ctx.LA 1 := by
      have hClock : (ctx.LA 0)ᴴ * ctx.LA 1 = UA 0 0 • (1 : QMat) := by
        calc
          (ctx.LA 0)ᴴ * ctx.LA 1 = Us * UA * Usᴴ := by
            simp only [UA, Matrix.mul_assoc, mul_eq_one_comm.mp hUs, Matrix.mul_one]
            rw [← Matrix.mul_assoc Us Usᴴ, mul_eq_one_comm.mp hUs, Matrix.one_mul]
          _ = UA 0 0 • (1 : QMat) := by
                conv_lhs => rw [hUA_sc]
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp hUs]
      have hLA1 : ctx.LA 1 = UA 0 0 • ctx.LA 0 := by
        calc
          ctx.LA 1 = ctx.LA 0 * ((ctx.LA 0)ᴴ * ctx.LA 1) := by
            rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul]
          _ = UA 0 0 • ctx.LA 0 := by rw [hClock, Matrix.mul_smul, Matrix.mul_one]
      have hNorm : star (UA 0 0) * UA 0 0 = 1 := by
        have h00 := congrFun (congrFun hUAL 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hUA_diag.2] using h00
      rw [hLA1, smul_smul, hNorm, one_smul]
    exact ctx.hTO_not_prop.1 (star (UA 0 0)) hLA_eq
  -- Step 5: `M := Urᴴ * Us` commutes with diagonal `UA` (`VA = UA`), hence `M` is diagonal!
  let M : QMat := Urᴴ * Us
  have hML : Mᴴ * M = 1 := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ur Urᴴ, mul_eq_one_comm.mp hUr, Matrix.one_mul, hUs]
  have hCommM : M * UA = UA * M := by
    calc
      M * UA = Urᴴ * (ctx.LA 0)ᴴ * ctx.LA 1 * Us := by
        simp only [M, UA, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Us Usᴴ, mul_eq_one_comm.mp hUs, Matrix.one_mul]
      _ = VA * M := by
        simp only [VA, M, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ur Urᴴ, mul_eq_one_comm.mp hUr, Matrix.one_mul]
      _ = UA * M := by rw [hVA_eq_UA]
  have hM_diag : M 0 1 = 0 ∧ M 1 0 = 0 := by
    constructor
    · have h01 := congrFun (congrFun hCommM 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hUA_diag.1,
        mul_zero, zero_mul, add_zero, zero_add] at h01
      have h1 : (UA 0 0 - UA 1 1) * M 0 1 = 0 := by linear_combination -h01
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hUA_ne)
    · have h10 := congrFun (congrFun hCommM 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hUA_diag.2,
        mul_zero, zero_mul, add_zero, zero_add] at h10
      have h1 : (UA 0 0 - UA 1 1) * M 1 0 = 0 := by linear_combination h10
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hUA_ne)
  -- Step 6: `hAnn` population readout on `g` at `src.u` gives `Tr(M * ω_A) = (1/2) * (M 0 0 + M 1 1) = 0`!
  have hPop := (ctx.hAnn (localLiftA g) hg _ hXker).2 (PhasePair.u src)
  rw [compressedEffect_trace_eq_diag_sum, hLiftStep] at hPop
  have hPopSimp :
      (∑ p : Path, (Mω ⊗ₖ rayOuter ws wr) (p, PhasePair.u src) (p, PhasePair.u src)) =
      Mω.trace * (ws (PhasePair.u src) * star (wr (PhasePair.u src))) := by
    simp only [Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  rw [hPopSimp] at hPop
  have hTrMω : Mω.trace = 0 := (mul_eq_zero.mp hPop).resolve_right hCoeffNe
  have hTrEq : Mω.trace = (M * sliceA_r3 ctx.ω.matrix (1 : QMat)).trace := by
    have h1 : Mω.trace = ((M ⊗ₖ (1 : QMat)) * ctx.ω.matrix).trace := by
      dsimp only [Mω]
      rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, sliceA_r3, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    ring
  rw [hTrEq] at hTrMω
  have hOmA_tr : (sliceA_r3 ctx.ω.matrix (1 : QMat)) 0 0 + (sliceA_r3 ctx.ω.matrix (1 : QMat)) 1 1 = 1 := by
    have hT := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hT
    simp only [sliceA_r3, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide]
    linear_combination hT
  have hOmA_Z : (sliceA_r3 ctx.ω.matrix (1 : QMat)) 0 0 - (sliceA_r3 ctx.ω.matrix (1 : QMat)) 1 1 = 0 :=
    sub_eq_zero.mpr ((h.sliceA _).mp ⟨1, rfl⟩)
  have hOmA00 : (sliceA_r3 ctx.ω.matrix (1 : QMat)) 0 0 = (2 : ℂ)⁻¹ := by
    have h2 : (2 : ℂ) * (sliceA_r3 ctx.ω.matrix (1 : QMat)) 0 0 = 1 := by
      linear_combination hOmA_tr + hOmA_Z
    have h3 := congrArg ((2 : ℂ)⁻¹ * ·) h2
    simpa [mul_assoc] using h3
  have hOmA11 : (sliceA_r3 ctx.ω.matrix (1 : QMat)) 1 1 = (2 : ℂ)⁻¹ := by
    linear_combination hOmA00 - hOmA_Z
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hM_diag.1, hM_diag.2, zero_mul, add_zero, zero_add, hOmA00, hOmA11] at hTrMω
  have hM11 : M 1 1 = -(M 0 0) := by
    have hHalf : (2 : ℂ)⁻¹ * (M 0 0 + M 1 1) = 0 := by linear_combination hTrMω
    have hSum0 := (mul_eq_zero.mp hHalf).resolve_left (by norm_num)
    linear_combination hSum0
  have hM_eq : M = M 0 0 • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hM_diag.1, hM_diag.2, hM11]
  have hNorm : M 0 0 * star (M 0 0) = 1 := by
    have h00 := congrFun (congrFun hML 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hM_diag.2,
      star_zero, zero_mul, add_zero, Matrix.one_apply_eq] at h00
    simpa [mul_comm] using h00
  refine ⟨M 0 0, hNorm, ?_⟩
  calc
    Us = Ur * (Urᴴ * Us) := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hUr, Matrix.one_mul]
    _ = M 0 0 • (Ur * pauliZ) := by
          change Ur * M = _
          conv_lhs => rw [hM_eq]
          rw [Matrix.mul_smul]

private theorem frobenius_pauliZ_sub_two (B0 : QMat) :
    ((pauliZ * B0 * pauliZ - (2 : ℂ) • B0)ᴴ * (pauliZ * B0 * pauliZ - (2 : ℂ) • B0)).trace =
    (B0ᴴ * B0).trace + (8 : ℂ) * (star (B0 0 1) * B0 0 1 + star (B0 1 0) * B0 1 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
    zero_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg]
  simp only [star_sub, star_mul', star_neg, star_ofNat]
  ring_nf
  rw [star_neg]
  ring

/-- **REGIME-1 `edgeCount = 2` WITH AT LEAST ONE CROSS-ORDER EDGE — `hClockB`-FREE BARE-SUBSET
THEOREM (`False` for `λ ≠ 0`!):**
Eliminates BOTH `ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ`
AND the requirement that the second edge be cross-order! -/
theorem eq_tilted_zeroOffPhase_edge2_exists_crossOrder_maps_bare_subsets
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hTwo : h.edgeCount = 2)
    (hExCross : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 ≠ v.1)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hZeroFwd : ZeroOffPhaseA ctx h gA) (hZeroAdj : ZeroOffPhaseA ctx h gAᴴ) :
    ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
      S.card = (compSet h.H h.hermitian c).card ∧
      gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
  have hCount2 : 2 ≤ h.edgeCount := by omega
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  -- Locate the cross-order edge component `e` and the second edge component `f ≠ e`!
  obtain ⟨ux, vx, hHuxvx, hCrossUV⟩ := hExCross
  have hux_ne_vx : ux ≠ vx := fun eq => hHuxvx (eq ▸ h.diagonal_zero ux)
  let ce := compOf h.H h.hermitian ux
  have hce2 : (compSet h.H h.hermitian ce).card = 2 := by
    have huxIn : ux ∈ compSet h.H h.hermitian ce := by simp [ce, compSet]
    have hvxIn : vx ∈ compSet h.H h.hermitian ce := by
      have hEq := (compOf_eq_iff h.H h.hermitian ux vx).mpr (Relation.ReflTransGen.single ⟨hux_ne_vx, hHuxvx⟩)
      simp [compSet, ce, hEq.symm]
    have hSub : ({ux, vx} : Finset (Bus B)) ⊆ compSet h.H h.hermitian ce := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_pair hux_ne_vx] at hLe
    have hSm := h.small ce
    omega
  have hceMem : ce ∈ EdgeComponents h.H h.hermitian := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce2⟩
  have hEcard2 : (EdgeComponents h.H h.hermitian).card = 2 := hTwo
  obtain ⟨c1, c2, hc12, hE2eq⟩ := Finset.card_eq_two.mp hEcard2
  have hceEq : ce = c1 ∨ ce = c2 := by
    have hMem := hceMem; rw [hE2eq, Finset.mem_insert, Finset.mem_singleton] at hMem; exact hMem
  let cf : GraphComp h.H h.hermitian := if ce = c1 then c2 else c1
  have hcef : ce ≠ cf := by
    rcases hceEq with h1 | h2
    · simp only [cf, h1, ↓reduceIte]; exact hc12
    · have hne1 : ce ≠ c1 := h2 ▸ hc12.symm
      simp only [cf, hne1, ↓reduceIte]; exact hne1
  have hcfMem : cf ∈ EdgeComponents h.H h.hermitian := by
    rw [hE2eq]; rcases hceEq with h1 | h2
    · simp [cf, h1]
    · have hne1 : ce ≠ c1 := h2 ▸ hc12.symm; simp [cf, hne1]
  have hcf2 : (compSet h.H h.hermitian cf).card = 2 := (Finset.mem_filter.mp hcfMem).2
  have hEef : EdgeComponents h.H h.hermitian = {ce, cf} := by
    rw [hE2eq]; rcases hceEq with h1 | h2
    · simp [cf, h1]
    · have hne1 : ce ≠ c1 := h2 ▸ hc12.symm
      simp [cf, h2, hc12.symm, Finset.pair_comm]
  obtain ⟨src, hSrcComp⟩ := phasePair_of_card_two h.H h.hermitian ce hce2
  obtain ⟨oth, hOthComp⟩ := phasePair_of_card_two h.H h.hermitian cf hcf2
  have hCrossSrc : (PhasePair.u src).1 ≠ (PhasePair.v src).1 := by
    have huxIn : ux ∈ compSet h.H h.hermitian (PhasePair.comp src) := by simp [hSrcComp, ce, compSet]
    have hvxIn : vx ∈ compSet h.H h.hermitian (PhasePair.comp src) := by
      have hEq := (compOf_eq_iff h.H h.hermitian ux vx).mpr (Relation.ReflTransGen.single ⟨hux_ne_vx, hHuxvx⟩)
      simp [hSrcComp, compSet, ce, hEq.symm]
    rw [PhasePair.vertices src, Finset.mem_insert, Finset.mem_singleton] at huxIn hvxIn
    rcases huxIn with h1 | h1 <;> rcases hvxIn with h2 | h2
    · exact (hux_ne_vx (h1.trans h2.symm)).elim
    · rwa [← h1, ← h2]
    · exact Ne.symm (by rwa [← h1, ← h2])
    · exact (hux_ne_vx (h1.trans h2.symm)).elim
  -- Step 1: Prove `gA * siteSupport (compSet src) * gAᴴ = siteSupport S_src` with `S_src.card = 2`!
  have hBareSrc : ∃ S : Finset (Bus B), S.card = 2 ∧
      gA * siteSupport (compSet h.H h.hermitian ce) * gAᴴ = siteSupport S := by
    -- Extract `Q, P, R` with `gA * onSite (pairProj src) * gAᴴ = onSite Q`,
    -- `gAᴴ * onSite (pairProj src) * gA = onSite P`, `gA * onSite (pairProj oth) * gAᴴ = onSite R`!
    have hBareProj (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hZ : ZeroOffPhaseA ctx h g)
        (hZadj : ZeroOffPhaseA ctx h gᴴ) (p : PhasePair h.H h.hermitian) :
        ∃ Q : CMatrix (Bus B) (Bus B),
          Q.IsHermitian ∧ Q * Q = Q ∧ g * onSite (pairProj p) * gᴴ = onSite Q ∧
          ∃ (d : Bus B → ℝ) (t : ℝ), Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H := by
      have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
      have hgH : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
      -- `gᴴ * (O ⊗ 1) * g` commutes with `onSite (pairProj p)` by `ZeroOffPhaseA`!
      have hCommP (O : QMat) :
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite (pairProj p) =
          onSite (pairProj p) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        have hPentry (x y : Qubit × Bus B) :
            onSite (pairProj p) x y =
            if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2 ∈ compSet h.H h.hermitian (PhasePair.comp p) then (1 : ℂ) else 0 := by
          rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
          simp only [onSite, pairProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply]
          by_cases ha : ax = ay <;> by_cases hm : mx = my <;>
            by_cases hc : mx ∈ compSet h.H h.hermitian (PhasePair.comp p) <;> simp [ha, hm, hc]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hL :
            (∑ a : Qubit, ∑ m : Bus B,
              (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a, m) *
                onSite (pairProj p) (a, m) (a2, m2)) =
            if m2 ∈ compSet h.H h.hermitian (PhasePair.comp p) then
              (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2)
            else 0 := by
          rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single m2]
            · rw [hPentry]; simp
            · intro m _ hm; rw [hPentry]; simp [hm]
            · intro hm; exact (hm (Finset.mem_univ m2)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hPentry]; simp [ha]
          · intro ha; exact (ha (Finset.mem_univ a2)).elim
        rw [hL]
        conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hR :
            (∑ a : Qubit, ∑ m : Bus B,
              onSite (pairProj p) (a1, m1) (a, m) *
                (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, m) (a2, m2)) =
            if m1 ∈ compSet h.H h.hermitian (PhasePair.comp p) then
              (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2)
            else 0 := by
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single m1]
            · rw [hPentry]; simp
            · intro m _ hm; rw [hPentry]; simp [Ne.symm hm]
            · intro hm; exact (hm (Finset.mem_univ m1)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hPentry]; simp [Ne.symm ha]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        rw [hR]
        by_cases h1 : m1 ∈ compSet h.H h.hermitian (PhasePair.comp p) <;>
          by_cases h2 : m2 ∈ compSet h.H h.hermitian (PhasePair.comp p)
        · simp [h1, h2]
        · have hne : m1 ≠ m2 := fun eq => h2 (eq ▸ h1)
          have hOff : h.H m1 m2 = 0 := by
            by_contra hneH
            have hEq := (compOf_eq_iff h.H h.hermitian m1 m2).mpr (Relation.ReflTransGen.single ⟨hne, hneH⟩)
            exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm.trans (Finset.mem_filter.mp h1).2⟩)
          have h0 := congrFun (congrFun (hZ O m1 m2 hne hOff) a1) a2
          simp only [] at h0; simp [h1, h2, h0]
        · have hne : m1 ≠ m2 := fun eq => h1 (eq.symm ▸ h2)
          have hOff : h.H m1 m2 = 0 := by
            by_contra hneH
            have hEq := (compOf_eq_iff h.H h.hermitian m1 m2).mpr (Relation.ReflTransGen.single ⟨hne, hneH⟩)
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.trans (Finset.mem_filter.mp h2).2⟩)
          have h0 := congrFun (congrFun (hZ O m1 m2 hne hOff) a1) a2
          simp only [] at h0; simp [h1, h2, h0]
        · simp [h1, h2]
      let M : SiteGate B := g * onSite (pairProj p) * gᴴ
      have hCommM (O : QMat) :
          (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
        have hC := congrArg (fun X => g * X * gᴴ) (hCommP O)
        dsimp only at hC
        have hL : g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * onSite (pairProj p)) * gᴴ =
            (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
          simp only [M, Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
        have hR : g * (onSite (pairProj p) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ =
            M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
          simp only [M, Matrix.mul_assoc, hgR, Matrix.mul_one]
        rw [hL, hR] at hC; exact hC
      let Q : CMatrix (Bus B) (Bus B) := fun x y => M (0, x) (0, y)
      have hM_eq : M = onSite Q := siteGate_comm_qubit_eq_onSite M hCommM
      have hPairH : (onSite (pairProj p)).IsHermitian := by
        rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [Matrix.conjTranspose_apply, onSite, pairProj, mediatorSupportProj,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
          by_cases hc : m1 ∈ compSet h.H h.hermitian (PhasePair.comp p) <;> simp_all [eq_comm]
      have hPairI : onSite (pairProj p) * onSite (pairProj p) = onSite (pairProj p) := by
        simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pairProj, mediatorSupportProj,
          Matrix.diagonal_mul_diagonal]
        congr 2; funext x; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp p) <;> simp [hx]
      have hQH : Q.IsHermitian := by
        have hMH : M.IsHermitian := by
          rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hPairH.eq, Matrix.mul_assoc]
        rw [Matrix.IsHermitian]; ext i j
        simpa [Q, Matrix.conjTranspose_apply] using congrFun (congrFun hMH.eq (0, i)) (0, j)
      have hQI : Q * Q = Q := by
        have hMI : M * M = M := by
          calc
            M * M = g * (onSite (pairProj p) * ((gᴴ * g) * onSite (pairProj p))) * gᴴ := by
              simp only [M, Matrix.mul_assoc]
            _ = M := by rw [hgU, Matrix.one_mul, hPairI]
        apply kron_one_left_injective
        simpa only [hM_eq, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hMI
      -- `Q ∈ InStrictB2L h.H` (and since `Q, h.H` are Hermitian, the scalar `t` is real!):
      have hOrthKer (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
          (Q * X).trace = 0 := by
        have hPop := (ctx.hAnn (localLiftA gᴴ) hgH X hX).2
        have hSum0 : (∑ j ∈ compSet h.H h.hermitian (PhasePair.comp p),
            (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = 0 :=
          Finset.sum_eq_zero fun j _ => hPop j
        have hSumEq :
            (∑ j ∈ compSet h.H h.hermitian (PhasePair.comp p),
              (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = (Q * X).trace := by
          have hEach (j : Bus B) :
              (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace =
              ∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j) := by
            rw [compressedEffect_trace_eq_diag_sum]
          simp_rw [hEach]
          have hTrPull :
              (∑ j ∈ compSet h.H h.hermitian (PhasePair.comp p), ∑ q : Path,
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)) =
              (((1 : Matter) ⊗ₖ pairProj p) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace := by
            conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type]
            have hFilt :
                (∑ j : Bus B, ∑ q : Path,
                  (((1 : Matter) ⊗ₖ pairProj p) *
                    (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (q, j) (q, j)) =
                ∑ j : Bus B, if j ∈ compSet h.H h.hermitian (PhasePair.comp p) then
                  ∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)
                else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hIn (q : Path) :
                  (((1 : Matter) ⊗ₖ pairProj p) *
                    (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (q, j) (q, j) =
                  if j ∈ compSet h.H h.hermitian (PhasePair.comp p) then
                    (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)
                  else 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single j]
                  · by_cases hj : j ∈ compSet h.H h.hermitian (PhasePair.comp p) <;>
                      simp [Matrix.kroneckerMap_apply, pairProj, mediatorSupportProj, hj]
                  · intro k _ hkj; simp [Matrix.kroneckerMap_apply, pairProj, mediatorSupportProj, Ne.symm hkj]
                  · intro h; exact (h (Finset.mem_univ j)).elim
                · intro r _ hrq
                  refine Finset.sum_eq_zero fun k _ => by
                    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)]
                · intro h; exact (h (Finset.mem_univ q)).elim
              simp_rw [hIn]
              by_cases hj : j ∈ compSet h.H h.hermitian (PhasePair.comp p) <;> simp [hj]
            have hSwap :
                (∑ q : Path, ∑ j : Bus B,
                  (((1 : Matter) ⊗ₖ pairProj p) *
                    (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (q, j) (q, j)) =
                ∑ j ∈ compSet h.H h.hermitian (PhasePair.comp p), ∑ q : Path,
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j) := by
              rw [Finset.sum_comm, hFilt, Finset.sum_ite_mem, Finset.univ_inter]
            simpa only [Matrix.diag_apply] using hSwap.symm
          rw [hTrPull]
          have hLiftPair : localLiftA (onSite (pairProj p)) = (1 : Matter) ⊗ₖ pairProj p := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hLiftQ : localLiftA (onSite Q) = (1 : Matter) ⊗ₖ Q := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hCycQ :
              (((1 : Matter) ⊗ₖ pairProj p) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace =
              (localLiftA (g * onSite (pairProj p) * gᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            rw [← hLiftPair]
            conv_rhs => rw [← HeadlineShadowGQFTExclusion.localLiftA_mul,
              ← HeadlineShadowGQFTExclusion.localLiftA_mul]
            calc
              (localLiftA (onSite (pairProj p)) *
                  (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace
                  = ((localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) *
                      localLiftA (onSite (pairProj p))).trace := Matrix.trace_mul_comm _ _
              _ = ((localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) *
                    ((localLiftA gᴴ)ᴴ * localLiftA (onSite (pairProj p)))).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (((localLiftA gᴴ)ᴴ * localLiftA (onSite (pairProj p))) *
                    (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X))).trace := Matrix.trace_mul_comm _ _
              _ = ((localLiftA gᴴ)ᴴ * localLiftA (onSite (pairProj p)) *
                    localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)).trace := by simp only [Matrix.mul_assoc]
              _ = (localLiftA g * localLiftA (onSite (pairProj p)) *
                    localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)).trace := by
                    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose]
          rw [hCycQ, show g * onSite (pairProj p) * gᴴ = onSite Q from hM_eq, hLiftQ,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
            ctx.ω.trace_one, one_mul]
        rw [hSumEq] at hSum0; exact hSum0
      let tc : ℂ := Q (PhasePair.u src) (PhasePair.v src) / h.H (PhasePair.u src) (PhasePair.v src)
      have hQ_tc : Q = Matrix.diagonal (fun x => Q x x) + tc • h.H := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [h.diagonal_zero i]
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul]
          by_cases hHij : h.H i j = 0
          · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
              apply (h.kernel _).mpr; refine ⟨fun k => ?_, ?_⟩
              · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm); simp [hne]
              · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
            have h0 := hOrthKer _ hKer
            simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h0
            rw [h0, hHij, mul_zero]
          · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T
                (h.H (PhasePair.u src) (PhasePair.v src) • Matrix.single j i (1 : ℂ) -
                 h.H i j • Matrix.single (PhasePair.v src) (PhasePair.u src) (1 : ℂ)) := by
              apply (h.kernel _).mpr; refine ⟨fun k => ?_, ?_⟩
              · have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
                have h2 : ¬ (PhasePair.v src = k ∧ PhasePair.u src = k) :=
                  fun ⟨a, b⟩ => PhasePair.distinct src (b.trans a.symm)
                simp [h1, h2]
              · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
                  Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]; ring
            have h0 := hOrthKer _ hKer
            simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one] at h0
            have hEq : h.H (PhasePair.u src) (PhasePair.v src) * Q i j =
                h.H i j * Q (PhasePair.u src) (PhasePair.v src) := sub_eq_zero.mp h0
            dsimp only [tc]; field_simp [PhasePair.edge src]; linear_combination hEq
      have htc_real : star tc = tc := by
        have hSymQ : Q (PhasePair.v src) (PhasePair.u src) = star (Q (PhasePair.u src) (PhasePair.v src)) := by
          simpa [Matrix.conjTranspose_apply] using
            (congrFun (congrFun hQH.eq (PhasePair.v src)) (PhasePair.u src)).symm
        have hSymH : h.H (PhasePair.v src) (PhasePair.u src) = star (h.H (PhasePair.u src) (PhasePair.v src)) := by
          simpa [Matrix.conjTranspose_apply] using
            (congrFun (congrFun h.hermitian.eq (PhasePair.v src)) (PhasePair.u src)).symm
        have hEntry := congrFun (congrFun hQ_tc (PhasePair.v src)) (PhasePair.u src)
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src).symm,
          zero_add, Matrix.smul_apply, smul_eq_mul, hSymQ, hSymH] at hEntry
        have h1 : star tc * star (h.H (PhasePair.u src) (PhasePair.v src)) =
            tc * star (h.H (PhasePair.u src) (PhasePair.v src)) := by
          dsimp only [tc]
          rw [Complex.star_def, map_div₀, ← Complex.star_def,
            div_mul_cancel₀ _ (star_ne_zero.mpr (PhasePair.edge src))]
          exact hEntry
        exact mul_right_cancel₀ (star_ne_zero.mpr (PhasePair.edge src)) h1
      have htc_eq : (tc.re : ℂ) = tc := by
        have him : tc.im = 0 := by have := congrArg Complex.im htc_real; simp at this; linarith
        exact Complex.ext rfl (by simp [him])
      have hQdiagReal (x : Bus B) : ((Q x x).re : ℂ) = Q x x := by
        have hSym : star (Q x x) = Q x x := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQH.eq x) x
        have him : (Q x x).im = 0 := by have := congrArg Complex.im hSym; simp at this; linarith
        exact Complex.ext rfl (by simp [him])
      refine ⟨Q, hQH, hQI, hM_eq, fun x => (Q x x).re, tc.re, ?_⟩
      rw [htc_eq]
      simpa only [hQdiagReal] using hQ_tc
    obtain ⟨Q, hQH, hQI, hQ, dQ, tQ, hQForm⟩ := hBareProj gA hgA hZeroFwd hZeroAdj src
    obtain ⟨P, hPH, hPI, hP, dP, tP, hPForm⟩ := hBareProj gAᴴ hgAH hZeroAdj
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hZeroFwd) src
    obtain ⟨R, hRH, hRI, hR, dR, tR, hRForm⟩ := hBareProj gA hgA hZeroFwd hZeroAdj oth
    have hP' : gAᴴ * onSite (pairProj src) * gA = onSite P := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hP
    by_cases htQ : tQ = 0
    · -- `tQ = 0`: `Q` is diagonal projection of trace `2` ⇒ `Q = mediatorSupportProj S` with `S.card = 2`!
      rw [htQ, Complex.ofReal_zero, zero_smul, add_zero] at hQForm
      obtain ⟨S, hSQ, _⟩ := diagonal_projector_is_support dQ hQForm hQI
      have hEqQ : gA * siteSupport (compSet h.H h.hermitian ce) * gAᴴ = siteSupport S := by
        have h1 : gA * onSite (pairProj src) * gAᴴ = onSite (mediatorSupportProj S) := hSQ ▸ hQ
        simpa only [siteSupport, onSite, pairProj, hSrcComp] using h1
      have hCard : S.card = 2 := by
        have hTr : (siteSupport S).trace = (siteSupport (compSet h.H h.hermitian ce)).trace := by
          rw [← hEqQ, Matrix.trace_mul_cycle, hgAU, Matrix.one_mul]
        have hSiteTr (T : Finset (Bus B)) : (siteSupport T).trace = (2 : ℂ) * (T.card : ℂ) := by
          simp only [siteSupport, Matrix.trace_kronecker, mediatorSupportProj, Matrix.trace_diagonal,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [show (1 : QMat).trace = 2 by simp [Matrix.trace]]
        rw [hSiteTr, hSiteTr, hce2] at hTr
        have hEqC : (S.card : ℂ) = (2 : ℂ) :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTr)
        exact_mod_cast hEqC
      exact ⟨S, hCard, hEqQ⟩
    · -- `tQ ≠ 0`: derive `False` via our `hClockB`-free `D * gA` + `D * gAᴴ` + Frobenius-norm proof!
      exfalso
      -- Helper: any Hermitian projection `M = diag(d) + t • H` (`t ≠ 0`) with `Tr(M) = 2`
      -- decomposes as `M = pairProj src * M + pairProj oth * M` (`Tr = 1` on `src`, `Tr = 1` on `oth`, `0` elsewhere)!
      have hProjSplit2 (M : CMatrix (Bus B) (Bus B)) (hMH : M.IsHermitian) (hMI : M * M = M)
          (hMTr : M.trace = 2) (dM : Bus B → ℝ) (tM : ℝ) (htM : tM ≠ 0)
          (hMForm : M = Matrix.diagonal (fun x => (dM x : ℂ)) + (tM : ℂ) • h.H) :
          (M = pairProj src * M + pairProj oth * M) ∧
          (pairProj src * M).trace = 1 ∧ (pairProj oth * M).trace = 1 := by
        obtain ⟨u0, hnu0, _, _, _, hMs⟩ :=
          split_projector_pair_ray_r4 src M hMH hMI dM tM htM hMForm
        obtain ⟨v0, hnv0, _, _, _, hMo⟩ :=
          split_projector_pair_ray_r4 oth M hMH hMI dM tM htM hMForm
        have hTrRay (v : Bus B → ℂ) (hnv : (∑ x, star (v x) * v x) = 1) :
            (Matrix.vecMulVec v (star v)).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
          simpa [mul_comm] using hnv
        have hTrS : (pairProj src * M).trace = 1 := by
          change (mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src)) * M).trace = 1
          rw [hMs]; exact hTrRay u0 hnu0
        have hTrO : (pairProj oth * M).trace = 1 := by
          change (mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp oth)) * M).trace = 1
          rw [hMo]; exact hTrRay v0 hnv0
        have hDiagNonneg (x : Bus B) : (M x x).im = 0 ∧ 0 ≤ (M x x).re := by
          have h1 : M x x = ∑ y : Bus B, star (M y x) * M y x := by
            have h0 := congrFun (congrFun hMI x) x
            rw [Matrix.mul_apply] at h0; rw [← h0]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hSym : M x y = star (M y x) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hMH.eq x) y).symm
            rw [hSym]
          rw [h1]
          refine ⟨?_, ?_⟩
          · rw [Complex.im_sum]; refine Finset.sum_eq_zero fun y _ => by
              have : star (M y x) * M y x = ((Complex.normSq (M y x) : ℝ) : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj]
              rw [this, Complex.ofReal_im]
          · rw [Complex.re_sum]; refine Finset.sum_nonneg fun y _ => ?_
            have : star (M y x) * M y x = ((Complex.normSq (M y x) : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
            rw [this, Complex.ofReal_re]; exact Complex.normSq_nonneg _
        have hTrSub (p : PhasePair h.H h.hermitian) :
            (pairProj p * M).trace = ∑ x ∈ compSet h.H h.hermitian (PhasePair.comp p), M x x := by
          simp only [Matrix.trace, Matrix.diag_apply, pairProj, mediatorSupportProj,
            Matrix.diagonal_mul]
          have h1 : (∑ x : Bus B, (if x ∈ compSet h.H h.hermitian (PhasePair.comp p) then (1 : ℂ) else 0) * M x x) =
              ∑ x ∈ compSet h.H h.hermitian (PhasePair.comp p), M x x := by
            rw [← Finset.sum_subset (Finset.subset_univ (compSet h.H h.hermitian (PhasePair.comp p)))]
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hx; simp [hx]
          exact h1
        have hDisjSO : Disjoint (compSet h.H h.hermitian (PhasePair.comp src))
            (compSet h.H h.hermitian (PhasePair.comp oth)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hEq := (Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2
          rw [hSrcComp, hOthComp] at hEq
          exact hcef hEq
        have hSumOut :
            (∑ x ∈ (compSet h.H h.hermitian (PhasePair.comp src) ∪
                    compSet h.H h.hermitian (PhasePair.comp oth))ᶜ, M x x) = 0 := by
          have hSplit : M.trace =
              (∑ x ∈ compSet h.H h.hermitian (PhasePair.comp src) ∪
                    compSet h.H h.hermitian (PhasePair.comp oth), M x x) +
              (∑ x ∈ (compSet h.H h.hermitian (PhasePair.comp src) ∪
                    compSet h.H h.hermitian (PhasePair.comp oth))ᶜ, M x x) := by
            simp only [Matrix.trace, Matrix.diag_apply]
            exact (Finset.sum_add_sum_compl _ _).symm
          rw [Finset.sum_union hDisjSO, ← hTrSub src, ← hTrSub oth, hTrS, hTrO, hMTr] at hSplit
          linear_combination -hSplit
        have hOutZero (x : Bus B) (hxS : x ∉ compSet h.H h.hermitian (PhasePair.comp src))
            (hxO : x ∉ compSet h.H h.hermitian (PhasePair.comp oth)) : M x x = 0 := by
          have hRe0 : (∑ y ∈ (compSet h.H h.hermitian (PhasePair.comp src) ∪
              compSet h.H h.hermitian (PhasePair.comp oth))ᶜ, (M y y).re) = 0 := by
            have := congrArg Complex.re hSumOut; simpa [Complex.re_sum] using this
          have hEachRe : (M x x).re = 0 := by
            have hMemC : x ∈ (compSet h.H h.hermitian (PhasePair.comp src) ∪
                compSet h.H h.hermitian (PhasePair.comp oth))ᶜ := by simp [hxS, hxO]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (hDiagNonneg y).2)).mp hRe0 x hMemC
          exact Complex.ext (by simp [hEachRe]) (by simp [(hDiagNonneg x).1])
        have hMeq : M = pairProj src * M + pairProj oth * M := by
          ext x y
          simp only [Matrix.add_apply, pairProj, mediatorSupportProj, Matrix.diagonal_mul]
          by_cases hxS : x ∈ compSet h.H h.hermitian (PhasePair.comp src)
          · have hxO : x ∉ compSet h.H h.hermitian (PhasePair.comp oth) :=
              Finset.disjoint_left.mp hDisjSO hxS
            simp [hxS, hxO]
          · by_cases hxO : x ∈ compSet h.H h.hermitian (PhasePair.comp oth)
            · simp [hxS, hxO]
            · simp only [hxS, hxO, ↓reduceIte, zero_mul, add_zero]
              by_cases hxy : x = y
              · subst hxy; exact hOutZero x hxS hxO
              · -- `x ∉ src ∪ oth` implies `x` is in a 1-vertex component (since `EdgeComponents = {ce, cf}`!), so `h.H x y = 0`!
                have hHx : h.H x y = 0 := by
                  by_contra hneH
                  have hcx2 : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 2 := by
                    have hxIn : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x) := by simp [compSet]
                    have hyIn : y ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x) := by
                      have hEq := (compOf_eq_iff h.H h.hermitian x y).mpr (Relation.ReflTransGen.single ⟨hxy, hneH⟩)
                      simp [compSet, hEq.symm]
                    have hSub : ({x, y} : Finset (Bus B)) ⊆ compSet h.H h.hermitian (compOf h.H h.hermitian x) := by
                      intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption
                    have hLe := Finset.card_le_card hSub; rw [Finset.card_pair hxy] at hLe
                    have hSm := h.small (compOf h.H h.hermitian x); omega
                  have hMemE : compOf h.H h.hermitian x ∈ EdgeComponents h.H h.hermitian :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx2⟩
                  rw [hEef, Finset.mem_insert, Finset.mem_singleton] at hMemE
                  rcases hMemE with h1 | h2
                  · exact hxS (by simp [compSet, hSrcComp, h1])
                  · exact hxO (by simp [compSet, hOthComp, h2])
                rw [hMForm]; simp [hxy, hHx]
        exact ⟨hMeq, hTrS, hTrO⟩
      have hTrQ : Q.trace = 2 := by
        have hMTr : (onSite Q).trace = 4 := by
          rw [← hQ, Matrix.trace_mul_cycle, hgAU, Matrix.one_mul, onSite, Matrix.trace_kronecker,
            show (1 : QMat).trace = 2 by simp [Matrix.trace]]
          simp only [pairProj, mediatorSupportProj, Matrix.trace_diagonal, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hSrcComp, hce2]
          norm_num
        rw [onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace]] at hMTr
        exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination hMTr)
      have hTrP : P.trace = 2 := by
        have hMTr : (onSite P).trace = 4 := by
          rw [← hP', Matrix.trace_mul_cycle, hgAR, Matrix.one_mul, onSite, Matrix.trace_kronecker,
            show (1 : QMat).trace = 2 by simp [Matrix.trace]]
          simp only [pairProj, mediatorSupportProj, Matrix.trace_diagonal, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hSrcComp, hce2]
          norm_num
        rw [onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace]] at hMTr
        exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination hMTr)
      have hTrR : R.trace = 2 := by
        have hMTr : (onSite R).trace = 4 := by
          rw [← hR, Matrix.trace_mul_cycle, hgAU, Matrix.one_mul, onSite, Matrix.trace_kronecker,
            show (1 : QMat).trace = 2 by simp [Matrix.trace]]
          simp only [pairProj, mediatorSupportProj, Matrix.trace_diagonal, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hOthComp, hcf2]
          norm_num
        rw [onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace]] at hMTr
        exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination hMTr)
      obtain ⟨hQsplit, hTrQS, hTrQO⟩ := hProjSplit2 Q hQH hQI hTrQ dQ tQ htQ hQForm
      -- Prove `tP ≠ 0`!
      have htP : tP ≠ 0 := by
        intro hP0
        rw [hP0, Complex.ofReal_zero, zero_smul, add_zero] at hPForm
        obtain ⟨SP, hSP, _⟩ := diagonal_projector_is_support dP hPForm hPI
        have hOnMul (X Y : CMatrix (Bus B) (Bus B)) : onSite (X * Y) = onSite X * onSite Y := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hTrPS : (pairProj src * P).trace = 1 := by
          have h1 : (onSite (pairProj src * P)).trace = (onSite (pairProj src * Q)).trace := by
            rw [hOnMul, hOnMul, ← hP', ← hQ]
            calc
              (onSite (pairProj src) * (gAᴴ * onSite (pairProj src) * gA)).trace
                  = ((gAᴴ * onSite (pairProj src) * gA) * onSite (pairProj src)).trace := Matrix.trace_mul_comm _ _
              _ = ((gAᴴ * onSite (pairProj src)) * (gA * onSite (pairProj src))).trace := by simp only [Matrix.mul_assoc]
              _ = ((gA * onSite (pairProj src)) * (gAᴴ * onSite (pairProj src))).trace := Matrix.trace_mul_comm _ _
              _ = (gA * onSite (pairProj src) * gAᴴ * onSite (pairProj src)).trace := by simp only [Matrix.mul_assoc]
              _ = (onSite (pairProj src) * (gA * onSite (pairProj src) * gAᴴ)).trace :=
                    Matrix.trace_mul_comm _ _
          simp only [onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace],
            hTrQS] at h1
          exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using h1)
        have hInterCard : (compSet h.H h.hermitian (PhasePair.comp src) ∩ SP).card = 1 := by
          have hProd : pairProj src * P = mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src) ∩ SP) := by
            change mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src)) * P = _
            rw [hSP, mediatorSupportProj, mediatorSupportProj, mediatorSupportProj, Matrix.diagonal_mul_diagonal]
            congr 1; funext x; by_cases h1 : x ∈ compSet h.H h.hermitian (PhasePair.comp src) <;>
              by_cases h2 : x ∈ SP <;> simp [h1, h2]
          rw [hProd, mediatorSupportProj, Matrix.trace_diagonal, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at hTrPS
          exact_mod_cast hTrPS
        obtain ⟨x0, hx0Eq⟩ := Finset.card_eq_one.mp hInterCard
        have hGateX0 : gA * siteSupport ({x0} : Finset (Bus B)) * gAᴴ = onSite (pairProj src * Q) := by
          have hS : siteSupport ({x0} : Finset (Bus B)) = onSite (pairProj src * P) := by
            rw [← hx0Eq, hSP]
            change onSite (mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src) ∩ SP)) =
              onSite (mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src)) * mediatorSupportProj SP)
            congr 1
            rw [mediatorSupportProj, mediatorSupportProj, mediatorSupportProj, Matrix.diagonal_mul_diagonal]
            congr 1; funext x; by_cases h1 : x ∈ compSet h.H h.hermitian (PhasePair.comp src) <;>
              by_cases h2 : x ∈ SP <;> simp [h1, h2]
          rw [hS]
          calc
            gA * onSite (pairProj src * P) * gAᴴ
                = (gA * onSite (pairProj src) * gAᴴ) * (gA * onSite P * gAᴴ) := by
                  rw [hOnMul]; simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
            _ = onSite Q * onSite (pairProj src) := by
                  rw [hQ, ← hP']; simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
            _ = onSite (pairProj src * Q) := by
                  rw [← hOnMul]; congr 1
                  dsimp only [pairProj]
                  rw [← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) Q dQ tQ hQForm]
        -- Pop readout of `gAᴴ` at `x0` on `X_d ∈ ker` gives `h.H oth.u oth.v * tQ * h.H src.u src.v = 0`!
        let Xd : CMatrix (Bus B) (Bus B) :=
          h.H (PhasePair.u oth) (PhasePair.v oth) • Matrix.single (PhasePair.v src) (PhasePair.u src) (1 : ℂ) -
          h.H (PhasePair.u src) (PhasePair.v src) • Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)
        have hXdKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
          apply (h.kernel _).mpr; refine ⟨fun m => ?_, ?_⟩
          · have h1 : ¬ (PhasePair.v src = m ∧ PhasePair.u src = m) :=
              fun ⟨a, b⟩ => PhasePair.distinct src (b.trans a.symm)
            have h2 : ¬ (PhasePair.v oth = m ∧ PhasePair.u oth = m) :=
              fun ⟨a, b⟩ => PhasePair.distinct oth (b.trans a.symm)
            simp [Xd, h1, h2]
          · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]; ring
        have hAnn0 := (ctx.hAnn (localLiftA gAᴴ) hgAH Xd hXdKer).2 x0
        have hEffX0 : compressedEffect ctx.ω.matrix (localLiftA gAᴴ) x0 = pairProj src * Q := by
          ext a b
          have hLiftSingle : (localLiftA gAᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single x0 x0 (1 : ℂ)) *
              localLiftA gAᴴ = (1 : Matter) ⊗ₖ (pairProj src * Q) := by
            have h1 : (1 : Matter) ⊗ₖ Matrix.single x0 x0 (1 : ℂ) = localLiftA (siteSupport ({x0} : Finset (Bus B))) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [siteSupport, mediatorSupportProj, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply,
                Finset.mem_singleton, Prod.mk.injEq]
              by_cases hm1 : m1 = x0
              · by_cases hm2 : m2 = x0
                · rw [hm1, hm2]; by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
                · rw [hm1]; simp [Ne.symm hm2]
              · by_cases hm2 : m2 = x0
                · rw [hm2]; simp [hm1, Ne.symm hm1]
                · by_cases hm12 : m1 = m2
                  · rw [hm12]; simp [hm2, Ne.symm hm2]
                  · simp [hm12, Ne.symm hm1]
            have h2 : localLiftA (onSite (pairProj src * Q)) = (1 : Matter) ⊗ₖ (pairProj src * Q) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            have hA : (localLiftA gAᴴ)ᴴ = localLiftA gA := by
              rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose]
            rw [h1, hA, HeadlineShadowGQFTExclusion.localLiftA_mul,
              HeadlineShadowGQFTExclusion.localLiftA_mul, hGateX0, h2]
          simp only [compressedEffect, hLiftSingle, Matrix.kroneckerMap_apply, Matrix.one_apply]
          have hSum : (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * ((if q = p then (1 : ℂ) else 0) *
              (pairProj src * Q) a b)) = ctx.ω.matrix.trace * (pairProj src * Q) a b := by
            simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro h; exact (h (Finset.mem_univ p)).elim
          rw [hSum, ctx.ω.trace_one, one_mul]
        rw [hEffX0] at hAnn0
        simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one] at hAnn0
        have huSrc : PhasePair.u src ∈ compSet h.H h.hermitian (PhasePair.comp src) := by
          rw [PhasePair.vertices src]; simp
        have huOthNot : PhasePair.u oth ∉ compSet h.H h.hermitian (PhasePair.comp src) := by
          intro hm
          have huO : PhasePair.u oth ∈ compSet h.H h.hermitian (PhasePair.comp oth) := by
            rw [PhasePair.vertices oth]; simp
          have hEqComp : PhasePair.comp src = PhasePair.comp oth :=
            (Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp huO).2
          rw [hSrcComp, hOthComp] at hEqComp
          exact hcef hEqComp
        have h1 : (pairProj src * Q) (PhasePair.u src) (PhasePair.v src) =
            (tQ : ℂ) * h.H (PhasePair.u src) (PhasePair.v src) := by
          simp [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huSrc, hQForm, PhasePair.distinct src]
        have h2 : (pairProj src * Q) (PhasePair.u oth) (PhasePair.v oth) = 0 := by
          simp [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huOthNot]
        rw [h1, h2, mul_zero, sub_zero] at hAnn0
        exact mul_ne_zero (PhasePair.edge oth)
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src)) hAnn0
      obtain ⟨hPsplit, hTrPS, hTrPO⟩ := hProjSplit2 P hPH hPI hTrP dP tP htP hPForm
      -- Prove `tR ≠ 0`!
      have htR : tR ≠ 0 := by
        intro hR0
        rw [hR0, Complex.ofReal_zero, zero_smul, add_zero] at hRForm
        obtain ⟨SR, hSR, _⟩ := diagonal_projector_is_support dR hRForm hRI
        have hOnMul (X Y : CMatrix (Bus B) (Bus B)) : onSite (X * Y) = onSite X * onSite Y := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hRQ0 : R * Q = 0 := by
          apply kron_one_left_injective
          have hDisjSO : onSite (pairProj oth) * onSite (pairProj src) = 0 :=
            pairProj_mul_of_distinct oth src (by rw [hOthComp, hSrcComp]; exact hcef.symm)
          have h1 : onSite R * onSite Q = 0 := by
            rw [← hR, ← hQ]
            calc
              (gA * onSite (pairProj oth) * gAᴴ) * (gA * onSite (pairProj src) * gAᴴ)
                  = gA * (onSite (pairProj oth) * ((gAᴴ * gA) * onSite (pairProj src))) * gAᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hgAU, Matrix.one_mul, hDisjSO, Matrix.mul_zero, Matrix.zero_mul]
          simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_zero] using h1
        have hTrRS : (pairProj src * R).trace = 1 := by
          have h1 : (onSite (pairProj src * R)).trace = (onSite (pairProj oth * P)).trace := by
            rw [hOnMul, hOnMul, ← hR, ← hP']
            calc
              (onSite (pairProj src) * (gA * onSite (pairProj oth) * gAᴴ)).trace
                  = ((gA * onSite (pairProj oth) * gAᴴ) * onSite (pairProj src)).trace := Matrix.trace_mul_comm _ _
              _ = ((gA * onSite (pairProj oth)) * (gAᴴ * onSite (pairProj src))).trace := by simp only [Matrix.mul_assoc]
              _ = ((gAᴴ * onSite (pairProj src)) * (gA * onSite (pairProj oth))).trace := Matrix.trace_mul_comm _ _
              _ = ((gAᴴ * onSite (pairProj src) * gA) * onSite (pairProj oth)).trace := by simp only [Matrix.mul_assoc]
              _ = (onSite (pairProj oth) * (gAᴴ * onSite (pairProj src) * gA)).trace :=
                    Matrix.trace_mul_comm _ _
          simp only [onSite, Matrix.trace_kronecker, show (1 : QMat).trace = 2 by simp [Matrix.trace],
            hTrPO] at h1
          exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using h1)
        -- Since `Tr(pairProj src * R) = 1`, some `x ∈ compSet src` has `x ∈ SR`, so `R x x = 1`, hence `Q x y = 0` for all `y`,
        -- contradicting `Q src.u src.v = tQ * H src.u src.v ≠ 0`!
        have hExistsX : ∃ x ∈ compSet h.H h.hermitian (PhasePair.comp src), x ∈ SR := by
          by_contra hc; push_neg at hc
          have hProd0 : pairProj src * R = 0 := by
            ext a b
            simp only [pairProj, hSR, mediatorSupportProj, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_apply, Matrix.zero_apply]
            by_cases hab : a = b
            · subst hab
              by_cases ha : a ∈ compSet h.H h.hermitian (PhasePair.comp src)
              · simp [ha, hc a ha]
              · simp [ha]
            · simp [hab]
          rw [hProd0, Matrix.trace_zero] at hTrRS; exact zero_ne_one hTrRS
        obtain ⟨x, hxSrc, hxSR⟩ := hExistsX
        have hxEither : x = PhasePair.u src ∨ x = PhasePair.v src := by
          simpa [PhasePair.vertices src] using hxSrc
        rcases hxEither with rfl | rfl
        · have h0 := congrFun (congrFun hRQ0 (PhasePair.u src)) (PhasePair.v src)
          simp only [hSR, mediatorSupportProj, Matrix.diagonal_mul, hxSR, ↓reduceIte, one_mul,
            hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src),
            zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src) h0
        · have h0 := congrFun (congrFun hRQ0 (PhasePair.v src)) (PhasePair.u src)
          simp only [hSR, mediatorSupportProj, Matrix.diagonal_mul, hxSR, ↓reduceIte, one_mul,
            hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src).symm,
            zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
          have hHvu : h.H (PhasePair.v src) (PhasePair.u src) ≠ 0 := by
            have hSym : h.H (PhasePair.v src) (PhasePair.u src) = star (h.H (PhasePair.u src) (PhasePair.v src)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (PhasePair.v src)) (PhasePair.u src)).symm
            rw [hSym]; exact star_ne_zero.mpr (PhasePair.edge src)
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) hHvu h0
      obtain ⟨hRsplit, hTrRS, hTrRO⟩ := hProjSplit2 R hRH hRI hTrR dR tR htR hRForm
      -- Step 1b: Extract the 4 orthonormal ray decompositions and the 4 transport unitaries `U0_r, U1_r, U0_s, U1_s`!
      have h1SubP_H : (1 - P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
      have h1SubP_I : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPI]; abel
      have h1SubP_Form : 1 - P = Matrix.diagonal (fun x => ((1 - dP x : ℝ) : ℂ)) + ((-tP : ℝ) : ℂ) • h.H := by
        ext x y; rw [Matrix.sub_apply, hPForm]
        by_cases hxy : x = y
        · subst hxy; simp [h.diagonal_zero x]
        · simp [hxy]
      obtain ⟨v0_r, hnv0r, hv0rNe, _, hv0rS, hPs0⟩ :=
        split_projector_pair_ray_r4 src P hPH hPI dP tP htP hPForm
      obtain ⟨v1_r, hnv1r, hv1rNe, _, hv1rS, hPs1⟩ :=
        split_projector_pair_ray_r4 src (1 - P) h1SubP_H h1SubP_I (fun x => 1 - dP x) (-tP) (neg_ne_zero.mpr htP) h1SubP_Form
      obtain ⟨v0_s, hnv0s, hv0sNe, _, hv0sS, hPo0⟩ :=
        split_projector_pair_ray_r4 oth P hPH hPI dP tP htP hPForm
      obtain ⟨v1_s, hnv1s, hv1sNe, _, hv1sS, hPo1⟩ :=
        split_projector_pair_ray_r4 oth (1 - P) h1SubP_H h1SubP_I (fun x => 1 - dP x) (-tP) (neg_ne_zero.mpr htP) h1SubP_Form
      obtain ⟨w0_r, hnw0r, hw0rNe, _, hw0rS, hQs0⟩ :=
        split_projector_pair_ray_r4 src Q hQH hQI dQ tQ htQ hQForm
      obtain ⟨w1_r, hnw1r, hw1rNe, _, hw1rS, hQo0⟩ :=
        split_projector_pair_ray_r4 oth Q hQH hQI dQ tQ htQ hQForm
      obtain ⟨w0_s, hnw0s, hw0sNe, _, hw0sS, hRs0⟩ :=
        split_projector_pair_ray_r4 src R hRH hRI dR tR htR hRForm
      obtain ⟨w1_s, hnw1s, hw1sNe, _, hw1sS, hRo0⟩ :=
        split_projector_pair_ray_r4 oth R hRH hRI dR tR htR hRForm
      change pairProj src * P = rayOuter v0_r v0_r at hPs0
      change pairProj src * (1 - P) = rayOuter v1_r v1_r at hPs1
      change pairProj oth * P = rayOuter v0_s v0_s at hPo0
      change pairProj oth * (1 - P) = rayOuter v1_s v1_s at hPo1
      change pairProj src * Q = rayOuter w0_r w0_r at hQs0
      change pairProj oth * Q = rayOuter w1_r w1_r at hQo0
      change pairProj src * R = rayOuter w0_s w0_s at hRs0
      change pairProj oth * R = rayOuter w1_s w1_s at hRo0
      have horthVr : (∑ k : Bus B, star (v0_r k) * v1_r k) = 0 := by
        have hProd0 : rayOuter v0_r v0_r * rayOuter v1_r v1_r = 0 := by
          rw [← hPs0, ← hPs1]
          calc
            pairProj src * P * (pairProj src * (1 - P))
                = pairProj src * (P * pairProj src) * (1 - P) := by simp only [Matrix.mul_assoc]
            _ = pairProj src * (pairProj src * P) * (1 - P) := by
                  dsimp only [pairProj]
                  rw [← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) P dP tP hPForm]
            _ = (pairProj src * pairProj src) * (P * (1 - P)) := by simp only [Matrix.mul_assoc]
            _ = 0 := by
                  have hP0 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPI, sub_self]
                  rw [hP0, Matrix.mul_zero]
        have hEntry := congrFun (congrFun hProd0 (PhasePair.u src)) (PhasePair.u src)
        simp only [Matrix.mul_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hEntry
        have hPull :
            (∑ k : Bus B, v0_r (PhasePair.u src) * star (v0_r k) * (v1_r k * star (v1_r (PhasePair.u src)))) =
            v0_r (PhasePair.u src) * star (v1_r (PhasePair.u src)) * (∑ k : Bus B, star (v0_r k) * v1_r k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hPull] at hEntry
        exact (mul_eq_zero.mp hEntry).resolve_left (mul_ne_zero hv0rNe (star_ne_zero.mpr hv1rNe))
      -- Helper: `gA` transports each of the 4 rays cleanly!
      have h1SubP : gA * onSite (1 - P) * gAᴴ = onSite (1 - pairProj src) := by
        have hPback : gA * onSite P * gAᴴ = onSite (pairProj src) := by
          rw [← hP']; simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
          rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
        have hSub (X : CMatrix (Bus B) (Bus B)) : onSite (1 - X) = 1 - onSite X := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [onSite, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp [ha, hm]
        rw [hSub, hSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgAR, hPback]
      have hOnMul (X Y : CMatrix (Bus B) (Bus B)) : onSite (X * Y) = onSite X * onSite Y := by
        simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hPairSubMul (M : CMatrix (Bus B) (Bus B)) (dM : Bus B → ℝ) (tM : ℝ)
          (hMForm : M = Matrix.diagonal (fun x => (dM x : ℂ)) + (tM : ℂ) • h.H)
          (hMsplit : M = pairProj src * M + pairProj oth * M) :
          M * (1 - pairProj src) = pairProj oth * M := by
        change M * (1 - mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src))) =
          mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp oth)) * M
        change M = mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src)) * M +
          mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp oth)) * M at hMsplit
        rw [Matrix.mul_sub, Matrix.mul_one,
          ← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) M dM tM hMForm]
        conv_lhs => arg 1; rw [hMsplit]
        exact add_sub_cancel_left (mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src)) * M) _
      have hConj_r0 : gA * onSite (rayOuter v0_r v0_r) * gAᴴ = onSite (rayOuter w0_r w0_r) := by
        rw [← hPs0, ← hQs0]
        calc
          gA * onSite (pairProj src * P) * gAᴴ
              = (gA * onSite (pairProj src) * gAᴴ) * (gA * onSite P * gAᴴ) := by
                rw [hOnMul]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = onSite Q * onSite (pairProj src) := by
                rw [hQ, ← hP']; simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
          _ = onSite (pairProj src * Q) := by
                rw [← hOnMul]; congr 1
                dsimp only [pairProj]
                rw [← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) Q dQ tQ hQForm]
      have hConj_r1 : gA * onSite (rayOuter v1_r v1_r) * gAᴴ = onSite (rayOuter w1_r w1_r) := by
        rw [← hPs1, ← hQo0]
        calc
          gA * onSite (pairProj src * (1 - P)) * gAᴴ
              = (gA * onSite (pairProj src) * gAᴴ) * (gA * onSite (1 - P) * gAᴴ) := by
                rw [hOnMul]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = onSite (Q * (1 - pairProj src)) := by
                rw [hQ, h1SubP, hOnMul]
          _ = onSite (pairProj oth * Q) := by rw [hPairSubMul Q dQ tQ hQForm hQsplit]
      have hConj_s0 : gA * onSite (rayOuter v0_s v0_s) * gAᴴ = onSite (rayOuter w0_s w0_s) := by
        rw [← hPo0, ← hRs0]
        calc
          gA * onSite (pairProj oth * P) * gAᴴ
              = (gA * onSite (pairProj oth) * gAᴴ) * (gA * onSite P * gAᴴ) := by
                rw [hOnMul]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = onSite R * onSite (pairProj src) := by
                rw [hR, ← hP']; simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
          _ = onSite (pairProj src * R) := by
                rw [← hOnMul]; congr 1
                dsimp only [pairProj]
                rw [← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) R dR tR hRForm]
      have hConj_s1 : gA * onSite (rayOuter v1_s v1_s) * gAᴴ = onSite (rayOuter w1_s w1_s) := by
        rw [← hPo1, ← hRo0]
        calc
          gA * onSite (pairProj oth * (1 - P)) * gAᴴ
              = (gA * onSite (pairProj oth) * gAᴴ) * (gA * onSite (1 - P) * gAᴴ) := by
                rw [hOnMul]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = onSite (R * (1 - pairProj src)) := by
                rw [hR, h1SubP, hOnMul]
          _ = onSite (pairProj oth * R) := by rw [hPairSubMul R dR tR hRForm hRsplit]
      obtain ⟨U0_r, hU0r, hG_r0⟩ := two_ray_transport_factor_r4 gA hgAU v0_r w0_r hnv0r hnw0r hConj_r0
      obtain ⟨U1_r, hU1r, hG_r1⟩ := two_ray_transport_factor_r4 gA hgAU v1_r w1_r hnv1r hnw1r hConj_r1
      obtain ⟨U0_s, hU0s, hG_s0⟩ := two_ray_transport_factor_r4 gA hgAU v0_s w0_s hnv0s hnw0s hConj_s0
      obtain ⟨U1_s, hU1s, hG_s1⟩ := two_ray_transport_factor_r4 gA hgAU v1_s w1_s hnv1s hnw1s hConj_s1
      -- Step 1c: Orthogonality `w0_s ⊥ w0_r`!
      have hOrthWsWr : (∑ k : Bus B, star (w0_s k) * w0_r k) = 0 := by
        have hRQ0 : R * Q = 0 := by
          apply kron_one_left_injective
          have hDisjSO : onSite (pairProj oth) * onSite (pairProj src) = 0 :=
            pairProj_mul_of_distinct oth src (by rw [hOthComp, hSrcComp]; exact hcef.symm)
          have h1 : onSite R * onSite Q = 0 := by
            rw [← hR, ← hQ]
            calc
              (gA * onSite (pairProj oth) * gAᴴ) * (gA * onSite (pairProj src) * gAᴴ)
                  = gA * (onSite (pairProj oth) * ((gAᴴ * gA) * onSite (pairProj src))) * gAᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hgAU, Matrix.one_mul, hDisjSO, Matrix.mul_zero, Matrix.zero_mul]
          simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_zero] using h1
        have hProd0 : rayOuter w0_s w0_s * rayOuter w0_r w0_r = 0 := by
          rw [← hRs0, ← hQs0]
          calc
            pairProj src * R * (pairProj src * Q)
                = pairProj src * (R * pairProj src) * Q := by simp only [Matrix.mul_assoc]
            _ = pairProj src * (pairProj src * R) * Q := by
                  dsimp only [pairProj]
                  rw [← component_scalar_commutes_r4 h.H h.hermitian (PhasePair.comp src) R dR tR hRForm]
            _ = (pairProj src * pairProj src) * (R * Q) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hRQ0, Matrix.mul_zero]
        have hEntry := congrFun (congrFun hProd0 (PhasePair.u src)) (PhasePair.u src)
        simp only [Matrix.mul_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at hEntry
        have hPull :
            (∑ k : Bus B, w0_s (PhasePair.u src) * star (w0_s k) * (w0_r k * star (w0_r (PhasePair.u src)))) =
            w0_s (PhasePair.u src) * star (w0_r (PhasePair.u src)) * (∑ k : Bus B, star (w0_s k) * w0_r k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hPull] at hEntry
        exact (mul_eq_zero.mp hEntry).resolve_left (mul_ne_zero hw0sNe (star_ne_zero.mpr hw0rNe))
      -- Step 1d: Apply `eq_tilted_crossOrder_pair_forces_Z_ratio` to `gA` on `(v0_s, v0_r)` ⇒ `U0_s = μ₀ • (U0_r * pauliZ)`!
      have hKer_vs_vr := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel
        (PhasePair.comp oth) (PhasePair.comp src) (by rw [hOthComp, hSrcComp]; exact hcef.symm)
        v0_s v0_r hv0sS hv0rS
      obtain ⟨μ₀, hμ₀Norm, hU0s_eq⟩ := eq_tilted_crossOrder_pair_forces_Z_ratio ctx h src hCrossSrc
        gA hgA v0_s v0_r w0_s w0_r U0_s U0_r hKer_vs_vr hw0sS hw0rS hnv0s hnv0r hOrthWsWr
        hw0sNe hw0rNe hU0s hU0r hG_s0 hG_r0
      -- Step 1e: Apply `eq_tilted_crossOrder_pair_forces_Z_ratio` to `gAᴴ` on `(w1_r, w0_r)` ⇒ `U1_r = ν • (pauliZ * U0_r)`!
      have hAdjGate (v w : Bus B → ℂ) (U : QMat)
          (hG : gA * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v)
          (hC : gA * onSite (rayOuter v v) * gAᴴ = onSite (rayOuter w w)) :
          gAᴴ * onSite (rayOuter w w) = Uᴴ ⊗ₖ rayOuter v w := by
        have h1 : gAᴴ * onSite (rayOuter w w) = onSite (rayOuter v v) * gAᴴ := by
          rw [← hC]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
        have h2 : (gA * onSite (rayOuter v v))ᴴ = onSite (rayOuter v v) * gAᴴ := by
          have hRayH : (onSite (rayOuter v v))ᴴ = onSite (rayOuter v v) := by
            ext ⟨a1, m1⟩ ⟨a2, m2⟩
            simp only [Matrix.conjTranspose_apply, onSite, rayOuter, Matrix.vecMulVec_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.star_apply, star_mul', star_star]
            by_cases ha : a1 = a2 <;> simp [ha, eq_comm, mul_comm]
          rw [Matrix.conjTranspose_mul, hRayH]
        have h3 : (U ⊗ₖ rayOuter w v)ᴴ = Uᴴ ⊗ₖ rayOuter v w := by
          rw [Matrix.conjTranspose_kronecker]
          congr 1; ext i j
          simp only [Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
            star_mul', star_star, mul_comm]
        rw [h1, ← h2, hG, h3]
      have hG_r0_adj := hAdjGate v0_r w0_r U0_r hG_r0 hConj_r0
      have hG_r1_adj := hAdjGate v1_r w1_r U1_r hG_r1 hConj_r1
      have hKer_w1_w0 := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel
        (PhasePair.comp oth) (PhasePair.comp src) (by rw [hOthComp, hSrcComp]; exact hcef.symm)
        w1_r w0_r hw1rS hw0rS
      have hOrthV10 : (∑ k : Bus B, star (v1_r k) * v0_r k) = 0 := by
        have hS := congrArg star horthVr
        simpa [star_sum, star_mul', mul_comm] using hS
      have hU1rR : (U1_rᴴ)ᴴ * U1_rᴴ = 1 := by simpa using mul_eq_one_comm.mp hU1r
      have hU0rR : (U0_rᴴ)ᴴ * U0_rᴴ = 1 := by simpa using mul_eq_one_comm.mp hU0r
      obtain ⟨ν₀, hν₀Norm, hU1rH_eq⟩ := eq_tilted_crossOrder_pair_forces_Z_ratio ctx h src hCrossSrc
        gAᴴ hgAH w1_r w0_r v1_r v0_r U1_rᴴ U0_rᴴ hKer_w1_w0 hv1rS hv0rS hnw1r hnw0r hOrthV10
        hv1rNe hv0rNe hU1rR hU0rR hG_r1_adj hG_r0_adj
      have hU1r_eq : U1_r = (star ν₀) • (pauliZ * U0_r) := by
        have hH := congrArg Matrix.conjTranspose hU1rH_eq
        simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, pauliZ_herm5] using hH
      -- Step 1f: Compute `partialTraceRight (localLiftA gA * (ω ⊗ X_d) * (localLiftA gA)ᴴ) = 0`!
      let Xd : CMatrix (Bus B) (Bus B) :=
        h.H (PhasePair.u oth) (PhasePair.v oth) • Matrix.single (PhasePair.v src) (PhasePair.u src) (1 : ℂ) -
        h.H (PhasePair.u src) (PhasePair.v src) • Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)
      have hXdKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
        apply (h.kernel _).mpr; refine ⟨fun m => ?_, ?_⟩
        · have h1 : ¬ (PhasePair.v src = m ∧ PhasePair.u src = m) :=
            fun ⟨a, b⟩ => PhasePair.distinct src (b.trans a.symm)
          have h2 : ¬ (PhasePair.v oth = m ∧ PhasePair.u oth = m) :=
            fun ⟨a, b⟩ => PhasePair.distinct oth (b.trans a.symm)
          simp [Xd, h1, h2]
        · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]; ring
      have hAnnXd : partialTraceRight (localLiftA gA * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA gA)ᴴ) = 0 :=
        (ctx.hAnn (localLiftA gA) hgA Xd hXdKer).1
      -- Helper: compute `partialTraceRight (localLiftA gA * (ω ⊗ Matrix.single p.v p.u 1) * (localLiftA gA)ᴴ)`!
      have hPtrEdge (p : PhasePair h.H h.hermitian)
          (v0 v1 w0 w1 : Bus B → ℂ) (U0 U1 : QMat)
          (hPs0' : pairProj p * P = rayOuter v0 v0)
          (hPs1' : pairProj p * (1 - P) = rayOuter v1 v1)
          (hw0S : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp src) → w0 k = 0)
          (hw1S : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp oth) → w1 k = 0)
          (hnv0 : (∑ k, star (v0 k) * v0 k) = 1) (hnv1 : (∑ k, star (v1 k) * v1 k) = 1)
          (hnw0 : (∑ k, star (w0 k) * w0 k) = 1) (hnw1 : (∑ k, star (w1 k) * w1 k) = 1)
          (hG0 : gA * onSite (rayOuter v0 v0) = U0 ⊗ₖ rayOuter w0 v0)
          (hG1 : gA * onSite (rayOuter v1 v1) = U1 ⊗ₖ rayOuter w1 v1) :
          partialTraceRight (localLiftA gA *
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ)) * (localLiftA gA)ᴴ) =
          ((tP : ℂ) * h.H (PhasePair.u p) (PhasePair.v p)) •
            ((U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U0 ⊗ₖ (1 : QMat))ᴴ -
             (U1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U1 ⊗ₖ (1 : QMat))ᴴ) := by
        -- Use `pairProj p = rayOuter v0 v0 + rayOuter v1 v1`!
        have hIdP : pairProj p = rayOuter v0 v0 + rayOuter v1 v1 := by
          rw [← hPs0', ← hPs1', ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
        have hSingleWrap :
            Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ) =
            pairProj p * Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ) * (pairProj p)ᴴ := by
          have hvP : PhasePair.v p ∈ compSet h.H h.hermitian (PhasePair.comp p) := by
            rw [PhasePair.vertices p]; simp
          have huP : PhasePair.u p ∈ compSet h.H h.hermitian (PhasePair.comp p) := by
            rw [PhasePair.vertices p]; simp
          ext x y
          have hPHerm : (pairProj p)ᴴ = pairProj p := by
            ext i j; simp only [pairProj, mediatorSupportProj, Matrix.conjTranspose_apply,
              Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij; by_cases hi : i ∈ compSet h.H h.hermitian (PhasePair.comp p) <;> simp [hi]
            · simp [hij, Ne.symm hij]
          rw [hPHerm]
          simp only [pairProj, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.single_apply]
          by_cases hxy : PhasePair.v p = x ∧ PhasePair.u p = y
          · rcases hxy with ⟨rfl, rfl⟩; simp [hvP, huP]
          · simp [hxy]
        have hFac (v w : Bus B → ℂ) (U : QMat)
            (hG : gA * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
            localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter v v) = (U ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w v := by
          have hL1 : localLiftA (onSite (rayOuter v v)) = (1 : Matter) ⊗ₖ rayOuter v v := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hL2 : localLiftA (U ⊗ₖ rayOuter w v) = (U ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter w v := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hb : b1 = b2 <;> simp [hb]
          rw [← hL1, ← hL2, HeadlineShadowGQFTExclusion.localLiftA_mul, hG]
        have hBlock (va vb wa wb : Bus B → ℂ) (Ua Ub : QMat)
            (hva : (∑ k, star (va k) * va k) = 1) (hvb : (∑ k, star (vb k) * vb k) = 1)
            (hGa : gA * onSite (rayOuter va va) = Ua ⊗ₖ rayOuter wa va)
            (hGb : gA * onSite (rayOuter vb vb) = Ub ⊗ₖ rayOuter wb vb) :
            localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter va va) *
              (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ)) *
              (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter vb vb))ᴴ =
            ((star (va (PhasePair.v p)) * vb (PhasePair.u p)) •
              ((Ua ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (Ub ⊗ₖ (1 : QMat))ᴴ)) ⊗ₖ rayOuter wa wb := by
          rw [hFac va wa Ua hGa, hFac vb wb Ub hGb]
          have hRayM : rayOuter wa va * Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ) *
              (rayOuter wb vb)ᴴ = (star (va (PhasePair.v p)) * vb (PhasePair.u p)) • rayOuter wa wb := by
            ext x y
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
              Pi.star_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
            rw [Finset.sum_eq_single (PhasePair.u p)]
            · rw [Finset.sum_eq_single (PhasePair.v p)]
              · simp; ring
              · intro k _ hk; simp [Ne.symm hk]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro k _ hk
              rw [Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hk]), zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRayM,
            Matrix.kronecker_smul, Matrix.smul_kronecker]
        have hPtrKron (M : Matter) (wa wb : Bus B → ℂ) :
            partialTraceRight (M ⊗ₖ rayOuter wa wb) = (∑ k : Bus B, wa k * star (wb k)) • M := by
          ext a b
          simp only [partialTraceRight, Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply,
            Pi.star_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hW0W1_zero : (∑ k : Bus B, w0 k * star (w1 k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp src)
          · have hkNot : k ∉ compSet h.H h.hermitian (PhasePair.comp oth) := by
              intro h2
              have hEq := (Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp h2).2
              rw [hSrcComp, hOthComp] at hEq
              exact hcef hEq
            rw [hw1S k hkNot, star_zero, mul_zero]
          · rw [hw0S k hk, zero_mul]
        have hW1W0_zero : (∑ k : Bus B, w1 k * star (w0 k)) = 0 := by
          have hS := congrArg star hW0W1_zero
          simpa [star_sum, star_mul', mul_comm] using hS
        have hW0W0_one : (∑ k : Bus B, w0 k * star (w0 k)) = 1 := by
          simpa [mul_comm] using hnw0
        have hW1W1_one : (∑ k : Bus B, w1 k * star (w1 k)) = 1 := by
          simpa [mul_comm] using hnw1
        have hExp :
            localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ)) *
              (localLiftA gA)ᴴ =
            ((star (v0 (PhasePair.v p)) * v0 (PhasePair.u p)) •
              ((U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U0 ⊗ₖ (1 : QMat))ᴴ)) ⊗ₖ rayOuter w0 w0 +
            ((star (v0 (PhasePair.v p)) * v1 (PhasePair.u p)) •
              ((U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U1 ⊗ₖ (1 : QMat))ᴴ)) ⊗ₖ rayOuter w0 w1 +
            ((star (v1 (PhasePair.v p)) * v0 (PhasePair.u p)) •
              ((U1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U0 ⊗ₖ (1 : QMat))ᴴ)) ⊗ₖ rayOuter w1 w0 +
            ((star (v1 (PhasePair.v p)) * v1 (PhasePair.u p)) •
              ((U1 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U1 ⊗ₖ (1 : QMat))ᴴ)) ⊗ₖ rayOuter w1 w1 := by
          have hStep :
              localLiftA gA * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ)) *
                (localLiftA gA)ᴴ =
              (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter v0 v0) +
               localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter v1 v1)) *
              (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v p) (PhasePair.u p) (1 : ℂ)) *
              (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter v0 v0) +
               localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter v1 v1))ᴴ := by
            rw [← Matrix.mul_add, ← Matrix.kronecker_add, ← hIdP]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : Matter) ⊗ₖ pairProj p), ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, ← hSingleWrap]
          rw [hStep, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.add_mul,
            hBlock v0 v0 w0 w0 U0 U0 hnv0 hnv0 hG0 hG0,
            hBlock v0 v1 w0 w1 U0 U1 hnv0 hnv1 hG0 hG1,
            hBlock v1 v0 w1 w0 U1 U0 hnv1 hnv0 hG1 hG0,
            hBlock v1 v1 w1 w1 U1 U1 hnv1 hnv1 hG1 hG1]
          abel
        have hPtrAdd (A1 A2 : Gate (Bus B)) :
            partialTraceRight (A1 + A2) = partialTraceRight A1 + partialTraceRight A2 := by
          ext a b; simp [partialTraceRight, Finset.sum_add_distrib]
        rw [hExp, hPtrAdd, hPtrAdd, hPtrAdd, hPtrKron, hPtrKron, hPtrKron, hPtrKron,
          hW0W0_one, hW0W1_zero, hW1W0_zero, hW1W1_one, one_smul, one_smul, zero_smul, zero_smul,
          add_zero, add_zero]
        have huP : PhasePair.u p ∈ compSet h.H h.hermitian (PhasePair.comp p) := by
          rw [PhasePair.vertices p]; simp
        have hC0 : star (v0 (PhasePair.v p)) * v0 (PhasePair.u p) =
            (tP : ℂ) * h.H (PhasePair.u p) (PhasePair.v p) := by
          have h0 := congrFun (congrFun hPs0' (PhasePair.u p)) (PhasePair.v p)
          simp only [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huP, ↓reduceIte, one_mul,
            hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct p), zero_add,
            Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply] at h0
          rw [mul_comm]; exact h0.symm
        have hC1 : star (v1 (PhasePair.v p)) * v1 (PhasePair.u p) =
            -((tP : ℂ) * h.H (PhasePair.u p) (PhasePair.v p)) := by
          have h0 := congrFun (congrFun hPs1' (PhasePair.u p)) (PhasePair.v p)
          simp only [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huP, ↓reduceIte, one_mul,
            Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct p), zero_sub, hPForm,
            Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct p), zero_add,
            Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply] at h0
          rw [mul_comm]; exact h0.symm
        rw [hC0, hC1, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      -- Plug `hPtrEdge` for `src` and `oth` into `hAnnXd`:
      have hKrXd : ctx.ω.matrix ⊗ₖ Xd =
          h.H (PhasePair.u oth) (PhasePair.v oth) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v src) (PhasePair.u src) (1 : ℂ)) -
          h.H (PhasePair.u src) (PhasePair.v src) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Xd, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hPtrSub (A1 A2 : Gate (Bus B)) :
          partialTraceRight (A1 - A2) = partialTraceRight A1 - partialTraceRight A2 := by
        ext a b; simp [partialTraceRight, Finset.sum_sub_distrib]
      have hPtrSmul (c0 : ℂ) (A1 : Gate (Bus B)) :
          partialTraceRight (c0 • A1) = c0 • partialTraceRight A1 := by
        ext a b; simp [partialTraceRight, Finset.mul_sum]
      rw [hKrXd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hPtrSub, hPtrSmul, hPtrSmul,
        hPtrEdge src v0_r v1_r w0_r w1_r U0_r U1_r hPs0 hPs1 hw0rS hw1rS hnv0r hnv1r hnw0r hnw1r hG_r0 hG_r1,
        hPtrEdge oth v0_s v1_s w0_s w1_s U0_s U1_s hPo0 hPo1 hw0sS hw1sS hnv0s hnv1s hnw0s hnw1s hG_s0 hG_s1,
        smul_smul, smul_smul] at hAnnXd
      have hScalarEq :
          h.H (PhasePair.u oth) (PhasePair.v oth) * ((tP : ℂ) * h.H (PhasePair.u src) (PhasePair.v src)) =
          h.H (PhasePair.u src) (PhasePair.v src) * ((tP : ℂ) * h.H (PhasePair.u oth) (PhasePair.v oth)) := by ring
      rw [← hScalarEq, ← smul_sub] at hAnnXd
      have hScNe : h.H (PhasePair.u oth) (PhasePair.v oth) *
          ((tP : ℂ) * h.H (PhasePair.u src) (PhasePair.v src)) ≠ 0 :=
        mul_ne_zero (PhasePair.edge oth) (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge src))
      have hDiffMat :
          ((U0_r ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U0_r ⊗ₖ (1 : QMat))ᴴ -
           (U1_r ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U1_r ⊗ₖ (1 : QMat))ᴴ) =
          ((U0_s ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U0_s ⊗ₖ (1 : QMat))ᴴ -
           (U1_s ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U1_s ⊗ₖ (1 : QMat))ᴴ) := by
        apply sub_eq_zero.mp; ext a b
        have h0 := congrFun (congrFun hAnnXd a) b
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left hScNe
      -- Step 1g: For `A ∈ {pauliX5, pauliY5}`, take `sliceA_r3` and derive `U0_r * A * U0_rᴴ` is diagonal!
      have hDiagOfPauli (A : QMat) (hAmem : ∃ OB : QMat, sliceA_r3 ctx.ω.matrix OB = A)
          (hAunit : Aᴴ * A = 1) (hAZ : pauliZ * A * pauliZ = -A) :
          (U0_r * A * U0_rᴴ) 0 1 = 0 ∧ (U0_r * A * U0_rᴴ) 1 0 = 0 := by
        obtain ⟨OB, hOB⟩ := hAmem
        have hSliceU (U : QMat) :
            sliceA_r3 ((U ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U ⊗ₖ (1 : QMat))ᴴ) OB =
            U * A * Uᴴ := by
          rw [← hOB]; ext a1 a2
          simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
            ↓reduceIte, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, star_zero]
          ring
        have hSliceSub (M1 M2 : Matter) :
            sliceA_r3 (M1 - M2) OB = sliceA_r3 M1 OB - sliceA_r3 M2 OB := by
          ext a1 a2; simp [sliceA_r3, Fin.sum_univ_two]; ring
        have hEqA : U0_r * A * U0_rᴴ - U1_r * A * U1_rᴴ = U0_s * A * U0_sᴴ - U1_s * A * U1_sᴴ := by
          have h0 := congrArg (fun M => sliceA_r3 M OB) hDiffMat
          simpa only [hSliceSub, hSliceU] using h0
        let B0 : QMat := U0_r * A * U0_rᴴ
        have hU0s_A : U0_s * A * U0_sᴴ = -B0 := by
          rw [hU0s_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, mul_comm (star μ₀), hμ₀Norm, one_smul]
          simp only [B0, Matrix.conjTranspose_mul, pauliZ_herm5, Matrix.mul_assoc]
          calc
            U0_r * (pauliZ * (A * (pauliZ * U0_rᴴ)))
                = U0_r * ((pauliZ * A * pauliZ) * U0_rᴴ) := by simp only [Matrix.mul_assoc]
            _ = -(U0_r * (A * U0_rᴴ)) := by rw [hAZ, Matrix.neg_mul, Matrix.mul_neg]
        have hU1r_A : U1_r * A * U1_rᴴ = pauliZ * B0 * pauliZ := by
          rw [hU1r_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, star_star, hν₀Norm, one_smul]
          simp only [B0, Matrix.conjTranspose_mul, pauliZ_herm5, Matrix.mul_assoc]
        have hU1s_eq : U1_s * A * U1_sᴴ = pauliZ * B0 * pauliZ - (2 : ℂ) • B0 := by
          rw [hU0s_A, hU1r_A] at hEqA
          ext i j
          have h0 := congrFun (congrFun hEqA i) j
          simp only [B0, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
          linear_combination h0
        -- Frobenius norm squared `Tr(Mᴴ * M)`: LHS = 2, RHS = 2 + 8 * (‖B0 0 1‖² + ‖B0 1 0‖²)!
        have hTrLHS : ((U1_s * A * U1_sᴴ)ᴴ * (U1_s * A * U1_sᴴ)).trace = 2 := by
          have h1 : (U1_s * A * U1_sᴴ)ᴴ * (U1_s * A * U1_sᴴ) = 1 := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U1_sᴴ U1_s, hU1s, Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A,
              hAunit, Matrix.one_mul, mul_eq_one_comm.mp hU1s]
          rw [h1]; simp [Matrix.trace]
        have hTrB0 : (B0ᴴ * B0).trace = 2 := by
          have h1 : B0ᴴ * B0 = 1 := by
            simp only [B0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U0_rᴴ U0_r, hU0r, Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A,
              hAunit, Matrix.one_mul, mul_eq_one_comm.mp hU0r]
          rw [h1]; simp [Matrix.trace]
        have hTrRHS := frobenius_pauliZ_sub_two B0
        rw [hU1s_eq, hTrRHS, hTrB0] at hTrLHS
        have hSum0 : star (B0 0 1) * B0 0 1 + star (B0 1 0) * B0 1 0 = 0 := by
          have h8 : (8 : ℂ) * (star (B0 0 1) * B0 0 1 + star (B0 1 0) * B0 1 0) = 0 := by
            linear_combination hTrLHS
          exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
        have hNormSq0 : Complex.normSq (B0 0 1) + Complex.normSq (B0 1 0) = 0 := by
          have hRe := congrArg Complex.re hSum0
          have h1 (z : ℂ) : (star z * z).re = Complex.normSq z := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          simpa [h1] using hRe
        have h01 : Complex.normSq (B0 0 1) = 0 := by
          linarith [Complex.normSq_nonneg (B0 0 1), Complex.normSq_nonneg (B0 1 0)]
        have h10 : Complex.normSq (B0 1 0) = 0 := by
          linarith [Complex.normSq_nonneg (B0 0 1), Complex.normSq_nonneg (B0 1 0)]
        exact ⟨Complex.normSq_eq_zero.mp h01, Complex.normSq_eq_zero.mp h10⟩
      have hDiagX := hDiagOfPauli pauliX5 (pauliX_mem_sliceSubspaceA ctx h)
        (by rw [pauliX_herm5, pauliX_sq5]) pauliZ_mul_X_mul_Z
      have hDiagY := hDiagOfPauli pauliY5 (pauliY_mem_sliceSubspaceA ctx h)
        (by rw [pauliY_herm5, pauliY_sq5]) pauliZ_mul_Y_mul_Z
      -- Two diagonal `2 × 2` matrices commute, contradicting `pauliX5 * pauliY5 ≠ pauliY5 * pauliX5`!
      have hCommXY : (U0_r * pauliX5 * U0_rᴴ) * (U0_r * pauliY5 * U0_rᴴ) =
          (U0_r * pauliY5 * U0_rᴴ) * (U0_r * pauliX5 * U0_rᴴ) := by
        let DX : QMat := U0_r * pauliX5 * U0_rᴴ
        let DY : QMat := U0_r * pauliY5 * U0_rᴴ
        have hDX : DX 0 1 = 0 ∧ DX 1 0 = 0 := hDiagX
        have hDY : DY 0 1 = 0 ∧ DY 1 0 = 0 := hDiagY
        change DX * DY = DY * DX
        ext i j; rcases qubit_eq_zero_or_one i with rfl | rfl <;> rcases qubit_eq_zero_or_one j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hDX.1, hDX.2, hDY.1, hDY.2, mul_comm]
      have hXY : pauliX5 * pauliY5 = pauliY5 * pauliX5 := by
        have hC := congrArg (fun M => U0_rᴴ * M * U0_r) hCommXY
        dsimp only at hC
        have hSimp (A1 A2 : QMat) :
            U0_rᴴ * ((U0_r * A1 * U0_rᴴ) * (U0_r * A2 * U0_rᴴ)) * U0_r = A1 * A2 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U0_rᴴ U0_r, hU0r, Matrix.one_mul,
            ← Matrix.mul_assoc U0_rᴴ U0_r, hU0r, Matrix.one_mul, Matrix.mul_one]
        rw [hSimp, hSimp] at hC; exact hC
      exact pauliX_mul_Y_ne_Y_mul_X hXY
  -- Step 2: Assemble ALL components (`c = ce`, singletons via `eq_tilted_zeroOffPhase_ge2_singletons_monomial`,
  -- and the complementary second edge `c = cf` by subtracting `ce` and all singletons from `1`!)
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
  · have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
    obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd c hc1
    exact ⟨{z}, by rw [hc1, Finset.card_singleton], hz⟩
  · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
    have hcMem : c ∈ EdgeComponents h.H h.hermitian := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
    rw [hEef, Finset.mem_insert, Finset.mem_singleton] at hcMem
    rcases hcMem with rfl | rfl
    · obtain ⟨S, hS2, hSmap⟩ := hBareSrc
      exact ⟨S, by rw [hS2, hc2], hSmap⟩
    · -- `c = cf`: `siteSupport (compSet cf) = 1 - siteSupport (compSet ce) - ∑_{singleton w} siteSupport {w}`!
      obtain ⟨Se, hSe2, hSemap⟩ := hBareSrc
      -- Define the Finset `U_sing` of all singleton vertices and their `gA`-images `Im_sing`:
      let Sings : Finset (Bus B) := Finset.univ.filter fun x =>
        (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
      have hSingImg (x : Bus B) (hx : x ∈ Sings) :
          ∃ z : Bus B, gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ = siteSupport ({z} : Finset (Bus B)) := by
        have hx1 : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1 :=
          (Finset.mem_filter.mp hx).2
        have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
          have hxIn : x ∈ ({y} : Finset (Bus B)) := hy ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
          rw [Finset.mem_singleton] at hxIn; rw [hy, hxIn]
        obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd
          (compOf h.H h.hermitian x) hx1
        exact ⟨z, by rwa [hxSet] at hz⟩
      choose fSing hfSing using fun x : Sings => hSingImg x.1 x.2
      let ImSing : Finset (Bus B) := Sings.attach.image fSing
      let Sf : Finset (Bus B) := (Se ∪ ImSing)ᶜ
      have hSingSum :
          siteSupport (compSet h.H h.hermitian cf) + siteSupport (compSet h.H h.hermitian ce) +
          ∑ x ∈ Sings.attach, siteSupport ({x.1} : Finset (Bus B)) = (1 : SiteGate B) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [Matrix.add_apply, Matrix.sum_apply, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton,
          Prod.mk.injEq]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
        · subst ha; subst hm
          have hSumM :
              (∑ x ∈ Sings.attach, (if m1 = x.1 then (1 : ℂ) else 0)) =
              if m1 ∈ Sings then 1 else 0 := by
            by_cases hIn : m1 ∈ Sings
            · rw [Finset.sum_eq_single ⟨m1, hIn⟩]
              · simp [hIn]
              · intro x _ hx; have hne : m1 ≠ x.1 := fun eq => hx (Subtype.ext eq.symm); simp [hne]
              · intro h; exact (h (Finset.mem_attach _ _)).elim
            · rw [if_neg hIn]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne : m1 ≠ x.1 := fun eq => hIn (eq ▸ x.2); simp [hne]
          simp only [↓reduceIte, one_mul, hSumM]
          have hPart : (m1 ∈ compSet h.H h.hermitian cf ∧ m1 ∉ compSet h.H h.hermitian ce ∧ m1 ∉ Sings) ∨
              (m1 ∉ compSet h.H h.hermitian cf ∧ m1 ∈ compSet h.H h.hermitian ce ∧ m1 ∉ Sings) ∨
              (m1 ∉ compSet h.H h.hermitian cf ∧ m1 ∉ compSet h.H h.hermitian ce ∧ m1 ∈ Sings) := by
            have hCardPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card :=
              Finset.card_pos.mpr ⟨m1, by simp [compSet]⟩
            have hCardLe := h.small (compOf h.H h.hermitian m1)
            by_cases h1 : (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card = 1
            · right; right
              refine ⟨fun hIn => ?_, fun hIn => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
              · have hEq := (Finset.mem_filter.mp hIn).2; rw [hEq, hcf2] at h1; omega
              · have hEq := (Finset.mem_filter.mp hIn).2; rw [hEq, hce2] at h1; omega
            · have h2 : (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card = 2 := by omega
              have hMemE : compOf h.H h.hermitian m1 ∈ EdgeComponents h.H h.hermitian :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
              rw [hEef, Finset.mem_insert, Finset.mem_singleton] at hMemE
              rcases hMemE with hEq | hEq
              · right; left
                refine ⟨fun hIn => hcef (hEq.symm.trans (Finset.mem_filter.mp hIn).2),
                  by simp [compSet, hEq], fun hIn => h1 (Finset.mem_filter.mp hIn).2⟩
              · left
                refine ⟨by simp [compSet, hEq],
                  fun hIn => hcef ((Finset.mem_filter.mp hIn).2.symm.trans hEq),
                  fun hIn => h1 (Finset.mem_filter.mp hIn).2⟩
          rcases hPart with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
        · simp [ha, hm]
        · simp [ha, hm]
        · simp [ha, hm]
      have hfSing_inj : Function.Injective fSing := by
        intro x1 x2 hEq
        have hSite : gA * siteSupport ({x1.1} : Finset (Bus B)) * gAᴴ =
            gA * siteSupport ({x2.1} : Finset (Bus B)) * gAᴴ := by
          rw [hfSing x1, hfSing x2, hEq]
        have hSet := support_injective gA hgAU hSite
        exact Subtype.ext (Finset.singleton_injective hSet)
      have hDisjSeIm : Disjoint Se ImSing := by
        rw [Finset.disjoint_left]; intro z hzSe hzIm
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzIm
        have hProd0 : siteSupport Se * siteSupport ({fSing x} : Finset (Bus B)) = 0 := by
          rw [← hSemap, ← hfSing x]
          have hDisj : compSet h.H h.hermitian ce ∩ ({x.1} : Finset (Bus B)) = ∅ := by
            ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro hy rfl
            have h1 := (Finset.mem_filter.mp x.2).2
            have hEq := (Finset.mem_filter.mp hy).2
            rw [hEq, hce2] at h1; omega
          calc
            (gA * siteSupport (compSet h.H h.hermitian ce) * gAᴴ) *
                (gA * siteSupport ({x.1} : Finset (Bus B)) * gAᴴ)
                = gA * (siteSupport (compSet h.H h.hermitian ce) * ((gAᴴ * gA) *
                    siteSupport ({x.1} : Finset (Bus B)))) * gAᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by
                  rw [hgAU, Matrix.one_mul]
                  have h0 : siteSupport (compSet h.H h.hermitian ce) * siteSupport ({x.1} : Finset (Bus B)) = 0 := by
                    ext ⟨a1, m1⟩ ⟨a2, m2⟩
                    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                      mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply,
                      Matrix.diagonal_apply, Matrix.zero_apply]
                    by_cases h1 : m1 ∈ compSet h.H h.hermitian ce <;> by_cases h2 : m1 ∈ ({x.1} : Finset (Bus B))
                    · exfalso; have hm : m1 ∈ compSet h.H h.hermitian ce ∩ {x.1} := Finset.mem_inter.mpr ⟨h1, h2⟩
                      rw [hDisj] at hm; exact Finset.notMem_empty _ hm
                    · simp [h1, h2]
                    · simp [h1, h2]
                    · simp [h1, h2]
                  rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        have h0 := congrFun (congrFun hProd0 (0, fSing x)) (0, fSing x)
        simp [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj, hzSe] at h0
      have hImSum : (∑ x ∈ Sings.attach, siteSupport ({fSing x} : Finset (Bus B))) = siteSupport ImSing := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
        · subst ha; subst hm; simp only [↓reduceIte, one_mul]
          by_cases hIn : m1 ∈ ImSing
          · obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp hIn
            rw [if_pos hIn, Finset.sum_eq_single x0]
            · simp [hx0]
            · intro x _ hx; have hne : m1 ≠ fSing x := fun eq => hx (hfSing_inj (hx0.trans eq).symm); simp [hne]
            · intro h; exact (h (Finset.mem_attach _ _)).elim
          · rw [if_neg hIn]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hne : m1 ≠ fSing x := fun eq => hIn (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, eq.symm⟩)
            simp [hne]
        · simp [ha, hm]
        · simp [ha, hm]
        · simp [ha, hm]
      have hConjSum := congrArg (fun M => gA * M * gAᴴ) hSingSum
      dsimp only at hConjSum
      rw [Matrix.mul_one, hgAR, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        hSemap, Finset.mul_sum, Finset.sum_mul] at hConjSum
      have hEach : (∑ x ∈ Sings.attach, gA * siteSupport ({x.1} : Finset (Bus B)) * gAᴴ) = siteSupport ImSing := by
        rw [← hImSum]; refine Finset.sum_congr rfl fun x _ => hfSing x
      rw [hEach] at hConjSum
      have hMapF : gA * siteSupport (compSet h.H h.hermitian cf) * gAᴴ = siteSupport Sf := by
        have hSub : siteSupport Sf + siteSupport Se + siteSupport ImSing = (1 : SiteGate B) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [Matrix.add_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq, Sf, Finset.mem_compl,
            Finset.mem_union]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm
            by_cases h1 : m1 ∈ Se <;> by_cases h2 : m1 ∈ ImSing
            · exact (Finset.disjoint_left.mp hDisjSeIm h1 h2).elim
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          · simp [ha, hm]
          · simp [ha, hm]
          · simp [ha, hm]
        ext x y
        have h1 := congrFun (congrFun hConjSum x) y
        have h2 := congrFun (congrFun hSub x) y
        simp only [Matrix.add_apply] at h1 h2
        linear_combination h1 - h2
      have hCardSf : Sf.card = (compSet h.H h.hermitian cf).card := by
        have hTr : (siteSupport Sf).trace = (siteSupport (compSet h.H h.hermitian cf)).trace := by
          rw [← hMapF, Matrix.trace_mul_cycle, hgAU, Matrix.one_mul]
        have hSiteTr (T : Finset (Bus B)) : (siteSupport T).trace = (2 : ℂ) * (T.card : ℂ) := by
          simp only [siteSupport, Matrix.trace_kronecker, mediatorSupportProj, Matrix.trace_diagonal,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [show (1 : QMat).trace = 2 by simp [Matrix.trace]]
        rw [hSiteTr, hSiteTr] at hTr
        have hEqC : (Sf.card : ℂ) = ((compSet h.H h.hermitian cf).card : ℂ) :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) hTr
        exact_mod_cast hEqC
      exact ⟨Sf, hCardSf, hMapF⟩

/-- **REGIME-1 `edgeCount = 2` WITH AT LEAST ONE CROSS-ORDER EDGE — `hClockB`-FREE CLOSURE (`False`!):**
Eliminates BOTH `ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ`
AND `hCross`-on-both-edges! -/
theorem false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hExCross : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 ≠ v.1)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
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
  have hBareAll (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
      ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian c).card ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
    have hgAH : localLiftA gAᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
    exact eq_tilted_zeroOffPhase_edge2_exists_crossOrder_maps_bare_subsets ctx h hTwo hExCross
      gA hgA (hRegime1 gA hgA) (hRegime1 gAᴴ hgAH)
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

/-- **100% UNCONDITIONAL REGIME-1 `edgeCount = 2` WITH AT LEAST ONE CROSS-ORDER EDGE CLOSURE
(`False`, ZERO SIDE PREMISES!):**
Eliminates `ZeroOffPhaseA`, `hClockB` (`reducedB_r4`), `hCross`-on-both-edges, AND `hBranch`! -/
theorem false_of_eq_tilted_regime1_edge2_exists_crossOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hExCross : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 ≠ v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) :
    False := by
  have hReg1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  have hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    intro i j _ w hw
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · rw [hi, hj] at hw; exact hR00 w hw
    · rw [hi, hj] at hw; exact hR01 w hw
    · rw [hi, hj] at hw
      have hH := congrArg Matrix.conjTranspose hw
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm5] at hH
      rw [← Matrix.mul_assoc] at hH
      exact hR01 (star w) hH
    · rw [hi, hj] at hw; exact hR11 w hw
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWordMem hWordT
      A f hWeighted hTwo hExCross hReg1 (Or.inr (Or.inl hNonZ))
  · push_neg at hNonZ
    have hBareAll (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
        ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
          S.card = (compSet h.H h.hermitian c).card ∧
          gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
      have hgAH : localLiftA gAᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
      exact eq_tilted_zeroOffPhase_edge2_exists_crossOrder_maps_bare_subsets ctx h hTwo hExCross
        gA hgA (hReg1 gA hgA) (hReg1 gAᴴ hgAH)
    have hAllMonoA : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA :=
      all_Z_block_bare_subset_edge_forces_monomial_of_clock_not_Z ctx h (by omega)
        hBareAll (fun gA hgA O u v huv => hNonZ gA O u v hgA huv) hEdgeClock
    exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWordMem hWordT
      A f hWeighted hTwo hExCross hReg1 (Or.inr (Or.inr hAllMonoA))

end Edge2HClockBFreeAndMixedOrder

/-! ## Section 4: Unified Round-5 Consumer (`quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`) -/

section UnifiedRound5Consumer

/-- **Unified Round-5 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` from Module #168 by adding:
1. **Unconditional Regime-1 `edgeCount ≥ 3` closure** (`¬ P00 ∧ ¬ P11 ∧ ¬ P01` — ZERO `ZeroOffPhaseA`,
   ZERO `activeBob`, ZERO non-`Z` Alice, ZERO inactive-Alice side premises!),
2. **Unconditional Regime-1 `edgeCount = 2` with ≥1 cross-order edge closure** (ZERO `ZeroOffPhaseA`,
   ZERO `hClockB`/`reducedB_r4`, ZERO `hCross`-on-both-edges, ZERO `hBranch`!),
3. **General `ZeroOffPhaseA` `edgeCount ≥ 3` with edge clock guard** (ZERO `hBranch`!) and
   **general `ZeroOffPhaseA` `edgeCount = 2` with ≥1 cross-order edge** (ZERO `hClockB`, ZERO `hCross`-on-both!),
4. **Regime-2 (`P00 ∨ P11`) same-order-edges `orderProj 0` bare-subset closure** (allowing arbitrary
   `Z_g ≠ 0` on same-order non-edges!),
composed cleanly with frozen Module #168 (`quantum_strict_b2_r3_eq_tilted_letter_list_not_gie`)! -/
theorem quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        -- Monomial-trailing depth-2 PPT (Module #162)
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gB ∧ ctx.T = localLiftB gB * localLiftA gA) ∨
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gA ∧ ctx.T = localLiftA gA * localLiftB gB) ∨
        ∃ h : EquatorialTiltedMatchingContext ctx,
          -- NEW (Round 5): 100% Unconditional Regime-1 `edgeCount ≥ 3` (ZERO side premises!)
          (3 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          -- NEW (Round 5): 100% Unconditional Regime-1 `edgeCount = 2` with ≥1 cross-order edge (ZERO side premises!)
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          -- NEW (Round 5): General `ZeroOffPhaseA` `edgeCount ≥ 3` with edge clock guard (ZERO `hBranch`!)
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ)) ∨
          -- NEW (Round 5): `hClockB`-free & mixed-order `ZeroOffPhaseA` `edgeCount = 2`
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          -- Frozen Module #168, #162, #157 closures:
          (∀ l ∈ wordLetters, match l with
            | .siteA g => IsMonomialSiteGate g
            | .siteB g => IsMonomialSiteGate g) ∨
          (2 ≤ h.edgeCount ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (∃ S₀ : Finset (Bus (Fin rest)),
            ctx.T * wholeCompProj (orderZeroSet (Fin rest)) * ctx.Tᴴ = wholeCompProj S₀) ∨
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
              ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ = wholeCompProj S) ∨
          (∃ c : Qubit,
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c ∧ j.1 = c) ∧
            (∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)) ∨
          rest = 1 ∨
          (rest = 2 ∧ ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 = v.1) ∨
          Commute ctx.T (outputOrderSign (Prod.fst : Bus (Fin rest) → Qubit)) ∨
          (∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
            ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
              wholeCompProj (compSet h.H h.hermitian c')) ∨
          (∃ (u₀ v₀ : Bus (Fin rest)), h.H u₀ v₀ ≠ 0 ∧
            (∀ i j : Bus (Fin rest), i ≠ j → h.H i j = 0 →
              (∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ) →
              pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
                h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx)) ∨
          (∃ α : Bus (Fin rest) → ℂ,
            orderProj (B := Fin rest) 0 =
              ∑ k : Bus (Fin rest), α k • compressedEffect ctx.ω.matrix ctx.T k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_letter_list_not_gie kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    hMonoB | hMonoA | ⟨h, hCase⟩
  · exact Or.inl hMonoB
  · exact Or.inr (Or.inl hMonoA)
  · rcases hCase with
      ⟨hCount3, hR00, hR11, hR01⟩ | ⟨hTwo, hExCross, hR00, hR11, hR01⟩ |
      ⟨hCount3, hReg1, hEdgeClock⟩ | ⟨hTwo, hExCross, hReg1, hBr2⟩ | hPrev
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_regime1_ge3 ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hCount3 hR00 hR11 hR01).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_regime1_edge2_exists_crossOrder ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hTwo hExCross hR00 hR11 hR01).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hCount3 hReg1 hEdgeClock).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hBr2' :
          (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
          (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
            localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
            ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
              z • pauliZ) ∨
          (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) := by
        rcases hBr2 with ⟨gB, hMemT, hAct⟩ | hRest
        · exact Or.inl ⟨gB, hTmem _ hMemT, hAct⟩
        · exact hRest
      exact (false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hTwo hExCross hReg1 hBr2').elim
    · rcases hPrev with hAllMono | hBothInact | hReg1Ge3 | hPrevTail
      · exact Or.inr (Or.inr ⟨h, Or.inl hAllMono⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inl hBothInact)⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inr (Or.inl hReg1Ge3))⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inr hPrevTail)))⟩)

end UnifiedRound5Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
