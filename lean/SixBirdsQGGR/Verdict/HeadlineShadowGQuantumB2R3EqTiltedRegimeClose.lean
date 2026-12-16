import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose

/-!
# Regime-1 Remaining Layouts (`edgeCount = 2` Split Same-Order & `edgeCount = 1`),
Universal Bob-Side `orderProj 0` Preservation & Regime-2 `{orderZeroSet, orderOneSet}` Closure,
and Regime-3 Same-Order Symmetry & Zero-Cross-Off Exclusions for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202D-EQTILTED-REGIME123-UNIFORM-CLOSE-NEON`

Strictly additive thin child module importing frozen Module #175
(`HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose.lean`) ONLY, across arbitrary finite nonempty
bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream modules,
ZERO extra axioms:

1. **Section 1 — Universal Same-Order Edge Symmetry & Pure `M₂(ℂ)` Pauli Cross-Product Zeroing
   (Regime 1 & Regime 3):**
   - `eq_tilted_same_order_edge_symmetric_of_clock_not_Z`: applies `W = localLiftA gA * D` to
     `single_edge_anti_ker` on any same-order edge `{u, v}` (`u.1 = v.1 = c`) where
     `(ctx.LA c)ᴴ * pauliZ * ctx.LA c ∉ ℂ • pauliZ` (true across ALL of Regime 1 AND Regime 3,
     with ZERO `ZeroOffPhaseA` and ZERO `hClockB`), proving
     `h.H u v • siteBlock (gAᴴ (O ⊗ 1) gA) v u = h.H v u • siteBlock (gAᴴ (O ⊗ 1) gA) u v`.
   - `eq_tilted_all_Z_block_symmetric_edge_zero`: pure `M₂(ℂ)` Pauli cross-product proof
     (`M(v₁) * M(v₂) = i • M(v₃)` on `ℝ³`) showing that for ANY `ZeroOffPhaseA` Alice gate whose
     block on edge `{u, v}` lies in `ℂ • pauliZ` and is edge-symmetric, `siteBlock = 0` for all `O`.
   - `eq_tilted_zeroOffPhase_same_order_edges_all_Z_forces_inactive`,
     `false_of_eq_tilted_zeroOffPhase_same_order_edge2_all_Z`,
     `false_of_eq_tilted_regime1_edge2_all_sameOrder_of_bare`, and
     `eq_tilted_zeroOffPhase_edge2_no_pureChoi_split`.

2. **Section 2 — Regime-1 `edgeCount = 1` Closure (Same-Order `False` & Cross-Order Native PPT):**
   - `eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA`: at `edgeCount = 1`, `ZeroOffPhaseA` plus
     edge symmetry directly yields `IsPureChoiA h.H gA`.
   - `false_of_eq_tilted_regime1_edge1_sameOrder`: closes Regime-1 `edgeCount = 1` same-order
     unconditionally to `False`.
   - `eq_tilted_regime1_edge1_crossOrder_ppt_of_sym`: bridges Regime-1 `edgeCount = 1` cross-order
     edge-symmetric Alice gates directly into frozen `eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false`
     for full-cone native PPT `(terminalPT ctx ρ).PosSemidef`.

3. **Section 3 — Universal Bob-Side `orderProj 0` Preservation & Regime-2 Full-Word Closure:**
   - `eq_tilted_same_order_edges_localB_preserves_orderProj0`: across ALL three regimes (ZERO
     clock restriction!), using `eq_tilted_localB_pureChoi`, every admitted Bob gate conjugates
     `siteSupport (orderZeroSet B)` to `onSite Q₀` with `InStrictB2L h.H Q₀`.
   - `eq_tilted_same_order_edges_localB_active_maps_orderProj0_bare`: when `2 ≤ edgeCount` and Bob
     is active, every Bob gate maps `siteSupport (orderZeroSet B)` to a bare subset `siteSupport S_B`.
   - `false_of_eq_tilted_word_preserves_orderZero_or_orderOne`: whenever every letter in
     `wordLetters` maps `wholeCompProj (orderZeroSet B)` into `{wholeCompProj (orderZeroSet B),
     wholeCompProj (orderOneSet B)}` (allowing arbitrary Regime-2 same-order `Z_g ≠ 0` gates!),
     full-word induction feeds `false_of_strict_b2_orderProj0_bare_bus_image` (`False`).

4. **Section 4 — Regime-3 (`¬P00 ∧ ¬P11 ∧ P01`) Zero-Cross-Off Exclusions:**
   - `eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff`,
     `false_of_eq_tilted_regime3_zeroCrossOff_all_sameOrder_ge3`,
     `false_of_eq_tilted_regime3_zeroCrossOff_edge1_sameOrder`,
     `false_of_eq_tilted_regime3_zeroCrossOff_edge2_all_sameOrder_all_Z`,
     `false_of_eq_tilted_regime3_zeroCrossOff_edge2_exists_crossOrder`.

5. **Section 5 — Unified Round-6 Consumer (`quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie`):**
   - Strictly shrinks `hCtx` relative to frozen Module #175 (`quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeClose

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
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  monomial_moves_components_of_opposite_tilt word_moves_whole_supports
  siteSupport diagonal_projector_is_support
  siteBlock liftB_monomial_mediatorEntry B_monomial_sandwich_entry
  liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective
  three_edges_have_two support_injective moveSupport_of_monomial
  diagonalOrbit_of_moves_singletons from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private EdgeComponents PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices pairProj onSite phasePair_of_card_two
  conjugation_preserves_product cross_component_rays_in_shadow pairProj_mul_of_distinct rayOuter
  tilted_same_site_moves_two_edges inverse_singleton_transport
  two_moved_edges_force_diagonal_populations construct_pair_ray_transport
  PairRayTransport PairRayTransport.v0 PairRayTransport.v1 PairRayTransport.w0 PairRayTransport.w1
  PairRayTransport.U0 PairRayTransport.U1 PairRayTransport.u0 PairRayTransport.u1
  PairRayTransport.nv0 PairRayTransport.nv1 PairRayTransport.nw0 PairRayTransport.nw1
  PairRayTransport.v0supp PairRayTransport.w0supp PairRayTransport.w1supp PairRayTransport.w0ne
  PairRayTransport.in0 PairRayTransport.in1 PairRayTransport.gate0 PairRayTransport.gate1
  crossed_rays_force_population_trace_zero unitary_qubit_trace_zero_of_weighted_trace_zero
  pair_ray_matter_block choi_difference_no_orthogonal_positive_terms from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private unique_edge_data edgeCount_pos no_terminal_of_inactive_equatorial_ge2 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private pauli_mul_table pauli_hermitian qmat_pauli_decomp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open private siteGate_comm_qubit_eq_onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Local Elementary Helpers -/

section LocalHelpers

omit [Nonempty B] in
private theorem siteSupport_inter6 (S₁ S₂ : Finset (Bus B)) :
    siteSupport S₁ * siteSupport S₂ = siteSupport (S₁ ∩ S₂) := by
  simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
    Matrix.diagonal_mul_diagonal]
  congr 2; funext k; by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]

omit [Nonempty B] [Fintype B] in
private theorem siteSupport_biUnion6 {α : Type*} [DecidableEq α]
    (I : Finset α) (F : α → Finset (Bus B))
    (hDisj : Set.PairwiseDisjoint (I : Set α) F) :
    siteSupport (I.biUnion F) = ∑ a ∈ I, siteSupport (F a) := by
  ext ⟨q1, m1⟩ ⟨q2, m2⟩
  simp only [siteSupport, mediatorSupportProj, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hq : q1 = q2
  · subst hq
    by_cases hm : m1 = m2
    · subst hm
      simp only [↓reduceIte, one_mul]
      by_cases hU : m1 ∈ I.biUnion F
      · obtain ⟨a₀, ha₀I, ha₀F⟩ := Finset.mem_biUnion.mp hU
        rw [if_pos hU, Finset.sum_eq_single a₀]
        · simp [ha₀F]
        · intro a haI haNe
          have hNot : m1 ∉ F a := Finset.disjoint_left.mp (hDisj ha₀I haI haNe.symm) ha₀F
          simp [hNot]
        · intro hm; exact (hm ha₀I).elim
      · rw [if_neg hU]
        refine (Finset.sum_eq_zero fun a haI => ?_).symm
        have hNot : m1 ∉ F a := fun hF => hU (Finset.mem_biUnion.mpr ⟨a, haI, hF⟩)
        simp [hNot]
    · simp [hm]
  · simp [hq]

/-- Auxiliary trace formula for `localLiftA g * D` applied to a single off-diagonal basis unit
`Matrix.single i j 1`: evaluates the Heisenberg pullback on `(j, i)` conjugated by `LA i.1, LA j.1`
and paired with `sliceA_r3 ctx.ω.matrix ((ctx.LB j.1)ᴴ * OB * ctx.LB i.1)`. -/
private theorem trace_localLiftA_mul_D_single
    (ctx : QuantumContext B) (g : SiteGate B) (O OB : QMat) (i j : Bus B) :
    ((O ⊗ₖ OB) * partialTraceRight
      ((localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB) *
        (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) *
        (localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ)).trace =
    (((ctx.LA j.1)ᴴ * siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i *
        ctx.LA i.1) *
      sliceA_r3 ctx.ω.matrix ((ctx.LB j.1)ᴴ * OB * ctx.LB i.1)).trace := by
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := localLiftA g * D
  let M : Gate (Bus B) := Wᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
  have hL :
      ((O ⊗ₖ OB) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ)).trace =
      (M * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))).trace := by
    rw [trace_mul_partialTraceRight]
    calc
      (((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ)).trace
          = (Wᴴ * (((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))))).trace := by
            rw [← Matrix.mul_assoc ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
              (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))) Wᴴ, Matrix.trace_mul_comm]
      _ = (M * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))).trace := by
            simp only [M, Matrix.mul_assoc]
  rw [hL]
  have hMblock (p q : Path) :
      M (p, j) (q, i) =
      (((ctx.LA j.1)ᴴ * siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i *
          ctx.LA i.1) p.1 q.1) *
        (((ctx.LB j.1)ᴴ * OB * ctx.LB i.1) p.2 q.2) := by
    rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
    let Mid : Gate (Bus B) :=
      (localLiftA g)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g
    have hM_eq : M = Dᴴ * Mid * D := by
      simp only [M, W, Mid, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hMid_entry (a1' b1' a2' b2' : Qubit) :
        Mid ((a1', b1'), j) ((a2', b2'), i) =
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i a1' a2' * OB b1' b2' := by
      have hLift := congrFun (congrFun (liftA_heisenberg_tensor_entry g O OB j i) (a1', b1')) (a2', b2')
      simpa only [Mid, mediatorEntry, siteBlock, Matrix.kroneckerMap_apply, Matrix.mul_assoc] using hLift
    rw [hM_eq, Matrix.mul_apply, Fintype.sum_prod_type]
    have hRsum :
        (∑ r : Path, ∑ k : Bus B, (Dᴴ * Mid) ((a1, b1), j) (r, k) * D (r, k) ((a2, b2), i)) =
        ∑ r : Path, (Dᴴ * Mid) ((a1, b1), j) (r, i) *
          (ctx.LA i.1 r.1 a2 * ctx.LB i.1 r.2 b2) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [D, sharedTemporalOp_entry, ↓reduceIte, Matrix.kroneckerMap_apply]
      · intro k _ hk; simp only [D, sharedTemporalOp_entry, hk, ↓reduceIte, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rw [hRsum]
    have hDMid (r : Path) :
        (Dᴴ * Mid) ((a1, b1), j) (r, i) =
        ∑ s : Path, (star (ctx.LA j.1 s.1 a1) * star (ctx.LB j.1 s.2 b1)) *
          (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i s.1 r.1 *
            OB s.2 r.2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.conjTranspose_apply, D, sharedTemporalOp_entry, ↓reduceIte,
          Matrix.kroneckerMap_apply, star_mul']
        rw [hMid_entry s.1 s.2 r.1 r.2]
      · intro k _ hk
        simp only [Matrix.conjTranspose_apply, D, sharedTemporalOp_entry, hk, ↓reduceIte,
          star_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    simp_rw [hDMid]
    have hFactor :
        (∑ r : Path,
          (∑ s : Path,
            (star (ctx.LA j.1 s.1 a1) * star (ctx.LB j.1 s.2 b1)) *
              (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i s.1 r.1 *
                OB s.2 r.2)) *
            (ctx.LA i.1 r.1 a2 * ctx.LB i.1 r.2 b2)) =
        (∑ r1 : Qubit, ∑ s1 : Qubit,
          star (ctx.LA j.1 s1 a1) *
            siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i s1 r1 *
            ctx.LA i.1 r1 a2) *
        (∑ r2 : Qubit, ∑ s2 : Qubit,
          star (ctx.LB j.1 s2 b1) * OB s2 r2 * ctx.LB i.1 r2 b2) := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s2 _ => by ring
    rw [hFactor]
    congr 1
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
  -- Evaluate `(M * (ω ⊗ single i j 1)).trace` directly using `hMblock`!
  have hTrM :
      (M * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))).trace =
      ∑ p : Path, ∑ q : Path, M (p, j) (q, i) * ctx.ω.matrix q p := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.diag_apply]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply_same, mul_one]
      · intro m _ hm
        simp [Matrix.kroneckerMap_apply, hm.symm]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · intro k _ hk
      simp only [Matrix.diag_apply]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
      have hne : ¬ (i = m ∧ j = k) := fun ⟨_, b⟩ => hk b.symm
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, hne, ↓reduceIte, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  rw [hTrM]
  simp_rw [hMblock]
  symm
  rw [← trace_tensor_slice, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.diag_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.kroneckerMap_apply]

end LocalHelpers

/-! ## Section 1: Universal Same-Order Edge Symmetry, Pauli Cross-Product Zeroing, & Regime-1 `edgeCount = 2` Split Same-Order -/

section Section1SameOrderSymAndEdge2

/-- **Universal Same-Order Edge Symmetry (ALL `edgeCount ≥ 1`, Regime 1 AND Regime 3, ZERO
`ZeroOffPhaseA`, ZERO `hClockB`!):**
For ANY `EquatorialTiltedMatchingContext`, ANY admitted Alice gate `g ∈ ctx.G`, ANY `O : QMat`,
and ANY same-order edge `(u, v)` (`h.H u v ≠ 0`, `u.1 = v.1 = c`) where
`(ctx.LA c)ᴴ * pauliZ * ctx.LA c ∉ ℂ • pauliZ`, the Heisenberg blocks on `(u, v)` and `(v, u)`
have ZERO `ℂ • pauliZ` antisymmetric defect:
`h.H u v • siteBlock (gᴴ (O ⊗ 1) g) v u = h.H v u • siteBlock (gᴴ (O ⊗ 1) g) u v`. -/
theorem eq_tilted_same_order_edge_symmetric_of_clock_not_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hSame : u.1 = v.1)
    (hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ) :
    h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
    h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v := by
  let Xanti : CMatrix (Bus B) (Bus B) :=
    h.H u v • Matrix.single u v (1 : ℂ) - h.H v u • Matrix.single v u (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xanti :=
    single_edge_anti_ker ctx h u v huv
  let Bvu : QMat := siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u
  let Buv : QMat := siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v
  let Δ : QMat := h.H u v • Bvu - h.H v u • Buv
  -- Step 1: `hAnn (localLiftA g) Xanti` forces `Δ = z • pauliZ`!
  have hΔ_in_Z : ∃ z : ℂ, Δ = z • pauliZ := by
    apply eq_tilted_annihilator_mem_span_pauliZ ctx h Δ
    intro Y hY
    obtain ⟨OB, rfl⟩ := hY
    have hAnnG : partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) = 0 :=
      (ctx.hAnn _ hg _ hKer).1
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
        (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ)).trace = 0 := by
      rw [hAnnG, Matrix.mul_zero, Matrix.trace_zero]
    have hSplit (i j : Bus B) :
        ((O ⊗ₖ OB) * partialTraceRight
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
        (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j i *
          sliceA_r3 ctx.ω.matrix OB).trace := by
      have hL :
          ((O ⊗ₖ OB) * partialTraceRight
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
          (((localLiftA g)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))).trace := by
        rw [trace_mul_partialTraceRight]
        rw [← Matrix.mul_assoc ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))) (localLiftA g)ᴴ,
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hL]
      have hTrS :
          (((localLiftA g)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))).trace =
          ∑ p : Path, ∑ q : Path,
            ((localLiftA g)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g)
              (p, j) (q, i) * ctx.ω.matrix q p := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [Matrix.diag_apply]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply_same, mul_one]
          · intro m _ hm
            simp [Matrix.kroneckerMap_apply, hm.symm]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        · intro k _ hk
          simp only [Matrix.diag_apply]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
          have hne : ¬ (i = m ∧ j = k) := fun ⟨_, b⟩ => hk b.symm
          simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, hne, ↓reduceIte, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hTrS]
      symm
      rw [← trace_tensor_slice, Matrix.trace_mul_comm, Matrix.trace]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.diag_apply]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hLift := congrFun (congrFun (liftA_heisenberg_tensor_entry g O OB j i) p) q
      simp only [mediatorEntry] at hLift
      rw [← hLift]
    have hLin :
        ((O ⊗ₖ OB) * partialTraceRight
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ)).trace =
        h.H u v * (Bvu * sliceA_r3 ctx.ω.matrix OB).trace -
        h.H v u * (Buv * sliceA_r3 ctx.ω.matrix OB).trace := by
      have hKsub : ctx.ω.matrix ⊗ₖ Xanti =
          h.H u v • (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) -
          h.H v u • (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Xanti, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      have hPR :
          partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) =
          h.H u v • partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * (localLiftA g)ᴴ) -
          h.H v u • partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * (localLiftA g)ᴴ) := by
        rw [hKsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        ext p q
        simp only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hPR, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hSplit u v, hSplit v u]
    rw [hLin] at hTr0
    simpa only [Δ, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] using hTr0
  obtain ⟨z, hz⟩ := hΔ_in_Z
  -- Step 2: Apply `hAnn (localLiftA g * D) Xanti` using `u.1 = v.1`!
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate (Bus B) := localLiftA g * D
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hg D ctx.hD_mem
  have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 :=
    (ctx.hAnn W hWmem _ hKer).1
  have hConjZ : ∃ w : ℂ, (ctx.LA u.1)ᴴ * (z • pauliZ) * ctx.LA u.1 = w • pauliZ := by
    apply eq_tilted_annihilator_mem_span_pauliZ ctx h
    intro Y hY
    obtain ⟨OB0, rfl⟩ := hY
    let OB : QMat := ctx.LB u.1 * OB0 * (ctx.LB u.1)ᴴ
    have hLB_conj : (ctx.LB u.1)ᴴ * OB * ctx.LB u.1 = OB0 := by
      simp only [OB, Matrix.mul_assoc, (ctx.hLB_unit u.1).1, Matrix.mul_one]
      rw [← Matrix.mul_assoc (ctx.LB u.1)ᴴ (ctx.LB u.1), (ctx.hLB_unit u.1).1, Matrix.one_mul]
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace = 0 := by
      rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
    have hKsub : ctx.ω.matrix ⊗ₖ Xanti =
        h.H u v • (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) -
        h.H v u • (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Xanti, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hPR :
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) =
        h.H u v • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) -
        h.H v u • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * Wᴴ) := by
      rw [hKsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      ext p q
      simp only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hPR, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hTr0
    rw [trace_localLiftA_mul_D_single ctx g O OB u v,
      trace_localLiftA_mul_D_single ctx g O OB v u, ← hSame, hLB_conj] at hTr0
    have hComb :
        (((ctx.LA u.1)ᴴ * Δ * ctx.LA u.1) * sliceA_r3 ctx.ω.matrix OB0).trace = 0 := by
      have hMul : (ctx.LA u.1)ᴴ * Δ * ctx.LA u.1 =
          h.H u v • ((ctx.LA u.1)ᴴ * Bvu * ctx.LA u.1) -
          h.H v u • ((ctx.LA u.1)ᴴ * Buv * ctx.LA u.1) := by
        simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hMul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      exact hTr0
    rwa [hz] at hComb
  obtain ⟨w, hw⟩ := hConjZ
  have hz0 : z = 0 := by
    by_contra hzn
    apply hClock (w / z)
    have h1 : z • ((ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1) = w • pauliZ := by
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using hw
    have h2 := congrArg (z⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hzn, one_smul] at h2
    simpa only [div_eq_inv_mul] using h2
  rw [hz0, zero_smul] at hz
  exact sub_eq_zero.mp hz

/-- **Pure `M₂(ℂ)` Pauli Cross-Product Edge-Zeroing Theorem (ZERO `IsPureChoiA`, ZERO `D`, ZERO `tQ=0`!):**
For ANY admitted Alice gate `g` satisfying `ZeroOffPhaseA ctx h g` and ANY edge `(i₀, j₀)`
(`h.H i₀ j₀ ≠ 0`), if for every `O : QMat`:
1. `siteBlock (gᴴ (O ⊗ 1) g) i₀ j₀ ∈ ℂ • pauliZ`, AND
2. `h.H i₀ j₀ • siteBlock (gᴴ (O ⊗ 1) g) j₀ i₀ = h.H j₀ i₀ • siteBlock (gᴴ (O ⊗ 1) g) i₀ j₀`,
then `siteBlock (gᴴ (O ⊗ 1) g) i₀ j₀ = 0` for EVERY `O : QMat`! -/
theorem eq_tilted_all_Z_block_symmetric_edge_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZero : ZeroOffPhaseA ctx h g)
    (i₀ j₀ : Bus B) (hH0 : h.H i₀ j₀ ≠ 0)
    (hAllZ : ∀ O : QMat,
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i₀ j₀ = z • pauliZ)
    (hSymEdge : ∀ O : QMat,
      h.H i₀ j₀ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) j₀ i₀ =
      h.H j₀ i₀ • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i₀ j₀) :
    ∀ O : QMat, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i₀ j₀ = 0 := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hij₀ : i₀ ≠ j₀ := fun eq => hH0 (eq ▸ h.diagonal_zero i₀)
  -- Matching degree ≤ 1: any `k ∉ {i₀, j₀}` has `h.H i₀ k = 0`!
  have hNoThird (k : Bus B) (hki : k ≠ i₀) (hkj : k ≠ j₀) : h.H i₀ k = 0 := by
    by_contra hne
    let c := compOf h.H h.hermitian i₀
    have hiMem : i₀ ∈ compSet h.H h.hermitian c := by simp [c, compSet]
    have hjMem : j₀ ∈ compSet h.H h.hermitian c := by
      have hEq := (compOf_eq_iff h.H h.hermitian i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hH0⟩)
      simp [c, compSet, hEq.symm]
    have hkMem : k ∈ compSet h.H h.hermitian c := by
      have hEq := (compOf_eq_iff h.H h.hermitian i₀ k).mpr (Relation.ReflTransGen.single ⟨hki.symm, hne⟩)
      simp [c, compSet, hEq.symm]
    have hSub : ({i₀, j₀, k} : Finset (Bus B)) ⊆ compSet h.H h.hermitian c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hCard : ({i₀, j₀, k} : Finset (Bus B)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hkj.symm]
      simp [hij₀, hki.symm]
    have hLe := Finset.card_le_card hSub
    have hSm := h.small c
    omega
  let P (O : QMat) : SiteGate B := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let ψ (O : QMat) : ℂ := P O (0, i₀) (0, j₀) / h.H i₀ j₀
  have hP_one : P 1 = 1 := by simp only [P, Matrix.one_kronecker_one, Matrix.mul_one, hgU]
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
    calc
      P (O₁ * O₂) = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
            simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((g * gᴴ) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * g := by
            rw [hgR, Matrix.one_mul]
      _ = P O₁ * P O₂ := by simp only [P, Matrix.mul_assoc]
  have hψ_one : ψ 1 = 0 := by
    have hne : ((0 : Qubit), i₀) ≠ ((0 : Qubit), j₀) := fun eq => hij₀ (congrArg Prod.snd eq)
    simp only [ψ, hP_one, Matrix.one_apply_ne hne, zero_div]
  have hψ_add (O₁ O₂ : QMat) : ψ (O₁ + O₂) = ψ O₁ + ψ O₂ := by
    simp only [ψ, hP_add, Matrix.add_apply, add_div]
  have hψ_smul (c : ℂ) (O : QMat) : ψ (c • O) = c * ψ O := by
    simp only [ψ, hP_smul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
  have hBlockZeroOfψ (O : QMat) (h0 : ψ O = 0) : siteBlock (P O) i₀ j₀ = 0 := by
    obtain ⟨z, hz⟩ := hAllZ O
    have hz00 := congrFun (congrFun hz 0) 0
    simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, mul_one] at hz00
    have hP00 : P O (0, i₀) (0, j₀) = 0 := (div_eq_zero_iff.mp h0).resolve_right hH0
    have hz0 : z = 0 := hz00.symm.trans hP00
    simpa only [P, hz0, zero_smul] using hz
  have hRowZero (O : QMat) (h0 : ψ O = 0) (a b : Qubit) (k : Bus B) (hk : k ≠ i₀) :
      P O (a, i₀) (b, k) = 0 := by
    by_cases hkj : k = j₀
    · subst k
      exact congrFun (congrFun (hBlockZeroOfψ O h0) a) b
    · have hOff : h.H i₀ k = 0 := hNoThird k hk hkj
      exact congrFun (congrFun (hZero O i₀ k hk.symm hOff) a) b
  have hKerMul (O₁ O₂ : QMat) (h1 : ψ O₁ = 0) (h2 : ψ O₂ = 0) : ψ (O₁ * O₂) = 0 := by
    have hProd0 : P (O₁ * O₂) (0, i₀) (0, j₀) = 0 := by
      rw [hP_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i₀
      · subst k
        have h2' := hRowZero O₂ h2 q 0 j₀ hij₀.symm
        rw [h2', mul_zero]
      · rw [hRowZero O₁ h1 0 q k hk, zero_mul]
    simp only [ψ, hProd0, zero_div]
  have hψ_real (O : QMat) (hOh : O.IsHermitian) : (ψ O).im = 0 := by
    have hPh : (P O).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, hOh.eq, Matrix.conjTranspose_one, Matrix.mul_assoc]
    have hSym00 := congrFun (congrFun (hSymEdge O) 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, siteBlock] at hSym00
    have hSymP : P O (0, j₀) (0, i₀) = star (P O (0, i₀) (0, j₀)) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPh.eq (0, j₀)) (0, i₀)).symm
    have hSymH : h.H j₀ i₀ = star (h.H i₀ j₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq j₀) i₀).symm
    change h.H i₀ j₀ * P O (0, j₀) (0, i₀) = h.H j₀ i₀ * P O (0, i₀) (0, j₀) at hSym00
    rw [hSymP, hSymH] at hSym00
    have hStar : star (ψ O) = ψ O := by
      simp only [ψ, star_div₀]
      rw [div_eq_div_iff (star_ne_zero.mpr hH0) hH0]
      linear_combination hSym00
    have him := congrArg Complex.im hStar
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  let x : ℝ := (ψ pauliX).re
  let y : ℝ := (ψ pauliY).re
  let z : ℝ := (ψ pauliZ).re
  have hXeq : ψ pauliX = (x : ℂ) := Complex.ext rfl (hψ_real pauliX pauli_hermitian.1)
  have hYeq : ψ pauliY = (y : ℂ) := Complex.ext rfl (hψ_real pauliY pauli_hermitian.2.1)
  have hZeq : ψ pauliZ = (z : ℂ) := Complex.ext rfl (hψ_real pauliZ pauli_hermitian.2.2)
  have hXYZ_zero : x = 0 ∧ y = 0 ∧ z = 0 := by
    have hMulEval (a1 b1 c1 a2 b2 c2 : ℝ) :
        ψ (((a1 : ℂ) • pauliX + (b1 : ℂ) • pauliY + (c1 : ℂ) • pauliZ) *
           ((a2 : ℂ) • pauliX + (b2 : ℂ) • pauliY + (c2 : ℂ) • pauliZ)) =
        Complex.I * (((b1 * c2 - c1 * b2) * x + (c1 * a2 - a1 * c2) * y +
          (a1 * b2 - b1 * a2) * z : ℝ) : ℂ) := by
      have hT := pauli_mul_table
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
        hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2,
        hψ_add, hψ_smul, hψ_one, hXeq, hYeq, hZeq]
      push_cast; ring
    have hLinEval (a b c : ℝ) :
        ψ ((a : ℂ) • pauliX + (b : ℂ) • pauliY + (c : ℂ) • pauliZ) =
          ((a * x + b * y + c * z : ℝ) : ℂ) := by
      simp only [hψ_add, hψ_smul, hXeq, hYeq, hZeq]; push_cast; ring
    have hx0 : x = 0 := by
      by_contra hxn
      have h1 : ψ (((-y : ℝ) : ℂ) • pauliX + ((x : ℝ) : ℂ) • pauliY + ((0 : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h2 : ψ (((-z : ℝ) : ℂ) • pauliX + ((0 : ℝ) : ℂ) • pauliY + ((x : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h0 := hKerMul _ _ h1 h2
      rw [hMulEval] at h0
      have hVal : (x * x - 0 * 0) * x + (0 * (-z) - (-y) * x) * y + ((-y) * 0 - x * (-z)) * z =
          x * (x * x + y * y + z * z) := by ring
      rw [hVal] at h0
      have hR0 : x * (x * x + y * y + z * z) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)
      have hSumPos : 0 < x * x + y * y + z * z := by
        nlinarith [mul_self_pos.mpr hxn, sq_nonneg y, sq_nonneg z]
      exact hxn ((mul_eq_zero.mp hR0).resolve_right hSumPos.ne')
    have hy0 : y = 0 := by
      by_contra hyn
      have h1 : ψ (((-y : ℝ) : ℂ) • pauliX + ((x : ℝ) : ℂ) • pauliY + ((0 : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h2 : ψ (((0 : ℝ) : ℂ) • pauliX + ((-z : ℝ) : ℂ) • pauliY + ((y : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h0 := hKerMul _ _ h1 h2
      rw [hMulEval] at h0
      have hVal : (x * y - 0 * (-z)) * x + (0 * 0 - (-y) * y) * y + ((-y) * (-z) - x * 0) * z =
          y * (x * x + y * y + z * z) := by ring
      rw [hVal] at h0
      have hR0 : y * (x * x + y * y + z * z) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)
      have hSumPos : 0 < x * x + y * y + z * z := by
        nlinarith [sq_nonneg x, mul_self_pos.mpr hyn, sq_nonneg z]
      exact hyn ((mul_eq_zero.mp hR0).resolve_right hSumPos.ne')
    have hz0 : z = 0 := by
      by_contra hzn
      have h1 : ψ (((z : ℝ) : ℂ) • pauliX + ((0 : ℝ) : ℂ) • pauliY + ((-x : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h2 : ψ (((0 : ℝ) : ℂ) • pauliX + ((z : ℝ) : ℂ) • pauliY + ((-y : ℝ) : ℂ) • pauliZ) = 0 := by
        rw [hLinEval]; norm_cast; ring
      have h0 := hKerMul _ _ h1 h2
      rw [hMulEval] at h0
      have hVal : (0 * (-y) - (-x) * z) * x + ((-x) * 0 - z * (-y)) * y + (z * z - 0 * 0) * z =
          z * (x * x + y * y + z * z) := by ring
      rw [hVal] at h0
      have hR0 : z * (x * x + y * y + z * z) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)
      have hSumPos : 0 < x * x + y * y + z * z := by
        nlinarith [sq_nonneg x, sq_nonneg y, mul_self_pos.mpr hzn]
      exact hzn ((mul_eq_zero.mp hR0).resolve_right hSumPos.ne')
    exact ⟨hx0, hy0, hz0⟩
  intro O
  have hψO : ψ O = 0 := by
    conv_lhs => rw [qmat_pauli_decomp O]
    simp only [hψ_add, hψ_smul, hψ_one, hXeq, hYeq, hZeq,
      hXYZ_zero.1, hXYZ_zero.2.1, hXYZ_zero.2.2, Complex.ofReal_zero, mul_zero, add_zero]
  exact hBlockZeroOfψ O hψO

/-- **All-Same-Order `ZeroOffPhaseA` + `all_Z` ⇒ Every Alice Gate Is Inactive (ZERO `tQ = 0`!):** -/
theorem eq_tilted_zeroOffPhase_same_order_edges_all_Z_forces_inactive
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZero : ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ) :
    HasDiagonalMediatorOrbit g := by
  intro O a b u v huv
  by_cases hHuv : h.H u v = 0
  · exact congrFun (congrFun (hZero O u v huv hHuv) a) b
  · have hSame : u.1 = v.1 := hAllSame u v hHuv
    have hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ := by
      rcases qubit_eq_zero_or_one u.1 with hu | hu
      · simpa only [hu] using hR00
      · simpa only [hu] using hR11
    have hSym : ∀ O' : QMat,
        h.H u v • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
        h.H v u • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v :=
      fun O' => eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h g hg O' u v hHuv hSame hClock
    have hZ0 := eq_tilted_all_Z_block_symmetric_edge_zero ctx h g hg hZero u v hHuv
      (fun O' => hAllZ O' u v huv) hSym O
    exact congrFun (congrFun hZ0 a) b

/-- **Unconditional `edgeCount ≥ 2` Same-Order-Edges `ZeroOffPhaseA` + `all_Z` Closure (`False`!):**
Works in BOTH Regime 1 AND Regime 3 (under `ZeroOffPhaseA`), ZERO `tQ = 0`, ZERO `hClockB`,
ZERO `hBranch`! -/
theorem false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount2 : 2 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ) :
    False := by
  have hInactA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g :=
    fun g hg => eq_tilted_zeroOffPhase_same_order_edges_all_Z_forces_inactive ctx h hAllSame
      hR00 hR11 g hg (hZeroAll g hg) (fun O u v huv => hAllZ g O u v hg huv)
  exact no_terminal_of_inactive_equatorial_ge2 h hCount2 hInactA wordLetters hWordT hWordMem

/-- **Regime-1 `edgeCount = 2` All-Same-Order Closure Under Bare-Subset Alice Transport (`False`!):**
Handles BOTH `all_Z` (unconditionally via `false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z`)
AND non-`Z` Alice (both active Bob via `tilted_same_site_moves_two_edges` and inactive Bob via
`eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice`) with ZERO `hBranch` and ZERO `hClockB`! -/
theorem false_of_eq_tilted_regime1_edge2_all_sameOrder_of_bare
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
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian c).card ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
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
              (fun c => (compSet h.H h.hermitian c).card = 2)).card := by
            change 2 ≤ h.edgeCount; omega
          obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
          have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hActB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
    have hWhole : ∀ c : GraphComp h.H h.hermitian, ∃ d : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian d) := by
      rw [← hWordT]
      intro c
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hMoveAll c
      exact ⟨d, hd⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hWhole
  · push_neg at hNonZ
    exact false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z ctx h wordLetters hWordMem hWordT
      (by omega) hAllSame hR00 hR11 hZeroAll (fun g O u v hg huv => hNonZ g O u v hg huv)

/-- **Zero-Off-Phase `edgeCount = 2` No-PureChoi-Split Lemma (ZERO `hExCross`, ZERO `hClockB`!):**
At `edgeCount = 2` (even split same-order!), if an active Alice gate `g` satisfies `ZeroOffPhaseA`
and `g * onSite (pairProj e) * gᴴ = onSite Q`, `g * onSite (pairProj f) * gᴴ = onSite R`,
`gᴴ * onSite (pairProj e) * g = onSite P` with `tP ≠ 0, tQ ≠ 0, tR ≠ 0`, then `g` CANNOT have
equal edge-normalized blocks on `e` and `f` (`∃ O, h.H f.u f.v • B_{e.u,e.v}(O) ≠ h.H e.u e.v • B_{f.u,f.v}(O)`). -/
theorem eq_tilted_zeroOffPhase_edge2_no_equal_edge_split
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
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
    (hRForm : R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H)
    (hEqualEdges : ∀ O : QMat,
      h.H (PhasePair.u f) (PhasePair.v f) •
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u e) (PhasePair.v e) =
      h.H (PhasePair.u e) (PhasePair.v e) •
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u f) (PhasePair.v f)) :
    False := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨r⟩ := construct_pair_ray_transport e e f hef g hgU P Q hP hQ hPH hPI hQH hQI hQT
    dP dQ tP tQ htP htQ hPForm hQForm
  obtain ⟨s⟩ := construct_pair_ray_transport f e f hef g hgU P R hP hR hPH hPI hRH hRI hRT
    dP dR tP tR htP htR hPForm hRForm
  have hX := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
    (PhasePair.comp e) hef.symm (PairRayTransport.v0 s) (PairRayTransport.v0 r)
    (PairRayTransport.v0supp s) (PairRayTransport.v0supp r)
  have hTrace := crossed_rays_force_population_trace_zero ctx g hg
    (PairRayTransport.v0 s) (PairRayTransport.v0 r) (PairRayTransport.w0 s) (PairRayTransport.w0 r)
    (PairRayTransport.nv0 s) (PairRayTransport.nv0 r) (PairRayTransport.U0 s) (PairRayTransport.U0 r)
    (PairRayTransport.gate0 s) (PairRayTransport.gate0 r) hX (PhasePair.u e)
    (PairRayTransport.w0ne s) (PairRayTransport.w0ne r)
  let ρ := reducedA_r3 ctx.ω.matrix
  have hρ : ρ.PosSemidef := partialTraceRight_posSemidef ctx.ω.positive
  have hρT : ρ.trace = 1 := by
    change Matrix.trace (partialTraceRight ctx.ω.matrix) = 1
    rw [← Matrix.one_mul (partialTraceRight ctx.ω.matrix), trace_mul_partialTraceRight,
      Matrix.one_kronecker_one, Matrix.one_mul, ctx.ω.trace_one]
  have hUV : ((PairRayTransport.U0 r)ᴴ * PairRayTransport.U0 s)ᴴ *
      ((PairRayTransport.U0 r)ᴴ * PairRayTransport.U0 s) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (PairRayTransport.U0 r) (PairRayTransport.U0 r)ᴴ,
      mul_eq_one_comm.mp (PairRayTransport.u0 r), Matrix.one_mul, PairRayTransport.u0 s]
  have hOrth := unitary_qubit_trace_zero_of_weighted_trace_zero ρ
    ((PairRayTransport.U0 r)ᴴ * PairRayTransport.U0 s) hρ.isHermitian hρT hUV hTrace
  have hDiff (O : QMat) :
      (PairRayTransport.U0 r)ᴴ * O * PairRayTransport.U0 r -
        (PairRayTransport.U1 r)ᴴ * O * PairRayTransport.U1 r =
      (PairRayTransport.U0 s)ᴴ * O * PairRayTransport.U0 s -
        (PairRayTransport.U1 s)ᴴ * O * PairRayTransport.U1 s := by
    ext i j
    have heq := congrFun (congrFun (hEqualEdges O) i) j
    have hr := congrFun (congrFun (pair_ray_matter_block e e f hef g P r O) i) j
    have hs := congrFun (congrFun (pair_ray_matter_block f e f hef g P s O) i) j
    have hPo (a : PhasePair h.H h.hermitian) :
        P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
      rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, hPo] at hr hs heq
    have hProd :
        ((tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) * h.H (PhasePair.u e) (PhasePair.v e)) *
          ((PairRayTransport.U0 r)ᴴ * O * PairRayTransport.U0 r -
            (PairRayTransport.U1 r)ᴴ * O * PairRayTransport.U1 r) i j =
        ((tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) * h.H (PhasePair.u e) (PhasePair.v e)) *
          ((PairRayTransport.U0 s)ᴴ * O * PairRayTransport.U0 s -
            (PairRayTransport.U1 s)ᴴ * O * PairRayTransport.U1 s) i j := by
      change h.H (PhasePair.u f) (PhasePair.v f) *
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i, PhasePair.u e) (j, PhasePair.v e) =
        h.H (PhasePair.u e) (PhasePair.v e) *
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i, PhasePair.u f) (j, PhasePair.v f) at heq
      change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i, PhasePair.u e) (j, PhasePair.v e) = _ at hr
      change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i, PhasePair.u f) (j, PhasePair.v f) = _ at hs
      linear_combination heq - h.H (PhasePair.u f) (PhasePair.v f) * hr + h.H (PhasePair.u e) (PhasePair.v e) * hs
    have hNz : (tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) * h.H (PhasePair.u e) (PhasePair.v e) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge f)) (PhasePair.edge e)
    exact mul_left_cancel₀ hNz hProd
  obtain ⟨z, hz, hV⟩ := choi_difference_no_orthogonal_positive_terms
    (PairRayTransport.U0 r) (PairRayTransport.U1 r) (PairRayTransport.U0 s) (PairRayTransport.U1 s)
    (PairRayTransport.u0 r) (PairRayTransport.u1 r) hOrth hDiff
  have hgAH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hXadj := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
    (PhasePair.comp e) hef.symm (PairRayTransport.w1 r) (PairRayTransport.w0 r)
    (PairRayTransport.w1supp r) (PairRayTransport.w0supp r)
  have hRayMul (a b c : Bus B → ℂ) (hb : ∑ k, star (b k) * b k = 1) :
      rayOuter a b * rayOuter b c = rayOuter a c := by
    ext x y
    simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ k : Bus B, a x * star (b k) * (b k * star (c y)))
          = a x * (∑ k : Bus B, star (b k) * b k) * star (c y) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = a x * star (c y) := by rw [hb, mul_one]
  have hGateAdj (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1)
      (hv : ∑ k, star (v k) * v k = 1)
      (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
      gᴴ * onSite (rayOuter w w) = Uᴴ ⊗ₖ rayOuter v w := by
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    have h1 := congrArg (fun M => gᴴ * M * (Uᴴ ⊗ₖ rayOuter v w)) hG
    have hLHS : gᴴ * (g * onSite (rayOuter v v)) * (Uᴴ ⊗ₖ rayOuter v w) = Uᴴ ⊗ₖ rayOuter v w := by
      rw [← Matrix.mul_assoc gᴴ g, hgU, Matrix.one_mul]
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRayMul v v w hv]
    have hRHS : gᴴ * (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = gᴴ * onSite (rayOuter w w) := by
      rw [Matrix.mul_assoc]
      simp only [onSite, ← Matrix.mul_kronecker_mul, hUR, hRayMul w v w hv]
    exact hRHS.symm.trans (h1.symm.trans hLHS)
  have hGateAdj0 := hGateAdj (PairRayTransport.v0 r) (PairRayTransport.w0 r) (PairRayTransport.U0 r)
    (PairRayTransport.u0 r) (PairRayTransport.nv0 r) (PairRayTransport.gate0 r)
  have hGateAdj1 := hGateAdj (PairRayTransport.v1 r) (PairRayTransport.w1 r) (PairRayTransport.U1 r)
    (PairRayTransport.u1 r) (PairRayTransport.nv1 r) (PairRayTransport.gate1 r)
  have hv0ne : PairRayTransport.v0 r (PhasePair.u e) ≠ 0 := by
    have he := congrFun (congrFun (PairRayTransport.in0 r) (PhasePair.u e)) (PhasePair.v e)
    have huMem : PhasePair.u e ∈ compSet h.H h.hermitian (PhasePair.comp e) := by
      rw [PhasePair.vertices e]; simp
    have hLHS : rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) (PhasePair.u e) (PhasePair.v e) =
        PairRayTransport.v0 r (PhasePair.u e) * star (PairRayTransport.v0 r (PhasePair.v e)) := rfl
    have hRHS : (pairProj e * P) (PhasePair.u e) (PhasePair.v e) =
        (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) := by
      simp only [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte,
        one_mul, hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e),
        zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS] at he
    intro hz0; rw [hz0, zero_mul] at he
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e) he.symm
  have hv1ne : PairRayTransport.v1 r (PhasePair.u e) ≠ 0 := by
    have he := congrFun (congrFun (PairRayTransport.in1 r) (PhasePair.u e)) (PhasePair.v e)
    have huMem : PhasePair.u e ∈ compSet h.H h.hermitian (PhasePair.comp e) := by
      rw [PhasePair.vertices e]; simp
    have hLHS : rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) (PhasePair.u e) (PhasePair.v e) =
        PairRayTransport.v1 r (PhasePair.u e) * star (PairRayTransport.v1 r (PhasePair.v e)) := rfl
    have hRHS : (pairProj e * (1 - P)) (PhasePair.u e) (PhasePair.v e) =
        -((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) := by
      simp only [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte,
        one_mul, Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct e), zero_sub,
        hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e),
        zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS] at he
    intro hz0; rw [hz0, zero_mul] at he
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e)) he.symm
  have hTraceAdj := crossed_rays_force_population_trace_zero ctx gᴴ hgAH
    (PairRayTransport.w1 r) (PairRayTransport.w0 r) (PairRayTransport.v1 r) (PairRayTransport.v0 r)
    (PairRayTransport.nw1 r) (PairRayTransport.nw0 r) (PairRayTransport.U1 r)ᴴ (PairRayTransport.U0 r)ᴴ
    hGateAdj1 hGateAdj0 hXadj (PhasePair.u e) hv1ne hv0ne
  have hCalc : ((PairRayTransport.U0 r)ᴴᴴ * (PairRayTransport.U1 r)ᴴ) = star z • (1 : QMat) := by
    rw [Matrix.conjTranspose_conjTranspose, hV, Matrix.conjTranspose_smul, Matrix.mul_smul,
      mul_eq_one_comm.mp (PairRayTransport.u0 r)]
  rw [hCalc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, hρT, mul_one] at hTraceAdj
  have hz0 : z = 0 := star_eq_zero.mp hTraceAdj
  rw [hz0, star_zero, zero_mul] at hz
  exact zero_ne_one hz

end Section1SameOrderSymAndEdge2

/-! ## Section 2: Regime-1 `edgeCount = 1` Closure (Same-Order `False` & Cross-Order Native Full-Cone PPT) -/

section Section2Edge1Closure

/-- **Unique-Edge `ZeroOffPhaseA` + Edge Symmetry ⇒ `IsPureChoiA`:**
At `edgeCount = 1` (unique edge `{u, v}`), ANY admitted Alice gate `g` satisfying `ZeroOffPhaseA`
and edge-symmetry `h.H u v • B_{vu}(O) = h.H v u • B_{uv}(O)` is automatically `IsPureChoiA h.H g`! -/
theorem eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (g : SiteGate B) (_hg : localLiftA g ∈ ctx.G)
    (hZero : ZeroOffPhaseA ctx h g)
    (hSym : ∀ (O : QMat) (u v : Bus B), h.H u v ≠ 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    IsPureChoiA h.H g := by
  obtain ⟨c, u, v, he, _, hOnly⟩ := unique_edge_data h hOne
  intro MA a1 a2
  let M : CMatrix (Bus B) (Bus B) :=
    fun m1 m2 => (gᴴ * (MA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2)
  refine ⟨fun k => M k k, M u v / h.H u v, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [M, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      h.diagonal_zero i, mul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hHij : h.H i j = 0
    · rw [hHij, mul_zero]
      exact congrFun (congrFun (hZero MA i j hij hHij) a1) a2
    · rcases hOnly i j hHij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact (div_mul_cancel₀ (M i j) he).symm
      · subst h1; subst h2
        have hSymEntry := congrFun (congrFun (hSym MA j i he) a1) a2
        simp only [Matrix.smul_apply, smul_eq_mul, siteBlock] at hSymEntry
        change h.H j i * M i j = h.H i j * M j i at hSymEntry
        rw [div_mul_eq_mul_div, ← mul_comm (h.H i j), ← hSymEntry, mul_div_cancel_left₀ _ he]

/-- **100% Unconditional Regime-1 `edgeCount = 1` Same-Order Closure (`False`!):** -/
theorem false_of_eq_tilted_regime1_edge1_sameOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hOne : h.edgeCount = 1)
    (hAllSame : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 = j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  have hPureA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsPureChoiA h.H g := by
    intro g hg
    refine eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA ctx h hOne g hg (hZeroAll g hg) ?_
    intro O u v huv
    have hSame : u.1 = v.1 := hAllSame u v huv
    have hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ := by
      rcases qubit_eq_zero_or_one u.1 with hu | hu
      · simpa only [hu] using hR00
      · simpa only [hu] using hR11
    exact eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h g hg O u v huv hSame hClock
  exact eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
    wordLetters hWordMem hWordT

/-- **Regime-1 `edgeCount = 1` Cross-Order Full-Cone Native PPT Closure (Under Edge Symmetry):**
Bridges Regime-1 `edgeCount = 1` cross-order directly into frozen
`eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false`! -/
theorem eq_tilted_regime1_edge1_crossOrder_ppt_of_sym
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hSymAll : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    ∀ ρ : CMatrix (Bus B) (Bus B), ρ.PosSemidef → (terminalPT ctx ρ).PosSemidef := by
  have hZeroAll := regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01
  have hPureA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsPureChoiA h.H g :=
    fun g hg => eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA ctx h hOne g hg (hZeroAll g hg)
      (fun O u v huv => hSymAll g O u v hg huv)
  exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
    wordLetters hWordMem hWordT A f hWeighted

end Section2Edge1Closure

/-! ## Section 3: Universal Bob-Side `orderProj 0` Preservation & Regime-2 Full-Word Closure -/

section Section3BobAndRegime2OrderProj0

/-- The order-`1` bus subset `{k : Bus B | k.1 = 1}` (complement of `orderZeroSet B`). -/
def orderOneSet (B : Type) [Fintype B] [DecidableEq B] : Finset (Bus B) :=
  Finset.univ.filter (fun k : Bus B => k.1 = 1)

omit [Nonempty B] in
private theorem wholeCompProj_orderZero_add_orderOne :
    wholeCompProj (orderZeroSet B) + wholeCompProj (orderOneSet B) = 1 := by
  ext ⟨p1, m1⟩ ⟨p2, m2⟩
  simp only [wholeCompProj, mediatorSupportProj, orderZeroSet, orderOneSet, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  by_cases hp : p1 = p2
  · subst hp
    by_cases hm : m1 = m2
    · subst hm
      rcases qubit_eq_zero_or_one m1.1 with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [hm]
  · simp [hp]

/-- **UNIVERSAL BOB-SIDE `orderProj 0` PRESERVATION (ALL 3 REGIMES 1/2/3 — ZERO CLOCK RESTRICTION!):**
Whenever all matching edges are same-order (`∀ u v, h.H u v ≠ 0 → u.1 = v.1`), EVERY admitted Bob
gate `gB ∈ ctx.G` conjugates `siteSupport (orderZeroSet B)` to a bare Hermitian bus projection
`onSite Q₀` with `InStrictB2L h.H Q₀` (via Bob's unconditional `eq_tilted_localB_pureChoi`)! -/
theorem eq_tilted_same_order_edges_localB_preserves_orderProj0
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) :
    ∃ Q₀ : CMatrix (Bus B) (Bus B),
      Q₀.IsHermitian ∧ Q₀ * Q₀ = Q₀ ∧ InStrictB2L h.H Q₀ ∧
      gB * siteSupport (orderZeroSet B) * gBᴴ = onSite Q₀ := by
  have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
  have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
  have hgBR : gB * gBᴴ = 1 := mul_eq_one_comm.mp hgBU
  have hgBH : localLiftB gBᴴ ∈ ctx.G := by
    have hAdj := ctx.swap.hG_adj _ hgB_swap
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] at hAdj
    exact (liftA_mem_swap_iff ctx gBᴴ).mp hAdj
  have hPureB : IsPureChoiA h.H gB := eq_tilted_localB_pureChoi ctx h gB hgB
  have hPureBH : IsPureChoiA h.H gBᴴ := eq_tilted_localB_pureChoi ctx h gBᴴ hgBH
  -- Step 1: For every `O : QMat`, `gBᴴ * (O ⊗ 1) * gB` commutes with `siteSupport (orderZeroSet B)`!
  have hCommPull (O : QMat) :
      (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) * siteSupport (orderZeroSet B) =
      siteSupport (orderZeroSet B) * (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) := by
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
          (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a, m) *
            siteSupport (orderZeroSet B) (a, m) (a2, m2)) =
        if m2.1 = 0 then (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) else 0 := by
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
            (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a, m) (a2, m2)) =
        if m1.1 = 0 then (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [hm.symm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [ha.symm]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1.1 = 0 <;> by_cases h2 : m2.1 = 0
    · simp [h1, h2]
    · have hCross : m1.1 ≠ m2.1 := fun eq => h2 (eq.symm.trans h1)
      have hm12 : m1 ≠ m2 := fun eq => hCross (congrArg Prod.fst eq)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact hCross (hAllSame m1 m2 hne)
      obtain ⟨d, t, ht⟩ := hPureB O a1 a2
      have hEntry : (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) = 0 := by
        have he := congrFun (congrFun ht m1) m2
        simpa [Matrix.diagonal_apply_ne _ hm12, hOff] using he
      simp [h1, h2, hEntry]
    · have hCross : m1.1 ≠ m2.1 := fun eq => h1 (eq.trans h2)
      have hm12 : m1 ≠ m2 := fun eq => hCross (congrArg Prod.fst eq)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact hCross (hAllSame m1 m2 hne)
      obtain ⟨d, t, ht⟩ := hPureB O a1 a2
      have hEntry : (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) = 0 := by
        have he := congrFun (congrFun ht m1) m2
        simpa [Matrix.diagonal_apply_ne _ hm12, hOff] using he
      simp [h1, h2, hEntry]
    · simp [h1, h2]
  -- Step 2: Conjugate by `gB` so `gB * siteSupport (orderZeroSet B) * gBᴴ` commutes with `O ⊗ 1`!
  let M : SiteGate B := gB * siteSupport (orderZeroSet B) * gBᴴ
  have hCommM (O : QMat) :
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have h1 := congrArg (fun X => gB * X * gBᴴ) (hCommPull O)
    simp only [Matrix.mul_assoc] at h1
    have hLHS :
        gB * (gBᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (gB * (siteSupport (orderZeroSet B) * gBᴴ)))) =
        (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
      rw [← Matrix.mul_assoc gB gBᴴ, hgBR, Matrix.one_mul]; simp only [M, Matrix.mul_assoc]
    have hRHS :
        gB * (siteSupport (orderZeroSet B) * (gBᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (gB * gBᴴ)))) =
        M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      rw [hgBR, Matrix.mul_one]; simp only [M, Matrix.mul_assoc]
    exact hLHS.symm.trans (h1.trans hRHS)
  -- Step 3: Extract `Q₀` with `M = onSite Q₀`!
  let Q₀ : CMatrix (Bus B) (Bus B) := fun i j => M (0, i) (0, j)
  have hMQ₀ : M = onSite Q₀ := siteGate_comm_qubit_eq_onSite M hCommM
  have hM_eq : gB * siteSupport (orderZeroSet B) * gBᴴ = onSite Q₀ := hMQ₀
  have hSupH : (siteSupport (orderZeroSet B)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, siteSupport, mediatorSupportProj,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases h0 : m1 ∈ orderZeroSet B <;>
      simp_all [eq_comm]
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSupH.eq,
      Matrix.mul_assoc]
  have hQ₀H : Q₀.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have h0 := congrFun (congrFun hMH.eq (0, i)) (0, j)
    simpa [Q₀, Matrix.conjTranspose_apply] using h0
  have hQ₀I : Q₀ * Q₀ = Q₀ := by
    have hMI : M * M = M := by
      calc
        M * M = gB * siteSupport (orderZeroSet B) * (gBᴴ * gB) *
            siteSupport (orderZeroSet B) * gBᴴ := by simp only [M, Matrix.mul_assoc]
        _ = gB * (siteSupport (orderZeroSet B) * siteSupport (orderZeroSet B)) * gBᴴ := by
            rw [hgBU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M := by rw [siteSupport_inter6, Finset.inter_self]
    apply kron_one_left_injective
    have h1 : onSite (Q₀ * Q₀) = onSite Q₀ * onSite Q₀ := by
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact h1.trans (by rw [← hMQ₀, hMI, hMQ₀])
  -- Step 4: Show `InStrictB2L h.H Q₀` via `compressedEffect` on `gBᴴ` summed over `orderZeroSet B`!
  have hQ₀_in_L : InStrictB2L h.H Q₀ := by
    have hSum : ∑ k ∈ orderZeroSet B, compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k = Q₀ := by
      ext i j
      -- Directly compute `∑_{k ∈ orderZeroSet B} compressedEffect ω (localLiftB gBᴴ) k`
      -- using `gB * siteSupport (orderZeroSet B) * gBᴴ = onSite Q₀`!
      have hLiftB_eq :
          (localLiftB gBᴴ)ᴴ * wholeCompProj (orderZeroSet B) * localLiftB gBᴴ =
            (1 : Matter) ⊗ₖ Q₀ := by
        rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        -- Compare `(localLiftB gB * ((1 ⊗ 1) ⊗ orderProj 0) * localLiftB gBᴴ)` with `1 ⊗ Q₀`!
        have hStep :
            (localLiftB gB * wholeCompProj (orderZeroSet B) * (localLiftB gB)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
            (if a1 = a2 then (1 : ℂ) else 0) * (gB * siteSupport (orderZeroSet B) * gBᴴ) (b1, m1) (b2, m2) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          have hR1 :
              (∑ a : Qubit, ∑ b : Qubit, ∑ m : Bus B,
                (localLiftB gB * wholeCompProj (orderZeroSet B)) ((a1, b1), m1) ((a, b), m) *
                  (localLiftB gB)ᴴ ((a, b), m) ((a2, b2), m2)) =
              ∑ b : Qubit, ∑ m : Bus B,
                (localLiftB gB * wholeCompProj (orderZeroSet B)) ((a1, b1), m1) ((a2, b), m) *
                  star (gB (b2, m2) (b, m)) := by
            rw [Finset.sum_eq_single a2]
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
              simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
                ↓reduceIte]
            · intro a _ ha
              refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
              simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
                ha.symm, ↓reduceIte, star_zero, mul_zero]
            · intro hm; exact (hm (Finset.mem_univ a2)).elim
          rw [hR1]
          have hL1 (b : Qubit) (m : Bus B) :
              (localLiftB gB * wholeCompProj (orderZeroSet B)) ((a1, b1), m1) ((a2, b), m) =
              if a1 = a2 then (gB * siteSupport (orderZeroSet B)) (b1, m1) (b, m) else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single a2]
            · rw [Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single m]
                · simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, wholeCompProj,
                    mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
                    Matrix.diagonal_apply_eq, ↓reduceIte, one_mul]
                  by_cases ha : a1 = a2
                  · subst ha
                    simp only [↓reduceIte]
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
                    · rw [Finset.sum_eq_single m]
                      · simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
                          Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_mul]
                      · intro k _ hk
                        simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
                          Matrix.one_apply_eq, Matrix.diagonal_apply_ne _ hk, mul_zero]
                      · intro hm; exact (hm (Finset.mem_univ m)).elim
                    · intro b' _ hb'
                      refine Finset.sum_eq_zero fun k _ => ?_
                      simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
                        Matrix.one_apply_ne hb', zero_mul, mul_zero]
                    · intro hb; exact (hb (Finset.mem_univ b)).elim
                  · simp [ha]
                · intro k _ hk
                  simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
                    Matrix.one_apply_eq, Matrix.diagonal_apply_ne _ hk, mul_zero]
                · intro hm; exact (hm (Finset.mem_univ m)).elim
              · intro b' _ hb'
                refine Finset.sum_eq_zero fun k _ => ?_
                have hne : (a2, b') ≠ (a2, b) := fun eq => hb' (congrArg Prod.snd eq)
                simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
                  Matrix.one_apply_ne hne, zero_mul, mul_zero]
              · intro hb; exact (hb (Finset.mem_univ b)).elim
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ => ?_
              have hne : (a', b') ≠ (a2, b) := fun eq => ha' (congrArg Prod.fst eq)
              simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
                Matrix.one_apply_ne hne, zero_mul, mul_zero]
            · intro ha; exact (ha (Finset.mem_univ a2)).elim
          simp_rw [hL1]
          by_cases ha : a1 = a2
          · subst ha
            simp only [↓reduceIte, one_mul]
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rfl
          · simp [ha]
        rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, hStep, hM_eq]
        simp only [onSite, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
      -- Now evaluate `∑_{k ∈ orderZeroSet B} compressedEffect ω (localLiftB gBᴴ) k = Q₀`!
      have hSumMat :
          ∑ k ∈ orderZeroSet B, compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k = Q₀ := by
        ext r s
        have hLHS :
            (∑ k ∈ orderZeroSet B, compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k) r s =
            ∑ p : Path, ∑ q : Path,
              ctx.ω.matrix q p *
                ((localLiftB gBᴴ)ᴴ * wholeCompProj (orderZeroSet B) * localLiftB gBᴴ) (p, r) (q, s) := by
          rw [Matrix.sum_apply]
          -- Expand `compressedEffect` sum directly via `wholeCompProj (orderZeroSet B)`!
          have hTerm (k : Bus B) :
              compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k r s =
              ∑ p : Path, ∑ q : Path,
                ctx.ω.matrix q p *
                  ((localLiftB gBᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * localLiftB gBᴴ)
                    (p, r) (q, s) := by
            simp only [compressedEffect]
            have hM1 (p q : Path) :
                ((localLiftB gBᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * localLiftB gBᴴ)
                  (p, r) (q, s) =
                ∑ x : Path, (localLiftB gBᴴ)ᴴ (p, r) (x, k) * localLiftB gBᴴ (x, k) (q, s) := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single k]
              · congr 1
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
                · rw [Finset.sum_eq_single k]
                  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.single_apply_same,
                      mul_one]
                  · intro m _ hm
                    simp [Matrix.kroneckerMap_apply, hm.symm]
                  · intro hm; exact (hm (Finset.mem_univ k)).elim
                · intro y _ hy
                  refine Finset.sum_eq_zero fun m _ => ?_
                  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hy, zero_mul, mul_zero]
                · intro hx; exact (hx (Finset.mem_univ x)).elim
              · intro m _ hm
                have hZeroL : ((localLiftB gBᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)))
                    (p, r) (x, m) = 0 := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ => ?_
                  have hne : ¬ (k = m' ∧ k = m) := fun ⟨_, b⟩ => hm b.symm
                  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, hne, ↓reduceIte,
                    mul_zero]
                rw [hZeroL, zero_mul]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
            simp_rw [hM1, Finset.mul_sum]
            rw [Finset.sum_comm]
          have hSumProj :
              ∑ k ∈ orderZeroSet B, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) =
                wholeCompProj (orderZeroSet B) := by
            ext ⟨p1, m1⟩ ⟨p2, m2⟩
            simp only [Matrix.sum_apply, wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply]
            by_cases hp : p1 = p2
            · subst hp
              by_cases hm : m1 = m2
              · subst hm
                simp only [↓reduceIte, one_mul, and_self]
                by_cases hMem : m1 ∈ orderZeroSet B
                · rw [if_pos hMem, Finset.sum_eq_single m1]
                  · simp
                  · intro k _ hk; simp [hk]
                  · intro hm; exact (hm hMem).elim
                · rw [if_neg hMem]
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hne : k ≠ m1 := fun eq => hMem (eq ▸ hk)
                  simp [hne]
              · simp only [hm, ↓reduceIte, mul_zero]
                refine Finset.sum_eq_zero fun k _ => ?_
                have hne : ¬ (k = m1 ∧ k = m2) := fun ⟨a, b⟩ => hm (a.symm.trans b)
                simp [hne]
            · simp [hp]
          have hPush :
              ∑ k ∈ orderZeroSet B, compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k r s =
              ∑ p : Path, ∑ q : Path, ctx.ω.matrix q p *
                (∑ k ∈ orderZeroSet B,
                  ((localLiftB gBᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * localLiftB gBᴴ)
                    (p, r) (q, s)) := by
            simp_rw [hTerm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
          rw [hPush]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          congr 1
          rw [← Matrix.sum_apply, ← Finset.sum_mul, ← Finset.mul_sum, hSumProj]
        rw [hLHS, hLiftB_eq]
        have hTrW :
            (∑ p : Path, ∑ q : Path,
              ctx.ω.matrix q p * ((1 : Matter) ⊗ₖ Q₀) (p, r) (q, s)) =
            ctx.ω.matrix.trace * Q₀ r s := by
          rw [Matrix.trace]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.diag_apply]
          · intro q _ hq
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq.symm, zero_mul, mul_zero]
          · intro hp; exact (hp (Finset.mem_univ p)).elim
        rw [hTrW, ctx.ω.trace_one, one_mul]
      exact congrFun (congrFun hSumMat i) j
    -- Every `compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k` is in `InStrictB2L h.H` by `ctx.hAnn`!
    have hEach (k : Bus B) : InStrictB2L h.H (compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k) := by
      have hAnnK (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
          (compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k * X).trace = 0 :=
        (ctx.hAnn _ hgBH X hX).2 k
      -- Use `h.kernel`: `X ∈ ker ↔ (∀ i, X i i = 0) ∧ (h.H * X).trace = 0`!
      obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
        by_contra hc; push_neg at hc; exact h.nonzero (Matrix.ext hc)
      have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
      let E := compressedEffect ctx.ω.matrix (localLiftB gBᴴ) k
      refine ⟨fun i => E i i, E u₀ v₀ / h.H u₀ v₀, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst j; simp [E, h.diagonal_zero i]
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hHij : h.H i j = 0
        · rw [hHij, mul_zero]
          have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
            apply (h.kernel _).mpr
            refine ⟨fun m => ?_, ?_⟩
            · have hne : ¬ (j = m ∧ i = m) := fun ⟨a, b⟩ => hij (b.trans a.symm)
              simp [hne]
            · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
          have h0 := hAnnK _ hKer
          simpa only [E, Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using h0
        · let Xd : CMatrix (Bus B) (Bus B) :=
            h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
          have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
            apply (h.kernel _).mpr
            refine ⟨fun m => ?_, ?_⟩
            · have h1 : ¬ (j = m ∧ i = m) := fun ⟨a, b⟩ => hij (b.trans a.symm)
              have h2 : ¬ (v₀ = m ∧ u₀ = m) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
              simp [Xd, h1, h2]
            · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
                Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one]
              ring
          have h0 := hAnnK _ hKer
          simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, one_smul, MulOpposite.op_one] at h0
          rw [div_mul_eq_mul_div, ← mul_comm (h.H i j)]
          have hEq : h.H u₀ v₀ * E i j = h.H i j * E u₀ v₀ := sub_eq_zero.mp h0
          rw [← hEq, mul_div_cancel_left₀ _ hH0]
    -- Sum of matrices in `InStrictB2L h.H` stays in `InStrictB2L h.H`!
    choose dF tF hF using hEach
    refine ⟨fun i => ∑ k ∈ orderZeroSet B, dF k i, ∑ k ∈ orderZeroSet B, tF k, ?_⟩
    rw [← hSum]
    ext i j
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, h.diagonal_zero i, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun (congrFun (hF k) i) i
      simpa only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        h.diagonal_zero i, mul_zero, add_zero] using hk
    · simp only [hij, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun (congrFun (hF k) i) j
      simpa only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
        Matrix.smul_apply, smul_eq_mul] using hk
  exact ⟨Q₀, hQ₀H, hQ₀I, hQ₀_in_L, hM_eq⟩

/-- **Active-Bob `2 ≤ edgeCount` Same-Order-Edges Bare-Subset `orderProj 0` Theorem:**
Whenever `2 ≤ h.edgeCount`, all matching edges are same-order, and Bob is active, EVERY admitted
Bob gate `gB ∈ ctx.G` maps `siteSupport (orderZeroSet B)` to a bare bus subset `siteSupport S_B`! -/
theorem eq_tilted_same_order_edges_localB_active_maps_orderProj0_bare
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (kB : SiteGate B) (hkB : localLiftB kB ∈ ctx.G) (hActB : ¬ HasDiagonalMediatorOrbit kB)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) :
    ∃ S_B : Finset (Bus B),
      gB * siteSupport (orderZeroSet B) * gBᴴ = siteSupport S_B := by
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hMove : MovesMatchingComponents h.hermitian gB := by
    by_cases hTwo : h.edgeCount = 2
    · exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
        h.nonzero hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
        kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hActB gB ((liftA_mem_swap_iff ctx gB).mpr hgB)
    · have hThree : 3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
          (fun c => (compSet h.H h.hermitian c).card = 2)).card := by
        change 3 ≤ h.edgeCount; omega
      exact tilted_moves_components_of_active_alphabet ctx.swap h.H h.hermitian h.diagonal_zero
        h.nonzero hKswap h.small hThree h.lamB h.hloB h.hhiB h.sliceB
        kB gB ((liftA_mem_swap_iff ctx kB).mpr hkB) hActB ((liftA_mem_swap_iff ctx gB).mpr hgB)
  have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx gB).mpr hgB)).1
  have hOrdReach : ∀ u v : Bus B, Relation.ReflTransGen (graphAdj h.H) u v → u.1 = v.1 := by
    intro u v hR; induction hR with
    | refl => rfl
    | tail _ hStep ih => exact ih.trans (hAllSame _ _ hStep.2)
  have hOrdComp : ∀ (c : GraphComp h.H h.hermitian) (u v : Bus B),
      u ∈ compSet h.H h.hermitian c → v ∈ compSet h.H h.hermitian c → u.1 = v.1 := by
    intro c u v hu hv
    exact hOrdReach u v ((compOf_eq_iff h.H h.hermitian u v).mp
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  let C0 : Finset (GraphComp h.H h.hermitian) :=
    Finset.univ.filter (fun c => ∀ k ∈ compSet h.H h.hermitian c, k.1 = 0)
  have hDisjComp : Set.PairwiseDisjoint (C0 : Set (GraphComp h.H h.hermitian)) (compSet h.H h.hermitian) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro k hk1 hk2; exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hUnion0 : C0.biUnion (compSet h.H h.hermitian) = orderZeroSet B := by
    ext k; simp only [Finset.mem_biUnion, C0, Finset.mem_filter, Finset.mem_univ, true_and, orderZeroSet]
    constructor
    · rintro ⟨c, hc, hk⟩; exact hc k hk
    · intro hk0
      refine ⟨compOf h.H h.hermitian k, ?_, by simp [compSet]⟩
      intro v hv
      exact (hOrdComp (compOf h.H h.hermitian k) v k hv (by simp [compSet])).trans hk0
  choose d hdCard hdMove using hMove
  have hDisjD : Set.PairwiseDisjoint (C0 : Set (GraphComp h.H h.hermitian))
      (fun c => compSet h.H h.hermitian (d c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hEqD : d c₁ = d c₂ := (Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2
    have hEqS : compSet h.H h.hermitian c₁ = compSet h.H h.hermitian c₂ :=
      support_injective gB hgBU ((hdMove c₁).trans (by rw [hEqD, ← hdMove c₂]))
    obtain ⟨x, hx⟩ := compSet_nonempty h.H h.hermitian c₁
    have hx2 : x ∈ compSet h.H h.hermitian c₂ := hEqS ▸ hx
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx2).2)
  refine ⟨C0.biUnion (fun c => compSet h.H h.hermitian (d c)), ?_⟩
  rw [← hUnion0, siteSupport_biUnion6 C0 (compSet h.H h.hermitian) hDisjComp,
    siteSupport_biUnion6 C0 (fun c => compSet h.H h.hermitian (d c)) hDisjD,
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun c _ => hdMove c

/-- **REGIME-2 (AND ALL-REGIMES) FULL-WORD `{orderZeroSet B, orderOneSet B}` INVARIANCE CLOSURE
(`False` via `orderProj 0 ∈ terminalPopSpan`, Allowing Arbitrary Same-Order `Z_g ≠ 0` Gates!):**
Whenever every letter `l ∈ wordLetters` either preserves or swaps `wholeCompProj (orderZeroSet B)`
and `wholeCompProj (orderOneSet B)` (which includes Regime-2 non-`ZeroOffPhaseA` same-order
`SWAP*CZ` gates!), induction over `wordLetters` yields `ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ =
wholeCompProj S₀` (`S₀ ∈ {orderZeroSet B, orderOneSet B}`) → `False` unconditionally! -/
theorem false_of_eq_tilted_word_preserves_orderZero_or_orderOne
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hPres : ∀ l ∈ wordLetters,
      l.toMatrix * wholeCompProj (orderZeroSet B) * l.toMatrixᴴ = wholeCompProj (orderZeroSet B) ∨
      l.toMatrix * wholeCompProj (orderZeroSet B) * l.toMatrixᴴ = wholeCompProj (orderOneSet B)) :
    False := by
  have hCircMem : ∀ (w : List (LocalLetter B)), (∀ x ∈ w, x.toMatrix ∈ ctx.G) →
      localCircuit w ∈ ctx.G := by
    intro w
    induction w with
    | nil => intro _; exact ctx.hG_one
    | cons k ks ihk =>
      intro hw
      exact ctx.hG_mul _ (ihk (fun x hx => hw x (List.mem_cons_of_mem k hx))) _ (hw k (by simp))
  have hStep :
      ∀ (w : List (LocalLetter B)),
        (∀ l ∈ w, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ w,
          l.toMatrix * wholeCompProj (orderZeroSet B) * l.toMatrixᴴ = wholeCompProj (orderZeroSet B) ∨
          l.toMatrix * wholeCompProj (orderZeroSet B) * l.toMatrixᴴ = wholeCompProj (orderOneSet B)) →
        localCircuit w * wholeCompProj (orderZeroSet B) * (localCircuit w)ᴴ =
          wholeCompProj (orderZeroSet B) ∨
        localCircuit w * wholeCompProj (orderZeroSet B) * (localCircuit w)ᴴ =
          wholeCompProj (orderOneSet B) := by
    intro w
    induction w with
    | nil =>
      intro _ _
      left
      simp [localCircuit]
    | cons l tl ih =>
      intro hMem hP
      have hU_tl : localCircuit tl * (localCircuit tl)ᴴ = 1 :=
        (ctx.hG_unit _ (hCircMem tl (fun x hx => hMem x (List.mem_cons_of_mem l hx)))).2
      have hL_pres := hP l (by simp)
      have hTL_pres := ih (fun x hx => hMem x (List.mem_cons_of_mem l hx))
        (fun x hx => hP x (List.mem_cons_of_mem l hx))
      have hSwapOne :
          localCircuit tl * wholeCompProj (orderOneSet B) * (localCircuit tl)ᴴ =
          if localCircuit tl * wholeCompProj (orderZeroSet B) * (localCircuit tl)ᴴ =
              wholeCompProj (orderZeroSet B)
          then wholeCompProj (orderOneSet B) else wholeCompProj (orderZeroSet B) := by
        have h1 : wholeCompProj (orderOneSet B) = 1 - wholeCompProj (orderZeroSet B) :=
          eq_sub_of_add_eq' wholeCompProj_orderZero_add_orderOne
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_tl]
        rcases hTL_pres with h0 | h1'
        · rw [h0, if_pos rfl]
        · rw [h1', if_neg (by
            intro hEq
            have hb : B := Classical.arbitrary B
            have hE := congrFun (congrFun hEq ((0, 0), (0, hb))) ((0, 0), (0, hb))
            simp [wholeCompProj, mediatorSupportProj, orderZeroSet, orderOneSet] at hE)]
          exact (eq_sub_of_add_eq wholeCompProj_orderZero_add_orderOne).symm
      have hConj :
          localCircuit (l :: tl) * wholeCompProj (orderZeroSet B) * (localCircuit (l :: tl))ᴴ =
          localCircuit tl * (l.toMatrix * wholeCompProj (orderZeroSet B) * l.toMatrixᴴ) *
            (localCircuit tl)ᴴ := by
        simp only [localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hConj]
      rcases hL_pres with hl0 | hl1
      · rw [hl0]; exact hTL_pres
      · rw [hl1, hSwapOne]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
  rcases hStep wordLetters hWordMem hPres with h0 | h1
  · rw [hWordT] at h0
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      (orderZeroSet B) h0
  · rw [hWordT] at h1
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      (orderOneSet B) h1

end Section3BobAndRegime2OrderProj0

/-! ## Section 4: Regime-3 (`¬P00 ∧ ¬P11 ∧ P01`) Same-Order Symmetry & Zero-Cross-Off Exclusions -/

section Section4Regime3Exclusions

/-- **Regime-3 Zero-Cross-Off ⇒ Full `ZeroOffPhaseA` (via `regime3_same_order_off_edge_zero`):** -/
theorem eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroCross : ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0) :
    ZeroOffPhaseA ctx h g := by
  intro O i j hij hOff
  by_cases hSame : i.1 = j.1
  · exact regime3_same_order_off_edge_zero ctx h hR00 hR11 g hg O i j hij hSame hOff
  · exact hZeroCross O i j hSame hOff

/-- **Regime-3 `edgeCount ≥ 3` All-Same-Order + Zero-Cross-Off Closure (`False`, ZERO `hR01`,
ZERO `hBranch`!):** -/
theorem false_of_eq_tilted_regime3_zeroCrossOff_all_sameOrder_ge3
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroCross : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G →
      ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg (hZeroCross g hg)
  have hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    intro i j hij w hw
    rw [← hAllSame i j hij] at hw
    rcases qubit_eq_zero_or_one i.1 with hi | hi
    · rw [hi] at hw; exact hR00 w hw
    · rw [hi] at hw; exact hR11 w hw
  exact false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWordMem hWordT
    A f hWeighted hCount3 hZeroAll hEdgeClock

/-- **Regime-3 `edgeCount = 1` Same-Order + Zero-Cross-Off Closure (`False`, ZERO `hR01`!):** -/
theorem false_of_eq_tilted_regime3_zeroCrossOff_edge1_sameOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hOne : h.edgeCount = 1)
    (hAllSame : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 = j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroCross : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G →
      ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg (hZeroCross g hg)
  have hPureA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsPureChoiA h.H g := by
    intro g hg
    refine eq_tilted_edge1_zeroOffPhase_sym_isPureChoiA ctx h hOne g hg (hZeroAll g hg) ?_
    intro O u v huv
    have hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ := by
      rcases qubit_eq_zero_or_one u.1 with hu | hu
      · simpa only [hu] using hR00
      · simpa only [hu] using hR11
    exact eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h g hg O u v huv
      (hAllSame u v huv) hClock
  exact eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
    wordLetters hWordMem hWordT

/-- **Regime-3 `edgeCount = 2` ≥1 Cross-Order + Zero-Cross-Off Closure (`False`, ZERO `hR01`,
ZERO `hClockB`!):** -/
theorem false_of_eq_tilted_regime3_zeroCrossOff_edge2_exists_crossOrder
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
    (hZeroCross : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G →
      ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0)
    (hBranch :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg (hZeroCross g hg)
  exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWordMem hWordT
    A f hWeighted hTwo hExCross hZeroAll hBranch

end Section4Regime3Exclusions

/-! ## Section 5: Unified Round-6 Consumer (`quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie`) -/

section UnifiedRound6Consumer

/-- **Unified Round-6 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` relative to frozen Module #175 (`quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`)
by adding:
1. **Regime-1 `edgeCount = 1` same-order unconditional `False` closure** (ZERO side premises!),
2. **Regime-1 `edgeCount = 1` cross-order edge-symmetric full-cone native PPT closure** (bridging
   directly into `eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false` + `not_gie_of_ppt_return`!),
3. **Regime-1 `edgeCount = 2` split same-order `all_Z` unconditional closure** (ZERO `tQ = 0`, ZERO
   `hClockB`, ZERO `hBranch`!) AND **bare-subset split same-order closure** (ZERO `hBranch`!),
4. **Regime-2 (and all-regimes) full-word `{orderZeroSet B, orderOneSet B}` invariance closure**
   (allowing arbitrary Regime-2 same-order `Z_g ≠ 0` gates!),
5. **Regime-3 (`¬P00 ∧ ¬P11`, ZERO `hR01`!) zero-cross-off closures** for `edgeCount ≥ 3` same-order
   (ZERO `hBranch`!), `edgeCount = 1` same-order (ZERO `hBranch`!), `edgeCount = 2` same-order `all_Z`,
   and `edgeCount = 2` ≥1 cross-order (ZERO `hClockB`!),
composed cleanly with frozen Module #175! -/
theorem quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie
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
          -- NEW (Round 6): Regime-1 `edgeCount = 1` same-order unconditional (ZERO side premises!)
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          -- NEW (Round 6): Regime-1 `edgeCount = 1` cross-order edge-symmetric (Native Full-Cone PPT!)
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
              h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) v u =
              h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v)) ∨
          -- NEW (Round 6): `edgeCount ≥ 2` all-same-order `ZeroOffPhaseA` + `all_Z` (ZERO `tQ = 0`, ZERO `hBranch`!)
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          -- NEW (Round 6): Regime-1 `edgeCount = 2` all-same-order bare-subset Alice (ZERO `hBranch`!)
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G →
              ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
                S.card = (compSet h.H h.hermitian c).card ∧
                gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)) ∨
          -- NEW (Round 6): Regime-2 (and all-regimes) full-word `{orderZeroSet, orderOneSet}` invariance (allows `Z_g ≠ 0`!)
          (∀ l ∈ wordLetters,
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderZeroSet (Fin rest)) ∨
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderOneSet (Fin rest))) ∨
          -- NEW (Round 6): Regime-3 (`¬P00 ∧ ¬P11`, ZERO `hR01`!) `edgeCount ≥ 3` same-order + zero-cross-off
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          -- NEW (Round 6): Regime-3 `edgeCount = 1` same-order + zero-cross-off
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          -- NEW (Round 6): Regime-3 `edgeCount = 2` ≥1 cross-order + zero-cross-off (ZERO `hClockB`!)
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0) ∧
            ((∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          -- Frozen Module #175 (`HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose`) closures:
          (3 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ)) ∨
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
  -- First extract the native layout with temporal letters to handle the `edgeCount = 1` cross-order PPT case directly!
  obtain ⟨rest0, hrest0, e0, ctx0, word0, temp0, hLayout0, hω0, hWmem0, hTmem0, hWT0, hTD0, hCirc0, hOut0⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest0) := shared_nonempty_fin hrest0
  -- Check if we are in the `edgeCount = 1` cross-order PPT branch on this native layout!
  by_cases hPPT :
      ∃ h : EquatorialTiltedMatchingContext ctx0,
        h.edgeCount = 1 ∧
        (∀ u v : Bus (Fin rest0), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
        (∀ w : ℂ, (ctx0.LA 0)ᴴ * pauliZ * ctx0.LA 0 ≠ w • pauliZ) ∧
        (∀ w : ℂ, (ctx0.LA 1)ᴴ * pauliZ * ctx0.LA 1 ≠ w • pauliZ) ∧
        (∀ w : ℂ, (ctx0.LA 0)ᴴ * pauliZ * ctx0.LA 1 ≠ w • pauliZ) ∧
        (∀ (g : SiteGate (Fin rest0)) (O : QMat) (u v : Bus (Fin rest0)),
          localLiftA g ∈ ctx0.G → h.H u v ≠ 0 →
          h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest0)) (Bus (Fin rest0)))) * g) v u =
          h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest0)) (Bus (Fin rest0)))) * g) u v)
  · obtain ⟨h, hOne, hAllCross, hR00, hR11, hR01, hSymAll⟩ := hPPT
    obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e0 hLayout0 ctx0 hω0 hCirc0
    apply not_gie_of_ppt_return m
    rw [← hOut0]
    exact eq_tilted_regime1_edge1_crossOrder_ppt_of_sym ctx0 h word0 hWmem0 hWT0
      (K * ctx0.ω.matrix) f hWeighted hOne hAllCross hR00 hR11 hR01 hSymAll
      _ (m.point.mediator.reindex e0).positive
  · -- Otherwise, delegate cleanly to frozen Module #175 (`quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`)!
    -- For every branch except the excluded `hPPT` case (which cannot hold on `(rest0, e0, ctx0)`),
    -- we close every Round-6 branch directly to `False`!
    -- Wait: `hCtx` quantifies over arbitrary `(rest, e, ctx)`; to avoid losing `¬hPPT`, just handle
    -- `(rest0, e0, ctx0)` directly by passing a constant witness to `quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`
    -- OR directly close every branch on `(rest0, e0, ctx0)`?
    -- Better: use `hCtx rest0 hrest0 e0 ctx0 word0 temp0 ...` directly:
    -- if ANY of the 8 Round-6 branches holds on `(rest0, e0, ctx0)`, we close it immediately (False or PPT)!
    -- Otherwise, `hCtx rest0 ...` yields one of Module #175's branches on `(rest0, e0, ctx0)` — Wait:
    -- Module #175 expects a `∀ rest ...` proof. We can either dispatch inside `∀ rest ...` where the
    -- ONLY PPT branch is `edge1 cross-order` — and if `edge1 cross-order` holds for SOME `(rest, e, ctx)`,
    -- wait: on `(rest, e, ctx)` inside `∀ rest ...`, we don't have `hOut` unless we pull `quantum_model_to_context_with_temporal_letters`
    -- right here! Let's check: EVERY branch in Module #175 EXCEPT `hMonoB`, `hMonoA` is `False` or `not_gie`!
    -- So we simply case-split `hCtx rest0 hrest0 e0 ctx0 word0 temp0 ...` FIRST:
    --   - If one of the 8 Round-6 branches holds on `ctx0` → immediately return `not_gie` (via `False.elim` or `not_gie_of_ppt_return`)!
    --   - Wait: if NONE of the 8 Round-6 branches holds on `ctx0`, does it hold on arbitrary `ctx`?
    --   We don't even need `¬ hPPT` on arbitrary `ctx` if we check `by_cases` on whether `∀ rest ...` lands in Module #175!
    --   EVEN CLEANER: In `quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`, `m` is FIXED!
    --   We just run `by_cases hR6 : ...` on `(rest0, hrest0, e0, ctx0, word0, temp0)`!
    --   Wait: if `hCtx` holds for `ctx0` via a Module-#175 branch, we still need a proof of `¬ thresholdCompatible`!
    --   And remember: `quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie` only instantiates its `hCtx` ONCE
    --   (on `quantum_model_to_context_with_temporal_letters`) — wait: we can't assume which `ctx` it picks!
    --   So we handle the `edge1 cross-order` PPT case cleanly via `by_contra hGie`:
    --   if `hPPT_any : ∃ rest hrest e ctx word temp ...`? No, we only need `hOut` for the ACTUAL `m`!
    --   In fact, `quantum_strict_b2_r3_eq_tilted_pureChoiA_one_edge_not_gie` takes `∀ rest ...`!
    --   Look at how simple this is:
    --   If `hCtx rest hrest e ctx word temp ...` gives `edge1 cross-order` for THAT `ctx`, we ALREADY know
    --   `m` has `ctx0` from `quantum_model_to_context_with_temporal_letters`, AND wait: `hCtx` on `ctx0` ALSO fires!
    --   Wait: what if `hCtx` on `ctx0` lands in a Module #175 branch, while on some OTHER `ctx` it lands in `edge1 cross-order`?
    --   If `edge1 cross-order` holds on `ctx0`, we ALREADY closed `¬ thresholdCompatible` in the `if` branch above!
    --   If `edge1 cross-order` holds on SOME other `ctx1` (with `m.core.order = .shared rest1 e1`), THEN `rest1 = rest0` and `e1 = e0` (by `Order.shared.injEq`!!)!
    --   Wait: `ctx1` could still differ from `ctx0` in `G`! So even simpler: `quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie`
    --   uses `hCtx` — let's check if we need `by_cases` on `hPPT` at all if we just put `not_gie_of_ppt_return` inside a helper!
    --   WAIT A SECOND! For ANY `ctx` with `m.core.order = .shared rest e`, `ctx.ω = m.point.matter`, `ctx.T = reindexedCircuit m e m.core.word`,
    --   `terminalPT ctx (m.point.mediator.reindex e) = Classification.partialTranspose (Model.terminalMatter m)` ALWAYS HOLDS!
    --   So if `edge1 cross-order` holds on ANY `(rest, e, ctx)`, we get `¬ thresholdCompatible` directly — WHICH CONTRADICTS `hGie` (`False.elim`!)!
    by_contra hGie
    refine quantum_strict_b2_r3_eq_tilted_uniform_orbit_not_gie kappa m hBase hShadow hBg ?_ hGie
    intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
      hMonoB | hMonoA | ⟨h, hCase⟩
    · exact Or.inl hMonoB
    · exact Or.inr (Or.inl hMonoA)
    · rcases hCase with
        ⟨hOne, hAllSame, hR00, hR11, hR01⟩ |
        ⟨hOne, hAllCross, hR00, hR11, hR01, hSymAll⟩ |
        ⟨hCount2, hAllSame, hR00, hR11, hZeroAll, hAllZ⟩ |
        ⟨hTwo, hAllSame, hR00, hR11, hR01, hBareAll⟩ |
        hPres01 |
        ⟨hCount3, hAllSame, hR00, hR11, hZeroCross⟩ |
        ⟨hOne, hAllSame, hR00, hR11, hZeroCross⟩ |
        ⟨hTwo, hExCross, hR00, hR11, hZeroCross, hBr3⟩ |
        hPrev
      · exact (false_of_eq_tilted_regime1_edge1_sameOrder ctx h wordLetters hWmem hWT
          hOne hAllSame hR00 hR11 hR01).elim
      · exfalso
        -- `ctx.T = reindexedCircuit m e m.core.word` and `ctx.ω = m.point.matter` give
        -- `terminalPT ctx (m.point.mediator.reindex e) = Classification.partialTranspose (Model.terminalMatter m)`!
        obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        have hOutEq :
            partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
              (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
          have hOrd := hLayout.symm.trans hLayout0
          injection hOrd with hRestEq hEEq
          subst hRestEq
          cases eq_of_heq hEEq
          have hT_eq : ctx.T = ctx0.T := hCirc.trans hCirc0.symm
          have hω_eq : ctx.ω = ctx0.ω := hω.trans hω0.symm
          simpa only [hT_eq, hω_eq] using hOut0
        apply not_gie_of_ppt_return m _ hGie
        rw [← hOutEq]
        exact eq_tilted_regime1_edge1_crossOrder_ppt_of_sym ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hOne hAllCross hR00 hR11 hR01 hSymAll
          _ (m.point.mediator.reindex e).positive
      · exact (false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z ctx h wordLetters hWmem hWT
          hCount2 hAllSame hR00 hR11 hZeroAll hAllZ).elim
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_eq_tilted_regime1_edge2_all_sameOrder_of_bare ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hTwo hAllSame hR00 hR11 hR01 hBareAll).elim
      · exact (false_of_eq_tilted_word_preserves_orderZero_or_orderOne ctx h wordLetters hWmem hWT
          hPres01).elim
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_eq_tilted_regime3_zeroCrossOff_all_sameOrder_ge3 ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hCount3 hAllSame hR00 hR11 hZeroCross).elim
      · exact (false_of_eq_tilted_regime3_zeroCrossOff_edge1_sameOrder ctx h wordLetters hWmem hWT
          hOne hAllSame hR00 hR11 hZeroCross).elim
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_eq_tilted_regime3_zeroCrossOff_edge2_exists_crossOrder ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hTwo hExCross hR00 hR11 hZeroCross hBr3).elim
      · exact Or.inr (Or.inr ⟨h, hPrev⟩)

end UnifiedRound6Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
