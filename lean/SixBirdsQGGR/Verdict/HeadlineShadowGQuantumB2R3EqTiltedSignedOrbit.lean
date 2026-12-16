import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram

/-!
# Signed-Orbit Ray Transport, 100% Unconditional `PureChoiA` Branch Closure, and
Strengthened Bilinear `Z_g(O) Z_g(O')` / Zero-Off-Phase Laws for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-ORBIT-RAY-TRANSPORT`
Wave: `WAVE-20261201-EQTILTED-SIGNED-ORBIT-RAY-TRANSPORT-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, zero edits to frozen modules):

1. **Section 1 (Item 1 — Product-Ray Dephasing & Unique Cross-Order `PureChoiA` Closure):**
   Proves `product_unitary_conj_partialTranspose_posSemidef`,
   `terminalPT_singleton_ppt_of_product_ray`, and
   `terminalPT_pair_ppt_of_orthogonal_product_rays` (cross terms cancel identically under
   `partialTraceRight` whenever `u ⊥ v`, even if `u, v` land in the SAME component).
   Combines `cross_order_terminal_contradiction` (fixed-edge case) with
   `first_mark_of_component_motion` + `word_carries_ray` + Product-Ray Dephasing (moved-edge case)
   to close **all `PureChoiA` `edgeCount = 1`** (same-order AND cross-order, arbitrary Bob activity).

2. **Section 2 (Item 2 — `PureChoiA` Two-Edge & `≥ 2`-Edge Component Motion):**
   Transfers `two_edge_split_transport_impossible` directly at the `IsPureChoiA` interface
   (zero strict-tilt parameter `lamA`), proves isolated singleton transport (`tr = 1 < 2` +
   `pureChoi_input_singleton_isolated`) and inactive same-site monomial component motion via
   `kA * g`, closing **all `2 ≤ edgeCount` `PureChoiA` with active Bob**.

3. **Section 3 (Items 3a & 3b — Pauli-Cross-Product Law, Opposite-Monomial Visibility &
   100% Unconditional `PureChoiA` Master Closure):**
   - Proves `pureChoi_all_Z_blocks_implies_inactive`: any unitary `g` satisfying `IsPureChoiA H g`
     whose phase-edge Heisenberg blocks all lie in `ℂ • pauliZ` MUST be inactive
     (`HasDiagonalMediatorOrbit g`), via the Pauli cross product in `ℝ³` on `ker(ψ)`.
   - Consequently, every active `PureChoiA` Alice gate has a phase block outside `ℂ • pauliZ`,
     which via the `lamA = -1` opposite-monomial visibility test forces every Bob monomial to
     preserve the phase graph (`eq_tilted_opposite_monomial_preserves_edges_of_active_pureChoiA`)
     and hence move matching components!
   - Assembles **`quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`**, closing **100% of the
     entire `PureChoiA` branch of `V2.V.ROWS.Q.3.EQ_TILTED`** unconditionally (all `edgeCount ≥ 1`,
     same-order & cross-order, active & inactive Alice, active & inactive Bob, arbitrary finite
     nonempty `B`).

4. **Section 4 (Item 4 — Strengthened Non-`PureChoiA` Bilinear `Z_g(O) Z_g(O')` & Zero-Off-Phase Laws):**
   - Extends `eq_tilted_localA_Z_part_sq_block_diagonal` to EVERY pair `(O, O') : QMat × QMat`:
     `eq_tilted_localA_Z_part_mul_block_diagonal`,
     `eq_tilted_localA_Z_part_adj_mul_block_diagonal`, and
     `eq_tilted_localA_Z_part_cols_orthogonal` (mutually orthogonal ranges across distinct
     input matching components).
   - Proves `eq_tilted_zero_off_phase_component_projector`: even WITHOUT `IsPureChoiA`, any
     admitted Alice gate with zero off-phase blocks conjugates every component support projector
     into `(1 : QMat) ⊗ₖ Q` with `Q ∈ InStrictB2LReal h.H`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private embedMatrix embedMatrix_image embedMatrix_off_range siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  monomial_moves_components_of_opposite_tilt word_moves_whole_supports cut_of_component
  siteSupport diagonal_projector_is_support pureChoi_has_active_edge
  diagonalOrbit_of_moves_singletons moveSupport_of_monomial support_injective
  eq_of_equal_site_conjugates three_edges_have_two kron_one_left_injective
  siteBlock pure_choi_offdiag_traceless liftB_monomial_mediatorEntry B_monomial_sandwich_entry
  liftA_heisenberg_tensor_entry trace_tensor_slice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private IsolatedLabel inverse_singleton_transport pureChoi_input_singleton_isolated
  EdgeComponents PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices pairProj onSite busProj phasePair_of_card_two
  support_complement_pair conjugation_preserves_product construct_pair_ray_transport
  two_edge_split_transport_impossible pairProj_mul_of_distinct rayOuter
  tilted_same_site_moves_two_edges two_moved_edges_force_diagonal_populations from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private MatchingRayData MatchingRayData.mk EdgeData EdgeData.mk EdgeData.c
  same_order_one_edge_impossible unique_edge_data edgeCount_pos
  no_terminal_of_inactive_equatorial_ge2 cross_order_terminal_contradiction
  rayCoord rayPairing UnitRay rayIn rayIn_sandwich busObs readable_support
  rayOuter_coordinate ProductRay ProductRay.orthogonal proj supportedOn
  MarkedRay MarkedRay.other MarkedRay.unit MarkedRay.support MarkedRay.orth
  MarkedRay.frame MarkedRay.reverse
  pair_readable_reverse CarriesRay word_carries_ray first_mark_of_component_motion from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private matchingRayDataOfPureChoiA eq_tilted_pureChoiA_active_letter_moves_components
  matching_mul_off_phase_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)
private abbrev Ray (B : Type) := Bus B → ℂ

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Product-Ray Dephasing & Unconditional `PureChoiA` `edgeCount = 1` Closure -/

/-- Product-unitary conjugation `(A ⊗ₖ D) * ω * (A ⊗ₖ D)ᴴ` preserves PPT (`partialTranspose ⪰ 0`)
for every separable two-qubit state `ω`. -/
theorem product_unitary_conj_partialTranspose_posSemidef (ctx : QuantumContext B)
    (A D : QMat) :
    (Classification.partialTranspose ((A ⊗ₖ D) * ctx.ω.matrix * (A ⊗ₖ D)ᴴ)).PosSemidef := by
  let Dbar : QMat := D.map (starRingEnd ℂ)
  have hEq :
      Classification.partialTranspose ((A ⊗ₖ D) * ctx.ω.matrix * (A ⊗ₖ D)ᴴ) =
        (A ⊗ₖ Dbar) * Classification.partialTranspose ctx.ω.matrix * (A ⊗ₖ Dbar)ᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change ((A ⊗ₖ D) * ctx.ω.matrix * (A ⊗ₖ D)ᴴ) (a, d) (c, b) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Classification.partialTranspose, Dbar, Matrix.map_apply, star_mul',
      Fintype.sum_prod_type]
    have hSwap :
        (∑ a2 : Qubit, ∑ b2 : Qubit,
          (∑ a1 : Qubit, ∑ b1 : Qubit,
            A a a1 * D d b1 * ctx.ω.matrix (a1, b1) (a2, b2)) *
          ((starRingEnd ℂ) (A c a2) * (starRingEnd ℂ) (D b b2))) =
        ∑ a2 : Qubit, ∑ b1 : Qubit,
          (∑ a1 : Qubit, ∑ b2 : Qubit,
            A a a1 * (starRingEnd ℂ) (D b b2) * ctx.ω.matrix (a1, b1) (a2, b2)) *
          ((starRingEnd ℂ) (A c a2) * (starRingEnd ℂ) ((starRingEnd ℂ) (D d b1))) := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
      rw [starRingEnd_self_apply]
      ring
    exact hSwap
  rw [hEq]
  exact (Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep).mul_mul_conjTranspose_same
    (A ⊗ₖ Dbar)

private theorem partialTraceRight_product_ray_outer (ctx : QuantumContext B)
    (x y u v : Ray B) (Ax Dx Ay Dy : QMat)
    (hX : ctx.T * rayIn Path x = rayIn Path u * (Ax ⊗ₖ Dx))
    (hY : ctx.T * rayIn Path y = rayIn Path v * (Ay ⊗ₖ Dy)) :
    partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ rayOuter x y) * ctx.Tᴴ) =
      rayPairing v u • ((Ax ⊗ₖ Dx) * ctx.ω.matrix * (Ay ⊗ₖ Dy)ᴴ) := by
  have hMat :
      ctx.T * (ctx.ω.matrix ⊗ₖ rayOuter x y) * ctx.Tᴴ =
        ((Ax ⊗ₖ Dx) * ctx.ω.matrix * (Ay ⊗ₖ Dy)ᴴ) ⊗ₖ rayOuter u v := by
    calc
      ctx.T * (ctx.ω.matrix ⊗ₖ rayOuter x y) * ctx.Tᴴ
          = (ctx.T * rayIn Path x) * ctx.ω.matrix * (ctx.T * rayIn Path y)ᴴ := by
            rw [← rayIn_sandwich]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (rayIn Path u * (Ax ⊗ₖ Dx)) * ctx.ω.matrix * (rayIn Path v * (Ay ⊗ₖ Dy))ᴴ := by
            rw [hX, hY]
      _ = rayIn Path u * ((Ax ⊗ₖ Dx) * ctx.ω.matrix * (Ay ⊗ₖ Dy)ᴴ) * (rayIn Path v)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := rayIn_sandwich u v _
  rw [hMat]
  ext p q
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    rayPairing, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Singleton Product-Ray PPT Lemma:**
If a singleton coordinate ray `rayCoord t` is carried by `ProductRay ctx.T (rayCoord t) w`,
then `terminalPT ctx (Matrix.single t t 1)` is positive semidefinite. -/
theorem terminalPT_singleton_ppt_of_product_ray (ctx : QuantumContext B)
    (t : Bus B) (w : Ray B) (hw : UnitRay w) (hPR : ProductRay ctx.T (rayCoord t) w) :
    (terminalPT ctx (Matrix.single t t 1)).PosSemidef := by
  obtain ⟨A, D, _, _, hEq⟩ := hPR
  have hSingle : Matrix.single t t (1 : ℂ) = rayOuter (rayCoord t) (rayCoord t) := by
    ext a b
    simp only [Matrix.single_apply, rayOuter, Matrix.vecMulVec_apply, rayCoord,
      Pi.star_apply, Pi.single_apply]
    by_cases ha : a = t
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  rw [terminalPT, hSingle,
    partialTraceRight_product_ray_outer ctx _ _ _ _ A D A D hEq hEq, hw, one_smul]
  exact product_unitary_conj_partialTranspose_posSemidef ctx A D

/-- **Product-Ray Dephasing Lemma (Item 1 Core):**
If `(x, y)` is an orthonormal frame for `{e 0, e 1}` (`proj x + proj y = mediatorSupportProj {e 0, e 1}`)
and `ProductRay ctx.T x u`, `ProductRay ctx.T y v` with `rayPairing v u = 0` (which holds
automatically by unitarity even when `u, v` land in the SAME component!), then for EVERY
`2 × 2` PSD matrix `ρ₂ ⪰ 0`:
`partialTraceRight (T (ω ⊗ embedMatrix e ρ₂) Tᴴ) = ⟨x, ρ x⟩ • (U_x ω U_xᴴ) + ⟨y, ρ y⟩ • (U_y ω U_yᴴ)`,
so `terminalPT ctx (embedMatrix e ρ₂)` is positive semidefinite! -/
theorem terminalPT_pair_ppt_of_orthogonal_product_rays (ctx : QuantumContext B)
    (e : Qubit ↪ Bus B) (x y u v : Ray B)
    (hu : UnitRay u) (hv : UnitRay v) (huv : rayPairing v u = 0)
    (hFrame : proj x + proj y = mediatorSupportProj ({e 0, e 1} : Finset (Bus B)))
    (hX : ProductRay ctx.T x u) (hY : ProductRay ctx.T y v)
    (ρ₂ : QMat) (hρ₂ : ρ₂.PosSemidef) :
    (terminalPT ctx (embedMatrix e ρ₂)).PosSemidef := by
  obtain ⟨Ax, Dx, _, _, hTx⟩ := hX
  obtain ⟨Ay, Dy, _, _, hTy⟩ := hY
  let ρ : CMatrix (Bus B) (Bus B) := embedMatrix e ρ₂
  let P : CMatrix (Bus B) (Bus B) := mediatorSupportProj ({e 0, e 1} : Finset (Bus B))
  have hPρP : P * ρ * P = ρ := by
    ext i j
    simp only [P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ ({e 0, e 1} : Finset (Bus B))
    · by_cases hj : j ∈ ({e 0, e 1} : Finset (Bus B))
      · simp [hi, hj]
      · have hnr : j ∉ Set.range e := by
          intro ⟨q, hq⟩
          fin_cases q
          · exact hj (by rw [← hq]; simp)
          · exact hj (by rw [← hq]; simp)
        simp [hi, hj, ρ, embedMatrix_off_range e ρ₂ i j (Or.inr hnr)]
    · have hnr : i ∉ Set.range e := by
        intro ⟨q, hq⟩
        fin_cases q
        · exact hi (by rw [← hq]; simp)
        · exact hi (by rw [← hq]; simp)
      simp [hi, ρ, embedMatrix_off_range e ρ₂ i j (Or.inl hnr)]
  have hOuterQuad (a b : Ray B) :
      proj a * ρ * proj b = (star a ⬝ᵥ ρ.mulVec b) • rayOuter a b := by
    ext i j
    simp only [proj, rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hDecomp :
      ρ = (star x ⬝ᵥ ρ.mulVec x) • rayOuter x x +
          (star x ⬝ᵥ ρ.mulVec y) • rayOuter x y +
          (star y ⬝ᵥ ρ.mulVec x) • rayOuter y x +
          (star y ⬝ᵥ ρ.mulVec y) • rayOuter y y := by
    calc
      ρ = P * ρ * P := hPρP.symm
      _ = (proj x + proj y) * ρ * (proj x + proj y) := by dsimp only [P]; rw [← hFrame]
      _ = proj x * ρ * proj x + proj x * ρ * proj y + proj y * ρ * proj x + proj y * ρ * proj y := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = _ := by rw [hOuterQuad x x, hOuterQuad x y, hOuterQuad y x, hOuterQuad y y]
  have hvu_swap : rayPairing u v = 0 := by
    have h := congrArg star huv
    simp only [rayPairing, star_sum, star_mul', star_star, star_zero] at h
    change (∑ k, star (u k) * v k) = 0
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let tm (A : CMatrix (Bus B) (Bus B)) : CMatrix Path Path :=
    partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ A) * ctx.Tᴴ)
  have hLinAdd (A Bmat : CMatrix (Bus B) (Bus B)) : tm (A + Bmat) = tm A + tm Bmat := by
    ext p q
    have hK : ctx.ω.matrix ⊗ₖ (A + Bmat) = (ctx.ω.matrix ⊗ₖ A) + (ctx.ω.matrix ⊗ₖ Bmat) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    simp only [tm, hK, partialTraceRight, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Finset.sum_add_distrib]
  have hLinSmul (c : ℂ) (A : CMatrix (Bus B) (Bus B)) : tm (c • A) = c • tm A := by
    ext p q
    have hK : ctx.ω.matrix ⊗ₖ (c • A) = c • (ctx.ω.matrix ⊗ₖ A) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    simp only [tm, hK, partialTraceRight, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
  have hTerm :
      tm ρ =
        (star x ⬝ᵥ ρ.mulVec x) • ((Ax ⊗ₖ Dx) * ctx.ω.matrix * (Ax ⊗ₖ Dx)ᴴ) +
        (star y ⬝ᵥ ρ.mulVec y) • ((Ay ⊗ₖ Dy) * ctx.ω.matrix * (Ay ⊗ₖ Dy)ᴴ) := by
    conv_lhs => rw [hDecomp]
    rw [hLinAdd, hLinAdd, hLinAdd, hLinSmul, hLinSmul, hLinSmul, hLinSmul]
    dsimp only [tm]
    rw [partialTraceRight_product_ray_outer ctx x x u u Ax Dx Ax Dx hTx hTx,
      partialTraceRight_product_ray_outer ctx x y u v Ax Dx Ay Dy hTx hTy,
      partialTraceRight_product_ray_outer ctx y x v u Ay Dy Ax Dx hTy hTx,
      partialTraceRight_product_ray_outer ctx y y v v Ay Dy Ay Dy hTy hTy,
      hu, hv, huv, hvu_swap, one_smul, one_smul, zero_smul, zero_smul,
      smul_zero, smul_zero, add_zero, add_zero]
  have hρPos : ρ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian]
      ext i j
      by_cases hi : i ∈ Set.range e
      · obtain ⟨p, rfl⟩ := hi
        by_cases hj : j ∈ Set.range e
        · obtain ⟨q, rfl⟩ := hj
          simp only [ρ, Matrix.conjTranspose_apply, embedMatrix_image]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ₂.isHermitian.eq p) q
        · simp only [ρ, Matrix.conjTranspose_apply,
            embedMatrix_off_range e ρ₂ j (e p) (Or.inl hj),
            embedMatrix_off_range e ρ₂ (e p) j (Or.inr hj), star_zero]
      · simp only [ρ, Matrix.conjTranspose_apply,
          embedMatrix_off_range e ρ₂ j i (Or.inr hi),
          embedMatrix_off_range e ρ₂ i j (Or.inl hi), star_zero]
    · let w₂ : Qubit → ℂ := fun q => w (e q)
      have hEqQuad : star w ⬝ᵥ ρ.mulVec w = star w₂ ⬝ᵥ ρ₂.mulVec w₂ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        have hOutA : ∀ i : Bus B, i ∉ Finset.image e Finset.univ →
            (∑ j : Bus B, star (w i) * (ρ i j * w j)) = 0 := by
          intro i hi
          have hnr : i ∉ Set.range e := fun ⟨q, hq⟩ => hi (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
          refine Finset.sum_eq_zero fun j _ => by
            rw [show ρ i j = 0 from embedMatrix_off_range e ρ₂ i j (Or.inl hnr), zero_mul, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
          (fun i _ hi => hOutA i hi), Finset.sum_image (fun p _ q _ h => e.injective h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hOutB : ∀ j : Bus B, j ∉ Finset.image e Finset.univ →
            star (w (e p)) * (ρ (e p) j * w j) = 0 := by
          intro j hj
          have hnr : j ∉ Set.range e := fun ⟨q, hq⟩ => hj (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
          rw [show ρ (e p) j = 0 from embedMatrix_off_range e ρ₂ (e p) j (Or.inr hnr), zero_mul, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
          (fun j _ hj => hOutB j hj), Finset.sum_image (fun a _ b _ h => e.injective h)]
        refine Finset.sum_congr rfl fun q _ => by simp only [ρ, embedMatrix_image, w₂]
      rw [hEqQuad]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ₂).2 w₂
  have hxNN : (0 : ℂ) ≤ star x ⬝ᵥ ρ.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρPos).2 x
  have hyNN : (0 : ℂ) ≤ star y ⬝ᵥ ρ.mulVec y := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρPos).2 y
  change (Classification.partialTranspose (tm ρ)).PosSemidef
  rw [hTerm]
  have hPTAdd (M₁ M₂ : CMatrix Path Path) :
      Classification.partialTranspose (M₁ + M₂) =
        Classification.partialTranspose M₁ + Classification.partialTranspose M₂ := by
    ext ⟨a, b⟩ ⟨c, d⟩; rfl
  have hPTSmul (c : ℂ) (M₁ : CMatrix Path Path) :
      Classification.partialTranspose (c • M₁) = c • Classification.partialTranspose M₁ := by
    ext ⟨a, b⟩ ⟨c, d⟩; rfl
  rw [hPTAdd, hPTSmul, hPTSmul]
  exact ((product_unitary_conj_partialTranspose_posSemidef ctx Ax Dx).smul hxNN).add
    ((product_unitary_conj_partialTranspose_posSemidef ctx Ay Dy).smul hyNN)

/-- **Unique Cross-Order `PureChoiA` Edge Closure (Arbitrary Bob Activity!):**
For ANY `EquatorialTiltedMatchingContext` with `IsPureChoiA` on Alice, `edgeCount = 1`, and a
cross-order unique edge, EITHER `False` (fixed-edge contradiction via reached comparison) OR
full-cone native PPT `(terminalPT ctx ρ).PosSemidef` for EVERY PSD mediator density `ρ ⪰ 0`! -/
theorem eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (hOne : h.edgeCount = 1)
    (hCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (A : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) :
    ∀ ρ : CMatrix (Bus B) (Bus B), ρ.PosSemidef → (terminalPT ctx ρ).PosSemidef := by
  obtain ⟨c, u, v, he, hC, hOnly⟩ := unique_edge_data h hOne
  let rayData : MatchingRayData ctx := matchingRayDataOfPureChoiA h hPureA
  let ed : EdgeData ctx rayData :=
    EdgeData.mk c u v (fun eq => he (eq ▸ h.diagonal_zero u)) he hC hOnly
  let S := compSet h.H h.hermitian c
  let P := busObs (mediatorSupportProj S)
  by_cases hFixed : ∀ l ∈ word, Commute P l.toMatrix
  · exfalso
    have hAll : Commute P (localCircuit word) := by
      clear hT hWord
      induction word with
      | nil => exact Commute.one_right P
      | cons l tl ih =>
        exact (ih (fun k hk => hFixed k (List.mem_cons_of_mem l hk))).mul_right (hFixed l (by simp))
    rw [hT] at hAll
    apply cross_order_terminal_contradiction h u v he (hCross u v he) A f hCompare
    intro i j hi hj p q
    have hEntry := congrFun (congrFun hAll.eq (p, i)) (q, j)
    have hiS : i ∉ S := by simpa [S, hC] using hi
    have hjS : j ∈ S := by simpa [S, hC] using hj
    change (P * ctx.T) (p, i) (q, j) = (ctx.T * P) (p, i) (q, j) at hEntry
    have hP_diag (x y : Whole (Bus B)) :
        P x y = if x = y then (if x.2 ∈ S then (1 : ℂ) else 0) else 0 := by
      rcases x with ⟨px, ix⟩; rcases y with ⟨py, iy⟩
      simp only [P, busObs, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases hp : px = py <;> by_cases hi' : ix = iy <;> simp [hp, hi']
    have hL0 : (P * ctx.T) (p, i) (q, j) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hP_diag]
      by_cases hx : (p, i) = x
      · subst hx; simp [hiS]
      · simp [hx]
    have hR0 : (ctx.T * P) (p, i) (q, j) = ctx.T (p, i) (q, j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (q, j)]
      · rw [hP_diag]; simp [hjS]
      · intro x _ hx; rw [hP_diag, if_neg hx, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL0, hR0] at hEntry
    exact hEntry.symm
  · push_neg at hFixed
    obtain ⟨l, hl, hn⟩ := hFixed
    obtain ⟨x, hx⟩ := first_mark_of_component_motion ed l (hWord l hl) hn
    let m := (hx.2.2.2 rfl).some
    have hy : CarriesRay ed (EdgeData.c ed) (MarkedRay.other m) :=
      ⟨MarkedRay.unit m, MarkedRay.support m,
        pair_readable_reverse _ x (MarkedRay.other m) (MarkedRay.frame m) hx.2.2.1,
        fun _ => ⟨MarkedRay.reverse m hx.1 hx.2.1⟩⟩
    obtain ⟨_, pRay, hP, hp⟩ := word_carries_ray ed word hWord (EdgeData.c ed) x hx
    obtain ⟨_, qRay, hQ, hq⟩ := word_carries_ray ed word hWord (EdgeData.c ed) (MarkedRay.other m) hy
    rw [hT] at hP hQ
    have hOrth : rayPairing qRay pRay = 0 :=
      ProductRay.orthogonal (ctx.hG_unit _ ctx.hT_mem).1 hP hQ (MarkedRay.orth m)
    intro ρ hρ
    refine strictB2_matching_full_cone_ppt_of_components ctx h.H h.hermitian h.diagonal_zero
      h.kernel h.small (fun t hIso => ?_) (fun emb hEdge ρ₂ hρ₂ => ?_) ρ hρ
    · -- Singleton `t`: `compOf t ≠ c` so `CarriesRay ed (compOf t) (rayCoord t)` holds directly!
      have htc : compOf h.H h.hermitian t ≠ EdgeData.c ed := by
        intro heq
        have htMem : t ∈ compSet h.H h.hermitian c := by
          simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact heq
        rw [hC, Finset.mem_insert, Finset.mem_singleton] at htMem
        rcases htMem with htu | htv
        · rw [htu] at hIso; exact he (hIso v)
        · have hvu : h.H v u ≠ 0 := by
            have hh := congrFun (congrFun h.hermitian.eq v) u
            simpa only [Matrix.conjTranspose_apply, ← hh] using star_ne_zero.mpr he
          rw [htv] at hIso; exact hvu (hIso u)
      have htCarry : CarriesRay ed (compOf h.H h.hermitian t) (rayCoord t) := by
        refine ⟨?_, ?_, ?_, fun hEq => (htc hEq).elim⟩
        · change (∑ k, star ((rayCoord t : Ray B) k) * (rayCoord t : Ray B) k) = 1
          simp [rayCoord, Pi.single_apply]
        · intro k hk
          have hkt : k = t := by
            by_contra hne
            exact hk (show (rayCoord t : Ray B) k = 0 from by simp [rayCoord, hne])
          subst k
          simp [compSet, rayData, matchingRayDataOfPureChoiA]
        · rw [show proj (rayCoord t) = mediatorSupportProj {t} from rayOuter_coordinate t]
          exact readable_support ctx {t}
      obtain ⟨_, wRay, hW, hw⟩ := word_carries_ray ed word hWord (compOf h.H h.hermitian t) _ htCarry
      rw [hT] at hW
      exact terminalPT_singleton_ppt_of_product_ray ctx t wRay hw.1 hW
    · -- Unique phase edge `emb`: `{emb 0, emb 1} = {u, v}`!
      have hSetEq : ({emb 0, emb 1} : Finset (Bus B)) = {u, v} := by
        rcases hOnly (emb 0) (emb 1) hEdge with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · simp [h0, h1]
        · ext k; simp [h0, h1, or_comm]
      have hFrame' : proj x + proj (MarkedRay.other m) = mediatorSupportProj ({emb 0, emb 1} : Finset (Bus B)) := by
        rw [hSetEq, ← hC]
        exact MarkedRay.frame m
      exact terminalPT_pair_ppt_of_orthogonal_product_rays ctx emb x (MarkedRay.other m) pRay qRay
        hp.1 hq.1 hOrth hFrame' hP hQ ρ₂ hρ₂

/-- **Unconditional `PureChoiA` `edgeCount = 1` Literal GIE Exclusion (Same-Order AND Cross-Order,
Arbitrary Alice & Bob Activity!):** -/
theorem quantum_strict_b2_r3_eq_tilted_pureChoiA_one_edge_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g) ∧ h.edgeCount = 1) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hPureA, hOne⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨c, u, v, he, _, hOnly⟩ := unique_edge_data h hOne
  by_cases hSame : u.1 = v.1
  · have hAllSame : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = j.1 := by
      intro i j hij
      rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hSame
      · exact hSame.symm
    exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
      word hWord hT).elim
  · have hAllCross : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1 := by
      intro i j hij
      rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hSame
      · exact Ne.symm hSame
    obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
    apply not_gie_of_ppt_return m
    rw [← hOut]
    exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
      word hWord hT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive

/-! ## Section 2: `PureChoiA` Two-Edge & `≥ 2`-Edge Component Motion (Zero `lamA ≠ -1`!) -/

private theorem pureChoiA_active_isolated_support
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA H g)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g) :
    ∀ i, IsolatedLabel hH i → ∃ m, IsolatedLabel hH m ∧
      g * siteSupport {i} * gᴴ = siteSupport {m} := by
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR := mul_eq_one_comm.mp hL
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hPC := hPureA g hg
  have hPCAdj := hPureA gᴴ hAdj
  let Isolated := {i : Bus B // IsolatedLabel hH i}
  have hPre (m : Isolated) :
      ∃ i : Isolated, gᴴ * siteSupport {m.1} * g = siteSupport {i.1} := by
    have hCut : ∀ a b, (a ∈ ({m.1} : Finset (Bus B)) ↔ b ∈ ({m.1} : Finset (Bus B))) ∨
        H a b = 0 := by
      rw [← m.2]
      exact cut_of_component hH (compOf H hH m.1)
    obtain ⟨S, hS, hEq⟩ := r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2
      gᴴ hAdj hPCAdj {m.1} hCut (by rw [Finset.card_singleton]; omega)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hS.trans (Finset.card_singleton m.1))
    change gᴴ * siteSupport {m.1} * gᴴᴴ = siteSupport {i} at hEq
    have hBack := inverse_singleton_transport gᴴ (by rwa [Matrix.conjTranspose_conjTranspose]) _ _ hEq
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    exact ⟨⟨i, pureChoi_input_singleton_isolated hH hLe2 g hL hPC hAct i m.1 hBack⟩,
      by simpa only [Matrix.conjTranspose_conjTranspose] using hEq⟩
  choose f hf using hPre
  have hInj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have he : gᴴ * siteSupport {u.1} * gᴴᴴ = gᴴ * siteSupport {v.1} * gᴴᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, hf u, hf v, huv]
    have hS := support_injective gᴴ (by rwa [Matrix.conjTranspose_conjTranspose]) he
    exact Finset.singleton_inj.mp hS
  intro i hi
  obtain ⟨m, hm⟩ := (Finite.injective_iff_bijective.mp hInj).2 ⟨i, hi⟩
  have he := hf m
  rw [hm] at he
  have hBack := inverse_singleton_transport gᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
    m.1 i (by simpa only [Matrix.conjTranspose_conjTranspose] using he)
  exact ⟨m.1, m.2, by simpa only [Matrix.conjTranspose_conjTranspose] using hBack⟩

private theorem pureChoiA_alphabet_isolated_support
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA H g)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∀ i, IsolatedLabel hH i → ∃ m, IsolatedLabel hH m ∧
      g * siteSupport {i} * gᴴ = siteSupport {m} := by
  by_cases hgAct : HasDiagonalMediatorOrbit g
  · obtain ⟨u, v, x, y, he, hf, hcd⟩ := three_edges_have_two H hH hCount
    have hMono (a : SiteGate B) (ha : localLiftA a ∈ ctx.G) (hOff : HasDiagonalMediatorOrbit a) :=
      siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern u v x y he hf hcd a ha hOff
    have hProd : localLiftA (k * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hk _ hg
    have hKU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
    have hGU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split g hGU (hMono g hg hgAct)
    have hProdAct : ¬ HasDiagonalMediatorOrbit (k * g) := by
      intro hOff
      obtain ⟨σ, V, hV, hVForm⟩ := monomial_columns_of_empty_split (k * g)
        (localLiftA_unitary_left (k * g) (ctx.hG_unit _ hProd).1) (hMono _ hProd hOff)
      apply hAct (diagonalOrbit_of_moves_singletons k (mul_eq_one_comm.mp hKU) ?_)
      intro j
      let i := π.symm j
      refine ⟨σ i, ?_⟩
      have he : π i = j := π.apply_symm_apply j
      rw [← he, ← moveSupport_of_monomial g π U (fun i => mul_eq_one_comm.mp (hU i)) hForm i]
      have hMove := moveSupport_of_monomial (k * g) σ V
        (fun i => mul_eq_one_comm.mp (hV i)) hVForm i
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMove
    have hKG := pureChoiA_active_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount
      hPureA (k * g) hProd hProdAct
    have hKgAdj : localLiftA kᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hk
    intro i hi
    obtain ⟨m, hm, hMove⟩ := hKG i hi
    have hCut : ∀ a b, (a ∈ ({m} : Finset (Bus B)) ↔ b ∈ ({m} : Finset (Bus B))) ∨
        H a b = 0 := by
      rw [← hm]
      exact cut_of_component hH (compOf H hH m)
    obtain ⟨S, hS, hEq⟩ := r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2
      kᴴ hKgAdj (hPureA kᴴ hKgAdj) {m} hCut (by rw [Finset.card_singleton]; omega)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hS.trans (Finset.card_singleton m))
    change kᴴ * siteSupport {m} * kᴴᴴ = siteSupport {j} at hEq
    have hBack := inverse_singleton_transport kᴴ
      (by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hKU) _ _ hEq
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    refine ⟨j, pureChoi_input_singleton_isolated hH hLe2 k hKU (hPureA k hk) hAct j m hBack, ?_⟩
    apply eq_of_equal_site_conjugates k hKU
    rw [hBack]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMove
  · exact pureChoiA_active_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount hPureA g hg hgAct

/-- **Two-Edge `PureChoiA` Active Coordinate Transfer (Zero `lamA ≠ -1`!):**
Directly transfers `two_edge_split_transport_impossible` at the `IsPureChoiA` interface:
every active `PureChoiA` gate on a 2-edge matching moves each phase edge to a phase edge. -/
private theorem pureChoiA_two_edge_active_coordinate
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c, (compSet H hH c).card ≤ 2)
    (e f : PhasePair H hH) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (hEdges : EdgeComponents H hH = {PhasePair.comp e, PhasePair.comp f})
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA H g)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g) :
    ∃ d, (compSet H hH d).card = 2 ∧
      g * onSite (pairProj e) * gᴴ = siteSupport (compSet H hH d) := by
  have hCount : 2 ≤ (EdgeComponents H hH).card := by rw [hEdges, Finset.card_pair hef]
  have hc (a : PhasePair H hH) : (compSet H hH (PhasePair.comp a)).card = 2 := by
    rw [PhasePair.vertices a, Finset.card_pair (PhasePair.distinct a)]
  have hTwo (d : GraphComp H hH) (hd : (compSet H hH d).card = 2) :
      d = PhasePair.comp e ∨ d = PhasePair.comp f := by
    have h : d ∈ EdgeComponents H hH := by simp [EdgeComponents, hd]
    simpa [hEdges] using h
  have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUR := mul_eq_one_comm.mp hU
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hUA : gᴴᴴ * gᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hUR
  have hAdjAct : ¬ HasDiagonalMediatorOrbit gᴴ := by
    intro hOff
    have hEf : compOf H hH (PhasePair.u e) ≠ compOf H hH (PhasePair.u f) := by
      have hmem (a : PhasePair H hH) : compOf H hH (PhasePair.u a) = PhasePair.comp a :=
        (Finset.mem_filter.mp (show PhasePair.u a ∈ compSet H hH (PhasePair.comp a) by
          rw [PhasePair.vertices a]; simp)).2
      rwa [hmem, hmem]
    obtain ⟨π, U, hUnits, hForm⟩ := monomial_columns_of_empty_split gᴴ hUA
      (siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern _ _ _ _
        (PhasePair.edge e) (PhasePair.edge f) hEf gᴴ hAdj hOff)
    apply hAct (diagonalOrbit_of_moves_singletons g hUR ?_)
    intro j
    let i := π.symm j
    have h := moveSupport_of_monomial gᴴ π U (fun k => mul_eq_one_comm.mp (hUnits k)) hForm i
    have hb := inverse_singleton_transport gᴴ hUA i (π i) h
    rw [Matrix.conjTranspose_conjTranspose, show π i = j from π.apply_symm_apply j] at hb
    exact ⟨i, hb⟩
  have hIso (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) :=
    pureChoiA_alphabet_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount hPureA g hg hAct k hk
  have hCoord (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hK : kᴴ * k = 1)
      (hkAct : ¬ HasDiagonalMediatorOrbit kᴴ) (a : PhasePair H hH)
      (P : CMatrix (Bus B) (Bus B)) (hP : P * P = P) (hT : P.trace = 2)
      (d : Bus B → ℝ) (hD : P = Matrix.diagonal (fun i => (d i : ℂ)))
      (hMove : k * onSite (pairProj a) * kᴴ = onSite P) :
      ∃ b, (compSet H hH b).card = 2 ∧ k * onSite (pairProj a) * kᴴ = siteSupport (compSet H hH b) := by
    have hk' : localLiftA kᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hk
    obtain ⟨S, hS, hCard⟩ := diagonal_projector_is_support d hD hP
    have hST : S.card = 2 := by exact_mod_cast hCard.symm.trans hT
    have hMove' : k * siteSupport (compSet H hH (PhasePair.comp a)) * kᴴ = siteSupport S := by
      simpa only [hS] using hMove
    obtain ⟨b, hb, hB⟩ := support_complement_pair H hH hLe2 hDiag k hK (hPureA _ hk') hkAct a S
      hST hMove' (fun j hj => by
        obtain ⟨m, hm, he⟩ := hIso kᴴ hk' j hj
        exact ⟨m, hm, by simpa only [Matrix.conjTranspose_conjTranspose] using he⟩)
    exact ⟨b, hb, hB ▸ hMove'⟩
  obtain ⟨Q, hQ, hQH, hQI, hQT, dQ, tQ, hQForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern g hg (hPureA _ hg) _ (cut_of_component hH (PhasePair.comp e))
  obtain ⟨R, hR, hRH, hRI, hRT, dR, tR, hRForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern g hg (hPureA _ hg) _ (cut_of_component hH (PhasePair.comp f))
  obtain ⟨P, hP, hPH, hPI, hPT, dP, tP, hPForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern gᴴ hAdj (hPureA _ hAdj) _ (cut_of_component hH (PhasePair.comp e))
  change g * onSite (pairProj e) * gᴴ = onSite Q at hQ
  change g * onSite (pairProj f) * gᴴ = onSite R at hR
  change gᴴ * onSite (pairProj e) * gᴴᴴ = onSite P at hP
  have hQT' : Q.trace = 2 := by simpa [hc e] using hQT
  have hRT' : R.trace = 2 := by simpa [hc f] using hRT
  have hPT' : P.trace = 2 := by simpa [hc e] using hPT
  by_cases htQ : tQ = 0
  · exact hCoord g hg hU hAdjAct e Q hQI hQT' dQ (by simpa [htQ] using hQForm) hQ
  have hEntry (a : PhasePair H hH) : Q (PhasePair.u a) (PhasePair.v a) ≠ 0 := by
    rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
      Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge a)
  have hProd (a b : PhasePair H hH) (hab : PhasePair.comp a ≠ PhasePair.comp b) :
      (g * onSite (pairProj a) * gᴴ) * (g * onSite (pairProj b) * gᴴ) = 0 := by
    rw [conjugation_preserves_product g _ _ hU, pairProj_mul_of_distinct a b hab,
      Matrix.mul_zero, Matrix.zero_mul]
  have hNot (a : PhasePair H hH) : onSite Q * onSite (pairProj a) ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz (0, PhasePair.u a)) (0, PhasePair.v a)
    have hm : PhasePair.v a ∈ compSet H hH (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    apply hEntry a
    simpa [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kroneckerMap_apply,
      mediatorSupportProj, Matrix.mul_diagonal, hm] using he
  have hNR : tR ≠ 0 := by
    intro htR
    obtain ⟨b, hb, hRB⟩ := hCoord g hg hU hAdjAct f R hRI hRT' dR (by simpa [htR] using hRForm) hR
    have he := hProd e f hef
    rw [hQ, hRB] at he
    rcases hTwo b hb with hb' | hb'
    · exact hNot e (by simpa only [hb'] using he)
    · exact hNot f (by simpa only [hb'] using he)
  have hNP : tP ≠ 0 := by
    intro htP
    have hAct' : ¬ HasDiagonalMediatorOrbit gᴴᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hAct
    obtain ⟨d, hd, hBack⟩ := hCoord gᴴ hAdj hUA hAct' e P hPI hPT' dP
      (by simpa [htP] using hPForm) hP
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    have hF : g * siteSupport (compSet H hH d) * gᴴ = onSite (pairProj e) := by
      rw [← hBack]
      simp only [Matrix.mul_assoc, hUR, Matrix.mul_one]
      rw [← Matrix.mul_assoc g gᴴ, hUR, Matrix.one_mul]
    rcases hTwo d hd with hd' | hd'
    · rw [hd'] at hF
      have he := congrFun (congrFun (kron_one_left_injective (hQ.symm.trans hF))
        (PhasePair.u e)) (PhasePair.v e)
      exact hEntry e (by
        simpa [mediatorSupportProj, Matrix.diagonal_apply_ne _ (PhasePair.distinct e)] using he)
    · rw [hd'] at hF
      have he := hProd e f hef
      change g * onSite (pairProj f) * gᴴ = _ at hF
      rw [hQ, hF] at he
      exact hNot e he
  rw [Matrix.conjTranspose_conjTranspose] at hP
  obtain ⟨r⟩ := construct_pair_ray_transport e e f hef g hU P Q hP hQ hPH hPI hQH hQI hQT'
    dP dQ tP tQ hNP htQ hPForm hQForm
  obtain ⟨s⟩ := construct_pair_ray_transport f e f hef g hU P R hP hR hPH hPI hRH hRI hRT'
    dP dR tP tR hNP hNR hPForm hRForm
  exact (two_edge_split_transport_impossible ctx H hH hKern g hg (hPureA _ hg) hAct
    e f hef P dP tP hNP hPForm r s).elim

/-- **Unified `2 ≤ edgeCount` Same-Site `PureChoiA` Component Motion (Active AND Inactive Alice Gates!):**
Whenever `2 ≤ h.edgeCount`, Alice satisfies `IsPureChoiA h.H`, and Alice has AT LEAST ONE active
gate `kA`, EVERY admitted Alice gate `g` (active OR inactive monomial!) moves matching components. -/
theorem eq_tilted_pureChoiA_ge2_same_site_moves_components
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ h.edgeCount)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    MovesMatchingComponents h.hermitian g := by
  let V := {c : GraphComp h.H h.hermitian // (compSet h.H h.hermitian c).card = 2}
  have hEdge (p : SiteGate B) (hp : localLiftA p ∈ ctx.G) (ha : ¬ HasDiagonalMediatorOrbit p)
      (c : V) : ∃ d : V, p * siteSupport (compSet h.H h.hermitian c.1) * pᴴ =
        siteSupport (compSet h.H h.hermitian d.1) := by
    by_cases h3 : 3 ≤ h.edgeCount
    · obtain ⟨d, hdCard, hdMove⟩ :=
        eq_tilted_pureChoiA_active_letter_moves_components ctx h h3 hPureA p hp ha c.1
      exact ⟨⟨d, hdCard.trans c.2⟩, hdMove⟩
    · have hEq2 : (EdgeComponents h.H h.hermitian).card = 2 := by
        change h.edgeCount = 2; omega
      have hc : c.1 ∈ EdgeComponents h.H h.hermitian := by simp [EdgeComponents, c.2]
      have hOther : ∃ d ∈ EdgeComponents h.H h.hermitian, d ≠ c.1 := by
        by_contra! hn
        have hS : EdgeComponents h.H h.hermitian ⊆ {c.1} := fun d hd => Finset.mem_singleton.mpr (hn d hd)
        have hle := Finset.card_le_card hS
        rw [hEq2, Finset.card_singleton] at hle
        omega
      obtain ⟨d, hd, hn⟩ := hOther
      obtain ⟨e, he⟩ := phasePair_of_card_two h.H h.hermitian c.1 c.2
      obtain ⟨f, hf⟩ := phasePair_of_card_two h.H h.hermitian d (Finset.mem_filter.mp hd).2
      have hSet : EdgeComponents h.H h.hermitian = {PhasePair.comp e, PhasePair.comp f} := by
        rw [he, hf]
        apply (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) _).symm
        rw [hEq2, Finset.card_pair hn.symm]
      obtain ⟨b, hb, hMove⟩ := pureChoiA_two_edge_active_coordinate ctx h.H h.hermitian
        h.diagonal_zero h.nonzero h.kernel h.small e f (by rw [he, hf]; exact hn.symm)
        hSet hPureA p hp ha
      exact ⟨⟨b, hb⟩, by simpa only [pairProj, busProj, onSite, siteSupport, he] using hMove⟩
  have hMono (p : SiteGate B) (hp : localLiftA p ∈ ctx.G) (ho : HasDiagonalMediatorOrbit p) :
      IsR3SplitOrLocal p ∅ := by
    obtain ⟨a, b, c, d, he, hf, hcd⟩ := three_edges_have_two h.H h.hermitian hCount
    exact siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero h.kernel
      a b c d he hf hcd p hp ho
  have hAll (c : V) : ∃ d : V, g * siteSupport (compSet h.H h.hermitian c.1) * gᴴ =
      siteSupport (compSet h.H h.hermitian d.1) := by
    by_cases ho : HasDiagonalMediatorOrbit g
    · have hkU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
      have hgU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      have hkg : localLiftA (k * g) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ hk _ hg
      obtain ⟨π, U, hU, hF⟩ := monomial_columns_of_empty_split g hgU (hMono _ hg ho)
      have hkgA : ¬ HasDiagonalMediatorOrbit (k * g) := by
        intro hs
        obtain ⟨τ, D, hD, hDF⟩ := monomial_columns_of_empty_split (k * g)
          (localLiftA_unitary_left _ (ctx.hG_unit _ hkg).1) (hMono _ hkg hs)
        apply hAct (diagonalOrbit_of_moves_singletons k (mul_eq_one_comm.mp hkU) ?_)
        intro j
        let i := π.symm j
        refine ⟨τ i, ?_⟩
        rw [← show π i = j from π.apply_symm_apply j,
          ← moveSupport_of_monomial g π U (fun i => mul_eq_one_comm.mp (hU i)) hF i]
        simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
          moveSupport_of_monomial (k * g) τ D (fun i => mul_eq_one_comm.mp (hD i)) hDF i
      choose p hp using hEdge k hk hAct
      have hi : Function.Injective p := by
        intro a b hab
        have he := support_injective k hkU ((hp a).trans (by rw [hab, hp b]))
        apply Subtype.ext
        obtain ⟨i, hi⟩ := compSet_nonempty h.H h.hermitian a.1
        have hi' : i ∈ compSet h.H h.hermitian b.1 := he ▸ hi
        exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2
      obtain ⟨d, hd⟩ := hEdge _ hkg hkgA c
      obtain ⟨i, hi⟩ := (Finite.injective_iff_bijective.mp hi).2 d
      refine ⟨i, ?_⟩
      apply eq_of_equal_site_conjugates k hkU
      change k * (g * _ * gᴴ) * kᴴ = k * siteSupport (compSet h.H h.hermitian i.1) * kᴴ
      rw [hp i, hi]
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hd
    · exact hEdge g hg ho c
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨i, hi⟩ | ⟨u, v, huv, _, hUV⟩
  · have hc : compOf h.H h.hermitian i = c :=
      (Finset.mem_filter.mp (show i ∈ compSet h.H h.hermitian c by rw [hi]; simp)).2
    obtain ⟨m, hm, hMove⟩ := pureChoiA_alphabet_isolated_support ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel h.small hCount hPureA k hk hAct g hg i
      (by show compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i}; rwa [hc])
    exact ⟨compOf h.H h.hermitian m, by rw [hm, hi]; simp, by rw [hi, hm]; exact hMove⟩
  · have hc : (compSet h.H h.hermitian c).card = 2 := by rw [hUV, Finset.card_pair huv]
    obtain ⟨d, he⟩ := hAll ⟨c, hc⟩
    exact ⟨d.1, d.2.trans hc.symm, he⟩

/-- **`2 ≤ edgeCount` + `PureChoiA` + Active Bob Exclusion (Item 2 Full Transfer!):** -/
theorem eq_tilted_pureChoiA_ge2_activeB_impossible
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ h.edgeCount)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (hActB : ∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False := by
  by_cases h3 : 3 ≤ h.edgeCount
  · exact eq_tilted_pureChoiA_ge3_activeB_impossible ctx h h3 hPureA hActB word hWord hT
  · have hEq2 : (EdgeComponents h.H h.hermitian).card = 2 := by
      change h.edgeCount = 2; omega
    obtain ⟨kB, hkB, hActB'⟩ := hActB
    have hkB' : localLiftA kB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx kB).mpr hkB
    have hKern' := fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
    obtain ⟨u, v, x, y, he, hf, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount
    have hMove : ∀ l ∈ word, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWord l hl
      cases l with
      | siteA g =>
        by_cases hDiag : HasDiagonalMediatorOrbit g
        · have hOpp : localLiftB g ∈ ctx.swap.G := by
            apply (liftA_mem_swap_iff ctx.swap g).mp
            simpa only [hSwap] using hMem
          exact monomial_moves_components_of_opposite_tilt ctx.swap h.H h.hermitian
            h.diagonal_zero h.nonzero hKern' h.lamB h.hloB h.hhiB h.sliceB kB g hkB' hOpp hActB'
            (siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero
              h.kernel u v x y he hf hDiff g hMem hDiag)
        · exact eq_tilted_pureChoiA_ge2_same_site_moves_components ctx h hCount hPureA g hMem hDiag g hMem
      | siteB g =>
        have hg := (liftA_mem_swap_iff ctx g).mpr hMem
        exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
          hKern' h.small hEq2 h.lamB h.hloB h.hhiB h.sliceB kB hkB' hActB' g hg
    have hWordMem : localCircuit word ∈ ctx.G := by rw [hT]; exact ctx.hT_mem
    have hPop := two_moved_edges_force_diagonal_populations ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel hCount (localCircuit word) hWordMem
      (word_moves_whole_supports h.hermitian word hMove)
    rw [hT] at hPop
    obtain ⟨m, i, j, hij, hRead⟩ :=
      r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
    exact hRead (hPop m i j hij)

/-! ## Section 3: Pauli-Cross-Product Law, Opposite-Monomial Visibility & 100% `PureChoiA` Closure -/

private theorem pauli_mul_table :
    pauliX * pauliY = Complex.I • pauliZ ∧
    pauliY * pauliX = (-Complex.I) • pauliZ ∧
    pauliY * pauliZ = Complex.I • pauliX ∧
    pauliZ * pauliY = (-Complex.I) • pauliX ∧
    pauliZ * pauliX = Complex.I • pauliY ∧
    pauliX * pauliZ = (-Complex.I) • pauliY ∧
    pauliX * pauliX = (1 : QMat) ∧
    pauliY * pauliY = (1 : QMat) ∧
    pauliZ * pauliZ = (1 : QMat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauli_hermitian :
    pauliX.IsHermitian ∧ pauliY.IsHermitian ∧ pauliZ.IsHermitian := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private theorem qmat_pauli_decomp (O : QMat) :
    O = (((2 : ℂ)⁻¹) * (O 0 0 + O 1 1)) • (1 : QMat) +
        (((2 : ℂ)⁻¹) * (O 0 1 + O 1 0)) • pauliX +
        (((2 : ℂ)⁻¹) * Complex.I * (O 0 1 - O 1 0)) • pauliY +
        (((2 : ℂ)⁻¹) * (O 0 0 - O 1 1)) • pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, pauliZ] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

omit [Nonempty B] in
/-- **Pauli-Cross-Product Impossibility Law (Item 3b):**
If a unitary Alice gate `g` satisfies `IsPureChoiA H g` (for Hermitian `H` with `H i i = 0, H ≠ 0`)
and EVERY phase-edge Heisenberg block `siteBlock (gᴴ (O ⊗ I) g) i j` lies in `ℂ • pauliZ`,
then `g` MUST be inactive (`HasDiagonalMediatorOrbit g`)! -/
theorem pureChoi_all_Z_blocks_implies_inactive
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : SiteGate B) (hgU : gᴴ * g = 1) (hPC : IsPureChoiA H g)
    (hAllZ : ∀ (O : QMat) (i j : Bus B), H i j ≠ 0 →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = z • pauliZ) :
    HasDiagonalMediatorOrbit g := by
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  obtain ⟨i₀, j₀, hH0⟩ : ∃ i j : Bus B, H i j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hNe (Matrix.ext hc)
  have hij₀ : i₀ ≠ j₀ := fun eq => hH0 (eq ▸ hDiag i₀)
  let P (O : QMat) : SiteGate B := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let ψ (O : QMat) : ℂ := P O (0, i₀) (0, j₀) / H i₀ j₀
  have hP_one : P 1 = 1 := by
    simp only [P, Matrix.one_kronecker_one, Matrix.mul_one, hgU]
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
  -- If `ψ O = 0`, then `P O` is strictly mediator-diagonal!
  have hDiagOfZero (O : QMat) (h0 : ψ O = 0) :
      ∀ (a b : Qubit) (i j : Bus B), i ≠ j → P O (a, i) (b, j) = 0 := by
    obtain ⟨z, hz⟩ := hAllZ O i₀ j₀ hH0
    have hz00 := congrFun (congrFun hz 0) 0
    simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, mul_one] at hz00
    have hP00 : P O (0, i₀) (0, j₀) = 0 := (div_eq_zero_iff.mp h0).resolve_right hH0
    have hz0 : z = 0 := hz00.symm.trans hP00
    intro a b i j hij
    obtain ⟨d, t, ht⟩ := hPC O a b
    have hEntry (r s : Bus B) (hrs : r ≠ s) : P O (a, r) (b, s) = t * H r s := by
      simpa [P, Matrix.diagonal_apply_ne _ hrs] using congrFun (congrFun ht r) s
    have h0ab : P O (a, i₀) (b, j₀) = 0 := by
      have hab := congrFun (congrFun hz a) b
      simpa [siteBlock, hz0] using hab
    have ht0 : t = 0 := (mul_eq_zero.mp ((hEntry i₀ j₀ hij₀).symm.trans h0ab)).resolve_right hH0
    rw [hEntry i j hij, ht0, zero_mul]
  -- Product of two `ker(ψ)` matrices stays in `ker(ψ)`!
  have hKerMul (O₁ O₂ : QMat) (h1 : ψ O₁ = 0) (h2 : ψ O₂ = 0) : ψ (O₁ * O₂) = 0 := by
    have hD1 := hDiagOfZero O₁ h1
    have hD2 := hDiagOfZero O₂ h2
    have hProd0 : P (O₁ * O₂) (0, i₀) (0, j₀) = 0 := by
      rw [hP_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : i₀ = k
      · subst k; rw [hD2 q 0 i₀ j₀ hij₀, mul_zero]
      · rw [hD1 0 q i₀ k hk, zero_mul]
    simp only [ψ, hProd0, zero_div]
  -- For Hermitian `O`, `ψ O` is real!
  have hψ_real (O : QMat) (hOh : O.IsHermitian) : (ψ O).im = 0 := by
    have hPh : (P O).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, hOh.eq, Matrix.conjTranspose_one, Matrix.mul_assoc]
    obtain ⟨d, t, ht⟩ := hPC O 0 0
    have h01 : P O (0, i₀) (0, j₀) = t * H i₀ j₀ := by
      simpa [P, Matrix.diagonal_apply_ne _ hij₀] using congrFun (congrFun ht i₀) j₀
    have h10 : P O (0, j₀) (0, i₀) = t * H j₀ i₀ := by
      simpa [P, Matrix.diagonal_apply_ne _ hij₀.symm] using congrFun (congrFun ht j₀) i₀
    have hSymP : P O (0, j₀) (0, i₀) = star (P O (0, i₀) (0, j₀)) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPh.eq (0, j₀)) (0, i₀)).symm
    have hSymH : H j₀ i₀ = star (H i₀ j₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j₀) i₀).symm
    have hEq : t * star (H i₀ j₀) = star t * star (H i₀ j₀) := by
      calc
        t * star (H i₀ j₀) = t * H j₀ i₀ := by rw [hSymH]
        _ = P O (0, j₀) (0, i₀) := h10.symm
        _ = star (P O (0, i₀) (0, j₀)) := hSymP
        _ = star (t * H i₀ j₀) := by rw [h01]
        _ = star t * star (H i₀ j₀) := by rw [star_mul', mul_comm]
    have htStar : t = star t := mul_right_cancel₀ (star_ne_zero.mpr hH0) hEq
    have hψt : ψ O = t := by simp only [ψ, h01, mul_div_cancel_right₀ _ hH0]
    rw [hψt]
    have him := congrArg Complex.im htStar
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  -- Apply Pauli cross product to `(x, y, z) = (Re ψ(X), Re ψ(Y), Re ψ(Z))`!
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
      push_cast
      ring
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
  intro O a b i j hij
  have hψO : ψ O = 0 := by
    conv_lhs => rw [qmat_pauli_decomp O]
    simp only [hψ_add, hψ_smul, hψ_one, hXeq, hYeq, hZeq,
      hXYZ_zero.1, hXYZ_zero.2.1, hXYZ_zero.2.2, Complex.ofReal_zero, mul_zero, add_zero]
  exact hDiagOfZero O hψO a b i j hij

omit [Nonempty B] in
/-- Corollary: every active `PureChoiA` Alice gate `g` has an observable `O : QMat` whose phase
block on ANY phase edge `(i, j)` lies OUTSIDE `ℂ • pauliZ`! -/
theorem pureChoi_exists_phase_block_not_mem_span_pauliZ
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : SiteGate B) (hgU : gᴴ * g = 1) (hPC : IsPureChoiA H g)
    (hAct : ¬ HasDiagonalMediatorOrbit g) (i j : Bus B) (he : H i j ≠ 0) :
    ∃ O : QMat, ∀ z : ℂ,
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j ≠ z • pauliZ := by
  by_contra hc
  push_neg at hc
  apply hAct
  apply pureChoi_all_Z_blocks_implies_inactive H hH hDiag hNe g hgU hPC
  intro O r s hrs
  obtain ⟨z, hz⟩ := hc O
  have hij : i ≠ j := fun eq => he (eq ▸ hDiag i)
  have hrs' : r ≠ s := fun eq => hrs (eq ▸ hDiag r)
  refine ⟨(z / H i j) * H r s, ?_⟩
  ext a b
  obtain ⟨d, t, ht⟩ := hPC O a b
  have h1 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j a b = t * H i j := by
    simpa [siteBlock, Matrix.diagonal_apply_ne _ hij] using congrFun (congrFun ht i) j
  have h2 : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) r s a b = t * H r s := by
    simpa [siteBlock, Matrix.diagonal_apply_ne _ hrs'] using congrFun (congrFun ht r) s
  have h3 := congrFun (congrFun hz a) b
  rw [h1] at h3
  simp only [Matrix.smul_apply, smul_eq_mul] at h3 ⊢
  rw [h2]
  have htEq : t = (z / H i j) * pauliZ a b := by
    apply mul_right_cancel₀ he
    calc
      t * H i j = z * pauliZ a b := h3
      _ = (z / H i j) * pauliZ a b * H i j := by field_simp [he]
  rw [htEq]
  ring

private theorem equatorial_traceless_annihilator_mem_span_pauliZ
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : QMat) (hTr : K.trace = 0)
    (hAnn : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, (K * Y).trace = 0) :
    ∃ z : ℂ, K = z • pauliZ := by
  have hX : pauliX ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    rw [h.sliceA]; simp [pauliX]
  have hY : pauliY ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    rw [h.sliceA]; simp [pauliY]
  have h00 : K 0 0 + K 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
  have hKX : K 0 1 + K 1 0 = 0 := by
    have h0 := hAnn pauliX hX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliX, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, add_zero] at h0
    linear_combination h0
  have hKY : Complex.I * (K 0 1 - K 1 0) = 0 := by
    have h0 := hAnn pauliY hY
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliY, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero] at h0
    linear_combination h0
  have hDiff : K 0 1 - K 1 0 = 0 := (mul_eq_zero.mp hKY).resolve_left Complex.I_ne_zero
  have h01 : K 0 1 = 0 := by linear_combination ((2 : ℂ)⁻¹) * (hKX + hDiff)
  have h10 : K 1 0 = 0 := by linear_combination ((2 : ℂ)⁻¹) * (hKX - hDiff)
  have h11 : K 1 1 = -K 0 0 := by linear_combination h00
  refine ⟨K 0 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ, h01, h10, h11]

/-- **Item 3a+3b Opposite-Monomial Visibility Theorem at `lamA = -1`:**
Whenever Alice admits an active `PureChoiA` gate `g`, EVERY Bob monomial `hB` (`localLiftB hB ∈ ctx.G`)
preserves the phase graph: `h.H (π i) (π j) ≠ 0 → h.H i j ≠ 0`! -/
theorem eq_tilted_opposite_monomial_preserves_edges_of_active_pureChoiA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g hB : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB hB ∈ ctx.G)
    (hPC : IsPureChoiA h.H g) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, hB (a, m) (b, i) = if m = π i then U i a b else 0)
    (i j : Bus B) (he : h.H (π i) (π j) ≠ 0) : h.H i j ≠ 0 := by
  have hij : i ≠ j := fun eq => he (eq ▸ h.diagonal_zero (π i))
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨O, hNotZ⟩ := pureChoi_exists_phase_block_not_mem_span_pauliZ
    h.H h.hermitian h.diagonal_zero h.nonzero g hL hPC hAct (π i) (π j) he
  let K : QMat := siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (π i) (π j)
  have hTrK : K.trace = 0 :=
    pure_choi_offdiag_traceless h.H h.hermitian h.diagonal_zero h.nonzero g hL
      (mul_eq_one_comm.mp hL) hPC _ _ (π.injective.ne hij) O
  intro hz
  obtain ⟨z, hzEq⟩ := equatorial_traceless_annihilator_mem_span_pauliZ ctx h K hTrK (by
    rintro Y ⟨Z, rfl⟩
    let C := U i * Z * (U j)ᴴ
    let W := localLiftA g * localLiftB hB
    let L := Wᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
    have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (h.kernel X).mpr
      refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hz]⟩
      have hn : ¬(j = k ∧ i = k) := fun e => hij (e.2.trans e.1.symm)
      simp [X, hn]
    have hAnn := (ctx.hAnn W (ctx.hG_mul _ hg _ hh) X hx).1
    have hW : Matrix.trace (weightedBusEffect ctx.ω.matrix L * X) = 0 := by
      rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
    have hEntry : mediatorEntry L i j = K ⊗ₖ Z := by
      have hEq : L = (localLiftB hB)ᴴ *
          ((localLiftA g)ᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          localLiftB hB := by simp only [L, W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq, B_monomial_sandwich_entry _ _ π U (liftB_monomial_mediatorEntry hB π U hForm),
        liftA_heisenberg_tensor_entry]
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, C, Matrix.mul_assoc, hU, K]
      rw [← Matrix.mul_assoc (U i)ᴴ (U i), hU, Matrix.one_mul]
    have hTr : weightedBusEffect ctx.ω.matrix L i j = Matrix.trace (K * sliceA_r3 ctx.ω.matrix Z) := by
      rw [← trace_tensor_slice, ← hEntry]
      rfl
    change Matrix.trace (K * sliceA_r3 ctx.ω.matrix Z) = 0
    rw [← hTr]
    simpa only [X, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hW)
  exact hNotZ z hzEq

omit [Nonempty B] in
private theorem monomial_moves_components_of_preserves_edges
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hB : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, hB (a, m) (b, i) = if m = π i then U i a b else 0)
    (hPresBack : ∀ i j : Bus B, H (π i) (π j) ≠ 0 → H i j ≠ 0) :
    MovesMatchingComponents hH hB := by
  -- On finite `Bus B`, `H (π i) (π j) ≠ 0 → H i j ≠ 0` is an injection on the finite edge set,
  -- hence a bijection: `H (π i) (π j) ≠ 0 ↔ H i j ≠ 0`!
  let E := (Finset.univ : Finset (Bus B × Bus B)).filter (fun p => H p.1 p.2 ≠ 0)
  have hMap : ∀ p ∈ E, (π.symm p.1, π.symm p.2) ∈ E := by
    intro ⟨a, b⟩ hp
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hPresBack (π.symm a) (π.symm b) (by simpa only [Equiv.apply_symm_apply] using hp)
  have hInj : Set.InjOn (fun p : Bus B × Bus B => (π.symm p.1, π.symm p.2)) (E : Set (Bus B × Bus B)) := by
    intro p _ q _ hpq
    exact Prod.ext (π.symm.injective (congrArg Prod.fst hpq)) (π.symm.injective (congrArg Prod.snd hpq))
  have hImgEq : E.image (fun p => (π.symm p.1, π.symm p.2)) = E :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hMap p hp)
      (by rw [Finset.card_image_of_injOn hInj])
  have hPresFwd : ∀ i j : Bus B, H i j ≠ 0 → H (π i) (π j) ≠ 0 := by
    intro i j hij
    have hMem : (i, j) ∈ E := by simp [E, hij]
    rw [← hImgEq, Finset.mem_image] at hMem
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := hMem
    have ha : a = π i := by
      have h1 := congrArg Prod.fst hEq; dsimp only at h1
      exact (congrArg π h1).symm.trans (π.apply_symm_apply a) |>.symm
    have hb : b = π j := by
      have h2 := congrArg Prod.snd hEq; dsimp only at h2
      exact (congrArg π h2).symm.trans (π.apply_symm_apply b) |>.symm
    rw [← ha, ← hb]
    exact (Finset.mem_filter.mp hab).2
  have hCompIff (i j : Bus B) :
      compOf H hH (π i) = compOf H hH (π j) ↔ compOf H hH i = compOf H hH j := by
    rw [compOf_eq_iff, compOf_eq_iff]
    constructor
    · intro hPath
      have hLift : ∀ a b : Bus B, graphReach H a b → graphReach H (π.symm a) (π.symm b) := by
        intro a b hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hEdge ih =>
          refine ih.tail ⟨π.symm.injective.ne hEdge.1, ?_⟩
          exact hPresBack _ _ (by simpa only [Equiv.apply_symm_apply] using hEdge.2)
      simpa only [Equiv.symm_apply_apply] using hLift (π i) (π j) hPath
    · intro hPath
      induction hPath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hEdge ih =>
        exact ih.tail ⟨π.injective.ne hEdge.1, hPresFwd _ _ hEdge.2⟩
  intro c
  obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH c
  have hi₀c : compOf H hH i₀ = c := (Finset.mem_filter.mp hi₀).2
  let d := compOf H hH (π i₀)
  have hImgSet : (compSet H hH c).image π = compSet H hH d := by
    ext m
    simp only [Finset.mem_image, compSet, Finset.mem_filter, Finset.mem_univ, true_and, d]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hCompIff x i₀).mpr (hx.trans hi₀c.symm)
    · intro hm
      refine ⟨π.symm m, ?_, π.apply_symm_apply m⟩
      have h1 : compOf H hH (π (π.symm m)) = compOf H hH (π i₀) := by
        simpa only [Equiv.apply_symm_apply] using hm
      exact ((hCompIff _ _).mp h1).trans hi₀c
  have hCard : (compSet H hH d).card = (compSet H hH c).card := by
    rw [← hImgSet, Finset.card_image_of_injective _ π.injective]
  refine ⟨d, hCard, ?_⟩
  have hUR : ∀ i, U i * (U i)ᴴ = 1 := fun i => mul_eq_one_comm.mp (hU i)
  have hSum : ∀ S : Finset (Bus B),
      hB * siteSupport S * hBᴴ = siteSupport (S.image π) := by
    intro S
    ext ⟨a, m⟩ ⟨b, n⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteSupport, mediatorSupportProj,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
    have hL :
        (∑ p : Qubit, ∑ k : Bus B,
          (∑ q : Qubit, ∑ r : Bus B,
            hB (a, m) (q, r) * ((if q = p then (1 : ℂ) else 0) * (if r = k then (if r ∈ S then 1 else 0) else 0))) *
          star (hB (b, n) (p, k))) =
        if m = n then (if m ∈ S.image π then (if a = b then 1 else 0) else 0) else 0 := by
      have hInner (p : Qubit) (k : Bus B) :
          (∑ q : Qubit, ∑ r : Bus B,
            hB (a, m) (q, r) * ((if q = p then (1 : ℂ) else 0) * (if r = k then (if r ∈ S then 1 else 0) else 0))) =
          hB (a, m) (p, k) * (if k ∈ S then 1 else 0) := by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hr; simp [hr]
          · intro hm; exact (hm (Finset.mem_univ k)).elim
        · intro q _ hq; apply Finset.sum_eq_zero; intro r _; simp [hq]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      simp_rw [hInner, hForm]
      have hPick (p : Qubit) :
          (∑ k : Bus B,
            (if m = π k then U k a p else 0) * (if k ∈ S then (1 : ℂ) else 0) *
              star (if n = π k then U k b p else 0)) =
          (if n = m then (if π.symm m ∈ S then U (π.symm m) a p * star (U (π.symm m) b p) else 0) else 0) := by
        rw [Finset.sum_eq_single (π.symm m)]
        · rw [Equiv.apply_symm_apply]
          by_cases hnm : n = m
          · subst hnm
            by_cases hms : π.symm n ∈ S <;> simp [hms]
          · simp [hnm]
        · intro k _ hk
          have hmk : m ≠ π k := fun eq => hk (by simp [eq])
          simp [hmk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hPick]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte]
        have hMemIff : π.symm m ∈ S ↔ m ∈ S.image π := by
          constructor
          · intro hm; exact Finset.mem_image.mpr ⟨π.symm m, hm, π.apply_symm_apply m⟩
          · intro hm
            obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hm
            simpa [← hxm] using hx
        by_cases hms : π.symm m ∈ S
        · simp only [hms, hMemIff.mp hms, ↓reduceIte]
          have hUnit := congrFun (congrFun (hUR (π.symm m)) a) b
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hUnit
        · simp [hms, mt hMemIff.mpr hms]
      · simp [Ne.symm hmn, hmn]
    have hL' :
        (∑ p : Qubit, ∑ k : Bus B,
          (∑ q : Qubit, ∑ r : Bus B,
            hB (a, m) (q, r) * ((if q = p then (1 : ℂ) else 0) * (if r = k then (if r ∈ S then 1 else 0) else 0))) *
          star (hB (b, n) (p, k))) =
        (if a = b then (1 : ℂ) else 0) * (if m = n then (if m ∈ S.image π then 1 else 0) else 0) := by
      rw [hL]
      by_cases hmn : m = n
      · subst hmn; by_cases hm : m ∈ S.image π <;> by_cases hab : a = b <;> simp [hm, hab]
      · simp [hmn]
    simpa only [Fintype.sum_prod_type] using hL'
  rw [hSum, hImgSet]

/-- **`2 ≤ edgeCount` + `PureChoiA` Exclusion (BOTH Active AND Inactive Bob, Active AND Inactive Alice!):** -/
theorem eq_tilted_pureChoiA_ge2_impossible
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ h.edgeCount)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False := by
  by_cases hActB : ∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k
  · exact eq_tilted_pureChoiA_ge2_activeB_impossible ctx h hCount hPureA hActB word hWord hT
  · push_neg at hActB
    by_cases hActA : ∃ k, localLiftA k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k
    · obtain ⟨kA, hkA, hActA'⟩ := hActA
      obtain ⟨u, v, x, y, he, hf, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount
      have hKern' := fun X => (swap_kernel ctx X).trans (h.kernel X)
      have hMove : ∀ l ∈ word, match l with
          | .siteA g => MovesMatchingComponents h.hermitian g
          | .siteB g => MovesMatchingComponents h.hermitian g := by
        intro l hl
        have hMem := hWord l hl
        cases l with
        | siteA g =>
          exact eq_tilted_pureChoiA_ge2_same_site_moves_components ctx h hCount hPureA
            kA hkA hActA' g hMem
        | siteB g =>
          have hgSwap : localLiftA g ∈ ctx.swap.G := (liftA_mem_swap_iff ctx g).mpr hMem
          have hgU := localLiftA_unitary_left g (ctx.swap.hG_unit _ hgSwap).1
          have hMono := siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
            h.nonzero hKern' u v x y he hf hDiff g hgSwap (hActB g hMem)
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split g hgU hMono
          exact monomial_moves_components_of_preserves_edges h.H h.hermitian g π U hU hForm
            (eq_tilted_opposite_monomial_preserves_edges_of_active_pureChoiA ctx h kA g hkA hMem
              (hPureA kA hkA) hActA' π U hU hForm)
      have hWordMem : localCircuit word ∈ ctx.G := by rw [hT]; exact ctx.hT_mem
      have hPop := two_moved_edges_force_diagonal_populations ctx h.H h.hermitian
        h.diagonal_zero h.nonzero h.kernel hCount (localCircuit word) hWordMem
        (word_moves_whole_supports h.hermitian word hMove)
      rw [hT] at hPop
      obtain ⟨m, i, j, hij, hRead⟩ :=
        r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
      exact hRead (hPop m i j hij)
    · push_neg at hActA
      exact no_terminal_of_inactive_equatorial_ge2 h hCount hActA word hT hWord

/-- **100% UNCONDITIONAL FULL-BRANCH `PureChoiA` CLOSURE FOR `V2.V.ROWS.Q.3.EQ_TILTED`:**
Closes EVERY `EquatorialTiltedMatchingContext` model whose admitted Alice gates satisfy
`IsPureChoiA h.H` — ALL `edgeCount ≥ 1`, same-order & cross-order, active & inactive Alice,
active & inactive Bob, arbitrary finite nonempty bus `B` — with ZERO extra certificate premises! -/
theorem quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hPureA⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  by_cases hCount : 2 ≤ h.edgeCount
  · exact (eq_tilted_pureChoiA_ge2_impossible ctx h hCount hPureA word hWord hT).elim
  · have hPos := edgeCount_pos h
    have hOne : h.edgeCount = 1 := by omega
    obtain ⟨c, u, v, he, _, hOnly⟩ := unique_edge_data h hOne
    by_cases hSame : u.1 = v.1
    · have hAllSame : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = j.1 := by
        intro i j hij
        rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hSame
        · exact hSame.symm
      exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
        word hWord hT).elim
    · have hAllCross : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1 := by
        intro i j hij
        rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hSame
        · exact Ne.symm hSame
      obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      apply not_gie_of_ppt_return m
      rw [← hOut]
      exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
        word hWord hT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive

/-! ## Section 4: Strengthened Non-`PureChoiA` Bilinear `Z_g(O) Z_g(O')` & Zero-Off-Phase Laws -/

/-- **Strengthened Matching-Component Block-Diagonality of `Z_g(O) * Z_g(O')` (Item 4 Core):**
For EVERY admitted Alice gate `g` (`localLiftA g ∈ ctx.G`) and EVERY pair of observables
`O, O' : QMat`, the product `localAHeisenbergZPart g O * localAHeisenbergZPart g O'` vanishes
identically on EVERY off-phase pair `(i, j)` (`i ≠ j, h.H i j = 0`). -/
theorem eq_tilted_localA_Z_part_mul_block_diagonal (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O O' : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    (localAHeisenbergZPart g O * localAHeisenbergZPart g O') i j = 0 := by
  let P (Q : QMat) : SiteGate B := gᴴ * (Q ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hP_mul : P O * P O' = P (O * O') := by
    calc
      P O * P O' = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((g * gᴴ) * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * g := by
        simp only [P, Matrix.mul_assoc]
      _ = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by rw [hgR, Matrix.one_mul]
      _ = P (O * O') := by simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  let A (Q : QMat) : CMatrix (Bus B) (Bus B) :=
    fun r s => ((2 : ℂ)⁻¹) * (P Q (0, r) (0, s) + P Q (1, r) (1, s))
  let N01 (Q : QMat) : CMatrix (Bus B) (Bus B) := fun r s => P Q (0, r) (1, s)
  let N10 (Q : QMat) : CMatrix (Bus B) (Bus B) := fun r s => P Q (1, r) (0, s)
  let Zmat (Q : QMat) : CMatrix (Bus B) (Bus B) :=
    fun r s => ((2 : ℂ)⁻¹) * (P Q (0, r) (0, s) - P Q (1, r) (1, s))
  have hOffDecomp (Q : QMat) :
      (∀ r s, r ≠ s → h.H r s = 0 → A Q r s = 0) ∧
      (∀ r s, r ≠ s → h.H r s = 0 → N01 Q r s = 0) ∧
      (∀ r s, r ≠ s → h.H r s = 0 → N10 Q r s = 0) := by
    obtain ⟨_, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg Q
    refine ⟨?_, ?_, ?_⟩
    · intro r s hrs hHrs
      obtain ⟨z, hz⟩ := hC r s hrs
      have h00 := congrFun (congrFun hz 0) 0
      have h11 := congrFun (congrFun hz 1) 1
      simp only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h00 h11
      change ((2 : ℂ)⁻¹) * ((gᴴ * (Q ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, r) (0, s) +
        (gᴴ * (Q ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, r) (1, s)) = 0
      rw [h00, h11]; ring
    · intro r s hrs hHrs
      obtain ⟨z, hz⟩ := hC r s hrs
      have h01 := congrFun (congrFun hz 0) 1
      simpa only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero] using h01
    · intro r s hrs hHrs
      obtain ⟨z, hz⟩ := hC r s hrs
      have h10 := congrFun (congrFun hz 1) 0
      simpa only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero] using h10
  have hId : (P O * P O') (0, i) (0, j) + (P O * P O') (1, i) (1, j) =
      2 * (A O * A O') i j + 2 * (Zmat O * Zmat O') i j +
      (N01 O * N10 O') i j + (N10 O * N01 O') i j := by
    have hSum :
        (P O * P O') (0, i) (0, j) + (P O * P O') (1, i) (1, j) =
          ∑ k : Bus B,
            (P O (0, i) (0, k) * P O' (0, k) (0, j) + P O (0, i) (1, k) * P O' (1, k) (0, j) +
             P O (1, i) (0, k) * P O' (0, k) (1, j) + P O (1, i) (1, k) * P O' (1, k) (1, j)) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hSum]
    simp only [Matrix.mul_apply, A, Zmat, N01, N10, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hLHS0 : (P O * P O') (0, i) (0, j) + (P O * P O') (1, i) (1, j) = 0 := by
    rw [hP_mul]
    have hAOO := (hOffDecomp (O * O')).1 i j hij hOff
    change ((2 : ℂ)⁻¹) * (P (O * O') (0, i) (0, j) + P (O * O') (1, i) (1, j)) = 0 at hAOO
    exact (mul_eq_zero.mp hAOO).resolve_left (by norm_num)
  have hAA : (A O * A O') i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small (A O) (A O')
      (hOffDecomp O).1 (hOffDecomp O').1 i j hij hOff
  have h0110 : (N01 O * N10 O') i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small (N01 O) (N10 O')
      (hOffDecomp O).2.1 (hOffDecomp O').2.2 i j hij hOff
  have h1001 : (N10 O * N01 O') i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small (N10 O) (N01 O')
      (hOffDecomp O).2.2 (hOffDecomp O').2.1 i j hij hOff
  rw [hLHS0, hAA, h0110, h1001] at hId
  have h2Z : (2 : ℂ) * (Zmat O * Zmat O') i j = 0 := by linear_combination -hId
  exact (mul_eq_zero.mp h2Z).resolve_left (by norm_num)

omit [Nonempty B] in
theorem localAHeisenbergZPart_conjTranspose (g : SiteGate B) (O : QMat) :
    (localAHeisenbergZPart g O)ᴴ = localAHeisenbergZPart g Oᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, localAHeisenbergZPart, star_mul', star_sub]
  have hAdj : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ =
      gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  have h0 : star ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, j) (0, i)) =
      (gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, i) (0, j) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAdj (0, i)) (0, j)
  have h1 : star ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, j) (1, i)) =
      (gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, i) (1, j) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAdj (1, i)) (1, j)
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [h0, h1, h2]

/-- **Adjoint Bilinear Orthogonality (`Z_g(O)ᴴ * Z_g(O')` Matching-Block Diagonal):**
Immediate consequence of `eq_tilted_localA_Z_part_mul_block_diagonal` and
`localAHeisenbergZPart_conjTranspose`. -/
theorem eq_tilted_localA_Z_part_adj_mul_block_diagonal (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O O' : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    ((localAHeisenbergZPart g O)ᴴ * localAHeisenbergZPart g O') i j = 0 := by
  rw [localAHeisenbergZPart_conjTranspose]
  exact eq_tilted_localA_Z_part_mul_block_diagonal ctx h g hg Oᴴ O' i j hij hOff

/-- **Mutual Column-Range Orthogonality Across Distinct Matching Components:**
For EVERY admitted Alice gate `g`, EVERY pair of vertices `i, j` in distinct matching components
(`i ≠ j, h.H i j = 0`), and ALL observables `O, O' : QMat`, the `i`-th column of `Z_g(O)` is
orthogonal in `ℂ^{Bus B}` to the `j`-th column of `Z_g(O')`! -/
theorem eq_tilted_localA_Z_part_cols_orthogonal (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O O' : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    (∑ k : Bus B, star (localAHeisenbergZPart g O k i) * localAHeisenbergZPart g O' k j) = 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
    eq_tilted_localA_Z_part_adj_mul_block_diagonal ctx h g hg O O' i j hij hOff

/-- **Zero-Off-Phase Alice Component-Projector Law (Even WITHOUT `IsPureChoiA`!):**
If an admitted Alice gate `g` lies in Regime 1 of `eq_tilted_localA_off_phase_order_dichotomy`
(zero off-phase Heisenberg blocks on `g`), then for EVERY matching component `c`, `g` conjugates
`siteSupport (compSet c)` into `(1 : QMat) ⊗ₖ Q` for a Hermitian idempotent `Q ∈ InStrictB2LReal h.H`
of trace `(compSet c).card`! -/
theorem eq_tilted_zero_off_phase_component_projector (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroOff : ∀ (O : QMat) (i j : Bus B), i ≠ j → h.H i j = 0 →
      (fun a b : Qubit =>
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0)
    (c : GraphComp h.H h.hermitian) :
    ∃ Q : CMatrix (Bus B) (Bus B),
      g * siteSupport (compSet h.H h.hermitian c) * gᴴ = (1 : QMat) ⊗ₖ Q ∧
      Q.IsHermitian ∧ Q * Q = Q ∧
      Q.trace = ((compSet h.H h.hermitian c).card : ℂ) ∧
      InStrictB2LReal h.H Q := by
  let S := compSet h.H h.hermitian c
  let P := siteSupport S
  let R := g * P * gᴴ
  have hL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUR : g * gᴴ = 1 := mul_eq_one_comm.mp hL
  -- Step 1: `P` commutes with `gᴴ (O ⊗ I) g` for EVERY `O : QMat`, hence `R` commutes with `O ⊗ I`!
  have hCommP (O : QMat) :
      P * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) =
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * P := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hPdiag (x y : Qubit × Bus B) :
        P x y = if x = y then (if x.2 ∈ S then (1 : ℂ) else 0) else 0 := by
      rcases x with ⟨px, ix⟩; rcases y with ⟨py, iy⟩
      simp only [P, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases hp : px = py <;> by_cases hi : ix = iy <;> simp [hp, hi]
    have hLmul : (P * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) (a, i) (b, j) =
        (if i ∈ S then (1 : ℂ) else 0) *
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (a, i)]
      · rw [hPdiag]; simp
      · intro x _ hx; rw [hPdiag, if_neg (Ne.symm hx), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRmul : ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * P) (a, i) (b, j) =
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j) *
          (if j ∈ S then (1 : ℂ) else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (b, j)]
      · rw [hPdiag]; simp
      · intro x _ hx; rw [hPdiag, if_neg hx, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLmul, hRmul]
    by_cases hCut : i ∈ S ↔ j ∈ S
    · by_cases hi : i ∈ S
      · simp [hi, hCut.mp hi]
      · simp [hi, mt hCut.mpr hi]
    · have hij : i ≠ j := fun eq => hCut (by simp [eq])
      have hOff : h.H i j = 0 := (cut_of_component h.hermitian c i j).resolve_left hCut
      have hZ : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j) = 0 :=
        congrFun (congrFun (hZeroOff O i j hij hOff) a) b
      rw [hZ, mul_zero, zero_mul]
  have hCommR (O : QMat) :
      R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R := by
    calc
      R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
          = g * (P * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ := by
            simp only [R, Matrix.mul_assoc, hUR, Matrix.mul_one]
      _ = g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * P) * gᴴ := by
            rw [hCommP O]
      _ = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R := by
            simp only [R, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, hUR, Matrix.one_mul]
  -- Step 2: Commutant of `M_2(ℂ) ⊗ I` is `I ⊗ M_{|M|}(ℂ)`!
  let Q : CMatrix (Bus B) (Bus B) := fun i j => R (0, i) (0, j)
  have hR_eq : R = (1 : QMat) ⊗ₖ Q := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Q]
    have hE (p q : Qubit) :
        R (p, i) (q, j) = if p = q then R (0, i) (0, j) else 0 := by
      have hC := congrFun (congrFun (hCommR (Matrix.single 0 p 1)) (0, i)) (q, j)
      have hMulL (x y : Qubit × Bus B) (O : QMat) :
          (R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) x y = ∑ r : Qubit, R x (r, y.2) * O r y.1 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single y.2]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hMulR (x y : Qubit × Bus B) (O : QMat) :
          ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R) x y = ∑ r : Qubit, O x.1 r * R (r, x.2) y := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single x.2]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hk)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hMulL, hMulR] at hC
      simp only [Matrix.single_apply, Fin.sum_univ_two] at hC
      by_cases hpq : p = q
      · subst hpq
        fin_cases p <;> simp_all
      · fin_cases p <;> fin_cases q <;> simp_all
    rw [hE a b]
    by_cases hab : a = b <;> simp [hab]
  -- Step 3: `Q` inherits Hermitian, idempotent, trace `= S.card`, and `InStrictB2LReal h.H Q`!
  have hPH : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [P, siteSupport, mediatorSupportProj, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, star_mul']
    by_cases hab : b = a <;> by_cases hij : j = i
    · subst hab; subst hij; by_cases hi : j ∈ S <;> simp [hi]
    · simp [hij, Ne.symm hij]
    · simp [hab, Ne.symm hab]
    · simp [hab, Ne.symm hab]
  have hPsq : P * P = P := by
    simp only [P, siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      mediatorSupportProj, Matrix.diagonal_mul_diagonal]
    congr 2; funext k; by_cases hk : k ∈ S <;> simp [hk]
  have hRH : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH.eq,
      Matrix.mul_assoc]
  have hRsq : R * R = R := by
    calc
      R * R = g * (P * ((gᴴ * g) * P)) * gᴴ := by simp only [R, Matrix.mul_assoc]
      _ = g * (P * P) * gᴴ := by rw [hL, Matrix.one_mul]
      _ = R := by rw [hPsq]
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have h0 := congrFun (congrFun hRH.eq (0, i)) (0, j)
    simpa only [hR_eq, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul] using h0
  have hQsq : Q * Q = Q := by
    have h0 : (1 : QMat) ⊗ₖ (Q * Q) = (1 : QMat) ⊗ₖ Q := by
      rw [← hR_eq, ← hRsq, hR_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact kron_one_left_injective h0
  have hQtr : Q.trace = (S.card : ℂ) := by
    have hTrR : R.trace = P.trace := by
      dsimp only [R]
      rw [Matrix.trace_mul_cycle, hL, Matrix.one_mul]
    have hTrL : R.trace = 2 * Q.trace := by
      rw [hR_eq, Matrix.trace_kronecker]
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      rw [hT1]
    have hTrP : P.trace = 2 * (S.card : ℂ) := by
      simp only [P, siteSupport, Matrix.trace_kronecker, mediatorSupportProj,
        Matrix.trace_diagonal, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      rw [hT1]
    have hEq : (2 : ℂ) * Q.trace = 2 * (S.card : ℂ) := by rw [← hTrL, hTrR, hTrP]
    exact mul_left_cancel₀ (by norm_num) hEq
  have hQL : InStrictB2LReal h.H Q := by
    -- `Q` is orthogonal to `InQuantumShadowKernel` because `localLiftA gᴴ ∈ ctx.G` and
    -- `localLiftA (1 ⊗ Q) = (localLiftA g) * (1 ⊗ P_S) * (localLiftA g)ᴴ`!
    have hAnnQ : ∀ X : CMatrix (Bus B) (Bus B), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        (Q * X).trace = 0 := by
      intro X hX
      have hgAdj : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ hg
      have hPop := (ctx.hAnn (localLiftA gᴴ) hgAdj X hX).2
      have hSumS : ∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace = 0 :=
        Finset.sum_eq_zero fun j _ => hPop j
      have hEqSum :
          (∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = (Q * X).trace := by
        have hEach (j : Bus B) :
            (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace =
              (((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace := by
          rw [compressedEffect_trace_duality]
        simp_rw [hEach, ← Matrix.trace_sum, ← Matrix.sum_mul]
        have hSumProj :
            (∑ j ∈ S, ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ))) =
              (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S := by
          ext ⟨p1, i1⟩ ⟨p2, i2⟩
          simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.single_apply, mediatorSupportProj, Matrix.diagonal_apply]
          by_cases hp : p1 = p2
          · subst hp
            by_cases hi : i1 = i2
            · subst hi
              by_cases hS : i1 ∈ S
              · rw [Finset.sum_eq_single i1]
                · simp [hS]
                · intro j _ hji; simp [hji]
                · intro hm; exact (hm hS).elim
              · simp only [if_neg hS, one_mul, ↓reduceIte]
                exact Finset.sum_eq_zero fun j hj => by
                  have hji : j ≠ i1 := fun eq => hS (eq ▸ hj)
                  simp [hji]
            · simp only [↓reduceIte, one_mul, hi]
              exact Finset.sum_eq_zero fun j _ => by
                by_cases h1 : j = i1
                · subst h1; simp [hi]
                · simp [h1]
          · simp [hp]
        rw [hSumProj]
        have hConjLift :
            (localLiftA gᴴ)ᴴ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) * localLiftA gᴴ =
              (1 : CMatrix Path Path) ⊗ₖ Q := by
          have hLP : (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S = localLiftA P := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
              HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, P, siteSupport]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hLQ : (1 : CMatrix Path Path) ⊗ₖ Q = localLiftA R := by
            rw [hR_eq]
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
              HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          rw [hLP, hLQ, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
            Matrix.conjTranspose_conjTranspose, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
            ← HeadlineShadowGQFTExclusion.localLiftA_mul]
        calc
          (((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) *
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace
              = (((localLiftA gᴴ)ᴴ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) *
                  localLiftA gᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
                rw [← Matrix.mul_assoc _ (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)),
                  Matrix.trace_mul_comm _ (localLiftA gᴴ)ᴴ]
                simp only [Matrix.mul_assoc]
          _ = (((1 : CMatrix Path Path) ⊗ₖ Q) * (ctx.ω.matrix ⊗ₖ X)).trace := by rw [hConjLift]
          _ = (ctx.ω.matrix ⊗ₖ (Q * X)).trace := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = ctx.ω.matrix.trace * (Q * X).trace := Matrix.trace_kronecker _ _
          _ = (Q * X).trace := by rw [ctx.ω.trace_one, one_mul]
      exact hEqSum.symm.trans hSumS
    -- Convert Hermitian + orthogonal to `ker(H)` into `InStrictB2LReal h.H Q`!
    have hOrth : ∀ X : CMatrix (Bus B) (Bus B),
        (∀ i, X i i = 0) → (h.H * X).trace = 0 → (Q * X).trace = 0 :=
      fun X hd htr => hAnnQ X ((h.kernel X).mpr ⟨hd, htr⟩)
    obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
      by_contra hc; push_neg at hc; exact h.nonzero (Matrix.ext hc)
    have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
    let c₀ : ℂ := Q u₀ v₀ / h.H u₀ v₀
    have hc₀_real : c₀.im = 0 := by
      have hQ10 : Q v₀ u₀ = star (Q u₀ v₀) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq v₀) u₀).symm
      have hH10 : h.H v₀ u₀ = star (h.H u₀ v₀) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v₀) u₀).symm
      let Xq : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single u₀ v₀ 1 - star (h.H u₀ v₀) • Matrix.single v₀ u₀ 1
      have hXq_diag : ∀ k, Xq k k = 0 := by
        intro k
        simp only [Xq, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases h1 : u₀ = k
        · subst h1; simp [huv₀.symm]
        · by_cases h2 : v₀ = k
          · subst h2; simp [huv₀]
          · simp [h1, h2]
      have hXq_H : (h.H * Xq).trace = 0 := by
        simp only [Xq, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, hH10]
        ring
      have hXq_Q := hOrth Xq hXq_diag hXq_H
      simp only [Xq, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, hQ10] at hXq_Q
      have hStarEq : star c₀ = c₀ := by
        simp only [c₀, star_div₀]
        have hEq : star (Q u₀ v₀) * h.H u₀ v₀ = Q u₀ v₀ * star (h.H u₀ v₀) := by
          linear_combination hXq_Q
        have hHstar : star (h.H u₀ v₀) ≠ 0 := star_ne_zero.mpr hH0
        rw [div_eq_div_iff hHstar hH0]
        exact hEq
      have him := congrArg Complex.im hStarEq
      rw [Complex.star_def, Complex.conj_im] at him
      linarith
    refine ⟨fun i => (Q i i).re, c₀.re, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, h.diagonal_zero, mul_zero, add_zero]
      have him : (Q i i).im = 0 := by
        have hEq := congrFun (congrFun hQH.eq i) i
        simp only [Matrix.conjTranspose_apply] at hEq
        have h1 := congrArg Complex.im hEq
        rw [Complex.star_def, Complex.conj_im] at h1
        linarith
      exact Complex.ext rfl him
    · simp only [if_neg hij, zero_add]
      have hc₀Eq : (c₀.re : ℂ) = c₀ := Complex.ext rfl hc₀_real.symm
      rw [hc₀Eq]
      let Xc : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i 1 - h.H i j • Matrix.single v₀ u₀ 1
      have hXc_diag : ∀ k, Xc k k = 0 := by
        intro k
        simp only [Xc, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h1 : ¬(j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
        have h2 : ¬(v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
        simp [h1, h2]
      have hXc_H : (h.H * Xc).trace = 0 := by
        simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
        ring
      have hXc_Q := hOrth Xc hXc_diag hXc_H
      simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hXc_Q
      dsimp only [c₀]
      field_simp [hH0]
      linear_combination hXc_Q
  exact ⟨Q, hR_eq, hQH, hQsq, hQtr, hQL⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
