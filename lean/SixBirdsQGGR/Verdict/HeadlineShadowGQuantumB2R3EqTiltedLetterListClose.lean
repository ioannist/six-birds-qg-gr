import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture

/-!
# Literal `wordLetters` + `temporalLetters` Closures, Universal `D * g` `orderProj 0` Pullback,
Non-`PureChoiA` Opposite-Monomial Preservation, Regime-1 `edgeCount ≥ 3` Non-`Z` Closure (Zero
Active-Bob), Same-Order-Pair Clock Transport, and Regime-1 `edgeCount = 2` Cross-Order `D * gA`
Elimination for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202B-EQTILTED-LETTER-LIST-CLOSURE-NEON`

Strictly additive thin child module importing frozen Module #162
(`HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture.lean`) ONLY, across arbitrary finite nonempty
bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream modules,
ZERO extra axioms:

1. **Section 1 — Universal Clock-Difference Nonvanishing, `D * g` `orderProj 0` Pullback Laws
   (ALL Regimes 1/2/3; ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`), & Literal `temporalLetters`
   Non-Factorizability:**
   - `exists_sliceA_clockDiffB_ne_zero` & `exists_sliceB_clockDiffA_ne_zero`: in EVERY
     `QuantumContext B` (via `2 × 2` unitary spectral decomposition + `ctx.hTO_not_prop` +
     `ctx.hTO_not_same_ray_A/B`), there exists `O_B` with
     `sliceA_r3 ctx.ω.matrix ((ctx.LB 0)ᴴ * O_B * ctx.LB 0 - (ctx.LB 1)ᴴ * O_B * ctx.LB 1) ≠ 0`
     (and symmetrically on `ctx.swap`).
   - `eq_tilted_localA_orderProj0_pullback_in_L_complex` &
     `eq_tilted_localB_orderProj0_pullback_in_L_complex`: for EVERY admitted Alice gate `gA ∈ ctx.G`
     (and symmetrically Bob gate `gB ∈ ctx.G`), the clock-difference weighted pullback of
     `orderProj 0` lies in `InStrictB2LComplex h.H`.
   - `temporalLetters_exists_nonfactorized_siteB` & `temporalLetters_exists_nonfactorized_siteA`:
     actively consumes the literal `temporalLetters` list from
     `quantum_model_to_context_with_temporal_letters`, proving `temporalLetters` cannot consist
     solely of opposite-site letters and tensor-factorized `V ⊗ₖ P` same-site letters.

2. **Section 2 — Universal All-Monomial-Word & Both-Inactive `edgeCount ≥ 2` Closure (`False`,
   ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`!):**
   - `localCircuit_monomial_product_form`, `false_of_strict_b2_all_letters_monomial`, and
     `false_of_eq_tilted_ge2_both_inactive`: any arbitrary-length `wordLetters` whose letters are
     all `IsMonomialSiteGate` evaluates to a product-unitary bus-monomial operator `∑_r (U_r ⊗ V_r)
     ⊗ E_{π(r), r}` whose compressed effects `D_k(T)` are 100% diagonal, contradicting `h.nonzero`!

3. **Section 3 — Non-`PureChoiA` Opposite-Monomial Preservation & Regime-1 `edgeCount ≥ 3` Non-`Z`
   Closure (`False`, Dropping `activeBob` From Module #162 Section 3!):**
   - `eq_tilted_nonZ_alice_block_every_edge_nonZ` &
     `eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice`: ANY single off-diagonal Alice
     Heisenberg block outside `ℂ • pauliZ` (ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`!) propagates to
     every phase edge and forces EVERY monomial Bob gate in `ctx.G` to preserve `H` and satisfy
     `MovesMatchingComponents h.H gB`.
   - `eq_tilted_zeroOffPhase_ge3_alice_moves_components_of_nonZ_alice` &
     `false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive`: under `ZeroOffPhaseA`
     and `3 ≤ edgeCount`, Finset intersection `S_c ∩ d_u = {u}` forces any edge-splitting Alice gate
     to be monomial on `{i, j}`, contradicting `ZeroOffPhaseA` on `gA₀ * gAᴴ ∈ ctx.G`! Closes ALL
     `3 ≤ edgeCount` Regime-1 instances with active Bob, OR non-`Z` Alice block, OR inactive Alice.

4. **Section 4 — Universal Same-Order-Pair Clock Transport (ALL Regimes 1/2/3) & Regime-1
   `edgeCount = 2` Cross-Order `D * gA` `λ ≠ 0` Elimination (`False`!):**
   - `eq_tilted_same_order_pair_phase_diff_clock_transport`: for ANY admitted Alice gate `gA` and
     any two directed phase edges `(i, j), (u₀, v₀)` with `(i.1, j.1) = (u₀.1, v₀.1)`, either their
     `z/H` ratios agree or `(ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ∈ ℂ • pauliZ`.
   - `eq_tilted_zeroOffPhase_ge2_singletons_monomial`: at `2 ≤ edgeCount`, `Tr(Q_s) = 1 < 2`
     already forces `λ = 0` on every singleton component.
   - `eq_tilted_zeroOffPhase_edge2_crossOrder_lam_zero`: at `edgeCount = 2` with two cross-order
     edges and `ctx.LB 0 * ω_B * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * ω_B * (ctx.LB 1)ᴴ`, `W = D * localLiftA gA`
     on the cross-component ray `rayOuter s.v0 r.v0` forces `U_B * ω_B * U_Bᴴ = ω_B`, eliminating
     `λ ≠ 0` (even on the single-gate-invisible sharpness witness `gA_ixyz`!) and closing active-Bob
     and non-`Z` Alice `edgeCount = 2` cross-order instances to `False`!

5. **Section 5 — Unified Round-4 Consumer (`quantum_strict_b2_r3_eq_tilted_letter_list_not_gie`):**
   - Actively passes BOTH literal `wordLetters` AND `temporalLetters` into the unified exclusion
     composing Sections 1–4 with frozen Module #162 and Module #157.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  word_moves_whole_supports siteSupport diagonal_projector_is_support
  siteBlock liftB_monomial_mediatorEntry B_monomial_sandwich_entry
  liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective
  three_edges_have_two support_injective moveSupport_of_monomial
  diagonalOrbit_of_moves_singletons from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private EdgeComponents PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices pairProj onSite phasePair_of_card_two
  conjugation_preserves_product construct_pair_ray_transport PairRayTransport
  cross_component_rays_in_shadow pairProj_mul_of_distinct rayOuter
  tilted_same_site_moves_two_edges inverse_singleton_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private monomial_moves_components_of_preserves_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open private siteSupport_singleton_eq_implies_monomial_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private clock_on_coordinate_ray from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinal
open private unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private rayIn rayIn_heisenberg_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Universal Clock-Difference Nonvanishing, `D * g` `orderProj 0` Pullback & Literal
`temporalLetters` Non-Factorizability -/

section ClockDiffAndTemporalLetters

/-- Every `2 × 2` complex unitary matrix `U` not proportional to `1` has two distinct eigenvalues
with an orthonormal eigenbasis. -/
private theorem unitary_qubit_orthonormal_eigenbasis (U : QMat)
    (hUL : Uᴴ * U = 1) (hNotScalar : ∀ μ : ℂ, U ≠ μ • 1) :
    ∃ (μ : Qubit → ℂ) (v : Qubit → Qubit → ℂ),
      μ 0 ≠ μ 1 ∧
      (∀ i, star (μ i) * μ i = 1) ∧
      (∀ i j, (∑ b : Qubit, star (v i b) * v j b) = if i = j then 1 else 0) ∧
      (∀ i, U.mulVec (v i) = μ i • v i) := by
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  -- Construct an eigenvalue `μ₀` via the explicit quadratic root of `det (U - λ I) = 0`.
  let trU : ℂ := U 0 0 + U 1 1
  let detU : ℂ := U 0 0 * U 1 1 - U 0 1 * U 1 0
  let disc : ℂ := (U 0 0 - U 1 1) ^ 2 + 4 * U 0 1 * U 1 0
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = disc := by
    obtain ⟨r, hr2⟩ := IsAlgClosed.exists_pow_nat_eq disc (by norm_num : 0 < 2)
    exact ⟨r, by simpa [pow_two] using hr2⟩
  let μ0 : ℂ := (trU + r) / 2
  have hChar : (U 0 0 - μ0) * (U 1 1 - μ0) - U 0 1 * U 1 0 = 0 := by
    have h4 : 4 * ((U 0 0 - μ0) * (U 1 1 - μ0) - U 0 1 * U 1 0) = r * r - disc := by
      dsimp only [μ0, trU, disc]
      ring
    rw [hr, sub_self] at h4
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  -- Produce a nonzero eigenvector `w0` for `μ0`.
  have hExVec : ∃ w : Qubit → ℂ, (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ U.mulVec w = μ0 • w := by
    by_cases h01 : U 0 1 ≠ 0
    · refine ⟨fun b => if b = 0 then U 0 1 else μ0 - U 0 0, Or.inl h01, ?_⟩
      ext b; fin_cases b
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte,
          show (1 : Qubit) ≠ 0 by decide, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte,
          show (1 : Qubit) ≠ 0 by decide, Pi.smul_apply, smul_eq_mul]
        linear_combination -hChar
    · push_neg at h01
      by_cases h10 : U 1 0 ≠ 0
      · refine ⟨fun b => if b = 0 then μ0 - U 1 1 else U 1 0, Or.inr h10, ?_⟩
        ext b; fin_cases b
        · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte,
            show (1 : Qubit) ≠ 0 by decide, Pi.smul_apply, smul_eq_mul]
          rw [h01] at hChar ⊢
          linear_combination -hChar
        · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte,
            show (1 : Qubit) ≠ 0 by decide, Pi.smul_apply, smul_eq_mul]; ring
      · push_neg at h10
        -- `U` is diagonal, so `e₀` is already an eigenvector with eigenvalue `U 0 0`.
        have hEq0 : (U 0 0 - μ0) * (U 1 1 - μ0) = 0 := by simpa [h01, h10] using hChar
        rcases mul_eq_zero.mp hEq0 with hA | hB
        · have hμ : U 0 0 = μ0 := sub_eq_zero.mp hA
          refine ⟨fun b => if b = 0 then 1 else 0, Or.inl one_ne_zero, ?_⟩
          ext b; fin_cases b
          · simp [Fin.zero_eta, Matrix.mulVec, dotProduct, hμ]
          · simp [Fin.mk_one, Matrix.mulVec, dotProduct, h10]
        · have hμ : U 1 1 = μ0 := sub_eq_zero.mp hB
          refine ⟨fun b => if b = 0 then 0 else 1, Or.inr one_ne_zero, ?_⟩
          ext b; fin_cases b
          · simp [Fin.zero_eta, Matrix.mulVec, dotProduct, h01]
          · simp [Fin.mk_one, Matrix.mulVec, dotProduct, hμ]
  obtain ⟨w, hwNz, hwEig⟩ := hExVec
  -- Normalize `w` to unit vector `v0`.
  let n2 : ℝ := Complex.normSq (w 0) + Complex.normSq (w 1)
  have hn2_pos : 0 < n2 := by
    rcases hwNz with h0 | h1
    · have hp : 0 < Complex.normSq (w 0) := Complex.normSq_pos.mpr h0
      have hnn : 0 ≤ Complex.normSq (w 1) := Complex.normSq_nonneg _
      linarith
    · have hp : 0 < Complex.normSq (w 1) := Complex.normSq_pos.mpr h1
      have hnn : 0 ≤ Complex.normSq (w 0) := Complex.normSq_nonneg _
      linarith
  let nrm : ℝ := Real.sqrt n2
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hn2_pos
  have hnrm_ne : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnrm_pos.ne'
  let v0 : Qubit → ℂ := fun b => ((nrm : ℂ)⁻¹) * w b
  let v1 : Qubit → ℂ := fun b => if b = 0 then -(star (v0 1)) else star (v0 0)
  have hv0_norm : (∑ b : Qubit, star (v0 b) * v0 b) = 1 := by
    have hStarMul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hInv : star ((nrm : ℂ)⁻¹) = (nrm : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    simp only [Fin.sum_univ_two, v0, star_mul', hInv]
    have hRe : ((nrm : ℂ)⁻¹) * (star (w 0) * w 0 + star (w 1) * w 1) * ((nrm : ℂ)⁻¹) = 1 := by
      rw [hStarMul (w 0), hStarMul (w 1)]
      have hSum : (Complex.normSq (w 0) : ℂ) + (Complex.normSq (w 1) : ℂ) = (nrm : ℂ) * (nrm : ℂ) := by
        norm_cast
        exact (Real.mul_self_sqrt hn2_pos.le).symm
      rw [hSum]
      field_simp [hnrm_ne]
    linear_combination hRe
  have hv1_norm : (∑ b : Qubit, star (v1 b) * v1 b) = 1 := by
    simp only [Fin.sum_univ_two, v1, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide,
      star_neg, star_star, neg_mul, mul_neg, neg_neg]
    have h0 := hv0_norm
    simp only [Fin.sum_univ_two] at h0
    linear_combination h0
  have hv01_orth : (∑ b : Qubit, star (v0 b) * v1 b) = 0 := by
    simp only [Fin.sum_univ_two, v1, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide]
    ring
  have hv10_orth : (∑ b : Qubit, star (v1 b) * v0 b) = 0 := by
    simp only [Fin.sum_univ_two, v1, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide,
      star_neg, star_star]
    ring
  have hv0_eig : U.mulVec v0 = μ0 • v0 := by
    ext b
    have hEq := congrFun hwEig b
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hEq ⊢
    simp only [v0]
    linear_combination ((nrm : ℂ)⁻¹) * hEq
  -- Because `U` is unitary, `U v1` is orthogonal to `U v0 = μ0 v0`, hence parallel to `v1`!
  have hInnerPres (x y : Qubit → ℂ) :
      (∑ b : Qubit, star ((U.mulVec x) b) * (U.mulVec y) b) =
        ∑ b : Qubit, star (x b) * y b := by
    have hLHS : (∑ b : Qubit, star ((U.mulVec x) b) * (U.mulVec y) b) =
        ∑ a : Qubit, ∑ c : Qubit, star (x a) * ((Uᴴ * U) a c) * y c := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul']
      ring
    rw [hLHS, hUL]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [Matrix.one_apply_ne (Ne.symm hca)]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  have hμ0_unit : star μ0 * μ0 = 1 := by
    have h0 := hInnerPres v0 v0
    rw [hv0_eig, hv0_norm] at h0
    have hL : (∑ b : Qubit, star ((μ0 • v0) b) * (μ0 • v0) b) =
        (star μ0 * μ0) * (∑ b : Qubit, star (v0 b) * v0 b) := by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hv0_norm, mul_one] at h0
    exact h0
  have hμ0_ne : μ0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hμ0_unit; exact zero_ne_one hμ0_unit
  have hUv1_orth : (∑ b : Qubit, star (v0 b) * (U.mulVec v1) b) = 0 := by
    have h0 := hInnerPres v0 v1
    rw [hv0_eig, hv01_orth] at h0
    have hL : (∑ b : Qubit, star ((μ0 • v0) b) * (U.mulVec v1) b) =
        star μ0 * (∑ b : Qubit, star (v0 b) * (U.mulVec v1) b) := by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hL] at h0
    exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hμ0_ne)
  let μ1 : ℂ := ∑ b : Qubit, star (v1 b) * (U.mulVec v1) b
  -- Expand `U.mulVec v1` in the orthonormal basis `{v0, v1}`:
  have hBasisExp (z : Qubit → ℂ) :
      z = (∑ b : Qubit, star (v0 b) * z b) • v0 + (∑ b : Qubit, star (v1 b) * z b) • v1 := by
    ext k
    have h0 := hv0_norm
    simp only [Fin.sum_univ_two] at h0
    fin_cases k
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, v1,
        ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, star_neg, star_star]
      linear_combination (z 0) * (-h0)
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, v1,
        ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, star_neg, star_star]
      linear_combination (z 1) * (-h0)
  have hv1_eig : U.mulVec v1 = μ1 • v1 := by
    have hExp := hBasisExp (U.mulVec v1)
    rw [hUv1_orth, zero_smul, zero_add] at hExp
    exact hExp
  have hμ1_unit : star μ1 * μ1 = 1 := by
    have h0 := hInnerPres v1 v1
    rw [hv1_eig, hv1_norm] at h0
    have hL : (∑ b : Qubit, star ((μ1 • v1) b) * (μ1 • v1) b) =
        (star μ1 * μ1) * (∑ b : Qubit, star (v1 b) * v1 b) := by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hv1_norm, mul_one] at h0
    exact h0
  have hNeq : μ0 ≠ μ1 := by
    intro hEq
    apply hNotScalar μ0
    ext a b
    let eb : Qubit → ℂ := fun j => if j = b then 1 else 0
    have hcol : U.mulVec eb = μ0 • eb := by
      have hE := hBasisExp eb
      conv_lhs => rw [hE]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv0_eig, hv1_eig, ← hEq]
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hEk := congrFun hE k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEk
      linear_combination μ0 * hEk.symm
    have ha := congrFun hcol a
    simp only [Matrix.mulVec, dotProduct, eb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply] at ha ⊢
    exact ha
  let μ : Qubit → ℂ := fun i => if i = 0 then μ0 else μ1
  let v : Qubit → Qubit → ℂ := fun i => if i = 0 then v0 else v1
  refine ⟨μ, v, hNeq, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hμ0_unit
    · exact hμ1_unit
  · intro i j; fin_cases i <;> fin_cases j
    · simpa [v] using hv0_norm
    · simpa [v] using hv01_orth
    · simpa [v] using hv10_orth
    · simpa [v] using hv1_norm
  · intro i; fin_cases i
    · exact hv0_eig
    · exact hv1_eig

/-- **UNIVERSAL CLOCK-DIFFERENCE NONVANISHING (ALICE SLICE, EVERY `QuantumContext B`!):**
From `ctx.hTO_not_prop.2` and `ctx.hTO_not_same_ray_B` alone, there exists a Bob observable
`O_B : QMat` such that `sliceA_r3 ctx.ω.matrix ((ctx.LB 0)ᴴ * O_B * ctx.LB 0 - (ctx.LB 1)ᴴ * O_B * ctx.LB 1) ≠ 0`. -/
theorem exists_sliceA_clockDiffB_ne_zero (ctx : QuantumContext B) :
    ∃ O_B : QMat,
      sliceA_r3 ctx.ω.matrix
        ((ctx.LB 0)ᴴ * O_B * ctx.LB 0 - (ctx.LB 1)ᴴ * O_B * ctx.LB 1) ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  -- Step 1: `(1 ⊗ LB 0) * ω * (1 ⊗ LB 0)ᴴ = (1 ⊗ LB 1) * ω * (1 ⊗ LB 1)ᴴ`.
  let U : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hUL : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 1) (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).2, Matrix.one_mul,
      (ctx.hLB_unit 0).1]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hNotScalar : ∀ μ : ℂ, U ≠ μ • 1 := by
    intro μ hEq
    apply ctx.hTO_not_prop.2 μ
    calc
      ctx.LB 0 = ctx.LB 1 * U := by
        simp only [U, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * (μ • 1) := by rw [hEq]
      _ = μ • ctx.LB 1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  -- Entrywise equality `(1 ⊗ U) * ω * (1 ⊗ U)ᴴ = ω` from `hAll`:
  have hCommU : ((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ U)ᴴ = ctx.ω.matrix := by
    have hEqLB : ∀ O_B : QMat, ∀ a b : Qubit,
        ∑ p : Qubit, ∑ q : Qubit,
          (((ctx.LB 0)ᴴ * O_B * ctx.LB 0) q p - ((ctx.LB 1)ᴴ * O_B * ctx.LB 1) q p) *
            ctx.ω.matrix (a, p) (b, q) = 0 := by
      intro O_B a b
      have h0 := congrFun (congrFun (hAll O_B) a) b
      simp only [sliceA_r3, Matrix.sub_apply, Matrix.zero_apply] at h0
      simpa only [mul_comm] using h0
    have hMatEq :
        ((1 : QMat) ⊗ₖ ctx.LB 0) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ ctx.LB 0)ᴴ =
        ((1 : QMat) ⊗ₖ ctx.LB 1) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ ctx.LB 1)ᴴ := by
      ext ⟨a, r⟩ ⟨b, s⟩
      have h0 := hEqLB (Matrix.single s r (1 : ℂ)) a b
      have hSub :
          (∑ p : Qubit, ∑ q : Qubit,
            ((ctx.LB 0)ᴴ * Matrix.single s r (1 : ℂ) * ctx.LB 0) q p * ctx.ω.matrix (a, p) (b, q)) -
          (∑ p : Qubit, ∑ q : Qubit,
            ((ctx.LB 1)ᴴ * Matrix.single s r (1 : ℂ) * ctx.LB 1) q p * ctx.ω.matrix (a, p) (b, q)) = 0 := by
        simp only [← Finset.sum_sub_distrib, ← sub_mul]
        exact h0
      have hDirect (c : Qubit) :
          (((1 : QMat) ⊗ₖ ctx.LB c) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ ctx.LB c)ᴴ) (a, r) (b, s) =
          ∑ p : Qubit, ∑ q : Qubit,
            ((ctx.LB c)ᴴ * Matrix.single s r (1 : ℂ) * ctx.LB c) q p * ctx.ω.matrix (a, p) (b, q) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two,
          ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
        fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
          simp <;> ring
      rw [hDirect 0, hDirect 1]
      exact sub_eq_zero.mp hSub
    calc
      ((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ U)ᴴ
          = ((1 : QMat) ⊗ₖ (ctx.LB 1)ᴴ) *
              (((1 : QMat) ⊗ₖ ctx.LB 0) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ ctx.LB 0)ᴴ) *
              ((1 : QMat) ⊗ₖ ctx.LB 1) := by
            simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ (ctx.LB 1)ᴴ), ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = ((1 : QMat) ⊗ₖ (ctx.LB 1)ᴴ) *
            (((1 : QMat) ⊗ₖ ctx.LB 1) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ ctx.LB 1)ᴴ) *
            ((1 : QMat) ⊗ₖ ctx.LB 1) := by rw [hMatEq]
      _ = ctx.ω.matrix := by
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ (ctx.LB 1)ᴴ), ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, (ctx.hLB_unit 1).1, Matrix.one_kronecker_one, Matrix.one_mul,
              Matrix.mul_one]
  -- Step 2: Diagonalize `U` via `unitary_qubit_orthonormal_eigenbasis` and contradict `hTO_not_same_ray_B`!
  obtain ⟨μ, v, hμNe, hμUnit, hvOrth, hvEig⟩ := unitary_qubit_orthonormal_eigenbasis U hUL hNotScalar
  let σ : Qubit → QMat := fun i a b =>
    ∑ p : Qubit, ∑ q : Qubit, star (v i p) * ctx.ω.matrix (a, p) (b, q) * v i q
  have hσPSD (i : Qubit) : (σ i).PosSemidef := by
    let P : CMatrix Path Qubit := fun ab c => if ab.1 = c then v i ab.2 else 0
    have hEq : σ i = Pᴴ * ctx.ω.matrix * P := by
      ext a b
      simp only [σ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, P,
        Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    rw [hEq]
    exact ctx.ω.positive.conjTranspose_mul_mul_same P
  -- Off-diagonal blocks in the `{v 0, v 1}` basis vanish because `μ 0 * star (μ 1) ≠ 1`!
  have hCrossZero (i j : Qubit) (hij : i ≠ j) (a b : Qubit) :
      (∑ p : Qubit, ∑ q : Qubit, star (v i p) * ctx.ω.matrix (a, p) (b, q) * v j q) = 0 := by
    let S : ℂ := ∑ p : Qubit, ∑ q : Qubit, star (v i p) * ctx.ω.matrix (a, p) (b, q) * v j q
    have hUeigStar (k : Qubit) (p : Qubit) :
        (∑ r : Qubit, star (v k r) * U r p) = μ k * star (v k p) := by
      have h1 : (Uᴴ.mulVec (v k)) p = star (μ k) * v k p := by
        have hEq : Uᴴ.mulVec (U.mulVec (v k)) = Uᴴ.mulVec (μ k • v k) := congrArg Uᴴ.mulVec (hvEig k)
        rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec, Matrix.mulVec_smul] at hEq
        have hp := congrFun hEq p
        simp only [Pi.smul_apply, smul_eq_mul] at hp
        have hMul := congrArg (star (μ k) * ·) hp
        dsimp only at hMul
        rw [← mul_assoc, hμUnit k, one_mul] at hMul
        exact hMul.symm
      have hStar := congrArg star h1
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star] at hStar
      simpa only [mul_comm] using hStar
    have hEigS : (μ i * star (μ j)) * S = S := by
      have hLHS :
          S = ∑ r : Qubit, ∑ s : Qubit,
            star (v i r) * (((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ U)ᴴ) (a, r) (b, s) *
              v j s := by
        simp only [S, hCommU]
      have hExpand (r s : Qubit) :
          (((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ U)ᴴ) (a, r) (b, s) =
            ∑ p : Qubit, ∑ q : Qubit, U r p * ctx.ω.matrix (a, p) (b, q) * star (U s q) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two, ite_mul,
          one_mul, zero_mul]
        fin_cases a <;> fin_cases b <;> simp <;> ring
      simp_rw [hExpand] at hLHS
      have hSwap :
          (∑ r : Qubit, ∑ s : Qubit,
            star (v i r) * (∑ p : Qubit, ∑ q : Qubit,
              U r p * ctx.ω.matrix (a, p) (b, q) * star (U s q)) * v j s) =
          ∑ p : Qubit, ∑ q : Qubit,
            (∑ r : Qubit, star (v i r) * U r p) * ctx.ω.matrix (a, p) (b, q) *
              star (∑ s : Qubit, star (v j s) * U s q) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]
        ring
      rw [hSwap] at hLHS
      simp_rw [hUeigStar] at hLHS
      have hPull :
          (∑ p : Qubit, ∑ q : Qubit,
            (μ i * star (v i p)) * ctx.ω.matrix (a, p) (b, q) * star (μ j * star (v j q))) =
          (μ i * star (μ j)) * S := by
        simp only [S, star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hPull] at hLHS
      exact hLHS.symm
    have hFactorNe : μ i * star (μ j) - 1 ≠ 0 := by
      intro h1
      have hEq1 : μ i * star (μ j) = 1 := sub_eq_zero.mp h1
      have hEqμ : μ i = μ j := by
        calc
          μ i = (μ i * star (μ j)) * μ j := by
            rw [mul_assoc, hμUnit j, mul_one]
          _ = 1 * μ j := by rw [hEq1]
          _ = μ j := one_mul _
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    exact (mul_eq_zero.mp (show (μ i * star (μ j) - 1) * S = 0 by linear_combination hEigS)).resolve_left hFactorNe
  -- Reconstruct `ctx.ω.matrix = ∑ i, σ i ⊗ₖ vecMulVec (v i) (star (v i))` via completeness of `{v 0, v 1}`!
  have hCompl (p q : Qubit) : (∑ i : Qubit, v i p * star (v i q)) = if p = q then 1 else 0 := by
    let V : QMat := fun r c => v c r
    have hVL : Vᴴ * V = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.one_apply]
      exact hvOrth i j
    have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hVL
    have h := congrFun (congrFun hVR p) q
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.one_apply] using h
  have hDecomp :
      ctx.ω.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) := by
    ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hDouble :
        ctx.ω.matrix (a, r) (b, s) =
          ∑ i : Qubit, ∑ j : Qubit,
            (∑ p : Qubit, ∑ q : Qubit, star (v i p) * ctx.ω.matrix (a, p) (b, q) * v j q) *
              (v i r * star (v j s)) := by
      have hId :
          (∑ i : Qubit, ∑ j : Qubit,
            (∑ p : Qubit, ∑ q : Qubit, star (v i p) * ctx.ω.matrix (a, p) (b, q) * v j q) *
              (v i r * star (v j s))) =
          ∑ p : Qubit, ∑ q : Qubit,
            (∑ i : Qubit, v i r * star (v i p)) * ctx.ω.matrix (a, p) (b, q) *
              (∑ j : Qubit, v j q * star (v j s)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hId]
      simp_rw [hCompl]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro q _ hqs; simp [hqs]
        · intro hm; exact (hm (Finset.mem_univ s)).elim
      · intro p _ hpr; refine Finset.sum_eq_zero fun q _ => ?_; simp [Ne.symm hpr]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    rw [hDouble]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hCrossZero i j (Ne.symm hji) a b, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  -- Contradict `ctx.hTO_not_same_ray_B`!
  refine ctx.hTO_not_same_ray_B σ v hσPSD hDecomp fun i => ⟨μ i, ?_⟩
  calc
    (ctx.LB 0).mulVec (v i)
        = (ctx.LB 1 * U).mulVec (v i) := by
          simp only [U, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul]
    _ = (ctx.LB 1).mulVec (U.mulVec (v i)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (ctx.LB 1).mulVec (μ i • v i) := by rw [hvEig i]
    _ = μ i • (ctx.LB 1).mulVec (v i) := Matrix.mulVec_smul _ _ _

/-- **UNIVERSAL CLOCK-DIFFERENCE NONVANISHING (BOB SLICE, EVERY `QuantumContext B`!):**
Symmetric counterpart of `exists_sliceA_clockDiffB_ne_zero` via `ctx.swap`. -/
theorem exists_sliceB_clockDiffA_ne_zero (ctx : QuantumContext B) :
    ∃ O_A : QMat,
      sliceA_r3 ctx.swap.ω.matrix
        ((ctx.LA 0)ᴴ * O_A * ctx.LA 0 - (ctx.LA 1)ᴴ * O_A * ctx.LA 1) ≠ 0 :=
  exists_sliceA_clockDiffB_ne_zero ctx.swap

omit [Fintype B] [Nonempty B] in
private theorem sharedTemporalOp_entry (LA LB : Qubit → QMat)
    (p q : Path) (m1 m2 : Bus B) :
    sharedTemporalOp (B := B) LA LB (p, m1) (q, m2) =
      if m1 = m2 then (LA m1.1 ⊗ₖ LB m1.1) p q else 0 := by
  simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  by_cases hm : m1 = m2
  · subst hm
    rcases qubit_eq_zero_or_one m1.1 with hc | hc <;> simp [hc]
  · simp [hm]

omit [Nonempty B] in
/-- Entrywise conjugation of `((1 ⊗ₖ B_mat) ⊗ₖ M_bus)` by `localLiftA gA`:
`mediatorEntry ((localLiftA gA)ᴴ * ((1 ⊗ₖ B_mat) ⊗ₖ M_bus) * localLiftA gA) i j = siteBlock (gAᴴ * (1 ⊗ₖ M_bus) * gA) i j ⊗ₖ B_mat`. -/
private theorem localLiftA_conj_kron_bus
    (gA : SiteGate B) (B_mat : QMat) (M_bus : CMatrix (Bus B) (Bus B)) (i j : Bus B) :
    mediatorEntry ((localLiftA gA)ᴴ * (((1 : QMat) ⊗ₖ B_mat) ⊗ₖ M_bus) * localLiftA gA) i j =
      siteBlock (gAᴴ * ((1 : QMat) ⊗ₖ M_bus) * gA) i j ⊗ₖ B_mat := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [mediatorEntry, Matrix.kroneckerMap_apply, siteBlock]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hInner (x : Path) (k : Bus B) :
      ((localLiftA gA)ᴴ * (((1 : QMat) ⊗ₖ B_mat) ⊗ₖ M_bus)) ((a1, b1), i) (x, k) =
        B_mat b1 x.2 * ∑ r : Bus B, star (gA (x.1, r) (a1, i)) * M_bus r k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hY (y : Path) :
        (∑ r : Bus B, (localLiftA gA)ᴴ ((a1, b1), i) (y, r) *
          (((1 : QMat) ⊗ₖ B_mat) ⊗ₖ M_bus) (y, r) (x, k)) =
        if y = (x.1, b1) then B_mat b1 x.2 * ∑ r : Bus B, star (gA (x.1, r) (a1, i)) * M_bus r k
        else 0 := by
      rcases y with ⟨ya, yb⟩
      by_cases hy : (ya, yb) = (x.1, b1)
      · rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
        simp only [↓reduceIte, Matrix.conjTranspose_apply,
          HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply_eq, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      · simp only [if_neg hy]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp only [Matrix.conjTranspose_apply,
          HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        by_cases h1 : yb = b1
        · subst h1
          have h2 : ya ≠ x.1 := fun h => hy (by rw [h])
          simp [h2]
        · simp [h1]
    simp_rw [hY]
    rw [Finset.sum_eq_single (x.1, b1)]
    · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hInner]
  rw [Fintype.sum_prod_type]
  simp_rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b2]
  · simp only [↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xa _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hL : (gAᴴ * ((1 : QMat) ⊗ₖ M_bus)) (a1, i) (xa, k) =
        ∑ r : Bus B, star (gA (xa, r) (a1, i)) * M_bus r k := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single xa]
      · refine Finset.sum_congr rfl fun r _ => by
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      · intro ya _ hya; refine Finset.sum_eq_zero fun r _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hya]
      · intro hm; exact (hm (Finset.mem_univ xa)).elim
    rw [hL]; ring
  · intro xb _ hxb; refine Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun k _ => by simp [hxb]
  · intro hm; exact (hm (Finset.mem_univ b2)).elim

private theorem localA_orderProj0_pullback_in_L
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (O_B : QMat) :
    let ΔB : QMat := (ctx.LB 0)ᴴ * O_B * ctx.LB 0 - (ctx.LB 1)ᴴ * O_B * ctx.LB 1
    let YB : QMat := sliceA_r3 ctx.ω.matrix ΔB
    let P0g : SiteGate B := gAᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * gA
    InStrictB2L H (fun i j => (siteBlock P0g i j * YB).trace) := by
  intro ΔB YB P0g
  let M : CMatrix (Bus B) (Bus B) := fun i j => (siteBlock P0g i j * YB).trace
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W := D * localLiftA gA
  have hWmem : W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem _ hgA
  let L : Gate (Bus B) := Wᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
  have hDpull :
      Dᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
        ((1 : QMat) ⊗ₖ ((ctx.LB 1)ᴴ * O_B * ctx.LB 1)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) +
        ((1 : QMat) ⊗ₖ ΔB) ⊗ₖ orderProj (B := B) 0 := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hDentry (x y : Whole (Bus B)) :
        D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 :=
      sharedTemporalOp_entry ctx.LA ctx.LB x.1 y.1 x.2 y.2
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hSumR :
        (∑ p : Path, ∑ k : Bus B,
          (Dᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, k) *
            D (p, k) ((a2, b2), m2)) =
        ∑ p : Path,
          (Dᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) *
            (ctx.LA m2.1 ⊗ₖ ctx.LB m2.1) p (a2, b2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single m2]
      · rw [hDentry]; simp
      · intro k _ hkm; rw [hDentry]; simp [hkm]
      · intro hm; exact (hm (Finset.mem_univ m2)).elim
    rw [hSumR]
    have hMid (p : Path) :
        (Dᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
          if m1 = m2 then
            ∑ q : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) (a1, b1) q *
              ((1 : QMat) ⊗ₖ O_B) q p
          else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single m1]
        · simp only [Matrix.conjTranspose_apply, hDentry, ↓reduceIte, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, mul_one, star_mul']
        · intro k _ hkm
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkm, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ m1)).elim
      · simp only [if_neg hm]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = m2
        · subst hk
          simp only [Matrix.conjTranspose_apply, hDentry, if_neg (Ne.symm hm), star_zero, zero_mul]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk, mul_zero]
    simp_rw [hMid]
    by_cases hm : m1 = m2
    · subst hm
      simp only [↓reduceIte]
      have hProd :
          (∑ p : Path,
            (∑ q : Path, ((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) (a1, b1) q * ((1 : QMat) ⊗ₖ O_B) q p) *
              (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) p (a2, b2)) =
          (((ctx.LA m1.1)ᴴ ⊗ₖ (ctx.LB m1.1)ᴴ) * ((1 : QMat) ⊗ₖ O_B) *
            (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1)) (a1, b1) (a2, b2) := by
        simp only [Matrix.mul_apply]
      rw [hProd, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        (ctx.hLA_unit m1.1).1]
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
        Matrix.diagonal_apply_eq, ↓reduceIte, mul_one]
      rcases qubit_eq_zero_or_one m1.1 with hc | hc
      · rw [hc]; simp only [↓reduceIte, mul_one, ΔB, Matrix.sub_apply]
        by_cases ha : a1 = a2 <;> simp [ha]
      · rw [hc]; simp only [show (1 : Qubit) ≠ 0 by decide, ↓reduceIte, mul_zero, add_zero]
    · simp only [if_neg hm, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero, orderProj,
        Matrix.diagonal_apply_ne _ hm, add_zero]
  have hLAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hMedOff (i j : Bus B) (hij : i ≠ j) : mediatorEntry L i j = siteBlock P0g i j ⊗ₖ ΔB := by
    have hLsplit :
        L = (localLiftA gA)ᴴ *
              (((1 : QMat) ⊗ₖ ((ctx.LB 1)ᴴ * O_B * ctx.LB 1)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              localLiftA gA +
            (localLiftA gA)ᴴ * (((1 : QMat) ⊗ₖ ΔB) ⊗ₖ orderProj (B := B) 0) * localLiftA gA := by
      calc
        L = (localLiftA gA)ᴴ * (Dᴴ * (((1 : QMat) ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) *
              localLiftA gA := by simp only [L, W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hDpull, Matrix.mul_add, Matrix.add_mul]
    rw [hLsplit]
    have hMedAdd (X Y : Gate (Bus B)) : mediatorEntry (X + Y) i j = mediatorEntry X i j + mediatorEntry Y i j := by
      ext p q; rfl
    rw [hMedAdd, localLiftA_conj_kron_bus, localLiftA_conj_kron_bus]
    have hZero1 : siteBlock (gAᴴ * ((1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) i j = 0 := by
      rw [Matrix.one_kronecker_one, Matrix.mul_one, hLAU]
      ext a b; simp [siteBlock, hij]
    rw [hZero1, Matrix.zero_kronecker, zero_add]
  have hOrth : ∀ X : CMatrix (Bus B) (Bus B),
      (∀ i, X i i = 0) → (H * X).trace = 0 → (M * X).trace = 0 := by
    intro X hXd hXH
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (hKern X).mpr ⟨hXd, hXH⟩
    have hAnn := (ctx.hAnn W hWmem X hXker).1
    have hW0 : (weightedBusEffect ctx.ω.matrix L * X).trace = 0 := by
      rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
    have hEqOff (i j : Bus B) (hij : i ≠ j) :
        weightedBusEffect ctx.ω.matrix L i j = M i j := by
      have hTr : weightedBusEffect ctx.ω.matrix L i j =
          (siteBlock P0g i j * sliceA_r3 ctx.ω.matrix ΔB).trace := by
        rw [← trace_tensor_slice, ← hMedOff i j hij]
        rfl
      exact hTr
    have hTrEq : (M * X).trace = (weightedBusEffect ctx.ω.matrix L * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; rw [hXd i, mul_zero, mul_zero]
      · rw [hEqOff i j hij]
    rw [hTrEq, hW0]
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, H u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hNe (Matrix.ext hc)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ hDiag u₀)
  refine ⟨fun i => M i i, M u₀ v₀ / H u₀ v₀, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [hDiag]; rfl
  · simp only [if_neg hij, zero_add]
    let Xc : CMatrix (Bus B) (Bus B) :=
      H u₀ v₀ • Matrix.single j i 1 - H i j • Matrix.single v₀ u₀ 1
    have hXc_diag : ∀ k, Xc k k = 0 := by
      intro k
      simp only [Xc, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬(j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      have h2 : ¬(v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
      simp [h1, h2]
    have hXc_H : (H * Xc).trace = 0 := by
      simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
    have hXc_M := hOrth Xc hXc_diag hXc_H
    simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hXc_M
    field_simp [hH0]
    linear_combination hXc_M

/-- **UNIVERSAL `D * gA` `orderProj 0` PULLBACK LAW (ALL REGIMES 1/2/3; ZERO `PureChoiA`,
ZERO `ZeroOffPhaseA`!):** -/
theorem eq_tilted_localA_orderProj0_pullback_in_L_complex
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (O_B : QMat) :
    let ΔB : QMat := (ctx.LB 0)ᴴ * O_B * ctx.LB 0 - (ctx.LB 1)ᴴ * O_B * ctx.LB 1
    let YB : QMat := sliceA_r3 ctx.ω.matrix ΔB
    let P0g : SiteGate B := gAᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * gA
    InStrictB2L h.H (fun i j => (siteBlock P0g i j * YB).trace) :=
  localA_orderProj0_pullback_in_L ctx h.H h.diagonal_zero h.nonzero h.kernel gA hgA O_B

/-- **UNIVERSAL `D * gB` `orderProj 0` PULLBACK LAW (SYMMETRIC BOB VERSION via `ctx.swap`):** -/
theorem eq_tilted_localB_orderProj0_pullback_in_L_complex
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) (O_A : QMat) :
    let ΔA : QMat := (ctx.LA 0)ᴴ * O_A * ctx.LA 0 - (ctx.LA 1)ᴴ * O_A * ctx.LA 1
    let YA : QMat := sliceA_r3 ctx.swap.ω.matrix ΔA
    let P0g : SiteGate B := gBᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * gB
    InStrictB2L h.H (fun i j => (siteBlock P0g i j * YA).trace) :=
  localA_orderProj0_pullback_in_L ctx.swap h.H h.diagonal_zero h.nonzero
    (fun X => (swap_kernel ctx X).trans (h.kernel X)) gB ((liftA_mem_swap_iff ctx gB).mpr hgB) O_A

/-- A site gate `g` is tensor-factorized (`V ⊗ₖ P`) across qubit and bus. -/
def IsTensorFactorizedSiteGate (g : SiteGate B) : Prop :=
  ∃ (V : QMat) (P : CMatrix (Bus B) (Bus B)), g = V ⊗ₖ P

omit [Nonempty B] in
/-- Product of arbitrary `.siteA` letters and tensor-factorized `.siteB (V ⊗ₖ P)` letters factors
globally across Bob's qubit (`W (a1, b1, m1) (a2, b2, m2) = A (a1, m1) (a2, m2) * V b1 b2`). -/
private theorem localCircuit_factors_bob_of_factorized_siteB
    (letters : List (LocalLetter B))
    (hFacB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ letters → IsTensorFactorizedSiteGate gB) :
    ∃ (A : SiteGate B) (V : QMat),
      ∀ (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B),
        localCircuit letters ((a1, b1), m1) ((a2, b2), m2) = A (a1, m1) (a2, m2) * V b1 b2 := by
  induction letters with
  | nil =>
    refine ⟨1, 1, fun a1 b1 a2 b2 m1 m2 => ?_⟩
    simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
  | cons l tl ih =>
    obtain ⟨At, Vt, htl⟩ := ih (fun gB hgB => hFacB gB (List.mem_cons_of_mem _ hgB))
    cases l with
    | siteA gA =>
      refine ⟨At * gA, Vt, fun a1 b1 a2 b2 m1 m2 => ?_⟩
      change (localCircuit tl * localLiftA gA) ((a1, b1), m1) ((a2, b2), m2) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b2]
      · simp only [↓reduceIte]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xa _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro xb _ hxb; refine Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun k _ => by simp [hxb]
      · intro hm; exact (hm (Finset.mem_univ b2)).elim
    | siteB gB =>
      obtain ⟨VB, PB, rfl⟩ := hFacB gB (List.mem_cons_self ..)
      refine ⟨At * ((1 : QMat) ⊗ₖ PB), Vt * VB, fun a1 b1 a2 b2 m1 m2 => ?_⟩
      change (localCircuit tl * localLiftB (VB ⊗ₖ PB)) ((a1, b1), m1) ((a2, b2), m2) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single a2]
      · simp only [↓reduceIte]
        have hLHS :
            (∑ xb : Qubit, ∑ k : Bus B, (At (a1, m1) (a2, k) * Vt b1 xb) * (VB xb b2 * PB k m2)) =
            (∑ k : Bus B, At (a1, m1) (a2, k) * PB k m2) * (∑ xb : Qubit, Vt b1 xb * VB xb b2) := by
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xb _ => by ring
        rw [hLHS]
        congr 1
        symm
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a2]
        · refine Finset.sum_congr rfl fun k _ => by simp [Matrix.kroneckerMap_apply]
        · intro xa _ hxa
          refine Finset.sum_eq_zero fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxa]
        · intro hm; exact (hm (Finset.mem_univ a2)).elim
      · intro xa _ hxa; refine Finset.sum_eq_zero fun xb _ => Finset.sum_eq_zero fun k _ => by simp [hxa]
      · intro hm; exact (hm (Finset.mem_univ a2)).elim

/-- **LITERAL `temporalLetters` NON-FACTORIZABILITY (BOB SIDE):**
In ANY `QuantumContext B`, if `localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB`,
then `temporalLetters` MUST contain a Bob letter `.siteB gB` that is NOT tensor-factorized
(`¬ IsTensorFactorizedSiteGate gB`)! -/
theorem temporalLetters_exists_nonfactorized_siteB (ctx : QuantumContext B)
    (temporalLetters : List (LocalLetter B))
    (hTempD : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB) :
    ∃ gB : SiteGate B, LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ IsTensorFactorizedSiteGate gB := by
  by_contra hAll
  push_neg at hAll
  obtain ⟨A, V, hFac⟩ := localCircuit_factors_bob_of_factorized_siteB temporalLetters hAll
  obtain ⟨b0⟩ := (inferInstance : Nonempty B)
  -- Evaluate at `m1 = m2 = (0, b0)` vs `(1, b0)`:
  have hEntry (c : Qubit) (a1 b1 a2 b2 : Qubit) :
      ctx.LA c a1 a2 * ctx.LB c b1 b2 = A (a1, (c, b0)) (a2, (c, b0)) * V b1 b2 := by
    have h0 := hFac a1 b1 a2 b2 (c, b0) (c, b0)
    rw [hTempD, sharedTemporalOp_entry] at h0
    simpa only [↓reduceIte, Matrix.kroneckerMap_apply] using h0
  -- Pick `(a1, a2)` with `ctx.LA 0 a1 a2 ≠ 0` and `(a1', a2')` with `ctx.LA 1 a1' a2' ≠ 0`:
  have hLA_nz (c : Qubit) : ∃ a1 a2 : Qubit, ctx.LA c a1 a2 ≠ 0 := by
    by_contra h0; push_neg at h0
    have hEq0 : ctx.LA c = 0 := Matrix.ext h0
    have hU := (ctx.hLA_unit c).1
    rw [hEq0, Matrix.mul_zero] at hU
    exact zero_ne_one (congrFun (congrFun hU 0) 0)
  obtain ⟨a1, a2, h0nz⟩ := hLA_nz 0
  obtain ⟨a1', a2', h1nz⟩ := hLA_nz 1
  have hLB0 : ctx.LB 0 = (A (a1, (0, b0)) (a2, (0, b0)) / ctx.LA 0 a1 a2) • V := by
    ext b1 b2
    have h := hEntry 0 a1 b1 a2 b2
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [h0nz]
    linear_combination h
  have hLB1 : ctx.LB 1 = (A (a1', (1, b0)) (a2', (1, b0)) / ctx.LA 1 a1' a2') • V := by
    ext b1 b2
    have h := hEntry 1 a1' b1 a2' b2
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [h1nz]
    linear_combination h
  have hSc1_ne : A (a1', (1, b0)) (a2', (1, b0)) / ctx.LA 1 a1' a2' ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hLB1
    have hU := (ctx.hLB_unit 1).1
    rw [hLB1, Matrix.mul_zero] at hU
    exact zero_ne_one (congrFun (congrFun hU 0) 0)
  apply ctx.hTO_not_prop.2
    ((A (a1, (0, b0)) (a2, (0, b0)) / ctx.LA 0 a1 a2) /
     (A (a1', (1, b0)) (a2', (1, b0)) / ctx.LA 1 a1' a2'))
  rw [hLB0, hLB1, smul_smul, div_mul_cancel₀ _ hSc1_ne]

/-- **LITERAL `temporalLetters` NON-FACTORIZABILITY (ALICE SIDE):**
Symmetric counterpart of `temporalLetters_exists_nonfactorized_siteB`. -/
theorem temporalLetters_exists_nonfactorized_siteA (ctx : QuantumContext B)
    (temporalLetters : List (LocalLetter B))
    (hTempD : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB) :
    ∃ gA : SiteGate B, LocalLetter.siteA gA ∈ temporalLetters ∧ ¬ IsTensorFactorizedSiteGate gA := by
  let swapLetter : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB g => .siteA g
  have hSwapCirc (w : List (LocalLetter B)) :
      localCircuit (w.map swapLetter) = swapWholeMatrix (localCircuit w) := by
    induction w with
    | nil =>
      ext ⟨⟨b1, a1⟩, m1⟩ ⟨⟨b2, a2⟩, m2⟩
      simp only [List.map_nil, localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
        Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply,
        Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
    | cons l tl ih =>
      simp only [List.map_cons, localCircuit, ih]
      have hMul (X Y : Gate (Bus B)) :
          swapWholeMatrix (X * Y) = swapWholeMatrix X * swapWholeMatrix Y := by
        ext ⟨⟨b1, a1⟩, m1⟩ ⟨⟨b2, a2⟩, m2⟩
        simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply,
          Prod.map_apply, Prod.swap_prod_mk]
        rw [Finset.sum_comm]
      rw [hMul]
      congr 1
      cases l with
      | siteA g =>
        ext ⟨⟨b1, a1⟩, m1⟩ ⟨⟨b2, a2⟩, m2⟩
        simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv]
      | siteB g =>
        ext ⟨⟨b1, a1⟩, m1⟩ ⟨⟨b2, a2⟩, m2⟩
        simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv]
  have hTempSwap :
      localCircuit (temporalLetters.map swapLetter) =
        sharedTemporalOp (B := B) ctx.swap.LA ctx.swap.LB := by
    rw [hSwapCirc, hTempD]
    ext ⟨⟨b1, a1⟩, m1⟩ ⟨⟨b2, a2⟩, m2⟩
    simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
      sharedTemporalOp_entry, QuantumContext.swap, Matrix.kroneckerMap_apply]
    by_cases hm : m1 = m2 <;> simp [hm, mul_comm]
  obtain ⟨gA, hMem, hNonFac⟩ :=
    temporalLetters_exists_nonfactorized_siteB ctx.swap (temporalLetters.map swapLetter) hTempSwap
  rw [List.mem_map] at hMem
  obtain ⟨l, hl, hEq⟩ := hMem
  cases l with
  | siteA g =>
    simp only [swapLetter, LocalLetter.siteB.injEq] at hEq
    subst hEq
    exact ⟨g, hl, hNonFac⟩
  | siteB g =>
    simp only [swapLetter, reduceCtorEq] at hEq

end ClockDiffAndTemporalLetters

/-! ## Section 2: Universal All-Monomial-Word & Both-Inactive `edgeCount ≥ 2` Closure (`False`) -/

section AllMonomialClosure

omit [Nonempty B] in
/-- Any arbitrary-length circuit of monomial Alice and monomial Bob site gates evaluates to a
product-unitary bus-monomial gate `∑_r (U_r ⊗ V_r) ⊗ E_{π(r), r}`! -/
theorem localCircuit_monomial_product_form (wordLetters : List (LocalLetter B))
    (hMono : ∀ l ∈ wordLetters, match l with
      | .siteA g => IsMonomialSiteGate g
      | .siteB g => IsMonomialSiteGate g) :
    ∃ (π : Bus B → Bus B) (U V : Bus B → QMat),
      Function.Bijective π ∧
      ∀ (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B),
        localCircuit wordLetters ((a1, b1), m1) ((a2, b2), m2) =
          if m1 = π m2 then U m2 a1 a2 * V m2 b1 b2 else 0 := by
  induction wordLetters with
  | nil =>
    refine ⟨id, fun _ => 1, fun _ => 1, Function.bijective_id, fun a1 b1 a2 b2 m1 m2 => ?_⟩
    simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq, id_eq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
  | cons l tl ih =>
    obtain ⟨πt, Ut, Vt, hπt, htl⟩ := ih (fun x hx => hMono x (List.mem_cons_of_mem _ hx))
    have hl := hMono l (List.mem_cons_self ..)
    cases l with
    | siteA gA =>
      obtain ⟨πA, UA, hFormA⟩ := hl
      refine ⟨πt ∘ πA, fun r => Ut (πA r) * UA r, fun r => Vt (πA r),
        hπt.comp πA.bijective, fun a1 b1 a2 b2 m1 m2 => ?_⟩
      change (localCircuit tl * localLiftA gA) ((a1, b1), m1) ((a2, b2), m2) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, hFormA]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b2]
      · simp only [↓reduceIte]
        have hIn (xa : Qubit) :
            (∑ k : Bus B,
              (if m1 = πt k then Ut k a1 xa * Vt k b1 b2 else 0) *
                (if k = πA m2 then UA m2 xa a2 else 0)) =
            if m1 = πt (πA m2) then Ut (πA m2) a1 xa * UA m2 xa a2 * Vt (πA m2) b1 b2 else 0 := by
          rw [Finset.sum_eq_single (πA m2)]
          · by_cases hm : m1 = πt (πA m2) <;> simp [hm]; ring
          · intro k _ hk; simp [hk]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        simp_rw [hIn]
        by_cases hm : m1 = πt (πA m2)
        · simp only [hm, Function.comp_apply, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
        · simp [hm]
      · intro xb _ hxb; refine Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun k _ => by simp [hxb]
      · intro hmem; exact (hmem (Finset.mem_univ b2)).elim
    | siteB gB =>
      obtain ⟨πB, VB, hFormB⟩ := hl
      refine ⟨πt ∘ πB, fun r => Ut (πB r), fun r => Vt (πB r) * VB r,
        hπt.comp πB.bijective, fun a1 b1 a2 b2 m1 m2 => ?_⟩
      change (localCircuit tl * localLiftB gB) ((a1, b1), m1) ((a2, b2), m2) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hFormB]
      rw [Finset.sum_eq_single a2]
      · simp only [↓reduceIte]
        have hIn (xb : Qubit) :
            (∑ k : Bus B,
              (if m1 = πt k then Ut k a1 a2 * Vt k b1 xb else 0) *
                (if k = πB m2 then VB m2 xb b2 else 0)) =
            if m1 = πt (πB m2) then Ut (πB m2) a1 a2 * (Vt (πB m2) b1 xb * VB m2 xb b2) else 0 := by
          rw [Finset.sum_eq_single (πB m2)]
          · by_cases hm : m1 = πt (πB m2) <;> simp [hm]; ring
          · intro k _ hk; simp [hk]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        simp_rw [hIn]
        by_cases hm : m1 = πt (πB m2)
        · simp only [hm, Function.comp_apply, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
        · simp [hm]
      · intro xa _ hxa; refine Finset.sum_eq_zero fun xb _ => Finset.sum_eq_zero fun k _ => by simp [hxa]
      · intro hmem; exact (hmem (Finset.mem_univ a2)).elim

/-- **UNIVERSAL ALL-MONOMIAL-WORD STRICT-B2 CONTRADICTION (`False`, ZERO `PureChoiA`,
ZERO `ZeroOffPhaseA`, ARBITRARY `edgeCount ≥ 1`!):**
If every letter in `wordLetters` is a monomial site gate (`IsMonomialSiteGate`), then every
compressed native population effect `D_k(T)` is strictly diagonal, contradicting `H ≠ 0`! -/
theorem false_of_strict_b2_all_letters_monomial
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (wordLetters : List (LocalLetter B))
    (hWordT : localCircuit wordLetters = ctx.T)
    (hMono : ∀ l ∈ wordLetters, match l with
      | .siteA g => IsMonomialSiteGate g
      | .siteB g => IsMonomialSiteGate g) :
    False := by
  obtain ⟨π, U, V, hπ, hForm⟩ := localCircuit_monomial_product_form wordLetters hMono
  have hTform (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
      ctx.T ((a1, b1), m1) ((a2, b2), m2) =
        if m1 = π m2 then U m2 a1 a2 * V m2 b1 b2 else 0 := by
    rw [← hWordT]; exact hForm a1 b1 a2 b2 m1 m2
  -- Every `compressedEffect ctx.ω.matrix ctx.T k` is strictly diagonal (`i ≠ j → D_k(T) i j = 0`)!
  have hDdiag (k i j : Bus B) (hij : i ≠ j) : compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hEntry :
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rcases x with ⟨xa, xb⟩; rcases p with ⟨pa, pb⟩; rcases q with ⟨qa, qb⟩
      rw [hTform xa xb pa pb m j]
      by_cases hm : m = π j
      · subst hm
        have hLeft :
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) ((qa, qb), i) ((xa, xb), π j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => ?_
          rcases y with ⟨ya, yb⟩
          simp only [Matrix.conjTranspose_apply, hTform ya yb qa qb r i,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
          by_cases hr1 : r = π i
          · subst hr1
            have hne : π i ≠ π j := fun eq => hij (hπ.1 eq)
            by_cases hk : k = π i
            · subst hk; simp [hne]
            · simp [hk]
          · simp [hr1]
        rw [hLeft, zero_mul]
      · simp [hm]
    rw [hEntry, mul_zero]
  -- Hence EVERY off-diagonal `Matrix.single j i 1` (`i ≠ j`) lies in `InQuantumShadowKernel`!
  obtain ⟨u, v, huv⟩ : ∃ u v : Bus B, H u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hNe (Matrix.ext hc)
  have hne : u ≠ v := fun eq => huv (eq ▸ hDiag u)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single v u (1 : ℂ)
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun k => ?_, fun c => ?_⟩
    · simp only [X, Matrix.trace_mul_single, one_smul, MulOpposite.op_one, hDdiag k u v hne]
    · simp only [X, Matrix.trace_mul_single, one_smul, MulOpposite.op_one, orderProj,
        Matrix.diagonal_apply_ne _ hne]
  have hHX := ((hKern X).mp hXker).2
  simp only [X, Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at hHX
  exact huv hHX

omit [Nonempty B] in
/-- Helper converting `IsR3SplitOrLocal g ∅` (from `siteA_monomial_of_two_edges`) into
`IsMonomialSiteGate g`. -/
private theorem isMonomialSiteGate_of_empty_split
    (g : SiteGate B) (hgU : gᴴ * g = 1) (hMono : IsR3SplitOrLocal g ∅) :
    IsMonomialSiteGate g := by
  obtain ⟨π, U, _, hForm⟩ := monomial_columns_of_empty_split g hgU hMono
  exact ⟨π, U, hForm⟩

/-- **BOTH-INACTIVE `edgeCount ≥ 2` CONTRADICTION (`False`, ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`!):**
At `2 ≤ h.edgeCount`, if all Alice and Bob gates in `ctx.G` have `HasDiagonalMediatorOrbit`, then
every letter in `wordLetters` is monomial (`siteA_monomial_of_two_edges` on `ctx` and `ctx.swap`),
contradicting strict B2! -/
theorem false_of_eq_tilted_ge2_both_inactive
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ h.edgeCount)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hAllA : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)
    (hAllB : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) :
    False := by
  obtain ⟨i, j, u, v, he, hf, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  apply false_of_strict_b2_all_letters_monomial ctx h.H h.diagonal_zero h.nonzero h.kernel
    wordLetters hWordT
  intro l hl
  have hMem := hWordMem l hl
  cases l with
  | siteA gA =>
    have hgU := localLiftA_unitary_left gA (ctx.hG_unit _ hMem).1
    exact isMonomialSiteGate_of_empty_split gA hgU
      (siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero h.kernel
        i j u v he hf hDiff gA hMem (hAllA gA hMem))
  | siteB gB =>
    have hMemS := (liftA_mem_swap_iff ctx gB).mpr hMem
    have hgU := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hMemS).1
    exact isMonomialSiteGate_of_empty_split gB hgU
      (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
        i j u v he hf hDiff gB hMemS (hAllB gB hMem))

/-- **UNCONDITIONAL HEADLINE CLOSURE #1 (All-Monomial `wordLetters`, ZERO `PureChoiA`):** -/
theorem quantum_strict_b2_r3_eq_tilted_all_monomial_word_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hAllMono : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        localCircuit wordLetters = ctx.T →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ _ : EquatorialTiltedMatchingContext ctx,
          ∀ l ∈ wordLetters, match l with
            | .siteA g => IsMonomialSiteGate g
            | .siteB g => IsMonomialSiteGate g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hLayout, hω, _, _, hWT, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hMono⟩ := hAllMono rest hrest e ctx wordLetters hLayout hω hWT hCirc
  exact (false_of_strict_b2_all_letters_monomial ctx h.H h.diagonal_zero h.nonzero h.kernel
    wordLetters hWT (fun l hl => by cases l with | siteA g => exact hMono _ hl | siteB g => exact hMono _ hl)).elim

end AllMonomialClosure

/-! ## Section 3: Non-`PureChoiA` Opposite-Monomial Preservation & Regime-1 `edgeCount ≥ 3` Non-`Z`
Closure (`False`, ZERO Active-Bob!) -/

section NonPureOppositeMonomialAndGe3NonZ

/-- Helper: any `2 × 2` matrix `K` annihilating `sliceSubspaceA_r3` (`Y 0 0 = Y 1 1`) lies in
`ℂ • pauliZ` (NO traceless premise needed because `1 ∈ sliceSubspaceA_r3`!). -/
private theorem eq_tilted_annihilator_mem_span_pauliZ
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : QMat) (hAnn : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, (K * Y).trace = 0) :
    ∃ z : ℂ, K = z • pauliZ := by
  have h1 : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by rw [h.sliceA]; simp
  have hX : pauliX ∈ sliceSubspaceA_r3 ctx.ω.matrix := by rw [h.sliceA]; simp [pauliX]
  have hY : pauliY ∈ sliceSubspaceA_r3 ctx.ω.matrix := by rw [h.sliceA]; simp [pauliY]
  have h00 : K 0 0 + K 1 1 = 0 := by
    have h0 := hAnn 1 h1
    simpa [Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h0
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
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, h01, h10, h11]

/-- **UNIVERSAL NON-`Z` BLOCK PROPAGATION (ALL REGIMES 1/2/3, ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`!):**
If an admitted Alice gate `gA` has a SINGLE off-diagonal Heisenberg block outside `ℂ • pauliZ`,
then EVERY phase edge `(i, j)` (`h.H i j ≠ 0`) has a Heisenberg block outside `ℂ • pauliZ`! -/
theorem eq_tilted_nonZ_alice_block_every_edge_nonZ
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (O : QMat) (u v : Bus B) (huv : u ≠ v)
    (hNotZ : ∀ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v ≠ z • pauliZ) :
    h.H u v ≠ 0 ∧
    ∀ (i j : Bus B), h.H i j ≠ 0 →
      ∀ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) i j ≠ z • pauliZ := by
  obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h gA hgA O
  obtain ⟨z0, hz0⟩ := hC u v huv
  have hHuv : h.H u v ≠ 0 := by
    intro h0
    apply hNotZ z0
    change (fun a b => (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a, u) (b, v)) = z0 • pauliZ
    simpa only [h0, zero_smul, zero_add] using hz0
  refine ⟨hHuv, fun i j hij z hEq => ?_⟩
  have hij_ne : i ≠ j := fun eq => hij (eq ▸ h.diagonal_zero i)
  obtain ⟨zij, hzij⟩ := hC i j hij_ne
  -- From `h.H i j • C + zij • pauliZ = z • pauliZ`, we get `C ∈ ℂ • pauliZ`, contradicting `hNotZ`!
  have hCmem : C = ((z - zij) / h.H i j) • pauliZ := by
    ext a b
    have h1 := congrFun (congrFun hzij a) b
    have h2 := congrFun (congrFun hEq a) b
    change (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a, i) (b, j) = _ at h2
    rw [h2] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
    field_simp [hij]
    linear_combination -h1
  apply hNotZ (h.H u v * ((z - zij) / h.H i j) + z0)
  change (fun a b => (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (a, u) (b, v)) = _
  rw [hz0, hCmem, smul_smul, ← add_smul]

/-- **NON-`PureChoiA` OPPOSITE-MONOMIAL PRESERVATION (ZERO `PureChoiA`, ZERO `ZeroOffPhaseA`!):**
Whenever ANY admitted Alice gate `gA ∈ ctx.G` has a single off-diagonal Heisenberg block outside
`ℂ • pauliZ`, EVERY monomial Bob gate `gB ∈ ctx.G` preserves the phase graph `H` and satisfies
`MovesMatchingComponents h.H gB`! -/
theorem eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA gB : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hgB : localLiftB gB ∈ ctx.G)
    (O : QMat) (u v : Bus B) (huv : u ≠ v)
    (hNotZ : ∀ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v ≠ z • pauliZ)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, gB (a, m) (b, i) = if m = π i then U i a b else 0) :
    (∀ i j : Bus B, h.H (π i) (π j) ≠ 0 → h.H i j ≠ 0) ∧
    MovesMatchingComponents h.hermitian gB := by
  have hEvery := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA hgA O u v huv hNotZ).2
  have hPres : ∀ i j : Bus B, h.H (π i) (π j) ≠ 0 → h.H i j ≠ 0 := by
    intro i j he
    have hij : i ≠ j := fun eq => he (eq ▸ h.diagonal_zero (π i))
    let K : QMat := siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π i) (π j)
    intro hz
    obtain ⟨z, hzEq⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h K (by
      rintro Y ⟨Z, rfl⟩
      let C := U i * Z * (U j)ᴴ
      let W := localLiftA gA * localLiftB gB
      let L := Wᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
      let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
      have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        apply (h.kernel X).mpr
        refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hz]⟩
        have hn : ¬(j = k ∧ i = k) := fun e => hij (e.2.trans e.1.symm)
        simp [X, hn]
      have hAnn := (ctx.hAnn W (ctx.hG_mul _ hgA _ hgB) X hx).1
      have hW : Matrix.trace (weightedBusEffect ctx.ω.matrix L * X) = 0 := by
        rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
      have hEntry : mediatorEntry L i j = K ⊗ₖ Z := by
        have hEq : L = (localLiftB gB)ᴴ *
            ((localLiftA gA)ᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA) *
            localLiftB gB := by simp only [L, W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEq, B_monomial_sandwich_entry _ _ π U (liftB_monomial_mediatorEntry gB π U hForm),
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
    exact hEvery (π i) (π j) he z hzEq
  exact ⟨hPres, monomial_moves_components_of_preserves_edges h.H h.hermitian gB π U hU hForm hPres⟩

/-- **KEY FINSET-INTERSECTION LEMMA (NO ACTIVE BOB NEEDED!):**
Suppose `gA` and `gAᴴ` both map every matching component `compSet c` to a bare bus subset of equal
cardinality, `gA` is unitary, and `gA₀ ∈ ctx.G` has a nonzero phase block on every phase edge
(`∀ i j, h.H i j ≠ 0 → siteBlock (gA₀ᴴ (O ⊗ 1) gA₀) i j ≠ 0`). If `gA₀ * gAᴴ` satisfies
`ZeroOffPhaseA ctx h`, then `gA` satisfies `MovesMatchingComponents h.H gA`! -/
theorem eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA₀ gA : SiteGate B) (_hgA₀ : localLiftA gA₀ ∈ ctx.G) (hgA : localLiftA gA ∈ ctx.G)
    (O : QMat)
    (hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
      siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0)
    (hZeroProd : ZeroOffPhaseA ctx h (gA₀ * gAᴴ))
    (hBareFwd : ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
      S.card = (compSet h.H h.hermitian c).card ∧
      gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)
    (hBareBwd : ∀ d : GraphComp h.H h.hermitian, ∃ T : Finset (Bus B),
      T.card = (compSet h.H h.hermitian d).card ∧
      gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA = siteSupport T) :
    MovesMatchingComponents h.hermitian gA := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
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
  -- Step 1: Every 2-vertex component `c = {i, j}` maps to a 2-vertex component `d`!
  have hTwoEdge (c : GraphComp h.H h.hermitian) (hc2 : (compSet h.H h.hermitian c).card = 2) :
      ∃ d : GraphComp h.H h.hermitian, (compSet h.H h.hermitian d).card = 2 ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport (compSet h.H h.hermitian d) := by
    obtain ⟨S, hScard, hSmap⟩ := hBareFwd c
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
      have hLe := Finset.card_le_card hSub
      have hSm := h.small d
      have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
      have hSeq : S = compSet h.H h.hermitian d := Finset.eq_of_subset_of_card_le hSub (by omega)
      exact ⟨d, hd2, hSeq ▸ hSmap⟩
    · -- Off-phase `h.H u v = 0`: `u` and `v` lie in DISTINCT matching components `d_u ≠ d_v`!
      push_neg at hHuv
      exfalso
      let du := compOf h.H h.hermitian u
      let dv := compOf h.H h.hermitian v
      have hdu_ne_dv : du ≠ dv := by
        intro hEq
        have hvDu : v ∈ compSet h.H h.hermitian du := by simp [compSet, du, hEq, dv]
        have huDu : u ∈ compSet h.H h.hermitian du := by simp [compSet, du]
        -- Since `(compSet du).card ≤ 2` and `{u, v} ⊆ compSet du`, `compSet du = {u, v}`,
        -- hence `u` and `v` are connected by an edge, contradicting `h.H u v = 0`!
        have hRel := (compOf_eq_iff h.H h.hermitian u v).mp hEq
        rcases small_component_vertices h.H h.hermitian du (h.small du) with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
        · have hu1 : u = w := by simpa [hw] using huDu
          have hv1 : v = w := by simpa [hw] using hvDu
          exact huv (hu1.trans hv1.symm)
        · have hu1 : u = a ∨ u = b := by simpa [hCab] using huDu
          have hv1 : v = a ∨ v = b := by simpa [hCab] using hvDu
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact huv rfl
          · exact hHab hHuv
          · have hSym : h.H u v = star (h.H v u) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq u) v).symm
            rw [hSym, star_eq_zero] at hHuv
            exact hHab hHuv
          · exact huv rfl
      -- Compute `S ∩ compSet du = {u}` and `S ∩ compSet dv = {v}`!
      have hInterU : S ∩ compSet h.H h.hermitian du = {u} := by
        ext x
        simp only [Finset.mem_inter, hSuv, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact (hdu_ne_dv (Finset.mem_filter.mp hx).2.symm).elim
        · rintro rfl; exact ⟨Or.inl rfl, by simp [du, compSet]⟩
      have hInterV : S ∩ compSet h.H h.hermitian dv = {v} := by
        ext x
        simp only [Finset.mem_inter, hSuv, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact (hdu_ne_dv (Finset.mem_filter.mp hx).2).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [dv, compSet]⟩
      obtain ⟨Tu, _, hTu⟩ := hBareBwd du
      obtain ⟨Tv, _, hTv⟩ := hBareBwd dv
      have hConjSub (d : GraphComp h.H h.hermitian) (Td : Finset (Bus B))
          (hTd : gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA = siteSupport Td) :
          gAᴴ * siteSupport (S ∩ compSet h.H h.hermitian d) * gA =
            siteSupport (compSet h.H h.hermitian c ∩ Td) := by
        calc
          gAᴴ * siteSupport (S ∩ compSet h.H h.hermitian d) * gA
              = gAᴴ * (siteSupport S * siteSupport (compSet h.H h.hermitian d)) * gA := by
                rw [hSiteInter]
          _ = (gAᴴ * siteSupport S * gA) * (gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
          _ = siteSupport (compSet h.H h.hermitian c) * siteSupport Td := by
                rw [← hSmap, hTd]
                simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = siteSupport (compSet h.H h.hermitian c ∩ Td) := hSiteInter _ _
      have hBackU := hConjSub du Tu hTu
      rw [hInterU] at hBackU
      have hBackV := hConjSub dv Tv hTv
      rw [hInterV] at hBackV
      have hCardU : (compSet h.H h.hermitian c ∩ Tu).card = 1 := by
        have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tu)).trace =
            (siteSupport ({u} : Finset (Bus B))).trace := by
          rw [← hBackU, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
        rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
        have hEq1 : ((compSet h.H h.hermitian c ∩ Tu).card : ℂ) = 1 :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
        exact_mod_cast hEq1
      have hCardV : (compSet h.H h.hermitian c ∩ Tv).card = 1 := by
        have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tv)).trace =
            (siteSupport ({v} : Finset (Bus B))).trace := by
          rw [← hBackV, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
        rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
        have hEq1 : ((compSet h.H h.hermitian c ∩ Tv).card : ℂ) = 1 :=
          mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
        exact_mod_cast hEq1
      obtain ⟨iu, hiuEq⟩ := Finset.card_eq_one.mp hCardU
      obtain ⟨iv, hivEq⟩ := Finset.card_eq_one.mp hCardV
      rw [hiuEq] at hBackU
      rw [hivEq] at hBackV
      -- `iu, iv ∈ compSet c` and `iu ≠ iv` (since `u ≠ v`)!
      have hiuC : iu ∈ compSet h.H h.hermitian c :=
        (Finset.mem_inter.mp (by rw [hiuEq]; simp)).1
      have hivC : iv ∈ compSet h.H h.hermitian c :=
        (Finset.mem_inter.mp (by rw [hivEq]; simp)).1
      have hiu_ne_iv : iu ≠ iv := by
        intro hEq
        subst hEq
        have hEqSite : siteSupport ({u} : Finset (Bus B)) = siteSupport ({v} : Finset (Bus B)) := by
          calc
            siteSupport ({u} : Finset (Bus B))
                = gA * (gAᴴ * siteSupport ({u} : Finset (Bus B)) * gA) * gAᴴ := by
                  simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
            _ = gA * (gAᴴ * siteSupport ({v} : Finset (Bus B)) * gA) * gAᴴ := by
                  rw [hBackU, ← hBackV]
            _ = siteSupport ({v} : Finset (Bus B)) := by
                  simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
        have hu0 := congrFun (congrFun hEqSite (0, u)) (0, u)
        simp [siteSupport, mediatorSupportProj, huv] at hu0
      -- Since `c` has card 2 and `iu, iv ∈ c` are distinct, `h.H iu iv ≠ 0`!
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
      -- Extract unitary monomial columns of `gAᴴ` at `u ↦ iu` and `v ↦ iv`!
      obtain ⟨hColU, hUuL⟩ :=
        siteSupport_singleton_eq_implies_monomial_column gAᴴ (by simpa using hgAR) u iu
          (by simpa [Matrix.conjTranspose_conjTranspose] using hBackU)
      let Uu : QMat := fun a b => gAᴴ (a, iu) (b, u)
      have hUuR : Uu * Uuᴴ = 1 := mul_eq_one_comm.mp hUuL
      obtain ⟨hColV, hUvL⟩ :=
        siteSupport_singleton_eq_implies_monomial_column gAᴴ (by simpa using hgAR) v iv
          (by simpa [Matrix.conjTranspose_conjTranspose] using hBackV)
      let Uv : QMat := fun a b => gAᴴ (a, iv) (b, v)
      have hUvR : Uv * Uvᴴ = 1 := mul_eq_one_comm.mp hUvL
      -- Compute the `(u, v)` Heisenberg block of `g3 := gA₀ * gAᴴ` on `O`:
      -- it equals `Uuᴴ * siteBlock (gA₀ᴴ (O ⊗ 1) gA₀) iu iv * Uv ≠ 0`, contradicting `hZeroProd`!
      let P0 : SiteGate B := gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀
      have hBlockEq :
          (fun a b : Qubit =>
            ((gA₀ * gAᴴ)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₀ * gAᴴ)) (a, u) (b, v)) =
          Uuᴴ * siteBlock P0 iu iv * Uv := by
        ext a b
        have hAssoc :
            (gA₀ * gAᴴ)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₀ * gAᴴ) =
              gA * P0 * gAᴴ := by
          simp only [P0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        have hColU' (x : Qubit) (m : Bus B) :
            gA (a, u) (x, m) = if m = iu then star (Uu x a) else 0 := by
          have h0 := hColU x m a
          have hS : gA (a, u) (x, m) = star (gAᴴ (x, m) (a, u)) := by
            simp [Matrix.conjTranspose_apply]
          rw [hS, h0]
          by_cases hm : m = iu
          · subst hm; simp only [↓reduceIte, Uu]
          · simp [hm]
        have hColV' (x : Qubit) (m : Bus B) :
            gAᴴ (x, m) (b, v) = if m = iv then Uv x b else 0 := hColV x m b
        have hMid (xb : Qubit) (k : Bus B) :
            (gA * P0) (a, u) (xb, k) = ∑ xa : Qubit, star (Uu xa a) * P0 (xa, iu) (xb, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun xa _ => ?_
          rw [Finset.sum_eq_single iu]
          · simp [hColU']
          · intro m _ hm; simp [hColU', hm]
          · intro hmem; exact (hmem (Finset.mem_univ iu)).elim
        rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [hMid, hColV']
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single iv]
        · simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock]
        · intro k _ hk; refine Finset.sum_eq_zero fun xb _ => by simp [hk]
        · intro hmem; exact (hmem (Finset.mem_univ iv)).elim
      have hZ0 := hZeroProd O u v huv hHuv
      rw [hBlockEq] at hZ0
      have hP0_zero : siteBlock P0 iu iv = 0 := by
        calc
          siteBlock P0 iu iv = Uu * (Uuᴴ * siteBlock P0 iu iv * Uv) * Uvᴴ := by
            simp only [Matrix.mul_assoc, hUvR, Matrix.mul_one]
            rw [← Matrix.mul_assoc Uu Uuᴴ, hUuR, Matrix.one_mul]
          _ = Uu * 0 * Uvᴴ := by rw [hZ0]
          _ = 0 := by simp
      exact hEdgeNz iu iv hHiuiv hP0_zero
  -- Step 2: Finite Pigeonhole closes every singleton component (identical to Module #162 Section 3)!
  let V2 := {c : GraphComp h.H h.hermitian // (compSet h.H h.hermitian c).card = 2}
  have hChoice : ∀ c : V2, ∃ d : V2,
      gA * siteSupport (compSet h.H h.hermitian c.1) * gAᴴ = siteSupport (compSet h.H h.hermitian d.1) := by
    intro c; obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c.1 c.2; exact ⟨⟨d, hd2⟩, hdMap⟩
  choose fV hfV using hChoice
  have hfV_inj : Function.Injective fV := by
    intro c₁ c₂ hEq
    have hEqConj : gA * siteSupport (compSet h.H h.hermitian c₁.1) * gAᴴ =
        gA * siteSupport (compSet h.H h.hermitian c₂.1) * gAᴴ := by
      rw [hfV c₁, hEq, ← hfV c₂]
    have hSetEq := support_injective gA hgAU hEqConj
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (compSet h.H h.hermitian c₁.1).card by omega)
    have hw2 : w ∈ compSet h.H h.hermitian c₂.1 := hSetEq ▸ hw
    exact Subtype.ext ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw2).2)
  have hfV_surj : Function.Surjective fV := Finite.injective_iff_surjective.mp hfV_inj
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
  · obtain ⟨S, hScard, hSmap⟩ := hBareFwd c
    rw [hw, Finset.card_singleton] at hScard
    obtain ⟨z, hSz⟩ := Finset.card_eq_one.mp hScard
    let d := compOf h.H h.hermitian z
    have hdCard : (compSet h.H h.hermitian d).card = 1 := by
      have hPos : 0 < (compSet h.H h.hermitian d).card :=
        Finset.card_pos.mpr ⟨z, by simp [d, compSet]⟩
      have hLe := h.small d
      by_contra hNe1
      have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
      obtain ⟨c', hc'⟩ := hfV_surj ⟨d, hd2⟩
      have hCne : c ≠ c'.1 := by
        intro hEq
        have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
        rw [hEq, c'.2] at hc1; omega
      have hProd0 : siteSupport (compSet h.H h.hermitian c) *
          siteSupport (compSet h.H h.hermitian c'.1) = 0 := by
        rw [hSiteInter]
        have hDisj : compSet h.H h.hermitian c ∩ compSet h.H h.hermitian c'.1 = ∅ := by
          ext k; simp only [Finset.mem_inter, compSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro h1 h2; exact hCne (h1.symm.trans h2)
        rw [hDisj]; ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [siteSupport, mediatorSupportProj]
      have hConj0 : siteSupport S * siteSupport (compSet h.H h.hermitian d) = 0 := by
        have hEqD : gA * siteSupport (compSet h.H h.hermitian c'.1) * gAᴴ =
            siteSupport (compSet h.H h.hermitian d) := by
          simpa only [hc'] using hfV c'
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
    have hSd : S = compSet h.H h.hermitian d := by
      have hSub : S ⊆ compSet h.H h.hermitian d := by
        intro k hk; rw [hSz, Finset.mem_singleton] at hk; subst hk; simp [d, compSet]
      exact Finset.eq_of_subset_of_card_le hSub (by omega)
    exact ⟨d, by rw [hdCard, hw, Finset.card_singleton], by rw [← hSd]; exact hSmap⟩
  · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
    obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c hc2
    exact ⟨d, hd2.trans hc2.symm, hdMap⟩

/-- **REGIME-1 `edgeCount ≥ 3` NON-`Z` ALICE CLOSURE (`False`, ZERO Active-Bob, ZERO `PureChoiA`!):** -/
theorem false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hBranch :
      (∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA)) :
    False := by
  by_cases hActB : ∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB
  · exact false_of_eq_tilted_zeroOffPhase_ge3_activeBob ctx h wordLetters hWordMem hWordT
      A f hWeighted hCount hRegime1 hActB
  · have hAllB : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB := by
      intro gB hgB; by_contra hAct; exact hActB ⟨gB, hgB, hAct⟩
    rcases hBranch with hActB' | ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ | hAllA
    · exact hActB hActB'
    · -- Non-`Z` Alice + purely diagonal-orbit Bob: ALL letters in `wordLetters` satisfy `MovesMatchingComponents`!
      have hEvery := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2
      have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
          siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 := by
        intro i j hij h0
        exact hEvery i j hij 0 (by simpa only [zero_smul] using h0)
      have hCount2 : 2 ≤ h.edgeCount := by
        dsimp only [EquatorialTiltedMatchingContext.edgeCount, EdgeComponents]; omega
      obtain ⟨i₀, j₀, u₀, v₀, he₀, hf₀, hDiff₀⟩ := three_edges_have_two h.H h.hermitian hCount2
      have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
          (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
        fun X => (swap_kernel ctx X).trans (h.kernel X)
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
          exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem O
            hEdgeNz (hRegime1 _ hProdMem)
            (eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets ctx h hCount gA hMem (hRegime1 _ hMem))
            (fun d => by
              obtain ⟨T, hTc, hTm⟩ :=
                eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets ctx h hCount gAᴴ hgAH (hRegime1 _ hgAH) d
              exact ⟨T, hTc, by simpa only [Matrix.conjTranspose_conjTranspose] using hTm⟩)
        | siteB gB =>
          have hMemS := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgU := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hMemS).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i₀ j₀ u₀ v₀ he₀ hf₀ hDiff₀ gB hMemS (hAllB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
      have hPerm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
          ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
            wholeCompProj (compSet h.H h.hermitian c') := by
        intro c
        obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
        rw [hWordT] at hd
        exact ⟨d, hd⟩
      exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small A f hWeighted hPerm
    · exact false_of_eq_tilted_ge2_both_inactive ctx h
        (by dsimp only [EquatorialTiltedMatchingContext.edgeCount, EdgeComponents]; omega)
        wordLetters hWordMem hWordT hAllA hAllB

/-- **UNCONDITIONAL HEADLINE CLOSURE #2 (Regime 1 `ZeroOffPhaseA` + `3 ≤ edgeCount`, Dropping
`activeBob` Whenever Non-`Z` Alice Exists or Alice Is Inactive!):** -/
theorem quantum_strict_b2_r3_eq_tilted_zeroOffPhase_ge3_expanded_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hReg : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
            (fun c => (compSet h.H h.hermitian c).card = 2)).card ∧
          (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
          ((∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
           (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
             localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
             ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
               z • pauliZ) ∨
           (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hLayout, hω, hWmem, _, hWT, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hCount, hReg1, hBranch⟩ := hReg rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  exact (false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
    hWmem hWT (K * ctx.ω.matrix) f hWeighted hCount hReg1 hBranch).elim

end NonPureOppositeMonomialAndGe3NonZ

/-! ## Section 4: Same-Order-Pair Clock Transport (ALL Regimes 1/2/3) & Regime-1 `edgeCount = 2`
Cross-Order `D * gA` `λ ≠ 0` Elimination (`False`!) -/

section SameOrderPairAndEdge2CrossOrder

/-- **UNIVERSAL SAME-ORDER-PAIR CLOCK TRANSPORT (ALL REGIMES 1/2/3; ZERO `PureChoiA`,
ZERO `ZeroOffPhaseA`!):**
For ANY admitted Alice gate `gA ∈ ctx.G`, ANY observable `O : QMat`, and ANY two directed phase
edges `(i, j)` and `(u₀, v₀)` with the SAME ordered pair of physical orders `(i.1, j.1) = (u₀.1, v₀.1)`,
writing `siteBlock (gAᴴ (O ⊗ 1) gA) r s = h.H r s • C + z r s • pauliZ`, EITHER
`h.H u₀ v₀ * z i j = h.H i j * z u₀ v₀` OR `(ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ∈ ℂ • pauliZ`! -/
theorem eq_tilted_same_order_pair_phase_diff_clock_transport
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (O : QMat)
    (C : QMat) (z : Bus B → Bus B → ℂ)
    (hDecomp : ∀ r s : Bus B, r ≠ s →
      siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) r s = h.H r s • C + z r s • pauliZ)
    (i j u₀ v₀ : Bus B) (hij : i ≠ j) (huv : u₀ ≠ v₀)
    (hOrd1 : i.1 = u₀.1) (hOrd2 : j.1 = v₀.1) :
    h.H u₀ v₀ * z i j = h.H i j * z u₀ v₀ ∨
      ∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ := by
  by_cases hEq : h.H u₀ v₀ * z i j = h.H i j * z u₀ v₀
  · exact Or.inl hEq
  · right
    have hΔne : h.H u₀ v₀ * z i j - h.H i j * z u₀ v₀ ≠ 0 := sub_ne_zero.mpr hEq
    let X : CMatrix (Bus B) (Bus B) :=
      h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (h.kernel X).mpr
      refine ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h1 : ¬(j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
        have h2 : ¬(v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv (b.trans a.symm)
        simp [h1, h2]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
        ring
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let W := localLiftA gA * D
    have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgA D ctx.hD_mem
    let Zcl : QMat := (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1
    obtain ⟨w, hw⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h Zcl (by
      rintro Y ⟨Z, rfl⟩
      let O_B : QMat := ctx.LB i.1 * Z * (ctx.LB j.1)ᴴ
      let L : Gate (Bus B) := Wᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
      have hAnn := (ctx.hAnn W hWmem X hXker).1
      have hW0 : (weightedBusEffect ctx.ω.matrix L * X).trace = 0 := by
        rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
      -- Compute `mediatorEntry L r s` for ANY `r, s : Bus B`!
      have hMedEntry (r s : Bus B) :
          mediatorEntry L r s =
            ((ctx.LA r.1)ᴴ * siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) r s *
              ctx.LA s.1) ⊗ₖ ((ctx.LB r.1)ᴴ * O_B * ctx.LB s.1) := by
        have hL : L = Dᴴ * ((localLiftA gA)ᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            localLiftA gA) * D := by
          simp only [L, W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        rw [mediatorEntry, hL]
        have hDentry (x y : Whole (Bus B)) :
            D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
          rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
          simpa only [D] using sharedTemporalOp_entry ctx.LA ctx.LB (xa, xb) (ya, yb) xm ym
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hR :
            (∑ p : Path, ∑ k : Bus B,
              (Dᴴ * ((localLiftA gA)ᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                localLiftA gA)) ((a1, b1), r) (p, k) * D (p, k) ((a2, b2), s)) =
            ∑ p : Path,
              (Dᴴ * ((localLiftA gA)ᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                localLiftA gA)) ((a1, b1), r) (p, s) * (ctx.LA s.1 ⊗ₖ ctx.LB s.1) p (a2, b2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single s]
          · rw [hDentry]; simp
          · intro k _ hks; rw [hDentry]; simp [hks]
          · intro hm; exact (hm (Finset.mem_univ s)).elim
        rw [hR]
        have hL1 (p : Path) :
            (Dᴴ * ((localLiftA gA)ᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              localLiftA gA)) ((a1, b1), r) (p, s) =
            ∑ q : Path, ((ctx.LA r.1)ᴴ ⊗ₖ (ctx.LB r.1)ᴴ) (a1, b1) q *
              (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) r s ⊗ₖ O_B) q p := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single r]
          · have hMid := congrFun (congrFun (liftA_heisenberg_tensor_entry gA O O_B r s) q) p
            simp only [Matrix.conjTranspose_apply, hDentry, ↓reduceIte, Matrix.kroneckerMap_apply,
              star_mul'] at hMid ⊢
            change star (ctx.LA r.1 q.1 a1) * star (ctx.LB r.1 q.2 b1) *
              mediatorEntry ((localLiftA gA)ᴴ * ((O ⊗ₖ O_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                localLiftA gA) r s q p = _
            rw [liftA_heisenberg_tensor_entry]
            rfl
          · intro k _ hkr
            simp only [Matrix.conjTranspose_apply, hDentry, if_neg hkr, star_zero, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        simp_rw [hL1]
        have hProd :
            (∑ p : Path,
              (∑ q : Path, ((ctx.LA r.1)ᴴ ⊗ₖ (ctx.LB r.1)ᴴ) (a1, b1) q *
                (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) r s ⊗ₖ O_B) q p) *
                (ctx.LA s.1 ⊗ₖ ctx.LB s.1) p (a2, b2)) =
            (((ctx.LA r.1)ᴴ ⊗ₖ (ctx.LB r.1)ᴴ) *
              (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) r s ⊗ₖ O_B) *
              (ctx.LA s.1 ⊗ₖ ctx.LB s.1)) (a1, b1) (a2, b2) := by
          simp only [Matrix.mul_apply]
        rw [hProd, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hEval (r s : Bus B) (hrs : r ≠ s) (hr1 : r.1 = i.1) (hs2 : s.1 = j.1) :
          weightedBusEffect ctx.ω.matrix L r s =
            (((ctx.LA i.1)ᴴ * (h.H r s • C + z r s • pauliZ) * ctx.LA j.1) *
              sliceA_r3 ctx.ω.matrix Z).trace := by
        have hOB : (ctx.LB i.1)ᴴ * O_B * ctx.LB j.1 = Z := by
          simp only [O_B, Matrix.mul_assoc, (ctx.hLB_unit j.1).1, Matrix.mul_one]
          rw [← Matrix.mul_assoc (ctx.LB i.1)ᴴ (ctx.LB i.1), (ctx.hLB_unit i.1).1, Matrix.one_mul]
        have hM := hMedEntry r s
        rw [hr1, hs2, hOB, hDecomp r s hrs] at hM
        rw [← trace_tensor_slice, ← hM]
        rfl
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hW0
      rw [hEval i j hij rfl rfl, hEval u₀ v₀ huv hOrd1.symm hOrd2.symm] at hW0
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hW0
      have hCancel :
          (h.H u₀ v₀ * z i j - h.H i j * z u₀ v₀) * (Zcl * sliceA_r3 ctx.ω.matrix Z).trace = 0 := by
        dsimp only [Zcl]
        linear_combination hW0
      exact (mul_eq_zero.mp hCancel).resolve_left hΔne)
    exact ⟨w, hw⟩

/-- **REGIME-1 `2 ≤ edgeCount` SINGLETON-MONOMIALITY:**
At `2 ≤ h.edgeCount` (not just `≥ 3`!), `Tr(Q_s) = 1 < 2` already forces `λ = 0` on every
singleton component `{w}`, so every Regime-1 Alice gate maps every singleton component to a single
bare bus vertex `{z}`! -/
theorem eq_tilted_zeroOffPhase_ge2_singletons_monomial
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hZeroOff : ZeroOffPhaseA ctx h gA)
    (c : GraphComp h.H h.hermitian) (hc1 : (compSet h.H h.hermitian c).card = 1) :
    ∃ z : Bus B,
      gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport ({z} : Finset (Bus B)) := by
  obtain ⟨Q, hQeq, _, hQsq, hQtr, d, lam, hQform⟩ :=
    eq_tilted_zero_off_phase_component_projector ctx h gA hgA hZeroOff c
  have hlam0 : lam = 0 := by
    by_contra hlam
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    let E2 := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun e => (compSet h.H h.hermitian e).card = 2)
    have hDnonneg : ∀ k : Bus B, 0 ≤ d k := by
      intro k
      have hDiag := congrFun (congrFun hQsq k) k
      have hQk : Q k k = (d k : ℂ) := by
        rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
          h.diagonal_zero k, mul_zero, add_zero]
      have hSq : (Q * Q) k k = ∑ m : Bus B, Q k m * star (Q k m) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hQH : Q.IsHermitian := by
          rw [Matrix.IsHermitian, hQform, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            h.hermitian.eq]
          congr 1
          · ext r s; by_cases hrs : r = s <;> simp [Matrix.conjTranspose_apply, hrs, Ne.symm]
          · simp
        have hSym : Q m k = star (Q k m) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq m) k).symm
        rw [hSym]
      rw [hSq, hQk] at hDiag
      have hRe := congrArg Complex.re hDiag
      simp only [Complex.ofReal_re, Complex.re_sum] at hRe
      rw [← hRe]
      refine Finset.sum_nonneg fun m _ => ?_
      have : (Q k m * star (Q k m)).re = Complex.normSq (Q k m) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [this]; exact Complex.normSq_nonneg _
    have hEdgeSum : ∀ e ∈ E2, (∑ k ∈ compSet h.H h.hermitian e, d k) = 1 := by
      intro e he
      have he2 : (compSet h.H h.hermitian e).card = 2 := (Finset.mem_filter.mp he).2
      rcases small_component_vertices h.H h.hermitian e (h.small e) with ⟨w, hw⟩ | ⟨u, v, huv, hHuv, hCuv⟩
      · rw [hw, Finset.card_singleton] at he2; omega
      · have hOff := congrFun (congrFun hQsq u) v
        have hQuv : Q u v = (lam : ℂ) * h.H u v := by
          rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add,
            Matrix.smul_apply, smul_eq_mul]
        have hQsum : (Q * Q) u v = (d u : ℂ) * Q u v + Q u v * (d v : ℂ) := by
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Bus B)))]
          · rw [Finset.sum_pair huv]
            have hQu : Q u u = (d u : ℂ) := by
              rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
                smul_eq_mul, h.diagonal_zero, mul_zero, add_zero]
            have hQv : Q v v = (d v : ℂ) := by
              rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
                smul_eq_mul, h.diagonal_zero, mul_zero, add_zero]
            rw [hQu, hQv]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hkNot : k ∉ compSet h.H h.hermitian e := by rw [hCuv]; simp [hk.1, hk.2]
            have hHuk : h.H u k = 0 := by
              by_contra hnz
              have hEq := (compOf_eq_iff h.H h.hermitian u k).mpr
                (Relation.ReflTransGen.single ⟨Ne.symm hk.1, hnz⟩)
              have huMem : u ∈ compSet h.H h.hermitian e := by rw [hCuv]; simp
              exact hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq.symm.trans (Finset.mem_filter.mp huMem).2⟩)
            have hQuk : Q u k = 0 := by
              rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ (Ne.symm hk.1), zero_add,
                Matrix.smul_apply, smul_eq_mul, hHuk, mul_zero]
            rw [hQuk, zero_mul]
        rw [hQsum, hQuv] at hOff
        have hFactor : ((d u + d v : ℝ) : ℂ) * ((lam : ℂ) * h.H u v) = 1 * ((lam : ℂ) * h.H u v) := by
          push_cast; linear_combination hOff
        have hSum1 : ((d u + d v : ℝ) : ℂ) = 1 :=
          mul_right_cancel₀ (mul_ne_zero hlamC hHuv) hFactor
        have hR1 : d u + d v = 1 := by exact_mod_cast hSum1
        rw [hCuv, Finset.sum_pair huv]; exact hR1
    have hTrReal : (∑ k : Bus B, d k) = 1 := by
      have hTr1 : Q.trace = ∑ k : Bus B, (d k : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, hQform, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, h.diagonal_zero, mul_zero, add_zero]
      rw [hTr1, hc1, Nat.cast_one] at hQtr
      exact_mod_cast hQtr
    have hDisj : (E2 : Set (GraphComp h.H h.hermitian)).PairwiseDisjoint (fun e => compSet h.H h.hermitian e) := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
    have hGe : (E2.card : ℝ) ≤ ∑ k : Bus B, d k := by
      calc
        (E2.card : ℝ) = ∑ e ∈ E2, (1 : ℝ) := by simp
        _ = ∑ e ∈ E2, ∑ k ∈ compSet h.H h.hermitian e, d k :=
            Finset.sum_congr rfl fun e he => (hEdgeSum e he).symm
        _ = ∑ k ∈ E2.biUnion (fun e => compSet h.H h.hermitian e), d k :=
            (Finset.sum_biUnion hDisj).symm
        _ ≤ ∑ k ∈ Finset.univ, d k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hDnonneg k)
    have hE2ge : (2 : ℝ) ≤ (E2.card : ℝ) := by exact_mod_cast hCount
    linarith
  have hQdiag : Q = Matrix.diagonal (fun k => (d k : ℂ)) := by simpa [hlam0] using hQform
  obtain ⟨S, hSQ, hScard⟩ := diagonal_projector_is_support d hQdiag hQsq
  have hS1 : S.card = 1 := by
    have : (S.card : ℂ) = 1 := by rw [← hScard, hQtr, hc1]; norm_num
    exact_mod_cast this
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hS1
  exact ⟨z, by rw [hQeq, hSQ]⟩

/-- **PSD SQUARE-ROOT COMMUTATION:** If `ω` is positive semidefinite and unitary `U` satisfies
`U * (ω * ω) * Uᴴ = ω * ω`, then `U * ω * Uᴴ = ω`! -/
private theorem posSemidef_conj_eq_of_sq_conj_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ω U : CMatrix n n) (hω : ω.PosSemidef) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hSq : U * (ω * ω) * Uᴴ = ω * ω) :
    U * ω * Uᴴ = ω := by
  have hH : ω.IsHermitian := hω.isHermitian
  let Q : CMatrix n n := (hH.eigenvectorUnitary : CMatrix n n)
  have hQL : Qᴴ * Q = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQR : Q * Qᴴ = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  let D : CMatrix n n := Matrix.diagonal (fun i => (ev i : ℂ))
  have hSpec : ω = Q * D * Qᴴ := by
    simpa only [Q, D, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let W : CMatrix n n := Qᴴ * U * Q
  have hSqComm : U * (ω * ω) = (ω * ω) * U := by
    calc
      U * (ω * ω) = U * (ω * ω) * (Uᴴ * U) := by rw [hUL, Matrix.mul_one]
      _ = (U * (ω * ω) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = (ω * ω) * U := by rw [hSq]
  have hDsq : ω * ω = Q * (D * D) * Qᴴ := by
    rw [hSpec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ Q, hQL, Matrix.one_mul]
  have hWcommSq : W * (D * D) = (D * D) * W := by
    calc
      W * (D * D) = Qᴴ * (U * (Q * (D * D) * Qᴴ)) * Q := by
        simp only [W, Matrix.mul_assoc, hQL, Matrix.mul_one]
      _ = Qᴴ * ((Q * (D * D) * Qᴴ) * U) * Q := by rw [← hDsq, hSqComm, hDsq]
      _ = (D * D) * W := by
        simp only [W, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qᴴ Q, hQL, Matrix.one_mul]
  have hWcomm : W * D = D * W := by
    ext i j
    have h0 := congrFun (congrFun hWcommSq i) j
    have hD2 : D * D = Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      congr 1; funext k; push_cast; rfl
    rw [hD2, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hEv : ev i = ev j
    · rw [hEv]; ring
    · have hNNi : 0 ≤ ev i := hω.eigenvalues_nonneg i
      have hNNj : 0 ≤ ev j := hω.eigenvalues_nonneg j
      have hSqNe : ev i * ev i ≠ ev j * ev j := by
        intro hEq
        have hFac : (ev i - ev j) * (ev i + ev j) = 0 := by linarith
        rcases mul_eq_zero.mp hFac with h1 | h2
        · exact hEv (sub_eq_zero.mp h1)
        · exact hEv (by linarith)
      have hDiffNe : ((ev j * ev j : ℝ) : ℂ) - ((ev i * ev i : ℝ) : ℂ) ≠ 0 := by
        intro hz
        have : ev j * ev j = ev i * ev i := by
          exact_mod_cast sub_eq_zero.mp hz
        exact hSqNe this.symm
      have hWij : W i j = 0 :=
        (mul_eq_zero.mp (show W i j * (((ev j * ev j : ℝ) : ℂ) - ((ev i * ev i : ℝ) : ℂ)) = 0 by
          linear_combination h0)).resolve_right hDiffNe
      rw [hWij, zero_mul, mul_zero]
  have hUcomm : U * ω = ω * U := by
    calc
      U * ω = Q * (W * D) * Qᴴ := by
        rw [hSpec]
        simp only [W, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Qᴴ, hQR, Matrix.one_mul]
      _ = Q * (D * W) * Qᴴ := by rw [hWcomm]
      _ = ω * U := by
        rw [hSpec]
        simp only [W, Matrix.mul_assoc]
        rw [hQR, Matrix.mul_one]
  calc
    U * ω * Uᴴ = ω * (U * Uᴴ) := by rw [hUcomm, Matrix.mul_assoc]
    _ = ω := by rw [hUR, Matrix.mul_one]

/-- Local ray-transport record for `eq_tilted_zeroOffPhase_edge2_crossOrder_maps_bare_subsets`
(self-contained so all fields are accessible in this module without private-field projection). -/
private structure PairRayTransportR4 (g : SiteGate B)
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (source out0 : PhasePair H hH) where
  v0 : Bus B → ℂ
  w0 : Bus B → ℂ
  U0 : QMat
  u0 : U0ᴴ * U0 = 1
  nv0 : (∑ k, star (v0 k) * v0 k) = 1
  nw0 : (∑ k, star (w0 k) * w0 k) = 1
  v0supp : ∀ k ∉ compSet H hH (PhasePair.comp source), v0 k = 0
  w0supp : ∀ k ∉ compSet H hH (PhasePair.comp out0), w0 k = 0
  w0ne : w0 (PhasePair.u out0) ≠ 0
  gate0 : g * onSite (rayOuter v0 v0) = U0 ⊗ₖ rayOuter w0 v0

omit [Nonempty B] in
private theorem split_projector_pair_ray_r4
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian} (e : PhasePair H hH)
    (P : CMatrix (Bus B) (Bus B)) (hP : P.IsHermitian) (hSq : P * P = P)
    (d : Bus B → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hForm : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H) :
    ∃ w : Bus B → ℂ, (∑ i, star (w i) * w i) = 1 ∧ w (PhasePair.u e) ≠ 0 ∧ w (PhasePair.v e) ≠ 0 ∧
      (∀ i, i ∉ compSet H hH (PhasePair.comp e) → w i = 0) ∧
      mediatorSupportProj (compSet H hH (PhasePair.comp e)) * P = Matrix.vecMulVec w (star w) := by
  let u := PhasePair.u e
  let v := PhasePair.v e
  let S := compSet H hH (PhasePair.comp e)
  have hS : S = {u, v} := PhasePair.vertices e
  have huv : u ≠ v := PhasePair.distinct e
  have huv' : u ∈ S := by rw [hS]; simp
  have hvu' : v ∈ S := by rw [hS]; simp
  have hOff (i j : Bus B) (hi : i ∈ S) (hj : j ∉ S) : P i j = 0 := by
    have hne : i ≠ j := fun eq => hj (eq ▸ hi)
    have hCompNe : compOf H hH i ≠ compOf H hH j := by
      intro hEq
      have hiC := (Finset.mem_filter.mp hi).2
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq.symm.trans hiC⟩)
    have he' : H i j = 0 := by
      by_contra hnz
      exact hCompNe ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hne, hnz⟩))
    rw [hForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
      he', smul_zero, zero_add]
  have hEntry (i j : Bus B) (hi : i ≠ j) : P i j = (t : ℂ) * H i j := by
    rw [hForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hi, zero_add, Matrix.smul_apply, smul_eq_mul]
  have hPuv : P u v ≠ 0 := by
    rw [hEntry u v huv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (PhasePair.edge e)
  have hSym (i j : Bus B) : star (P i j) = P j i := by
    exact congrFun (congrFun hP.eq j) i
  have hSum (i j : Bus B) (hi : i ∈ S) : P i u * P u j + P i v * P v j = P i j := by
    have he := congrFun (congrFun hSq i) j
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S)
      (fun m _ hm => by rw [hOff i m hi hm, zero_mul]), hS, Finset.sum_pair huv] at he
    exact he
  have hTr : P u u + P v v = 1 := by
    apply mul_right_cancel₀ hPuv
    linear_combination hSum u v huv'
  have hProd : P u u * P v v = P v u * P u v := by
    have h := hSum u u huv'
    linear_combination -h + P u u * hTr
  have hPuu : P u u ≠ 0 := by
    intro hz
    rw [hz, zero_mul, ← hSym u v] at hProd
    exact mul_ne_zero (star_ne_zero.mpr hPuv) hPuv hProd.symm
  have hPSD : P.PosSemidef := by
    simpa only [hP.eq, hSq] using Matrix.posSemidef_conjTranspose_mul_self P
  have hReal : P u u = ((P u u).re : ℂ) := by
    exact Complex.ext rfl (by simpa only [Complex.zero_im, Complex.ofReal_im] using
      (hPSD.diag_nonneg (i := u)).2.symm)
  let c : ℂ := (Real.sqrt (P u u).re : ℝ)
  have hcStar : star c = c := by simp [c]
  have hcSq : c * c = P u u := by
    rw [hReal]
    dsimp only [c]
    norm_cast
    exact Real.mul_self_sqrt (by simpa only [Complex.zero_re] using (hPSD.diag_nonneg (i := u)).1)
  have hc : c ≠ 0 := fun h => hPuu (by simpa only [h, zero_mul] using hcSq.symm)
  let w : Bus B → ℂ := fun i => if i ∈ S then P i u / c else 0
  have hwu : w u = c := by
    simp only [w, huv', if_true, ← hcSq]
    exact mul_div_cancel_right₀ c hc
  have hwv : w v = P v u / c := by simp [w, hvu']
  have hwv' : w v ≠ 0 := by
    rw [hwv, ← hSym]
    exact div_ne_zero (star_ne_zero.mpr hPuv) hc
  have hOuter : mediatorSupportProj S * P = Matrix.vecMulVec w (star w) := by
    rw [mediatorSupportProj]
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi, if_true, one_mul]
        rw [hS] at hi hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rw [hwu, hcStar, hcSq]
        · rw [hwu, hwv, star_div₀, hcStar, hSym]
          field_simp
        · rw [hwu, hwv, hcStar]
          field_simp
        · rw [hwv, star_div₀, hcStar, hSym]
          field_simp
          linear_combination hProd + P v v * hcSq
      · simp [w, hi, hj, hOff i j hi hj]
    · simp [w, hi]
  have hwNorm : (∑ i, star (w i) * w i) = 1 := by
    have hTrace := congrArg Matrix.trace hOuter
    simp only [Matrix.trace] at hTrace
    have hL : (∑ i, (mediatorSupportProj S * P).diag i) = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => by simp [mediatorSupportProj, Matrix.diagonal_mul, hi]),
        hS, Finset.sum_pair huv]
      simpa [mediatorSupportProj, Matrix.diagonal_mul, huv', hvu'] using hTr
    have hR : (∑ i, (Matrix.vecMulVec w (star w)).diag i) = 1 := hTrace.symm.trans hL
    simpa only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using hR
  exact ⟨w, hwNorm, hwu ▸ hc, hwv', fun i hi => by
    change i ∉ S at hi
    exact if_neg hi, hOuter⟩

omit [Nonempty B] in
private theorem component_scalar_commutes_r4 (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) (P : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ)
    (hP : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H) :
    mediatorSupportProj (compSet H hH c) * P = P * mediatorSupportProj (compSet H hH c) := by
  unfold mediatorSupportProj
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i ∈ compSet H hH c <;> by_cases hj : j ∈ compSet H hH c
  · simp [hi, hj]
  · have hij : i ≠ j := fun eq => hj (eq ▸ hi)
    have hCompNe : compOf H hH i ≠ compOf H hH j := fun hEq =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq.symm.trans (Finset.mem_filter.mp hi).2⟩)
    have hH0 : H i j = 0 := by
      by_contra hnz
      exact hCompNe ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hnz⟩))
    simp [hi, hj, hP, Matrix.diagonal_apply_ne _ hij, hH0]
  · have hij : i ≠ j := fun eq => hi (eq ▸ hj)
    have hCompNe : compOf H hH i ≠ compOf H hH j := fun hEq =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq.trans (Finset.mem_filter.mp hj).2⟩)
    have hH0 : H i j = 0 := by
      by_contra hnz
      exact hCompNe ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hnz⟩))
    simp [hi, hj, hP, Matrix.diagonal_apply_ne _ hij, hH0]
  · simp [hi, hj]

omit [Nonempty B] in
private theorem two_ray_transport_factor_r4 (g : SiteGate B) (hU : gᴴ * g = 1)
    (v w : Bus B → ℂ) (hv : (∑ k, star (v k) * v k) = 1)
    (hw : (∑ k, star (w k) * w k) = 1)
    (hMove : g * ((1 : QMat) ⊗ₖ rayOuter v v) * gᴴ = (1 : QMat) ⊗ₖ rayOuter w w) :
    ∃ U : QMat, Uᴴ * U = 1 ∧ g * ((1 : QMat) ⊗ₖ rayOuter v v) = U ⊗ₖ rayOuter w v := by
  let F : SiteGate B := (1 : QMat) ⊗ₖ rayOuter v v
  let G : SiteGate B := (1 : QMat) ⊗ₖ rayOuter w w
  have hRayProd (a b c d : Bus B → ℂ) :
      rayOuter a b * rayOuter c d = (∑ k : Bus B, star (b k) * c k) • rayOuter a d := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hRayAdj (a b : Bus B → ℂ) : (rayOuter a b)ᴴ = rayOuter b a := by
    ext i j; simp [Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply, mul_comm]
  have hFS : F * F = F := by
    simp only [F, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRayProd, hv, one_smul]
  have hFH : Fᴴ = F := by
    simp only [F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hRayAdj]
  have hInter : G * g = g * F := by
    change g * F * gᴴ = G at hMove
    rw [← hMove, Matrix.mul_assoc (g * F), hU, Matrix.mul_one]
  let U : QMat := fun a b => ∑ m : Bus B, ∑ r : Bus B, star (w m) * g (a, m) (b, r) * v r
  have hSand : G * g * F = U ⊗ₖ rayOuter w v := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, U, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
    have hG1 (xa : Qubit) (r : Bus B) :
        (G * g) (a1, m1) (xa, r) = w m1 * ∑ m : Bus B, star (w m) * g (a1, m) (xa, r) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a1]
      · simp only [G, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, rayOuter,
          Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      · intro y _ hy; refine Finset.sum_eq_zero fun m _ => by
          simp [G, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy)]
      · intro hm; exact (hm (Finset.mem_univ a1)).elim
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · simp_rw [hG1]
      simp only [F, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, rayOuter,
        Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
    · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by
        simp [F, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
    · intro hm; exact (hm (Finset.mem_univ a2)).elim
  have hForm : g * F = U ⊗ₖ rayOuter w v := by
    rw [← hSand, hInter, Matrix.mul_assoc, hFS]
  refine ⟨U, ?_, hForm⟩
  have hProd : (g * F)ᴴ * (g * F) = F := by
    simp only [Matrix.conjTranspose_mul, hFH, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hU, Matrix.one_mul, hFS]
  rw [hForm, Matrix.conjTranspose_kronecker, hRayAdj, ← Matrix.mul_kronecker_mul,
    hRayProd, hw, one_smul] at hProd
  obtain ⟨m, hm⟩ : ∃ m : Bus B, v m ≠ 0 := by
    by_contra hc; push_neg at hc; simp [hc] at hv
  ext a b
  have eq := congrFun (congrFun hProd (a, m)) (b, m)
  simp only [F, Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply] at eq
  exact mul_right_cancel₀ (mul_ne_zero hm (star_ne_zero.mpr hm)) eq

omit [Nonempty B] in
private theorem construct_pair_ray_transport_r4
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (source out0 : PhasePair H hH)
    (g : SiteGate B) (hU : gᴴ * g = 1) (P Q : CMatrix (Bus B) (Bus B))
    (hP : gᴴ * onSite (pairProj out0) * g = onSite P)
    (hQ : g * onSite (pairProj source) * gᴴ = onSite Q)
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q)
    (dP dQ : Bus B → ℝ) (tP tQ : ℝ) (hPt : tP ≠ 0) (hQt : tQ ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • H) :
    Nonempty (PairRayTransportR4 g source out0) := by
  obtain ⟨v0, hv0, _, _, hv0S, hv0E⟩ := split_projector_pair_ray_r4 source P hPH hPI dP tP hPt hPForm
  obtain ⟨w0, hw0, hw0N, _, hw0S, hw0E⟩ := split_projector_pair_ray_r4 out0 Q hQH hQI dQ tQ hQt hQForm
  have hUR := mul_eq_one_comm.mp hU
  have hPout : g * onSite P * gᴴ = onSite (pairProj out0) := by
    rw [← hP]
    simp only [Matrix.mul_assoc, hUR, Matrix.mul_one]
    rw [← Matrix.mul_assoc g gᴴ, hUR, Matrix.one_mul]
  change pairProj source * P = rayOuter v0 v0 at hv0E
  change pairProj out0 * Q = rayOuter w0 w0 at hw0E
  have eq0 : g * onSite (rayOuter v0 v0) * gᴴ = onSite (rayOuter w0 w0) := by
    rw [← hv0E, ← hw0E]
    have hComm : pairProj source * P = P * pairProj source :=
      component_scalar_commutes_r4 H hH (PhasePair.comp source) P dP tP hPForm
    calc
      g * onSite (pairProj source * P) * gᴴ
          = g * (onSite P * ((gᴴ * g) * onSite (pairProj source))) * gᴴ := by
            rw [hComm, hU, Matrix.one_mul]
            simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = (g * onSite P * gᴴ) * (g * onSite (pairProj source) * gᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = onSite (pairProj out0 * Q) := by
            rw [hPout, hQ]; simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  obtain ⟨U0, hU0, hg0⟩ := two_ray_transport_factor_r4 g hU v0 w0 hv0 hw0 eq0
  exact ⟨⟨v0, w0, U0, hU0, hv0, hw0, hv0S, hw0S, hw0N, hg0⟩⟩

/-- Reduced Bob marginal `ω_B := Tr_A(ω)` of a two-qubit matter state `ω`. -/
def reducedB_r4 (ω : Matter) : QMat :=
  fun b1 b2 => ∑ a : Qubit, ω (a, b1) (a, b2)

/-- **REGIME-1 `edgeCount = 2` CROSS-ORDER `D * gA` `λ ≠ 0` ELIMINATION (CLOSES EVEN THE
SINGLE-GATE-INVISIBLE `gA_ixyz` SHARPNESS WITNESS!):**
Suppose `h.edgeCount = 2`, both matching edges are cross-order (`∀ i j, h.H i j ≠ 0 → i.1 ≠ j.1`),
and `ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ`.
Then EVERY admitted Regime-1 Alice gate `gA` (`ZeroOffPhaseA ctx h gA` and `ZeroOffPhaseA ctx h gAᴴ`)
maps BOTH 2-vertex components to bare 2-element bus subsets (`λ = 0`)! -/
theorem eq_tilted_zeroOffPhase_edge2_crossOrder_maps_bare_subsets
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hTwo : h.edgeCount = 2)
    (hCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockB : ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠
      ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hZeroFwd : ZeroOffPhaseA ctx h gA) (hZeroBwd : ZeroOffPhaseA ctx h gAᴴ) :
    ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
      S.card = (compSet h.H h.hermitian c).card ∧
      gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  have hCount2 : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card := by
    change 2 ≤ h.edgeCount; omega
  -- Extract the two distinct 2-vertex components `e, f`!
  obtain ⟨c1, c2, h12, hE2eq⟩ := Finset.card_eq_two.mp (show (EdgeComponents h.H h.hermitian).card = 2 from hTwo)
  have hc1_2 : (compSet h.H h.hermitian c1).card = 2 := by
    have : c1 ∈ EdgeComponents h.H h.hermitian := by rw [hE2eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hc2_2 : (compSet h.H h.hermitian c2).card = 2 := by
    have : c2 ∈ EdgeComponents h.H h.hermitian := by rw [hE2eq]; simp
    exact (Finset.mem_filter.mp this).2
  obtain ⟨e, heComp⟩ := phasePair_of_card_two h.H h.hermitian c1 hc1_2
  obtain ⟨f, hfComp⟩ := phasePair_of_card_two h.H h.hermitian c2 hc2_2
  have hef : PhasePair.comp e ≠ PhasePair.comp f := by rw [heComp, hfComp]; exact h12
  -- First prove: for EVERY `c : GraphComp` of card 2, `λ = 0` in `eq_tilted_zero_off_phase_component_projector`!
  have hNoLam (src oth : PhasePair h.H h.hermitian) (hso : PhasePair.comp src ≠ PhasePair.comp oth)
      (hEdges : EdgeComponents h.H h.hermitian = {PhasePair.comp src, PhasePair.comp oth}) :
      ∃ S : Finset (Bus B), S.card = 2 ∧
        gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gAᴴ = siteSupport S := by
    obtain ⟨Q, hQ, hQH, hQI, hQT, dQ, tQ, hQForm⟩ :=
      eq_tilted_zero_off_phase_component_projector ctx h gA hgA hZeroFwd (PhasePair.comp src)
    obtain ⟨R, hR, hRH, hRI, hRT, dR, tR, hRForm⟩ :=
      eq_tilted_zero_off_phase_component_projector ctx h gA hgA hZeroFwd (PhasePair.comp oth)
    obtain ⟨P, hP, hPH, hPI, hPT, dP, tP, hPForm⟩ :=
      eq_tilted_zero_off_phase_component_projector ctx h gAᴴ hgAH hZeroBwd (PhasePair.comp src)
    have hCardSrc : (compSet h.H h.hermitian (PhasePair.comp src)).card = 2 := by
      rw [PhasePair.vertices src, Finset.card_pair (PhasePair.distinct src)]
    have hCardOth : (compSet h.H h.hermitian (PhasePair.comp oth)).card = 2 := by
      rw [PhasePair.vertices oth, Finset.card_pair (PhasePair.distinct oth)]
    rw [hCardSrc] at hQT hPT
    rw [hCardOth] at hRT
    by_cases htQ : tQ = 0
    · have hQd : Q = Matrix.diagonal (fun k => (dQ k : ℂ)) := by simpa [htQ] using hQForm
      obtain ⟨S, hSQ, hScard⟩ := diagonal_projector_is_support dQ hQd hQI
      have hS2 : S.card = 2 := by exact_mod_cast hScard.symm.trans hQT
      exact ⟨S, hS2, by rw [hQ, hSQ]⟩
    · exfalso
      -- First show `tR ≠ 0` and `tP ≠ 0`!
      -- Note: all singletons map to bare singletons under `gA` and `gAᴴ`, so `Q + R` is supported on `src ∪ oth`!
      -- Even simpler: compute `tQ + tR = 0` directly from `Q + R = I - ∑_{singletons} E_{z_s, z_s}`!
      have hQR_diag : ∀ x y : Bus B, x ≠ y → (Q + R) x y = 0 := by
        -- Since `gA` maps every singleton component to a bare singleton `{z_s}`, the sum of all
        -- singleton images is a diagonal matrix, hence `Q + R = 1 - ∑_{singletons} E_{z_s}` is diagonal!
        have hSumAll : (∑ c : GraphComp h.H h.hermitian, siteSupport (compSet h.H h.hermitian c)) = 1 := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm
            rw [Finset.sum_eq_single (compOf h.H h.hermitian m1)]
            · simp [compSet]
            · intro c _ hc; simp [compSet, Ne.symm hc]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · simp [hm]
          · simp [ha]
          · simp [ha]
        have hConjSum :
            gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gAᴴ +
            gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp oth)) * gAᴴ +
            ∑ c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 1),
              gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = 1 := by
          have hSplit :
              siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) +
              siteSupport (compSet h.H h.hermitian (PhasePair.comp oth)) +
              ∑ c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
                (fun c => (compSet h.H h.hermitian c).card = 1),
                siteSupport (compSet h.H h.hermitian c) = 1 := by
            rw [← hSumAll]
            let S1 := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 1)
            have hUnion : (Finset.univ : Finset (GraphComp h.H h.hermitian)) =
                EdgeComponents h.H h.hermitian ∪ S1 := by
              ext c; simp only [Finset.mem_univ, Finset.mem_union, EdgeComponents, S1,
                Finset.mem_filter, true_and, true_iff]
              have hPos : 0 < (compSet h.H h.hermitian c).card := by
                obtain ⟨w, hw⟩ := compOf_surjective h.H h.hermitian c
                exact Finset.card_pos.mpr ⟨w, by simp [compSet, hw]⟩
              have hLe := h.small c
              omega
            have hDisj : Disjoint (EdgeComponents h.H h.hermitian) S1 := by
              rw [Finset.disjoint_left]
              intro c hc1 hc2
              have h2 := (Finset.mem_filter.mp hc1).2
              have h1 := (Finset.mem_filter.mp hc2).2
              omega
            conv_rhs => rw [hUnion, Finset.sum_union hDisj, hEdges, Finset.sum_pair hso]
          calc
            gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gAᴴ +
            gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp oth)) * gAᴴ +
            ∑ c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 1),
              gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ
                = gA * (siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) +
                  siteSupport (compSet h.H h.hermitian (PhasePair.comp oth)) +
                  ∑ c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
                    (fun c => (compSet h.H h.hermitian c).card = 1),
                    siteSupport (compSet h.H h.hermitian c)) * gAᴴ := by
                  simp only [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
            _ = gA * 1 * gAᴴ := by rw [hSplit]
            _ = 1 := by rw [Matrix.mul_one, hgAR]
        intro x y hxy
        have h0 := congrFun (congrFun hConjSum (0, x)) (0, y)
        rw [hQ, hR] at h0
        have hSingZero :
            (∑ c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 1),
              gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ) (0, x) (0, y) = 0 := by
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun c hc => ?_
          obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA
            hZeroFwd c (Finset.mem_filter.mp hc).2
          rw [hz]
          simp [siteSupport, mediatorSupportProj, hxy]
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          hSingZero, add_zero, Matrix.one_apply, Prod.mk.injEq, hxy, and_false, ↓reduceIte] at h0
        simpa [Matrix.add_apply] using h0
      have htR : tR ≠ 0 := by
        intro h0
        have hxy := hQR_diag (PhasePair.u src) (PhasePair.v src) (PhasePair.distinct src)
        rw [Matrix.add_apply, hQForm, hRForm, h0, Complex.ofReal_zero, zero_smul, add_zero] at hxy
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src), zero_add,
          add_zero, Matrix.smul_apply, smul_eq_mul] at hxy
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src) hxy
      -- Now prove `tP ≠ 0`! If `tP = 0`, then `P = diag(S_P)` with `|S_P| = 2`.
      -- Since `Q` has nonzero `(src.u, src.v)` entry, `S_P` cannot equal `src` or `oth`, so `S_P`
      -- splits `src` and `oth` (`S_P = {i1, i2}` with `h.H i1 i2 = 0`); then `gA` maps `{i1}` to a
      -- rank-1 matrix in `InStrictB2LReal h.H`, which by `matching_rank_one_offdiag_zero` is diagonal,
      -- forcing `Q` to have a `1` on the diagonal of `src`, contradicting `tQ ≠ 0`!
      have htP : tP ≠ 0 := by
        intro h0
        have hPd : P = Matrix.diagonal (fun k => (dP k : ℂ)) := by simpa [h0] using hPForm
        obtain ⟨SP, hSP, hSPcard⟩ := diagonal_projector_is_support dP hPd hPI
        have hSP2 : SP.card = 2 := by exact_mod_cast hSPcard.symm.trans hPT
        have hBackP : gA * siteSupport SP * gAᴴ = siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) := by
          have hP' : gAᴴ * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gA = siteSupport SP := by
            simpa only [Matrix.conjTranspose_conjTranspose, hSP] using hP
          calc
            gA * siteSupport SP * gAᴴ
                = gA * (gAᴴ * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gA) * gAᴴ := by
                  rw [hP']
            _ = siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) := by
                  simp only [Matrix.mul_assoc, hgAR, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gA gAᴴ, hgAR, Matrix.one_mul]
        obtain ⟨x, y, hxy, hSPxy⟩ := Finset.card_eq_two.mp hSP2
        -- Check whether `SP = compSet src` or `SP = compSet oth` (both contradict `tQ ≠ 0`!):
        have hNotSrc : SP ≠ compSet h.H h.hermitian (PhasePair.comp src) := by
          intro hEq
          rw [hEq, hQ] at hBackP
          have hEqM := kron_one_left_injective hBackP
          have hE := congrFun (congrFun hEqM (PhasePair.u src)) (PhasePair.v src)
          rw [hQForm] at hE
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src), zero_add,
            Matrix.smul_apply, smul_eq_mul, mediatorSupportProj] at hE
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src) hE
        have hNotOth : SP ≠ compSet h.H h.hermitian (PhasePair.comp oth) := by
          intro hEq
          rw [hEq, hR] at hBackP
          have hEqM := kron_one_left_injective hBackP
          have hE := congrFun (congrFun hEqM (PhasePair.u src)) (PhasePair.v src)
          rw [hRForm] at hE
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src), zero_add,
            Matrix.smul_apply, smul_eq_mul, mediatorSupportProj] at hE
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htR) (PhasePair.edge src) hE
        -- Also `SP` cannot intersect any singleton component `{z}` (otherwise `gA` sends `{z}` into `src`,
        -- forcing a bare singleton in `src`, so `Q + R` wouldn't have trace 4 on `src ∪ oth`? Even simpler:
        -- `gA * siteSupport {z} * gAᴴ = siteSupport {w}` is orthogonal to `siteSupport src`? No, `{z} ⊆ SP`
        -- means `w ∈ src` while `z` is a singleton, so `gA * siteSupport {z} * gAᴴ` lies inside `siteSupport src`
        -- AND is orthogonal to `Q = gA * siteSupport src * gAᴴ` AND `R = gA * siteSupport oth * gAᴴ`,
        -- hence `Q w w = 0` and `R w w = 0`, contradicting `Q w w + R w w = 1`? Even better:
        -- `w ∈ src` has `Q * E_{ww} = 0 ⇒ (Q * E_{ww}) (src.u) w = Q (src.u) w = 0`, contradicting `tQ ≠ 0`!).
        have hNoSing (k : Bus B) (hkSP : k ∈ SP) : (compSet h.H h.hermitian (compOf h.H h.hermitian k)).card = 2 := by
          have hPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian k)).card :=
            Finset.card_pos.mpr ⟨k, by simp [compSet]⟩
          have hLe := h.small (compOf h.H h.hermitian k)
          by_contra hNe2
          have hk1 : (compSet h.H h.hermitian (compOf h.H h.hermitian k)).card = 1 := by omega
          obtain ⟨w, hw⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd
            (compOf h.H h.hermitian k) hk1
          have hEqK : compSet h.H h.hermitian (compOf h.H h.hermitian k) = {k} :=
            (Finset.eq_of_subset_of_card_le
              (by intro m hm; rw [Finset.mem_singleton] at hm; subst hm; simp [compSet])
              (by rw [hk1, Finset.card_singleton])).symm
          rw [hEqK] at hw
          -- Since `{k} ⊆ SP`, `siteSupport {w} ≤ siteSupport src`, so `w ∈ compSet src`:
          have hProdSP : siteSupport ({w} : Finset (Bus B)) * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) =
              siteSupport ({w} : Finset (Bus B)) := by
            rw [← hw, ← hBackP]
            have hSub : siteSupport ({k} : Finset (Bus B)) * siteSupport SP = siteSupport ({k} : Finset (Bus B)) := by
              simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
                Matrix.diagonal_mul_diagonal]
              congr 2; funext m; by_cases hm : m = k <;> simp [hm, hkSP]
            calc
              gA * siteSupport ({k} : Finset (Bus B)) * gAᴴ * (gA * siteSupport SP * gAᴴ)
                  = gA * (siteSupport ({k} : Finset (Bus B)) * ((gAᴴ * gA) * siteSupport SP)) * gAᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = gA * siteSupport ({k} : Finset (Bus B)) * gAᴴ := by rw [hgAU, Matrix.one_mul, hSub]
          have hwSrc : w ∈ compSet h.H h.hermitian (PhasePair.comp src) := by
            by_contra hwNot
            have h0 := congrFun (congrFun hProdSP (0, w)) (0, w)
            simp [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
              Matrix.diagonal_mul_diagonal, hwNot] at h0
          -- Yet `{k}` is disjoint from `compSet src` (different cardinalities 1 vs 2!), so `siteSupport {w} * (1 ⊗ Q) = 0`!
          have hDisjK : siteSupport ({k} : Finset (Bus B)) *
              siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) = 0 := by
            have hkNot : k ∉ compSet h.H h.hermitian (PhasePair.comp src) := by
              intro hm
              have hEqC := (Finset.mem_filter.mp hm).2
              rw [hEqC, hCardSrc] at hk1; omega
            ext ⟨a1, m1⟩ ⟨a2, m2⟩
            simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
              Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.diagonal_apply, Matrix.zero_apply]
            by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases hmk : m1 = k
            · subst ha; subst hm; subst hmk; simp [hkNot]
            · simp [hmk]
            · simp [hm]
            · simp [hm]
            · simp [ha]
            · simp [ha]
            · simp [ha]
            · simp [ha]
          have hQzero : siteSupport ({w} : Finset (Bus B)) * ((1 : QMat) ⊗ₖ Q) = 0 := by
            rw [← hw, ← hQ]
            calc
              gA * siteSupport ({k} : Finset (Bus B)) * gAᴴ *
                  (gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gAᴴ)
                  = gA * (siteSupport ({k} : Finset (Bus B)) *
                      ((gAᴴ * gA) * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)))) * gAᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hgAU, Matrix.one_mul, hDisjK, Matrix.mul_zero, Matrix.zero_mul]
          -- Evaluating at `(w, other_vertex_of_src)` gives `Q w other = 0`, contradicting `tQ ≠ 0`!
          rw [PhasePair.vertices src] at hwSrc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwSrc
          rcases hwSrc with rfl | rfl
          · have h0 := congrFun (congrFun hQzero (0, PhasePair.u src)) (0, PhasePair.v src)
            simp only [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
              Matrix.diagonal_mul, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
              Finset.mem_singleton, ↓reduceIte, Matrix.zero_apply] at h0
            rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src),
              zero_add, Matrix.smul_apply, smul_eq_mul] at h0
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src) h0
          · have h0 := congrFun (congrFun hQzero (0, PhasePair.v src)) (0, PhasePair.u src)
            simp only [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
              Matrix.diagonal_mul, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
              Finset.mem_singleton, ↓reduceIte, Matrix.zero_apply] at h0
            rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src).symm,
              zero_add, Matrix.smul_apply, smul_eq_mul] at h0
            have hSym : h.H (PhasePair.v src) (PhasePair.u src) = star (h.H (PhasePair.u src) (PhasePair.v src)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (PhasePair.v src)) (PhasePair.u src)).symm
            rw [hSym] at h0
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (star_ne_zero.mpr (PhasePair.edge src)) h0
        -- Therefore BOTH `x` and `y` lie in `{src, oth}`, and since `SP ≠ src` and `SP ≠ oth`,
        -- one lies in `src` and one lies in `oth`! So `h.H x y = 0`!
        have hxMem : compOf h.H h.hermitian x ∈ EdgeComponents h.H h.hermitian :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNoSing x (by rw [hSPxy]; simp)⟩
        have hyMem : compOf h.H h.hermitian y ∈ EdgeComponents h.H h.hermitian :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNoSing y (by rw [hSPxy]; simp)⟩
        rw [hEdges, Finset.mem_insert, Finset.mem_singleton] at hxMem hyMem
        have hSplitXY : compOf h.H h.hermitian x ≠ compOf h.H h.hermitian y := by
          intro hEq
          rcases hxMem with h1 | h1
          · have hSub : SP ⊆ compSet h.H h.hermitian (PhasePair.comp src) := by
              intro k hk; rw [hSPxy, Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · simp [compSet, h1]
              · simp [compSet, ← hEq, h1]
            exact hNotSrc (Finset.eq_of_subset_of_card_le hSub (by rw [hCardSrc, hSP2]))
          · have hSub : SP ⊆ compSet h.H h.hermitian (PhasePair.comp oth) := by
              intro k hk; rw [hSPxy, Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · simp [compSet, h1]
              · simp [compSet, ← hEq, h1]
            exact hNotOth (Finset.eq_of_subset_of_card_le hSub (by rw [hCardOth, hSP2]))
        -- Without loss of generality let `x0 ∈ SP` be the vertex in `compSet src`, and `y0 ∈ SP` in `compSet oth`!
        have hExSplit : ∃ x0 y0 : Bus B, SP = {x0, y0} ∧ x0 ≠ y0 ∧
            x0 ∈ compSet h.H h.hermitian (PhasePair.comp src) ∧
            y0 ∈ compSet h.H h.hermitian (PhasePair.comp oth) := by
          rcases hxMem with hx1 | hx1 <;> rcases hyMem with hy1 | hy1
          · exact (hSplitXY (hx1.trans hy1.symm)).elim
          · exact ⟨x, y, hSPxy, hxy, by simp [compSet, hx1], by simp [compSet, hy1]⟩
          · exact ⟨y, x, by rw [hSPxy, Finset.pair_comm], hxy.symm, by simp [compSet, hy1], by simp [compSet, hx1]⟩
          · exact (hSplitXY (hx1.trans hy1.symm)).elim
        obtain ⟨x0, y0, hSPeq, hx0y0, hx0S, hy0O⟩ := hExSplit
        -- Now compute `siteSupport (compSet src) * siteSupport SP = siteSupport {x0}`!
        -- Conjugate by `gA`: `(1 ⊗ Q) * siteSupport (compSet src) = gA * siteSupport {x0} * gAᴴ`!
        -- Wait: `gA` satisfies `ZeroOffPhaseA` and `h.H x0 y0 = 0`, so `gA * siteSupport {x0} * gAᴴ`
        -- commutes with ALL `O ⊗ 1`? YES: `gA * siteSupport {x0} * gAᴴ = (1 ⊗ Q) * (1 ⊗ pairProj src) = 1 ⊗ (Q * pairProj src)`!!
        have hInterX0 : siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * siteSupport SP =
            siteSupport ({x0} : Finset (Bus B)) := by
          simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
            Matrix.diagonal_mul_diagonal]
          congr 2; funext k
          by_cases hk : k = x0
          · subst hk; simp [hx0S, hSPeq]
          · have hNot : ¬(k ∈ compSet h.H h.hermitian (PhasePair.comp src) ∧ k ∈ SP) := by
              rintro ⟨h1, h2⟩
              rw [hSPeq, Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl
              · exact hk rfl
              · exact hso ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hy0O).2)
            by_cases h1 : k ∈ compSet h.H h.hermitian (PhasePair.comp src) <;>
              by_cases h2 : k ∈ SP <;> simp_all
        have hConjX0 : gA * siteSupport ({x0} : Finset (Bus B)) * gAᴴ =
            (1 : QMat) ⊗ₖ (Q * mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src))) := by
          calc
            gA * siteSupport ({x0} : Finset (Bus B)) * gAᴴ
                = gA * (siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) *
                    ((gAᴴ * gA) * siteSupport SP)) * gAᴴ := by
                  rw [hgAU, Matrix.one_mul, hInterX0]
            _ = (gA * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) * gAᴴ) *
                  (gA * siteSupport SP * gAᴴ) := by simp only [Matrix.mul_assoc]
            _ = ((1 : QMat) ⊗ₖ Q) * siteSupport (compSet h.H h.hermitian (PhasePair.comp src)) := by
                  rw [hQ, hBackP]
            _ = (1 : QMat) ⊗ₖ (Q * mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src))) := by
                  simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        -- Therefore `M_x0 := Q * pairProj src` is `compressedEffect ctx.ω.matrix (localLiftA gAᴴ) x0`!
        -- So `M_x0 ∈ InStrictB2LReal h.H`!!
        -- Wait: `M_x0` is supported ONLY on `compSet src` (`M_x0 (oth.u) (oth.v) = 0`), while
        -- `M_x0 (src.u) (src.v) = Q (src.u) (src.v) = tQ * H (src.u) (src.v) ≠ 0`!
        -- THAT DIRECTLY CONTRADICTS `M_x0 ∈ InStrictB2LReal h.H` (ZERO rank-1 lemma even needed!!)!
        let Mx0 : CMatrix (Bus B) (Bus B) :=
          Q * mediatorSupportProj (compSet h.H h.hermitian (PhasePair.comp src))
        have hMx0_eq : compressedEffect ctx.ω.matrix (localLiftA gAᴴ) x0 = Mx0 := by
          have hConjLift :
              (localLiftA gAᴴ)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single x0 x0 (1 : ℂ)) * localLiftA gAᴴ =
                (1 : Matter) ⊗ₖ Mx0 := by
            have hSingle : ((1 : Matter) ⊗ₖ Matrix.single x0 x0 (1 : ℂ)) =
                localLiftA (siteSupport ({x0} : Finset (Bus B))) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
                Prod.mk.injEq, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                siteSupport, mediatorSupportProj, Matrix.diagonal_apply, Finset.mem_singleton]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
                by_cases h1 : m1 = x0 <;> by_cases h2 : m2 = x0
              · subst ha; subst hb; subst h1; subst h2; simp
              · subst ha; subst hb; subst h1; simp [Ne.symm h2]
              · subst ha; subst hb; subst h2; simp [h1, Ne.symm h1]
              · subst ha; subst hb; simp [h1, Ne.symm h1]
              · simp [hb]
              · simp [hb]
              · simp [hb]
              · simp [hb]
              · simp [ha]
              · simp [ha]
              · simp [ha]
              · simp [ha]
              · simp [ha]
              · simp [ha]
              · simp [ha]
              · simp [ha]
            have hLiftMx : (1 : Matter) ⊗ₖ Mx0 = localLiftA ((1 : QMat) ⊗ₖ Mx0) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
                HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            rw [hSingle, hLiftMx, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
              Matrix.conjTranspose_conjTranspose, HeadlineShadowGQFTExclusion.localLiftA_mul,
              HeadlineShadowGQFTExclusion.localLiftA_mul, hConjX0]
          ext i j
          simp only [compressedEffect, hConjLift, Matrix.kroneckerMap_apply, Matrix.one_apply]
          have hSum :
              (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * ((if q = p then (1 : ℂ) else 0) * Mx0 i j)) =
              ctx.ω.matrix.trace * Mx0 i j := by
            simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro hmem; exact (hmem (Finset.mem_univ p)).elim
          rw [hSum, ctx.ω.trace_one, one_mul]
        -- `Mx0` annihilates `X_diff := H (oth.u) (oth.v) • E_{src.v, src.u} - H (src.u) (src.v) • E_{oth.v, oth.u} ∈ ker`!
        let Xd : CMatrix (Bus B) (Bus B) :=
          h.H (PhasePair.u oth) (PhasePair.v oth) • Matrix.single (PhasePair.v src) (PhasePair.u src) (1 : ℂ) -
          h.H (PhasePair.u src) (PhasePair.v src) • Matrix.single (PhasePair.v oth) (PhasePair.u oth) (1 : ℂ)
        have hXd_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
          apply (h.kernel Xd).mpr
          refine ⟨fun k => ?_, ?_⟩
          · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
            have h1 : ¬(PhasePair.v src = k ∧ PhasePair.u src = k) :=
              fun ⟨a, b⟩ => PhasePair.distinct src (b.trans a.symm)
            have h2 : ¬(PhasePair.v oth = k ∧ PhasePair.u oth = k) :=
              fun ⟨a, b⟩ => PhasePair.distinct oth (b.trans a.symm)
            simp [h1, h2]
          · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
            ring
        have hAnn0 := (ctx.hAnn (localLiftA gAᴴ) hgAH Xd hXd_ker).2 x0
        rw [hMx0_eq] at hAnn0
        simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hAnn0
        have hMx_src : Mx0 (PhasePair.u src) (PhasePair.v src) = (tQ : ℂ) * h.H (PhasePair.u src) (PhasePair.v src) := by
          have hvMem : PhasePair.v src ∈ compSet h.H h.hermitian (PhasePair.comp src) := by
            rw [PhasePair.vertices src]; simp
          simp only [Mx0, mediatorSupportProj, Matrix.mul_diagonal, hvMem, ↓reduceIte, mul_one,
            hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct src),
            zero_add, Matrix.smul_apply, smul_eq_mul]
        have hMx_oth : Mx0 (PhasePair.u oth) (PhasePair.v oth) = 0 := by
          have hvNot : PhasePair.v oth ∉ compSet h.H h.hermitian (PhasePair.comp src) := by
            intro hm
            have hvOth : PhasePair.v oth ∈ compSet h.H h.hermitian (PhasePair.comp oth) := by
              rw [PhasePair.vertices oth]; simp
            exact hso ((Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp hvOth).2)
          simp only [Mx0, mediatorSupportProj, Matrix.mul_diagonal, hvNot, ↓reduceIte, mul_zero]
        rw [hMx_src, hMx_oth, mul_zero, sub_zero] at hAnn0
        exact mul_ne_zero (PhasePair.edge oth)
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge src)) hAnn0
      -- Now we have BOTH `tQ ≠ 0`, `tR ≠ 0`, `tP ≠ 0`!
      -- Apply `construct_pair_ray_transport` to get `r` and `s`!
      have hP' : gAᴴ * onSite (pairProj src) * gA = onSite P := by
        simpa only [Matrix.conjTranspose_conjTranspose] using hP
      obtain ⟨r⟩ := construct_pair_ray_transport_r4 src src gA hgAU P Q hP' hQ hPH hPI hQH hQI
        dP dQ tP tQ htP htQ hPForm hQForm
      obtain ⟨s⟩ := construct_pair_ray_transport_r4 oth src gA hgAU P R hP' hR hPH hPI hRH hRI
        dP dR tP tR htP htR hPForm hRForm
      -- Evaluate `W := D * localLiftA gA ∈ ctx.G` on `X := rayOuter s.v0 r.v0 ∈ ker`!
      have hXker := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel
        (PhasePair.comp oth) (PhasePair.comp src) hso.symm s.v0 r.v0 s.v0supp r.v0supp
      let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
      let W := D * localLiftA gA
      have hWmem : W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem _ hgA
      have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * Wᴴ) = 0 :=
        (ctx.hAnn W hWmem _ hXker).1
      -- First prove `r.w0 ⊥ s.w0` (orthogonal on `compSet src = {src.u, src.v}`)!
      have hOrthW : (∑ k : Bus B, star (s.w0 k) * r.w0 k) = 0 := by
        have hV0orth : (∑ k : Bus B, star (s.v0 k) * r.v0 k) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp oth)
          · have hkNot : k ∉ compSet h.H h.hermitian (PhasePair.comp src) := by
              intro h1; exact hso ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hk).2)
            rw [r.v0supp k hkNot, mul_zero]
          · rw [s.v0supp k hk, star_zero, zero_mul]
        have hLHS0 :
            (s.U0 ⊗ₖ rayOuter s.w0 s.v0)ᴴ * (r.U0 ⊗ₖ rayOuter r.w0 r.v0) = 0 := by
          rw [← s.gate0, ← r.gate0]
          have hOn : (onSite (rayOuter s.v0 s.v0))ᴴ * onSite (rayOuter r.v0 r.v0) = 0 := by
            have hR0 : (rayOuter s.v0 s.v0)ᴴ * rayOuter r.v0 r.v0 = 0 := by
              ext m1 m2
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
                Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, Matrix.zero_apply]
              have hS : (∑ k : Bus B, star (s.v0 k) * s.v0 m1 * (r.v0 k * star (r.v0 m2))) =
                  s.v0 m1 * (∑ k : Bus B, star (s.v0 k) * r.v0 k) * star (r.v0 m2) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
              rw [hS, hV0orth, mul_zero, zero_mul]
            simp only [onSite, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR0, Matrix.kronecker_zero]
          calc
            (gA * onSite (rayOuter s.v0 s.v0))ᴴ * (gA * onSite (rayOuter r.v0 r.v0))
                = (onSite (rayOuter s.v0 s.v0))ᴴ * ((gAᴴ * gA) * onSite (rayOuter r.v0 r.v0)) := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 0 := by rw [hgAU, Matrix.one_mul, hOn]
        -- Pick nonzero entries of `s.U0ᴴ * r.U0`, `s.v0`, `r.v0`:
        obtain ⟨a, b, hab⟩ : ∃ a b : Qubit, (s.U0ᴴ * r.U0) a b ≠ 0 := by
          by_contra hc; push_neg at hc
          have h0 : s.U0ᴴ * r.U0 = 0 := Matrix.ext hc
          have hU := congrArg (s.U0 * ·) h0
          dsimp only at hU
          rw [← Matrix.mul_assoc, mul_eq_one_comm.mp s.u0, Matrix.one_mul, Matrix.mul_zero] at hU
          have h1 := r.u0; rw [hU, Matrix.mul_zero] at h1
          exact zero_ne_one (congrFun (congrFun h1 0) 0)
        obtain ⟨ms, hms⟩ : ∃ m : Bus B, s.v0 m ≠ 0 := by
          by_contra hc; push_neg at hc
          have h1 := s.nv0; simp [hc] at h1
        obtain ⟨mr, hmr⟩ : ∃ m : Bus B, r.v0 m ≠ 0 := by
          by_contra hc; push_neg at hc
          have h1 := r.nv0; simp [hc] at h1
        have hLHS0' : (s.U0ᴴ * r.U0) ⊗ₖ ((rayOuter s.w0 s.v0)ᴴ * rayOuter r.w0 r.v0) = 0 := by
          simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] using hLHS0
        have hEntry := congrFun (congrFun hLHS0' (a, ms)) (b, mr)
        simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter,
          Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, Matrix.zero_apply] at hEntry
        have hPull :
            (∑ k : Bus B, star (s.w0 k) * s.v0 ms * (r.w0 k * star (r.v0 mr))) =
            s.v0 ms * star (r.v0 mr) * (∑ k : Bus B, star (s.w0 k) * r.w0 k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hPull] at hEntry
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hEntry).resolve_left hab)).resolve_left
          (mul_ne_zero hms (star_ne_zero.mpr hmr))
      -- Compute `localLiftA gA * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * (localLiftA gA)ᴴ` explicitly!
      have hLiftStep :
          localLiftA gA * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * (localLiftA gA)ᴴ =
            ((s.U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (r.U0 ⊗ₖ (1 : QMat))ᴴ) ⊗ₖ rayOuter s.w0 r.w0 := by
        have hFactorS :
            localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter s.v0 s.v0) =
              (s.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter s.w0 s.v0 := by
          have hL1 : localLiftA (onSite (rayOuter s.v0 s.v0)) = (1 : Matter) ⊗ₖ rayOuter s.v0 s.v0 := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hL2 : localLiftA (s.U0 ⊗ₖ rayOuter s.w0 s.v0) = (s.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter s.w0 s.v0 := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hb : b1 = b2 <;> simp [hb]
          rw [← hL1, ← hL2, HeadlineShadowGQFTExclusion.localLiftA_mul, s.gate0]
        have hFactorR :
            localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter r.v0 r.v0) =
              (r.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter r.w0 r.v0 := by
          have hL1 : localLiftA (onSite (rayOuter r.v0 r.v0)) = (1 : Matter) ⊗ₖ rayOuter r.v0 r.v0 := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [onSite, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
          have hL2 : localLiftA (r.U0 ⊗ₖ rayOuter r.w0 r.v0) = (r.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter r.w0 r.v0 := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hb : b1 = b2 <;> simp [hb]
          rw [← hL1, ← hL2, HeadlineShadowGQFTExclusion.localLiftA_mul, r.gate0]
        have hRayId :
            rayOuter s.v0 r.v0 = rayOuter s.v0 s.v0 * rayOuter s.v0 r.v0 * (rayOuter r.v0 r.v0)ᴴ := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
            Pi.star_apply, star_mul', star_star]
          have h1 :
              (∑ k : Bus B, (∑ m : Bus B, s.v0 i * star (s.v0 m) * (s.v0 m * star (r.v0 k))) *
                (star (r.v0 j) * r.v0 k)) =
              s.v0 i * (∑ m : Bus B, star (s.v0 m) * s.v0 m) *
                (∑ k : Bus B, star (r.v0 k) * r.v0 k) * star (r.v0 j) := by
            have hIn (k : Bus B) :
                (∑ m : Bus B, s.v0 i * star (s.v0 m) * (s.v0 m * star (r.v0 k))) =
                (s.v0 i * ∑ m : Bus B, star (s.v0 m) * s.v0 m) * star (r.v0 k) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => by ring
            simp_rw [hIn]
            let cs : ℂ := s.v0 i * ∑ m : Bus B, star (s.v0 m) * s.v0 m
            change (∑ k : Bus B, cs * star (r.v0 k) * (star (r.v0 j) * r.v0 k)) =
              cs * (∑ k : Bus B, star (r.v0 k) * r.v0 k) * star (r.v0 j)
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, s.nv0, r.nv0, mul_one, mul_one]
        have hRayOut :
            rayOuter s.w0 s.v0 * rayOuter s.v0 r.v0 * (rayOuter r.w0 r.v0)ᴴ = rayOuter s.w0 r.w0 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
            Pi.star_apply, star_mul', star_star]
          have h1 :
              (∑ k : Bus B, (∑ m : Bus B, s.w0 i * star (s.v0 m) * (s.v0 m * star (r.v0 k))) *
                (star (r.w0 j) * r.v0 k)) =
              s.w0 i * (∑ m : Bus B, star (s.v0 m) * s.v0 m) *
                (∑ k : Bus B, star (r.v0 k) * r.v0 k) * star (r.w0 j) := by
            have hIn (k : Bus B) :
                (∑ m : Bus B, s.w0 i * star (s.v0 m) * (s.v0 m * star (r.v0 k))) =
                (s.w0 i * ∑ m : Bus B, star (s.v0 m) * s.v0 m) * star (r.v0 k) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => by ring
            simp_rw [hIn]
            let cs : ℂ := s.w0 i * ∑ m : Bus B, star (s.v0 m) * s.v0 m
            change (∑ k : Bus B, cs * star (r.v0 k) * (star (r.w0 j) * r.v0 k)) =
              cs * (∑ k : Bus B, star (r.v0 k) * r.v0 k) * star (r.w0 j)
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, s.nv0, r.nv0, mul_one, mul_one]
        calc
          localLiftA gA * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * (localLiftA gA)ᴴ
              = localLiftA gA *
                  (((1 : Matter) ⊗ₖ rayOuter s.v0 s.v0) * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) *
                    ((1 : Matter) ⊗ₖ rayOuter r.v0 r.v0)ᴴ) * (localLiftA gA)ᴴ := by
                simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                  ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hRayId]
          _ = (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter s.v0 s.v0)) *
                (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) *
                (localLiftA gA * ((1 : Matter) ⊗ₖ rayOuter r.v0 r.v0))ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = ((s.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter s.w0 s.v0) * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) *
                ((r.U0 ⊗ₖ (1 : QMat)) ⊗ₖ rayOuter r.w0 r.v0)ᴴ := by rw [hFactorS, hFactorR]
          _ = ((s.U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (r.U0 ⊗ₖ (1 : QMat))ᴴ) ⊗ₖ rayOuter s.w0 r.w0 := by
                simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRayOut]
      -- Now apply `D` and `partialTraceRight`!
      let Mω : Matter := (s.U0 ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (r.U0 ⊗ₖ (1 : QMat))ᴴ
      have hPtrD :
          partialTraceRight (D * (Mω ⊗ₖ rayOuter s.w0 r.w0) * Dᴴ) =
            ∑ k : Bus B, (s.w0 k * star (r.w0 k)) •
              ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ) := by
        ext p q
        simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hDentry (x y : Whole (Bus B)) :
            D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
          rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
          simpa only [D] using sharedTemporalOp_entry ctx.LA ctx.LB (xa, xb) (ya, yb) xm ym
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single k]
        · have hIn (x : Path) :
              (D * (Mω ⊗ₖ rayOuter s.w0 r.w0)) (p, k) (x, k) =
                (∑ y : Path, (ctx.LA k.1 ⊗ₖ ctx.LB k.1) p y * Mω y x) * (s.w0 k * star (r.w0 k)) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single k]
            · simp only [hDentry, ↓reduceIte, Matrix.kroneckerMap_apply, rayOuter,
                Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul, mul_assoc]
            · intro m _ hmk; refine Finset.sum_eq_zero fun y _ => by rw [hDentry]; simp [Ne.symm hmk]
            · intro hm; exact (hm (Finset.mem_univ k)).elim
          simp_rw [hIn]
          simp only [Matrix.conjTranspose_apply, hDentry, ↓reduceIte, Matrix.mul_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        · intro m _ hmk
          refine Finset.sum_eq_zero fun x _ => by
            simp only [Matrix.conjTranspose_apply, hDentry, if_neg (Ne.symm hmk), star_zero, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      have hAnnM :
          (∑ k : Bus B, (s.w0 k * star (r.w0 k)) •
            ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ)) = 0 := by
        have hW' : W * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * Wᴴ =
            D * (Mω ⊗ₖ rayOuter s.w0 r.w0) * Dᴴ := by
          calc
            W * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * Wᴴ
                = D * (localLiftA gA * (ctx.ω.matrix ⊗ₖ rayOuter s.v0 r.v0) * (localLiftA gA)ᴴ) * Dᴴ := by
                  simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = D * (Mω ⊗ₖ rayOuter s.w0 r.w0) * Dᴴ := by rw [hLiftStep]
        rw [hW', hPtrD] at hAnnW
        exact hAnnW
      -- Restrict the sum over `k` to `{src.u, src.v}` (both `s.w0` and `r.w0` vanish outside `compSet src`)!
      have hSum2 :
          (s.w0 (PhasePair.u src) * star (r.w0 (PhasePair.u src))) •
            ((ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1) * Mω *
              (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1)ᴴ) +
          (s.w0 (PhasePair.v src) * star (r.w0 (PhasePair.v src))) •
            ((ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1) * Mω *
              (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1)ᴴ) = 0 := by
        have hSub :
            (∑ k ∈ ({PhasePair.u src, PhasePair.v src} : Finset (Bus B)),
              (s.w0 k * star (r.w0 k)) •
                ((ctx.LA k.1 ⊗ₖ ctx.LB k.1) * Mω * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ)) = 0 := by
          rw [← PhasePair.vertices src, Finset.sum_subset (Finset.subset_univ _)]
          · exact hAnnM
          · intro k _ hk; rw [s.w0supp k hk, zero_mul, zero_smul]
        rwa [Finset.sum_pair (PhasePair.distinct src)] at hSub
      -- From `hOrthW` restricted to `{src.u, src.v}`:
      have hOrth2 :
          s.w0 (PhasePair.v src) * star (r.w0 (PhasePair.v src)) =
            -(s.w0 (PhasePair.u src) * star (r.w0 (PhasePair.u src))) := by
        have hS : (∑ k ∈ ({PhasePair.u src, PhasePair.v src} : Finset (Bus B)),
            star (s.w0 k) * r.w0 k) = 0 := by
          rw [← PhasePair.vertices src, Finset.sum_subset (Finset.subset_univ _)]
          · exact hOrthW
          · intro k _ hk; rw [s.w0supp k hk, star_zero, zero_mul]
        rw [Finset.sum_pair (PhasePair.distinct src)] at hS
        have hStar := congrArg star hS
        simp only [star_add, star_mul', star_star, star_zero] at hStar
        linear_combination hStar
      rw [hOrth2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSum2
      have hCoeffNe : s.w0 (PhasePair.u src) * star (r.w0 (PhasePair.u src)) ≠ 0 :=
        mul_ne_zero s.w0ne (star_ne_zero.mpr r.w0ne)
      have hMatEq0 :
          (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1) * Mω *
            (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1)ᴴ =
          (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1) * Mω *
            (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1)ᴴ := by
        have hSub0 :
            (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1) * Mω *
              (ctx.LA (PhasePair.u src).1 ⊗ₖ ctx.LB (PhasePair.u src).1)ᴴ -
            (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1) * Mω *
              (ctx.LA (PhasePair.v src).1 ⊗ₖ ctx.LB (PhasePair.v src).1)ᴴ = 0 := by
          ext a b
          have h0 := congrFun (congrFun hSum2 a) b
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
          exact (mul_eq_zero.mp h0).resolve_left hCoeffNe
        exact sub_eq_zero.mp hSub0
      -- Since `src` is a CROSS-ORDER edge (`(src.u).1 ≠ (src.v).1`), `{u.1, v.1} = {0, 1}`!
      have hCrossSrc : (PhasePair.u src).1 ≠ (PhasePair.v src).1 := hCross _ _ (PhasePair.edge src)
      have hEq01 :
          (ctx.LA 0 ⊗ₖ ctx.LB 0) * Mω * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
          (ctx.LA 1 ⊗ₖ ctx.LB 1) * Mω * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ := by
        rcases qubit_eq_zero_or_one (PhasePair.u src).1 with hu | hu <;>
          rcases qubit_eq_zero_or_one (PhasePair.v src).1 with hv | hv
        · exact (hCrossSrc (hu.trans hv.symm)).elim
        · simpa only [hu, hv] using hMatEq0
        · simpa only [hu, hv] using hMatEq0.symm
        · exact (hCrossSrc (hu.trans hv.symm)).elim
      -- Now multiply `hEq01` on the left by `((s.U0ᴴ * LA 0ᴴ) ⊗ LB 0ᴴ)` and on the right by
      -- `((LA 0 * r.U0) ⊗ LB 0)`, then take `M * Mᴴ` to get `(U_A ⊗ U_B) * ω² * (U_A ⊗ U_B)ᴴ = ω²`!
      let UA : QMat := s.U0ᴴ * (ctx.LA 0)ᴴ * ctx.LA 1 * s.U0
      let VA : QMat := r.U0ᴴ * (ctx.LA 0)ᴴ * ctx.LA 1 * r.U0
      let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
      have hUAL : UAᴴ * UA = 1 := by
        simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc s.U0 s.U0ᴴ, mul_eq_one_comm.mp s.u0, Matrix.one_mul,
          ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul,
          ← Matrix.mul_assoc (ctx.LA 1)ᴴ (ctx.LA 1), (ctx.hLA_unit 1).1, Matrix.one_mul, s.u0]
      have hVAL : VAᴴ * VA = 1 := by
        simp only [VA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc r.U0 r.U0ᴴ, mul_eq_one_comm.mp r.u0, Matrix.one_mul,
          ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul,
          ← Matrix.mul_assoc (ctx.LA 1)ᴴ (ctx.LA 1), (ctx.hLA_unit 1).1, Matrix.one_mul, r.u0]
      have hUBL : UBᴴ * UB = 1 := by
        simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul,
          (ctx.hLB_unit 1).1]
      have hΩ_eq : (UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ = ctx.ω.matrix := by
        have hCong := congrArg (fun X : Matter =>
          ((s.U0ᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) * X * ((ctx.LA 0 * r.U0) ⊗ₖ ctx.LB 0)) hEq01
        dsimp only at hCong
        have hLsimp :
            ((s.U0ᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) *
              ((ctx.LA 0 ⊗ₖ ctx.LB 0) * Mω * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
              ((ctx.LA 0 * r.U0) ⊗ₖ ctx.LB 0) = ctx.ω.matrix := by
          simp only [Mω, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((s.U0ᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ),
            ← Matrix.mul_kronecker_mul, Matrix.mul_assoc s.U0ᴴ, (ctx.hLA_unit 0).1, Matrix.mul_one,
            (ctx.hLB_unit 0).1, ← Matrix.mul_assoc (s.U0ᴴ ⊗ₖ (1 : QMat)),
            ← Matrix.mul_kronecker_mul, s.u0, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0), (ctx.hLA_unit 0).1,
            Matrix.one_mul, r.u0, Matrix.one_mul, (ctx.hLB_unit 0).1,
            Matrix.one_kronecker_one, Matrix.mul_one]
        have hRsimp :
            ((s.U0ᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ) *
              ((ctx.LA 1 ⊗ₖ ctx.LB 1) * Mω * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
              ((ctx.LA 0 * r.U0) ⊗ₖ ctx.LB 0) =
            (UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ := by
          simp only [Mω, UA, VA, UB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((s.U0ᴴ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0)ᴴ),
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc ((s.U0ᴴ * (ctx.LA 0)ᴴ * ctx.LA 1) ⊗ₖ _),
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
        rw [hLsimp, hRsimp] at hCong
        exact hCong.symm
      -- Take `M * Mᴴ`: `(UA ⊗ UB) * ω² * (UA ⊗ UB)ᴴ = ω²`!
      have hUAB_L : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAL, hUBL,
          Matrix.one_kronecker_one]
      have hUAB_R : (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := mul_eq_one_comm.mp hUAB_L
      have hVAB_L : (VA ⊗ₖ UB)ᴴ * (VA ⊗ₖ UB) = 1 := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVAL, hUBL,
          Matrix.one_kronecker_one]
      have hSqConj : (UA ⊗ₖ UB) * (ctx.ω.matrix * ctx.ω.matrix) * (UA ⊗ₖ UB)ᴴ =
          ctx.ω.matrix * ctx.ω.matrix := by
        have hωH : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.isHermitian.eq
        calc
          (UA ⊗ₖ UB) * (ctx.ω.matrix * ctx.ω.matrix) * (UA ⊗ₖ UB)ᴴ
              = ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ) *
                  (((VA ⊗ₖ UB) * ctx.ω.matrixᴴ * (UA ⊗ₖ UB)ᴴ)) := by
                rw [hωH]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (VA ⊗ₖ UB)ᴴ (VA ⊗ₖ UB), hVAB_L, Matrix.one_mul]
          _ = ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ) *
                ((UA ⊗ₖ UB) * ctx.ω.matrix * (VA ⊗ₖ UB)ᴴ)ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = ctx.ω.matrix * ctx.ω.matrixᴴ := by rw [hΩ_eq]
          _ = ctx.ω.matrix * ctx.ω.matrix := by rw [hωH]
      have hCommΩ : (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ = ctx.ω.matrix :=
        posSemidef_conj_eq_of_sq_conj_eq ctx.ω.matrix (UA ⊗ₖ UB) ctx.ω.positive hUAB_L hUAB_R hSqConj
      -- Take Bob marginal `reducedB_r4`: `UB * ω_B * UBᴴ = ω_B`, i.e. `LB 0 * ω_B * LB 0ᴴ = LB 1 * ω_B * LB 1ᴴ`!
      have hRedB : UB * reducedB_r4 ctx.ω.matrix * UBᴴ = reducedB_r4 ctx.ω.matrix := by
        ext b1 b2
        have h0 : ∑ a : Qubit, ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) (a, b1) (a, b2) =
            ∑ a : Qubit, ctx.ω.matrix (a, b1) (a, b2) := by
          rw [hCommΩ]
        have hLHS :
            (∑ a : Qubit, ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) (a, b1) (a, b2)) =
            (UB * reducedB_r4 ctx.ω.matrix * UBᴴ) b1 b2 := by
          have h1 :
              (∑ a : Qubit, ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) (a, b1) (a, b2)) =
              ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ q1 : Qubit, ∑ q2 : Qubit,
                (UAᴴ * UA) q1 p1 * UB b1 p2 * ctx.ω.matrix (p1, p2) (q1, q2) * star (UB b2 q2) := by
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, star_mul', Fin.sum_univ_two]
            ring
          rw [h1, hUAL]
          simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, reducedB_r4,
            Fin.sum_univ_two, ite_mul, one_mul, zero_mul, ↓reduceIte,
            show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide]
          ring
        rw [hLHS] at h0
        exact h0
      apply hClockB
      calc
        ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ
            = ctx.LB 0 * (UB * reducedB_r4 ctx.ω.matrix * UBᴴ) * (ctx.LB 0)ᴴ := by rw [hRedB]
        _ = ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ := by
            simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul,
              Matrix.mul_one]
  -- Assemble all components (singletons via `eq_tilted_zeroOffPhase_ge2_singletons_monomial`,
  -- the two 2-vertex components `e, f` via `hNoLam`)!
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
  · have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
    obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd c hc1
    exact ⟨{z}, by rw [hc1, Finset.card_singleton], hz⟩
  · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
    have hcMem : c ∈ EdgeComponents h.H h.hermitian := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
    rw [hE2eq, ← heComp, ← hfComp, Finset.mem_insert, Finset.mem_singleton] at hcMem
    rcases hcMem with rfl | rfl
    · obtain ⟨S, hS2, hSmap⟩ := hNoLam e f hef (by simpa only [heComp, hfComp] using hE2eq)
      exact ⟨S, by rw [hS2, hc2], hSmap⟩
    · obtain ⟨S, hS2, hSmap⟩ := hNoLam f e hef.symm (by rw [Finset.pair_comm]; simpa only [heComp, hfComp] using hE2eq)
      exact ⟨S, by rw [hS2, hc2], hSmap⟩

/-- **REGIME-1 `edgeCount = 2` CROSS-ORDER COMPLETE CLOSURE (`False`, ZERO `PureChoiA`!):**
Whenever `h.edgeCount = 2`, both matching edges are cross-order, `ZeroOffPhaseA` holds on Alice,
`LB 0 * ω_B * LB 0ᴴ ≠ LB 1 * ω_B * LB 1ᴴ`, AND `(∃ activeBob) ∨ (∃ non-Z Alice) ∨ (∀ Alice inactive)`,
the instance is unconditionally `False`! -/
theorem false_of_eq_tilted_zeroOffPhase_edge2_crossOrder
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockB : ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠
      ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ)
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
    exact eq_tilted_zeroOffPhase_edge2_crossOrder_maps_bare_subsets ctx h hTwo hCross hClockB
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
        -- Identical 2-column opposite-site kill + Pigeonhole as Module #162 Section 3, using `hBareAll`!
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
          have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
          rw [hT1]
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
            have hLe := Finset.card_le_card hSub
            have hSm := h.small d
            have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
            have hSeq : S = compSet h.H h.hermitian d := Finset.eq_of_subset_of_card_le hSub (by omega)
            exact ⟨d, hd2, hSeq ▸ hSmap⟩
          · push_neg at hHuv
            exfalso
            let du := compOf h.H h.hermitian u
            let dv := compOf h.H h.hermitian v
            have hdu_ne_dv : du ≠ dv := by
              intro hEq
              have hvDu : v ∈ compSet h.H h.hermitian du := by simp [compSet, du, hEq, dv]
              have huDu : u ∈ compSet h.H h.hermitian du := by simp [compSet, du]
              rcases small_component_vertices h.H h.hermitian du (h.small du) with ⟨w, hw⟩ | ⟨a, b, hab, hHab, hCab⟩
              · have hu1 : u = w := by simpa [hw] using huDu
                have hv1 : v = w := by simpa [hw] using hvDu
                exact huv (hu1.trans hv1.symm)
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
              have hEq1 : ((compSet h.H h.hermitian c ∩ Tu).card : ℂ) = 1 :=
                mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
              exact_mod_cast hEq1
            have hCardV : (compSet h.H h.hermitian c ∩ Tv).card = 1 := by
              have hTrEq : (siteSupport (compSet h.H h.hermitian c ∩ Tv)).trace =
                  (siteSupport ({v} : Finset (Bus B))).trace := by
                rw [← hBackV, Matrix.trace_mul_cycle, hgAR, Matrix.one_mul]
              rw [hSiteTr, hSiteTr, Finset.card_singleton] at hTrEq
              have hEq1 : ((compSet h.H h.hermitian c ∩ Tv).card : ℂ) = 1 :=
                mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by simpa using hTrEq)
              exact_mod_cast hEq1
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
            obtain ⟨hColU, hUuL⟩ :=
              siteSupport_singleton_eq_implies_monomial_column gAᴴ (by simpa using hgAR) u iu
                (by simpa [Matrix.conjTranspose_conjTranspose] using hBackU)
            let Uu : QMat := fun a b => gAᴴ (a, iu) (b, u)
            obtain ⟨hColV, hUvL⟩ :=
              siteSupport_singleton_eq_implies_monomial_column gAᴴ (by simpa using hgAR) v iv
                (by simpa [Matrix.conjTranspose_conjTranspose] using hBackV)
            let Uv : QMat := fun a b => gAᴴ (a, iv) (b, v)
            have hSwapSwap : ctx.swap.swap = ctx := by cases ctx; rfl
            have hgAH_B : localLiftB gAᴴ ∈ ctx.swap.G := by
              apply (liftA_mem_swap_iff ctx.swap gAᴴ).mp
              simpa only [hSwapSwap] using hgAH
            have hEdge := r3_opposite_two_column_preserves_active_edge ctx.swap h.H h.hermitian
              h.diagonal_zero h.nonzero hKswap h.lamB h.hloB h.hhiB h.sliceB
              gB gAᴴ ((liftA_mem_swap_iff ctx gB).mpr hgB) hgAH_B hAct
              u v iu iv Uu Uv hUuL hUvL hColU hColV hHiuiv
            exact hEdge hHuv
        let V2 := {c : GraphComp h.H h.hermitian // (compSet h.H h.hermitian c).card = 2}
        have hChoice : ∀ c : V2, ∃ d : V2,
            gA * siteSupport (compSet h.H h.hermitian c.1) * gAᴴ = siteSupport (compSet h.H h.hermitian d.1) := by
          intro c; obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c.1 c.2; exact ⟨⟨d, hd2⟩, hdMap⟩
        choose fV hfV using hChoice
        have hfV_inj : Function.Injective fV := by
          intro c₁ c₂ hEq
          have hEqConj : gA * siteSupport (compSet h.H h.hermitian c₁.1) * gAᴴ =
              gA * siteSupport (compSet h.H h.hermitian c₂.1) * gAᴴ := by
            rw [hfV c₁, hEq, ← hfV c₂]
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
            have hPos : 0 < (compSet h.H h.hermitian d).card :=
              Finset.card_pos.mpr ⟨z, by simp [d, compSet]⟩
            have hLe := h.small d
            by_contra hNe1
            have hd2 : (compSet h.H h.hermitian d).card = 2 := by omega
            obtain ⟨c', hc'⟩ := hfV_surj ⟨d, hd2⟩
            have hCne : c ≠ c'.1 := by
              intro hEq
              have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
              rw [hEq, c'.2] at hc1; omega
            have hProd0 : siteSupport (compSet h.H h.hermitian c) *
                siteSupport (compSet h.H h.hermitian c'.1) = 0 := by
              rw [hSiteInter]
              have hDisj : compSet h.H h.hermitian c ∩ compSet h.H h.hermitian c'.1 = ∅ := by
                ext k; simp only [Finset.mem_inter, compSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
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
          have hSd : S = compSet h.H h.hermitian d := by
            have hSub : S ⊆ compSet h.H h.hermitian d := by
              intro k hk; rw [hSz, Finset.mem_singleton] at hk; subst hk; simp [d, compSet]
            exact Finset.eq_of_subset_of_card_le hSub (by omega)
          exact ⟨d, by rw [hdCard, hw, Finset.card_singleton], by rw [← hSd]; exact hSmap⟩
        · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
          obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c hc2
          exact ⟨d, hd2.trans hc2.symm, hdMap⟩
      | siteB gB' =>
        exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
          hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
          gB ((liftA_mem_swap_iff ctx gB).mpr hgB) hAct gB' ((liftA_mem_swap_iff ctx gB').mpr hMem)
    have hPerm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian c') := by
      intro c
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
      rw [hWordT] at hd
      exact ⟨d, hd⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hPerm
  · have hAllB : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB := by
      intro gB hgB; by_contra hAct; exact hActB ⟨gB, hgB, hAct⟩
    rcases hBranch with hActB' | ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ | hAllA
    · exact hActB hActB'
    · have hEvery := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2
      have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
          siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 := by
        intro i j hij h0; exact hEvery i j hij 0 (by simpa only [zero_smul] using h0)
      obtain ⟨i₀, j₀, u₀, v₀, he₀, hf₀, hDiff₀⟩ := three_edges_have_two h.H h.hermitian
        (by dsimp only [EquatorialTiltedMatchingContext.edgeCount, EdgeComponents] at hTwo; omega)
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
          exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem O
            hEdgeNz (hRegime1 _ hProdMem) (hBareAll gA hMem)
            (fun d => by
              obtain ⟨T, hTc, hTm⟩ := hBareAll gAᴴ hgAH d
              exact ⟨T, hTc, by simpa only [Matrix.conjTranspose_conjTranspose] using hTm⟩)
        | siteB gB =>
          have hMemS := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgU := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hMemS).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i₀ j₀ u₀ v₀ he₀ hf₀ hDiff₀ gB hMemS (hAllB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
      have hPerm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
          ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
            wholeCompProj (compSet h.H h.hermitian c') := by
        intro c
        obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
        rw [hWordT] at hd
        exact ⟨d, hd⟩
      exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small A f hWeighted hPerm
    · exact false_of_eq_tilted_ge2_both_inactive ctx h (by omega) wordLetters hWordMem hWordT hAllA hAllB

/-- **UNCONDITIONAL HEADLINE CLOSURE #3 (Regime 1 `edgeCount = 2` Cross-Order `D * gA` Closure,
ZERO `PureChoiA`, ZERO `T`-Structure Assumption!):** -/
theorem quantum_strict_b2_r3_eq_tilted_zeroOffPhase_edge2_crossOrder_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hReg : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          h.edgeCount = 2 ∧
          (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1) ∧
          ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠
            ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ ∧
          (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
          ((∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
           (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
             localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
             ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
               z • pauliZ) ∨
           (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hLayout, hω, hWmem, _, hWT, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hTwo, hCross, hClockB, hReg1, hBranch⟩ := hReg rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  exact (false_of_eq_tilted_zeroOffPhase_edge2_crossOrder ctx h wordLetters hWmem hWT
    (K * ctx.ω.matrix) f hWeighted hTwo hCross hClockB hReg1 hBranch).elim

end SameOrderPairAndEdge2CrossOrder

/-! ## Section 5: Unified Round-4 Consumer Actively Carrying Both `wordLetters` AND `temporalLetters` -/

section UnifiedRound4Consumer

/-- **Unified Round-4 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Actively carries BOTH literal `wordLetters` AND literal `temporalLetters` (and their memberships
in `ctx.G` from `quantum_model_to_context_with_temporal_letters`) together with all Round-4
unconditional closures (all-monomial `wordLetters`, `edgeCount ≥ 2` both-inactive, Regime-1
`edgeCount ≥ 3` expanded without active-Bob, Regime-1 `edgeCount = 2` cross-order `D * gA`
elimination, and literal `temporalLetters` non-factorizability/active-Bob witness extraction)
composed with frozen Module #162 and Module #157! -/
theorem quantum_strict_b2_r3_eq_tilted_letter_list_not_gie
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
          -- NEW (Round 4): All letters of `wordLetters` monomial (arbitrary depth & edgeCount!)
          (∀ l ∈ wordLetters, match l with
            | .siteA g => IsMonomialSiteGate g
            | .siteB g => IsMonomialSiteGate g) ∨
          -- NEW (Round 4): `edgeCount ≥ 2` both Alice & Bob diagonal-orbit
          (2 ≤ h.edgeCount ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)) ∨
          -- NEW (Round 4): Regime-1 `edgeCount ≥ 3` (active Bob from `wordLetters`/`temporalLetters`/`ctx.G`,
          -- OR non-`Z` Alice block without active Bob, OR inactive Alice!)
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          -- NEW (Round 4): Regime-1 `edgeCount = 2` cross-order `D * gA` elimination
          (h.edgeCount = 2 ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1) ∧
            ctx.LB 0 * reducedB_r4 ctx.ω.matrix * (ctx.LB 0)ᴴ ≠
              ctx.LB 1 * reducedB_r4 ctx.ω.matrix * (ctx.LB 1)ᴴ ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          -- Module #162 & Module #157 unconditional closures:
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
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hLayout, hω, hWmem, hTmem, hWT, hTD,
    hCirc, hOut⟩ := quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  -- Actively extract the literal `temporalLetters` non-factorizable Bob witness (always available):
  have _hTempNonFacB := temporalLetters_exists_nonfactorized_siteB ctx temporalLetters hTD
  have hPureClose : ∀ (h : EquatorialTiltedMatchingContext ctx),
      (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → IsPureChoiA h.H g) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro h hPureA
    by_cases hCount : 2 ≤ h.edgeCount
    · exact (eq_tilted_pureChoiA_ge2_impossible ctx h hCount hPureA wordLetters hWmem hWT).elim
    · have hPos := edgeCount_pos h
      have hOne : h.edgeCount = 1 := by omega
      obtain ⟨_, u, v, _, _, hOnly⟩ := unique_edge_data h hOne
      by_cases hSame : u.1 = v.1
      · have hAllSame : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact hSame.symm
        exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
          wordLetters hWmem hWT).elim
      · have hAllCross : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact Ne.symm hSame
        obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        have hPT := eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
          wordLetters hWmem hWT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive
        exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
          (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    ⟨gA, gB, hMonoB, hEq⟩ | ⟨gA, gB, hMonoA, hEq⟩ | ⟨h, hCase⟩
  · have hPT := terminalPT_posSemidef_of_monomialB_after_A ctx gA gB hMonoB hEq _
      (m.point.mediator.reindex e).positive
    exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
      (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  · have hPT := terminalPT_posSemidef_of_monomialA_after_B ctx gA gB hMonoA hEq _
      (m.point.mediator.reindex e).positive
    exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
      (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  · rcases hCase with
      hAllMono | ⟨hCount2, hAllA, hAllB⟩ | ⟨hCount3, hReg1, hBr3⟩ |
      ⟨hTwo, hCross, hClockB, hReg1, hBr2⟩ | hPrev
    · exact (false_of_strict_b2_all_letters_monomial ctx h.H h.diagonal_zero h.nonzero h.kernel
        wordLetters hWT (fun l hl => by cases l with | siteA g => exact hAllMono _ hl | siteB g => exact hAllMono _ hl)).elim
    · exact (false_of_eq_tilted_ge2_both_inactive ctx h hCount2 wordLetters hWmem hWT hAllA hAllB).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hBr3' :
          (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
          (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
            localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
            ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
              z • pauliZ) ∨
          (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) := by
        rcases hBr3 with ⟨gB, hMemT, hAct⟩ | hRest
        · exact Or.inl ⟨gB, hTmem _ hMemT, hAct⟩
        · exact hRest
      exact (false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
        hWmem hWT (K * ctx.ω.matrix) f hWeighted hCount3 hReg1 hBr3').elim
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
      exact (false_of_eq_tilted_zeroOffPhase_edge2_crossOrder ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hTwo hCross hClockB hReg1 hBr2').elim
    · -- Delegate directly to Module #162's verified cases:
      rcases hPrev with
        ⟨S₀, hMap⟩ | ⟨hSame, hBare⟩ | ⟨c, hEdgesC, hNotZ, hReg1⟩ | hOne |
        ⟨hTwo, u, v, huv, hSameUV⟩ | hCommZ | hPerm | hMix | hPop
      · exact (false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero
          h.kernel S₀ hMap).elim
      · exact (false_of_strict_b2_same_order_matching_bare_bus_T ctx h.H h.hermitian h.diagonal_zero
          h.nonzero h.kernel hSame hBare).elim
      · exact hPureClose h fun g hg =>
          eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA ctx h c hEdgesC hNotZ g hg (hReg1 g hg)
      · obtain ⟨K, f, hf, hOpp, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := fun b₁ b₂ => by
          have : b₁ = b₂ := Fin.ext (by omega)
          rw [this]
        exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
          (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim
      · obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
        have hFuv : f u = f v :=
          strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj u v huv
        have huv_ne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
        have hb_ne : u.2 ≠ v.2 := fun hb => huv_ne (Prod.ext hSameUV hb)
        have hF0_eq : f (0, u.2) = f (0, v.2) := by
          rcases u with ⟨uc, ub⟩; rcases v with ⟨vc, vb⟩
          dsimp only at hSameUV hFuv; subst hSameUV
          rcases qubit_eq_zero_or_one uc with rfl | rfl
          · exact hFuv
          · have h1 := hOpp ub; have h2 := hOpp vb; linear_combination h1 - h2 - hFuv
        have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := by
          intro b₁ b₂
          have hEither : ∀ b : Fin rest, b = u.2 ∨ b = v.2 := by
            intro b; by_contra hNeither; push_neg at hNeither
            have h1 : b.val ≠ u.2.val := fun hh => hNeither.1 (Fin.ext hh)
            have h2 : b.val ≠ v.2.val := fun hh => hNeither.2 (Fin.ext hh)
            have h3 : u.2.val ≠ v.2.val := fun hh => hb_ne (Fin.ext hh)
            omega
          rcases hEither b₁ with rfl | rfl <;> rcases hEither b₂ with rfl | rfl
          · rfl
          · exact hF0_eq
          · exact hF0_eq.symm
          · rfl
        exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
          (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim
      · exact (false_of_strict_b2_commute_T_Zout ctx h.H h.diagonal_zero h.nonzero h.kernel hCommZ).elim
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
          h.kernel h.small (K * ctx.ω.matrix) f hWeighted hPerm).elim
      · exact hPureClose h (eq_tilted_signed_mixed_word_kernel_capture ctx h (Or.inl hMix))
      · exact (false_of_orderProj0_in_terminalPopSpan ctx h.H h.diagonal_zero h.nonzero h.kernel
          hPop.choose hPop.choose_spec).elim

end UnifiedRound4Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
