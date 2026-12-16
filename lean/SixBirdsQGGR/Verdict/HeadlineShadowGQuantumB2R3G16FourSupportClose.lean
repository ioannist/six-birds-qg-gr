import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingClose

/-!
# Four-Support Transport Bridges, Class-D Active-Local & Mixed-Split Closure, `W₃` Alignment, and `σ₁ = swap` `y ≠ 0` Exclusion for Strict Rank-3 G16

This thin child module imports frozen Module #164
(`HeadlineShadowGQuantumB2R3G16MatchingClose`) without modifying any frozen
upstream Lean file and establishes four unconditional, coordinate-free closure bridges
on leaf `V2.V.ROWS.Q.3.G16` under route `ROUTE-G16-FOUR-SUPPORT-TRANSPORT`:

1. **Large-Weight Independence & `AliceOrbit ⊆ Good4` Bridge (`r3_g16_largeWeight_eq`,
   `r3_g16_aliceOrbit_imp_good4`):**
   Every large component `compSet d` (`3 ≤ (compSet d).card`) shares the exact same squared
   edge weight `largeWeight H hH d r = largeWeight H hH c r0 = ((Fg.cK e3Vec / 2) ^ 2)⁻¹`,
   so every `AliceOrbit` support unconditionally satisfies `Good4 H hH (largeWeight H hH c r0) S`.
2. **Class-D Alice Saturated-Edge Mixed-Split Exclusion & Unconditional Active-Local `Good4`
   Transport (`r3_g16_classD_no_mixed_split_on_saturated_edge`,
   `r3_g16_classD_active_local_preserves_good4`):**
   - For ANY Class-D Alice gate `a` (`IsR3SplitOrLocal a S_a`) and ANY saturated edge `(i, j)`
     (`‖(Fg.cK e3Vec / 2) * H i j‖ = 1`), Cauchy–Schwarz unit-norm saturation on `k = g * a`
     together with `Fg.b e3Vec = 0` unconditionally excludes mixed split/local endpoints
     (`¬ (i ∈ S_a ∧ j ∉ S_a)`).
   - Every active-local Class-D Alice gate `a` preserves saturated 2-vertex components and their
     exact squared edge weights (via `M_X * M_Y = i * M_Z` forcing `Ui * Ujᴴ = u₀ • 1_Q`), hence
     unconditionally preserves `Good4 H hH (largeWeight H hH c r0) S` across BOTH large components
     and weight-`w` matchings (zero `hLarge`, zero `hNoThree`, zero `hLargeImg`).
3. **Active-Local Bob Matching-Image Site-B Alignment & `W₃` Projector Identity
   (`r3_g16_active_local_bob_matching_edge_alignment`,
   `r3_g16_matching_commute_siteA_coord_proj_of_matching`,
   `r3_g16_w3_bob_matching_projector_identity`):**
   Establishes exact Site-B unitary alignment `(H(π a₀, π b₀) / H a₀ b₀) • (V b₀ * ω_B * V a₀ᴴ) =
   (H(π a₁, π b₁) / H a₁ b₁) • (V b₁ * ω_B * V a₁ᴴ)` across the two edges of every matching
   image `S_m`, automatic disjointness of every `Matching` from `compSet c` for Step-2
   coordinate-projector collapse, and the exact 3-step `W₃ = (localLiftA g)ᴴ * (localLiftB b) *
   (localLiftA g)` projector-conjugation identity returning `π(S_m) ∈ AliceOrbit` once the
   conjugated matching projector lies on a large component.
4. **Unconditional Doubly-Swapped (`σ₁ = swap`) Equatorial-B Active-Split `y ≠ 0` Exclusion
   (`r3_g16_matching_equatorialB_no_swap_active_split_of_nonorth`,
   `r3_g16_matching_equatorialB_active_split_forces_swap_and_orth`):**
   Using the exact swapped packet chart `f_sw (0, i) = f (0, i)`, `f_sw (1, i) = f (1, 1 - i)`
   (`Fo_sw = Matrix.diagonal d_o * pauliX`, `c = 0, ss = 1`), proves from the `r = 0` matter
   equations alone that every `σ₁ = swap` Equatorial-B active-split chart with
   `(P * Vᴴ * Qᴴ).trace ≠ 0` forces `P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ` (`hAlign`), triggering
   Module #160's `crossing_frame_diag_U_of_dense_Fi` (Case A) and
   `weighted_contained_dense_Fi_aligned_false` (Case B) to yield `False`. Combining with
   Module #160's `r3_g16_matching_equatorialB_no_aligned_active_split` proves unconditionally
   (with ZERO `hAligned`/`hSwapped` callback) that EVERY admitted Equatorial-B active-split
   Bob gate on a matching image `S_m = g(compSet c)` MUST be doubly-swapped (`σ₁ = swap`)
   AND satisfy the exact codimension-1 gauge-invariant orthogonality law `(P * Vᴴ * Qᴴ).trace = 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FourSupportClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16Master HeadlineShadowGQuantumB2R3G16Complete
open HeadlineShadowGQuantumB2R3G16ShadowSum HeadlineShadowGQuantumB2R3G16AllLargeClose
open HeadlineShadowGQuantumB2R3G16CompleteClose HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MixedEqB HeadlineShadowGQuantumB2R3G16LeafClose
open HeadlineShadowGQuantumB2R3G16OrbitClose HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open HeadlineShadowGQuantumB2R3G16MatchingResidual HeadlineShadowGQuantumB2R3G16MatchingClose

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private liftA_mem_swap_iff weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private kronecker_support_diagonal compSet_map_edge_permutation
  exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport whole_siteB_transport
  component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private offdiag_of_phase_line from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
open private bobParity conjugated_matrix_unit_entry pauliCoordinates realColorRotation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum
open private sum_embedding colorEmbedding gateEmbedding mem_gateEmbedding colorEmbedding_mem
  phaseBasis phaseBasis_spec phaseBasis_entry sectorGate physicalFrame physicalFrame_adjoint
  nativePull restricted_native_diagonal colorProjector colorColumn colorSign
  xSource odd_eq_xSource orderedContrast unit_diagonal anti_diagonal_pair
  anti_diagonal_product_diagonal multiplied_frame_unit diag_conjugate_diag_zero
  two_color_gauge physicalFrame_rephase frameBlock frameL frameL'
  packetConjugation packetConjugation_ordered packetConjugation_coordinates
  pauliY_adjoint pauliY_unit pauli_real_coordinates pauli_traceY
  packetConjugation_rephase offdiag_weighted_contrast packet_contrasts qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private Matching EdgePair matching_map g16_image_shape g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private local_edge_law local_support_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose
open private source_closed_of_g16_support_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16OrbitClose
open private e1Vec e2Vec e3Vec pauliVec_e1 pauliVec_e2 pauliVec_e3 herm_entry_ne_zero
  local_col_mul_gate_block pauliX_mul_pauliY
  adjointActiveSplitPacketChart r3_g16_active_split_chart_proper_and_marginal
  active_split_odd_support_of_marginal active_siteA_siteB_chart_entry
  active_split_postB_odd_population color_chart_of_large active_packet_component_cases
  active_chart_weight_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private anti_diagonal_unitary_gauge crossing_frame_diag_U_of_dense_Fi
  weighted_contained_dense_Fi_aligned_false actual_phase_sectors_of_matching_pair
  matching_frame_native_zeros from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingResidual

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "FrameIndex" => Qubit × Qubit × Qubit
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Large-Weight Independence & `AliceOrbit ⊆ Good4` Bridge -/

section LargeWeightAndAliceOrbitBridge

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern hSlice hr in
/-- Exact identity relating any G16 gate's `F.cK e3Vec` to `largeWeight H hH d r` on every
large component `d`: `((F.cK e3Vec / 2) ^ 2) * largeWeight H hH d r = 1`. -/
theorem r3_g16_cK_e3_sq_mul_largeWeight
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (r : M) (hrd : r ∈ compSet H hH d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    ((((F.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH d r) = 1 := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  dsimp only
  obtain ⟨_, _, cK_fwd, _, ε_fwd, _, _, _, _, _, _, hε, _, _, _, _, hSq, _, _, hPullZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
  obtain ⟨i₀, hi₀, j₀, _, hij₀, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH d hd
  have hi₀d : compOf H hH i₀ = d := (Finset.mem_filter.mp hi₀).2
  have hj₀d : compOf H hH j₀ = d :=
    ((compOf_eq_iff H hH i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hEdge⟩)).symm.trans hi₀d
  have hPullAt (a : Qubit) :
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (a, i₀) (a, j₀) =
        ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * H i₀ j₀ := by
    have he := congrFun (congrFun hPullZ (a, i₀)) (a, j₀)
    have hD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun i : M => if compOf H hH i = d then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = d then (1 : ℂ) else 0) := by
      ext ⟨p, x⟩ ⟨q, y⟩
      by_cases hp : p = q <;> by_cases hx : x = y <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hx]
    rw [hD, Matrix.diagonal_mul, if_pos hi₀d, one_mul] at he
    simpa [Matrix.smul_apply, Matrix.kroneckerMap_apply, hi₀d, hj₀d, Complex.ofReal_mul, mul_assoc] using he
  have hAe3 : F.A e3Vec i₀ j₀ = ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * H i₀ j₀ := by
    rw [Fpkg.2.1, pauliVec_e3]; exact hPullAt 0
  have hEe3 : F.E e3Vec i₀ j₀ = ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * H i₀ j₀ := by
    rw [Fpkg.2.2.2, pauliVec_e3]; exact hPullAt 1
  have hcKe3 : F.cK e3Vec = ε_fwd * cK_fwd := by
    have hK := congrFun (congrFun (F.hK e3Vec) i₀) j₀
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hij₀, zero_add, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
    rw [hAe3, hEe3] at hK
    have hC : ((ε_fwd * cK_fwd : ℝ) : ℂ) * H i₀ j₀ = (F.cK e3Vec : ℂ) * H i₀ j₀ := by
      push_cast at hK ⊢
      linear_combination hK
    exact Complex.ofReal_injective (mul_right_cancel₀ hEdge hC.symm)
  have hSqVal : (((F.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) = (((cK_fwd / 2 : ℝ) : ℂ) ^ 2) := by
    rw [hcKe3]
    rcases hε with rfl | rfl <;> push_cast <;> ring
  have hrd' : compOf H hH r = d := (Finset.mem_filter.mp hrd).2
  have hLw : largeWeight H hH d r =
      ∑ k : M, if compOf H hH k = d then H r k * H k r else 0 := by
    rw [largeWeight, pow_two, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : compOf H hH k = d <;>
      simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, compSet, hrd', hk]
  have hAt := congrFun (congrFun hSq r) r
  simp only [Matrix.mul_apply, Matrix.diagonal_apply_eq, hrd', true_and, and_true, if_true] at hAt
  rw [hSqVal, hLw, Finset.mul_sum]
  rw [← hAt]
  apply Finset.sum_congr rfl; intro k _
  by_cases hk : compOf H hH k = d
  · simp only [hk, if_true]; ring
  · simp [hk]

include hDiag hNe hKern hSlice hr in
/-- **Large-Weight Independence:** Every two large components `c, d` (`3 ≤ card`) share the exact
same squared edge weight `largeWeight H hH d r = largeWeight H hH c r0`. -/
theorem r3_g16_largeWeight_eq
    (c d : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (hd : 3 ≤ (compSet H hH d).card)
    (r0 r : M) (hr0 : r0 ∈ compSet H hH c) (hrd : r ∈ compSet H hH d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    largeWeight H hH d r = largeWeight H hH c r0 := by
  let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
  have h1 := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
  have h2 := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r hrd g hg hG
  have hckNe : F.cK e3Vec ≠ 0 := (r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG).2.2.1
  have hCoeffNe : (((F.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_ne_zero hckNe two_ne_zero))
  exact mul_left_cancel₀ hCoeffNe (h2.trans h1.symm)

include hDiag hNe hKern hSlice hr in
/-- **`AliceOrbit ⊆ Good4` Bridge:** Every support in `AliceOrbit` unconditionally satisfies
`Good4 H hH (largeWeight H hH c r0) S` (for any large component `c` and `r0 ∈ compSet c`). -/
theorem r3_g16_aliceOrbit_imp_good4
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    {S : Finset M} (hS : AliceOrbit ctx H hH S) :
    Good4 H hH (largeWeight H hH c r0) S := by
  rcases r3_g16_alice_orbit_shape_uncond ctx H hH hDiag hNe hKern hSlice hr g hg hG hS with
    ⟨d, hd, hEq⟩ | ⟨d, r, hd, hrd, hM⟩
  · exact Or.inl ⟨d, hd, hEq⟩
  · rw [r3_g16_largeWeight_eq ctx H hH hDiag hNe hKern hSlice hr c d hc hd r0 r hr0 hrd g hg hG] at hM
    exact Or.inr hM

end LargeWeightAndAliceOrbitBridge

/-! ## Section 2: Class-D Alice Saturated-Edge Mixed-Split Exclusion & Active-Local `Good4` Preservation -/

section ClassDAliceClosure

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

private lemma pauliZ_mul_pauliX_eq : (pauliZ : QMat) * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply]

private lemma pauliZ_mul_pauliY_eq : (pauliZ : QMat) * pauliY = (-Complex.I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply]

include hDiag hNe hKern hSlice hr in
/-- Any two G16 Alice gates have equal `|F.cK e3Vec|`. -/
private theorem r3_g16_cK_e3_abs_eq
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g k : Gate) (hg : localLiftA g ∈ ctx.G) (hk : localLiftA k ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hK : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1) :
    let Fg := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    let Fk := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1
    ‖(((Fk.cK e3Vec / 2 : ℝ) : ℂ))‖ = ‖(((Fg.cK e3Vec / 2 : ℝ) : ℂ))‖ := by
  let Fg := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
  let Fk := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1
  dsimp only
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH c
  have h1 := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
  have h2 := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 k hk hK
  dsimp only at h1 h2
  have hLwNe : largeWeight H hH c r0 ≠ 0 := fun hz => by rw [hz, mul_zero] at h1; exact zero_ne_one h1
  have hSqEq : (((Fk.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) = (((Fg.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) :=
    mul_right_cancel₀ hLwNe (h2.trans h1.symm)
  have hNormSq := congrArg norm hSqEq
  simp only [norm_pow] at hNormSq
  nlinarith [norm_nonneg (((Fk.cK e3Vec / 2 : ℝ) : ℂ)), norm_nonneg (((Fg.cK e3Vec / 2 : ℝ) : ℂ))]

include hDiag hNe hKern hSlice hr in
/-- **Class-D Alice Saturated-Edge Mixed-Split Exclusion:**
For ANY G16 Alice gate `g`, ANY Class-D Alice gate `a` (`IsR3SplitOrLocal a S_a`), and ANY
saturated edge `(i, j)` (`i ≠ j`, `‖(Fg.cK e3Vec / 2) * H i j‖ = 1`), `a` CANNOT split one
endpoint while acting locally on the other: `¬ (i ∈ S_a ∧ j ∉ S_a)`. -/
theorem r3_g16_classD_no_mixed_split_on_saturated_edge
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_a : Set M) (hSplit : IsR3SplitOrLocal a S_a)
    (i j : M) (hij : i ≠ j)
    (hSat :
      let Fg := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
      ‖(((Fg.cK e3Vec / 2 : ℝ) : ℂ) * H i j)‖ = 1) :
    ¬ (i ∈ S_a ∧ j ∉ S_a) := by
  rintro ⟨hiS, hjS⟩
  let FgPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let Fg := FgPkg.1
  let k : Gate := g * a
  have hk : localLiftA k ∈ ctx.G := by
    rw [show k = g * a from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ ha
  have hK : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1 :=
    g16_mul_classD ctx H hH hDiag hNe hKern hSlice hr c hc g a hg ha hG ⟨S_a, hSplit⟩ hk
  let FkPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk
  let Fk := FkPkg.1
  have hSatK : ‖(((Fk.cK e3Vec / 2 : ℝ) : ℂ) * H i j)‖ = 1 := by
    have hAbs := r3_g16_cK_e3_abs_eq ctx H hH hDiag hNe hKern hSlice hr c hc g k hg hk hG hK
    dsimp only at hAbs hSat
    rw [norm_mul, hAbs, ← norm_mul]
    exact hSat
  obtain ⟨hValA, hValE, _, _⟩ :=
    r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice k hk i j hij hSatK
  let lam : ℂ := ((Fk.cK e3Vec / 2 : ℝ) : ℂ) * H i j
  have hLamUnit : lam * star lam = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hSatK]; norm_num
  have hLamNe : lam ≠ 0 := left_ne_zero_of_mul_eq_one hLamUnit
  let MZ : Gate := gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  have hZherm : (pauliZ : QMat)ᴴ = pauliZ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hMZherm : MZᴴ = MZ := by
    simp only [MZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hZherm, Matrix.mul_assoc]
  have hMZsq : MZ * MZ = 1 := by
    calc
      MZ * MZ = gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * g := by
        simp only [MZ, Matrix.mul_assoc]
      _ = gᴴ * (((pauliZ * pauliZ) ⊗ₖ (1 : CMatrix M M))) * g := by
        rw [hgR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = 1 := by rw [hZsq, Matrix.one_kronecker_one, Matrix.mul_one, hgL]
  have hMZ_unitL : (MZ * a)ᴴ * (MZ * a) = 1 := by
    simp only [Matrix.conjTranspose_mul, hMZherm, Matrix.mul_assoc, ← Matrix.mul_assoc MZ MZ, hMZsq,
      Matrix.one_mul, haL]
  -- Step 1: Cauchy–Schwarz unit-norm saturation gives `(MZ * a) x (r, j) = lam * a x (r, i)` for all `x, r`!
  have hInner (r : Qubit) : (aᴴ * (MZ * a)) (r, i) (r, j) = lam := by
    have hEq : aᴴ * (MZ * a) = kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k := by
      simp only [k, MZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq, ← pauliVec_e3]
    rcases qubit_cases r with rfl | rfl
    · rw [← FkPkg.2.1]; exact hValA
    · rw [← FkPkg.2.2.2]; exact hValE
  have hColEq (r : Qubit) (x : Qubit × M) : (MZ * a) x (r, j) = lam * a x (r, i) := by
    have hSumDiff : ∑ z : Qubit × M, Complex.normSq ((MZ * a) z (r, j) - lam * a z (r, i)) = 0 := by
      have h1 : ∑ z : Qubit × M, Complex.normSq ((MZ * a) z (r, j)) = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hMZ_unitL (r, j)) (r, j))
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
        rw [← h]
        apply Finset.sum_congr rfl; intro z _
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have h2 : ∑ z : Qubit × M, Complex.normSq (lam * a z (r, i)) = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun haL (r, i)) (r, i))
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
        have hLamNS : Complex.normSq lam = 1 := by
          rw [Complex.normSq_eq_norm_sq, hSatK]; norm_num
        simp only [map_mul, hLamNS, one_mul]
        rw [← h]
        apply Finset.sum_congr rfl; intro z _
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hCross : ∑ z : Qubit × M,
          (star (lam * a z (r, i)) * (MZ * a) z (r, j)).re = 1 := by
        have h := hInner r
        rw [Matrix.mul_apply] at h
        have hMul : star lam * ∑ z : Qubit × M, aᴴ (r, i) z * (MZ * a) z (r, j) = 1 := by
          rw [h, mul_comm]; exact hLamUnit
        have hRe := congrArg Complex.re hMul
        rw [Finset.mul_sum, Complex.re_sum, Complex.one_re] at hRe
        rw [← hRe]
        apply Finset.sum_congr rfl; intro z _
        simp only [Matrix.conjTranspose_apply, star_mul]
        ring_nf
      have hExp (u v : ℂ) :
          Complex.normSq (u - v) = Complex.normSq u + Complex.normSq v - 2 * (star v * u).re := by
        simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re]; ring
      simp_rw [hExp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg _)).mp hSumDiff x
      (Finset.mem_univ x)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hZero)
  -- Step 2: Unpack local column at `j ∉ S_a` and split columns at `i ∈ S_a`!
  obtain ⟨mj, Uj, hUjL, hUjR, hColJ⟩ := hSplit.1 j hjS
  obtain ⟨_, p₀, m₀, m₁, f₀, f₁, _, _, _, _, hmNe, hf₀, hf₁, _, _, _, hi₀, hi₁, _, _⟩ := hSplit.2 i hiS
  have hf₀Ne : f₀ ≠ 0 := left_ne_zero_of_mul_eq_one hf₀
  have hf₁Ne : f₁ ≠ 0 := left_ne_zero_of_mul_eq_one hf₁
  have hMZa_at (q : Qubit) (m : M) (r : Qubit) :
      (MZ * a) (q, m) (r, j) = ∑ p : Qubit, MZ (q, m) (p, mj) * Uj p r := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro p _
    simp [hColJ p _ r]
  have hColKill (q : Qubit) (m : M) (h0 : a (q, m) (0, i) = 0) (h1 : a (q, m) (1, i) = 0)
      (p : Qubit) : MZ (q, m) (p, mj) = 0 := by
    have hRow (r : Qubit) : ∑ t : Qubit, MZ (q, m) (t, mj) * Uj t r = 0 := by
      rw [← hMZa_at q m r, hColEq r (q, m)]
      rcases qubit_cases r with rfl | rfl <;> simp [h0, h1]
    have hSum : ∑ r : Qubit, (∑ t : Qubit, MZ (q, m) (t, mj) * Uj t r) * Ujᴴ r p = 0 := by
      simp [hRow]
    have hEq : ∑ r : Qubit, (∑ t : Qubit, MZ (q, m) (t, mj) * Uj t r) * Ujᴴ r p = MZ (q, m) (p, mj) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hIn (t : Qubit) :
          ∑ r : Qubit, MZ (q, m) (t, mj) * Uj t r * Ujᴴ r p =
            MZ (q, m) (t, mj) * (Uj * Ujᴴ) t p := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      simp_rw [hIn, hUjR, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      simp
    rw [← hEq]; exact hSum
  let q' : Qubit := 1 - p₀
  have hqp : q' ≠ p₀ := by fin_cases p₀ <;> decide
  have hMZ_q' (m : M) (p : Qubit) : MZ (q', m) (p, mj) = 0 :=
    hColKill q' m (by simp [hi₀, hqp]) (by simp [hi₁, hqp]) p
  have hMZ_outside (m : M) (hm0 : m ≠ m₀) (hm1 : m ≠ m₁) (p : Qubit) : MZ (p₀, m) (p, mj) = 0 :=
    hColKill p₀ m (by simp [hi₀, hm0]) (by simp [hi₁, hm1]) p
  have hFg_b : Fg.b e3Vec = 0 := by obtain ⟨_, _, _, _, _, _, hb, _, _, _⟩ := hG; exact hb e3Vec
  have hMZ_offQ (m : M) (hm : m ≠ mj) : MZ (p₀, m) (q', mj) = 0 := by
    have hB0 (x y : M) (hxy : x ≠ y) : Fg.B e3Vec x y = 0 := by
      rw [Fg.hB, hFg_b, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
    rcases qubit_cases p₀ with hp₀ | hp₀
    · have hq'1 : q' = 1 := by simp [q', hp₀]
      rw [hp₀, hq'1]
      change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (1, mj) = 0
      rw [← pauliVec_e3, ← FgPkg.2.2.1]; exact hB0 m mj hm
    · have hq'0 : q' = 0 := by simp [q', hp₀]
      rw [hp₀, hq'0]
      have hSym := congrFun (congrFun hMZherm (1, m)) (0, mj)
      rw [Matrix.conjTranspose_apply] at hSym
      rw [← hSym]
      change star ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, mj) (1, m)) = 0
      rw [← pauliVec_e3, ← FgPkg.2.2.1, hB0 mj m hm.symm, star_zero]
  -- Step 3: Unit norm of column `(q', mj)` of `MZ` concentrates 100% at `(p₀, mj)`!
  have hColNorm : Complex.normSq (MZ (p₀, mj) (q', mj)) = 1 := by
    have hSq := congrArg Complex.re (congrFun (congrFun hMZsq (q', mj)) (q', mj))
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hSq
    simp_rw [Complex.re_sum] at hSq
    have hTerm (q : Qubit) (m : M) :
        (MZ (q', mj) (q, m) * MZ (q, m) (q', mj)).re = Complex.normSq (MZ (q, m) (q', mj)) := by
      have hh := congrFun (congrFun hMZherm (q', mj)) (q, m)
      rw [Matrix.conjTranspose_apply] at hh
      rw [← hh, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hSq
    have hSplitQ : ∑ q : Qubit, ∑ m : M, Complex.normSq (MZ (q, m) (q', mj)) =
        (∑ m : M, Complex.normSq (MZ (p₀, m) (q', mj))) +
        (∑ m : M, Complex.normSq (MZ (q', m) (q', mj))) := by
      rcases qubit_cases p₀ with hp₀ | hp₀ <;>
        simp [q', hp₀, Fin.sum_univ_two, add_comm]
    rw [hSplitQ] at hSq
    have hZeroQ' : ∑ m : M, Complex.normSq (MZ (q', m) (q', mj)) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hMZ_q' m q', map_zero]
    rw [hZeroQ', add_zero, Finset.sum_eq_single mj] at hSq
    · exact hSq
    · intro m _ hm; rw [hMZ_offQ m hm, map_zero]
    · simp
  -- Step 4: Row `(p₀, mj)` of `MZ` is saturated by `(q', mj)`, forcing `MZ (p₀, m) (p₀, mj) = 0` for all `m ≠ mj`!
  have hRowZero (m : M) (hm : m ≠ mj) : MZ (p₀, m) (p₀, mj) = 0 := by
    have hSq := congrArg Complex.re (congrFun (congrFun hMZsq (p₀, mj)) (p₀, mj))
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hSq
    have hTerm (z : Qubit × M) :
        (MZ (p₀, mj) z * MZ z (p₀, mj)).re = Complex.normSq (MZ (p₀, mj) z) := by
      have hh := congrFun (congrFun hMZherm z) (p₀, mj)
      rw [Matrix.conjTranspose_apply] at hh
      rw [← hh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hSq
    have hErase := Finset.add_sum_erase Finset.univ
      (fun z : Qubit × M => Complex.normSq (MZ (p₀, mj) z)) (Finset.mem_univ (q', mj))
    dsimp only at hErase
    rw [← hErase, hColNorm] at hSq
    have hRest0 : ∑ z ∈ Finset.univ.erase (q', mj), Complex.normSq (MZ (p₀, mj) z) = 0 := by linarith
    have hMem : (p₀, m) ∈ Finset.univ.erase (q', mj) :=
      Finset.mem_erase.mpr ⟨fun h => hm (congrArg Prod.snd h), Finset.mem_univ _⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg _)).mp hRest0 (p₀, m) hMem
    have hEq0 : MZ (p₀, mj) (p₀, m) = 0 := Complex.normSq_eq_zero.mp h0
    have hSym := congrFun (congrFun hMZherm (p₀, m)) (p₀, mj)
    rw [Matrix.conjTranspose_apply, hEq0, star_zero] at hSym
    exact hSym.symm
  -- Step 5: Pick `m_other ∈ {m₀, m₁}` with `m_other ≠ mj`: `(MZ * a) (p₀, m_other) (r_other, j)` is BOTH `0` and `lam * f_other ≠ 0`!
  have hOther (r_o : Qubit) (m_o : M) (hm_o : m_o ≠ mj) (ha_ne : a (p₀, m_o) (r_o, i) ≠ 0) : False := by
    have hEq := hColEq r_o (p₀, m_o)
    rw [hMZa_at p₀ m_o r_o] at hEq
    have hSum0 : ∑ p : Qubit, MZ (p₀, m_o) (p, mj) * Uj p r_o = 0 := by
      apply Finset.sum_eq_zero; intro p _
      have hp_cases : p = p₀ ∨ p = q' := by
        rcases qubit_cases p₀ with hp₀ | hp₀ <;> rcases qubit_cases p with rfl | rfl <;>
          simp [q', hp₀]
      rcases hp_cases with rfl | rfl
      · rw [hRowZero m_o hm_o, zero_mul]
      · rw [hMZ_offQ m_o hm_o, zero_mul]
    rw [hSum0] at hEq
    exact mul_ne_zero hLamNe ha_ne hEq.symm
  by_cases h0 : m₀ = mj
  · have h1 : m₁ ≠ mj := fun h => hmNe (h0.trans h.symm)
    exact hOther 1 m₁ h1 (by rw [hi₁, if_pos ⟨rfl, rfl⟩]; exact hf₁Ne)
  · exact hOther 0 m₀ h0 (by rw [hi₀, if_pos ⟨rfl, rfl⟩]; exact hf₀Ne)

include hH hDiag hNe hKern hSlice hr in
/-- **Unconditional Active-Local Class-D Alice `Good4` Transport:**
Every active-local Class-D Alice gate `a` unconditionally preserves
`Good4 H hH (largeWeight H hH c r0) S` across BOTH large components and weight-`w` matchings
(ZERO `hLarge`, ZERO `hNoThree`, ZERO `hLargeImg`). -/
theorem r3_g16_classD_active_local_preserves_good4
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hClassD :
      let Fa := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1
      ∀ v, Fa.cK v = 0 ∧ Fa.b v = 0)
    (hActiveLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn a i k U)
    (S : Finset M) (hS : Good4 H hH (largeWeight H hH c r0) S) :
    ∃ U : Finset M, Good4 H hH (largeWeight H hH c r0) U ∧
      localLiftA a * Wproj S * (localLiftA a)ᴴ = Wproj U := by
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  rcases hS with ⟨d, hd, rfl⟩ | hMatch
  · -- Case 1: Large component `compSet d` → frozen `r3_g16_classD_maps_large_to_large`!
    have hSp := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
      (fun v => (hClassD v).1) (fun v => (hClassD v).2)).1
    obtain ⟨e, he, hMove⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
      d hd g a hg ha hG _ hSp
    exact ⟨compSet H hH e, Or.inl ⟨e, he, rfl⟩, whole_siteA_transport a _ _ hMove⟩
  · -- Case 2: Weight-`w` matching `S = {i₁, j₁} ∪ {i₂, j₂}`!
    let FgPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
    let Fg := FgPkg.1
    have hSp := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc a ha
      (fun v => (hClassD v).1) (fun v => (hClassD v).2)).1
    let k : Gate := g * a
    have hk : localLiftA k ∈ ctx.G := by
      rw [show k = g * a from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hg _ ha
    have hK : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1 :=
      g16_mul_classD ctx H hH hDiag hNe hKern hSlice hr c hc g a hg ha hG ⟨_, hSp⟩ hk
    let FkPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk
    let Fk := FkPkg.1
    obtain ⟨hFg_cK1, hFg_cK2, hFg_cK3, _⟩ :=
      r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
    obtain ⟨hFk_cK1, hFk_cK2, _, _⟩ :=
      r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr c hc k hk hK
    change Fg.cK e1Vec = 0 at hFg_cK1
    change Fg.cK e2Vec = 0 at hFg_cK2
    change Fg.cK e3Vec ≠ 0 at hFg_cK3
    change Fk.cK e1Vec = 0 at hFk_cK1
    change Fk.cK e2Vec = 0 at hFk_cK2
    have hFg_b : ∀ v, Fg.b v = 0 := by obtain ⟨_, _, _, _, _, _, hb, _, _, _⟩ := hG; exact hb
    have hFk_b : ∀ v, Fk.b v = 0 := by obtain ⟨_, _, _, _, _, _, hb, _, _, _⟩ := hK; exact hb
    -- Helper: targets of distinct active vertices under `a` are distinct!
    have hTargetNe (x y fx fy : M) (Ux Uy : QMat) (hxy : x ≠ y)
        (hUxL : Uxᴴ * Ux = 1) (hx : LocalColumn a x fx Ux) (hy : LocalColumn a y fy Uy) :
        fx ≠ fy := by
      intro hEq; subst fy
      have h0 : Uxᴴ * Uy = 0 := by
        ext p q
        have hh := congrFun (congrFun haL (p, x)) (q, y)
        rw [Matrix.one_apply_ne (fun h => hxy (congrArg Prod.snd h)), Matrix.mul_apply,
          Fintype.sum_prod_type] at hh
        rw [Matrix.mul_apply, Matrix.zero_apply, ← hh]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_eq_single fx]
        · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hx t fx p, hy t fx q,
            if_pos rfl, if_pos rfl]
        · intro m _ hm; rw [Matrix.conjTranspose_apply, hx t m p, if_neg hm, star_zero, zero_mul]
        · simp
      have hUy0 : Uy = 0 := by
        have h1 := congrArg (Ux * ·) h0
        dsimp only at h1
        rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hUxL, Matrix.one_mul, Matrix.mul_zero] at h1
        exact h1
      have h1 := congrFun (congrFun haL (0, y)) (0, y)
      rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_prod_type] at h1
      have hZ : ∑ t : Qubit, ∑ m : M, aᴴ (0, y) (t, m) * a (t, m) (0, y) = 0 := by
        apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro m _
        rw [hy t m 0, hUy0]; simp
      rw [hZ] at h1; exact zero_ne_one h1
    -- Core helper: every saturated 2-vertex edge `{x, y}` maps under `a` to a saturated 2-vertex edge `{fx, fy}`!
    have hMapSatEdge (x y fx fy : M) (Ux Uy : QMat)
        (hxy : H x y ≠ 0) (hw : H x y * H y x = largeWeight H hH c r0)
        (hUxL : Uxᴴ * Ux = 1) (hUyL : Uyᴴ * Uy = 1)
        (hx : LocalColumn a x fx Ux) (hy : LocalColumn a y fy Uy) :
        H fx fy ≠ 0 ∧ compSet H hH (compOf H hH fx) = {fx, fy} ∧
          H fx fy * H fy fx = largeWeight H hH c r0 := by
      have hne_xy : x ≠ y := fun h => hxy (h ▸ hDiag x)
      have hne_f : fx ≠ fy := hTargetNe x y fx fy Ux Uy hne_xy hUxL hx hy
      have hUxR : Ux * Uxᴴ = 1 := mul_eq_one_comm.mp hUxL
      have hUyR : Uy * Uyᴴ = 1 := mul_eq_one_comm.mp hUyL
      have hSatK : ‖(((Fk.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1 := by
        have hLw := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 k hk hK
        dsimp only at hLw
        have hMulNorm : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
          have hh : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
          rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← hw, hMulNorm] at hLw
        have hRe := congrArg Complex.re hLw
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hRe
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hSq1 : (|Fk.cK e3Vec / 2| * ‖H x y‖) ^ 2 = 1 := by
          rw [mul_pow, sq_abs]; exact hRe
        nlinarith [mul_nonneg (abs_nonneg (Fk.cK e3Vec / 2)) (norm_nonneg (H x y))]
      obtain ⟨hValA, hValE, _, hValB⟩ :=
        r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice k hk x y hne_xy hSatK
      let lam : ℂ := ((Fk.cK e3Vec / 2 : ℝ) : ℂ) * H x y
      have hLamUnit : lam * star lam = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hSatK]; norm_num
      have hLamNe : lam ≠ 0 := left_ne_zero_of_mul_eq_one hLamUnit
      let MX : Gate := gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g
      let MY : Gate := gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g
      let MZ : Gate := gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g
      have hHermPauli (v : Fin 3 → ℝ) : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
        have hPv : (pauliVec v).IsHermitian := by
          rw [Matrix.IsHermitian]
          ext p q; fin_cases p <;> fin_cases q <;>
            simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.add_apply]
        rw [Matrix.IsHermitian]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv.eq, Matrix.mul_assoc]
      have hHermK (v : Fin 3 → ℝ) : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k).IsHermitian := by
        have hPv : (pauliVec v).IsHermitian := by
          rw [Matrix.IsHermitian]
          ext p q; fin_cases p <;> fin_cases q <;>
            simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.add_apply]
        rw [Matrix.IsHermitian]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv.eq, Matrix.mul_assoc]
      -- `MZ|_{fx, fy} = lam • (Ux * Uyᴴ)`!
      let Bz : QMat := Matrix.of fun p q => MZ (p, fx) (q, fy)
      have hRelZ : Uxᴴ * Bz * Uy = lam • (1 : QMat) := by
        ext r s
        have h1 : (kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k) (r, x) (s, y) = (aᴴ * MZ * a) (r, x) (s, y) := by
          simp only [k, MZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [local_col_mul_gate_block a MZ x y fx fy Ux Uy hx hy] at h1
        rw [← h1, ← pauliVec_e3]
        rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
        · rw [← FkPkg.2.1]; simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hValA
        · rw [← FkPkg.2.2.1]; simpa only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1), smul_eq_mul, mul_zero] using (hValB y).1
        · have hSym := congrFun (congrFun (hHermK e3Vec).eq (1, x)) (0, y)
          rw [Matrix.conjTranspose_apply, ← FkPkg.2.2.1, (hValB y).2, star_zero] at hSym
          simpa only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0), smul_eq_mul, mul_zero] using hSym.symm
        · rw [← FkPkg.2.2.2]; simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hValE
      have hBz : Bz = lam • (Ux * Uyᴴ) := by
        have h1 := congrArg (fun Z : QMat => Ux * Z * Uyᴴ) hRelZ
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hUxR,
          Matrix.one_mul] at h1
        rw [Matrix.mul_assoc, hUyR, Matrix.mul_one] at h1
        exact h1
      -- Since `Fg.b e3Vec = 0` and `fx ≠ fy`, `Bz` and hence `Ux * Uyᴴ` are diagonal unitaries!
      have hFgB0 (v : Fin 3 → ℝ) (m₁ m₂ : M) (hm : m₁ ≠ m₂) : Fg.B v m₁ m₂ = 0 := by
        rw [Fg.hB, hFg_b v, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hm]
      have hUV_diag (r s : Qubit) (hrs : r ≠ s) : (Ux * Uyᴴ) r s = 0 := by
        have h0 : Bz r s = 0 := by
          rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
          · exact (hrs rfl).elim
          · change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, fy) = 0
            rw [← pauliVec_e3, ← FgPkg.2.2.1]; exact hFgB0 e3Vec fx fy hne_f
          · have hSym := congrFun (congrFun (hHermPauli e3Vec).eq (1, fx)) (0, fy)
            rw [Matrix.conjTranspose_apply, ← FgPkg.2.2.1, hFgB0 e3Vec fy fx hne_f.symm, star_zero] at hSym
            change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (1, fx) (0, fy) = 0
            rw [← pauliVec_e3]; exact hSym.symm
          · exact (hrs rfl).elim
        rw [hBz, Matrix.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hLamNe
      let u₀ : ℂ := (Ux * Uyᴴ) 0 0
      let u₁ : ℂ := (Ux * Uyᴴ) 1 1
      have hUV_unit : (Ux * Uyᴴ)ᴴ * (Ux * Uyᴴ) = 1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Uxᴴ Ux, hUxL, Matrix.one_mul, hUyR]
      have hu₀ : u₀ * star u₀ = 1 := by
        have h := congrFun (congrFun hUV_unit 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
        simp only [Matrix.conjTranspose_apply, hUV_diag 1 0 (by decide), star_zero, zero_mul, add_zero] at h
        simpa only [mul_comm] using h
      have hu₁ : u₁ * star u₁ = 1 := by
        have h := congrFun (congrFun hUV_unit 1) 1
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
        simp only [Matrix.conjTranspose_apply, hUV_diag 0 1 (by decide), star_zero, zero_mul, zero_add] at h
        simpa only [mul_comm] using h
      have hFgA3 : Fg.A e3Vec fx fy = lam * u₀ := by
        have h := congrFun (congrFun hBz 0) 0
        change MZ (0, fx) (0, fy) = lam * u₀ at h
        rw [FgPkg.2.1, pauliVec_e3]; exact h
      have hFgE3 : Fg.E e3Vec fx fy = lam * u₁ := by
        have h := congrFun (congrFun hBz 1) 1
        change MZ (1, fx) (1, fy) = lam * u₁ at h
        rw [FgPkg.2.2.2, pauliVec_e3]; exact h
      -- Saturation of `Fg.hSq00 e3Vec` and `Fg.hSq11 e3Vec` at `fx` and `fy`!
      have hSatRow (m₁ m₂ : M) (hA1 : Complex.normSq (Fg.A e3Vec m₁ m₂) = 1)
          (hE1 : Complex.normSq (Fg.E e3Vec m₁ m₂) = 1) :
          (∀ m, m ≠ m₂ → Fg.A e3Vec m₁ m = 0 ∧ Fg.E e3Vec m₁ m = 0) ∧
          (∀ m, Fg.B e3Vec m₁ m = 0 ∧ Fg.B e3Vec m m₁ = 0) := by
        have hDot3 : vec3Dot e3Vec e3Vec = 1 := by simp [vec3Dot, e3Vec]
        have hReSumA : (∑ m : M, Complex.normSq (Fg.A e3Vec m₁ m)) +
            (∑ m : M, Complex.normSq (Fg.B e3Vec m₁ m)) = 1 := by
          have hh := congrArg Complex.re (congrFun (congrFun (Fg.hSq00 e3Vec) m₁) m₁)
          have hL : (∑ m : M, Complex.normSq (Fg.A e3Vec m₁ m)) +
              (∑ m : M, Complex.normSq (Fg.B e3Vec m₁ m)) =
              ((Fg.A e3Vec * Fg.A e3Vec + Fg.B e3Vec * (Fg.B e3Vec)ᴴ) m₁ m₁).re := by
            simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro m _
            · have hAh : Fg.A e3Vec m m₁ = star (Fg.A e3Vec m₁ m) :=
                (congrFun (congrFun (Fg.A_herm e3Vec).eq m) m₁).symm
              rw [hAh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
            · rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          rw [hL, hh]; simp [hDot3]
        have hReSumE : (∑ m : M, Complex.normSq (Fg.B e3Vec m m₁)) +
            (∑ m : M, Complex.normSq (Fg.E e3Vec m₁ m)) = 1 := by
          have hh := congrArg Complex.re (congrFun (congrFun (Fg.hSq11 e3Vec) m₁) m₁)
          have hL : (∑ m : M, Complex.normSq (Fg.B e3Vec m m₁)) +
              (∑ m : M, Complex.normSq (Fg.E e3Vec m₁ m)) =
              (((Fg.B e3Vec)ᴴ * Fg.B e3Vec + Fg.E e3Vec * Fg.E e3Vec) m₁ m₁).re := by
            simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro m _
            · rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
            · have hEh : Fg.E e3Vec m m₁ = star (Fg.E e3Vec m₁ m) :=
                (congrFun (congrFun (Fg.E_herm e3Vec).eq m) m₁).symm
              rw [hEh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          rw [hL, hh]; simp [hDot3]
        have hRest (f0 g0 : M → ℂ)
            (hSum : (∑ m : M, Complex.normSq (f0 m)) + (∑ m : M, Complex.normSq (g0 m)) = 1)
            (hy1 : Complex.normSq (f0 m₂) = 1) :
            (∀ m, m ≠ m₂ → f0 m = 0) ∧ (∀ m, g0 m = 0) := by
          have hEr := Finset.add_sum_erase Finset.univ (fun m => Complex.normSq (f0 m)) (Finset.mem_univ m₂)
          have h1 : 0 ≤ ∑ m ∈ Finset.univ.erase m₂, Complex.normSq (f0 m) :=
            Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
          have h2 : 0 ≤ ∑ m : M, Complex.normSq (g0 m) :=
            Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
          have hS1 : ∑ m ∈ Finset.univ.erase m₂, Complex.normSq (f0 m) = 0 := by linarith
          have hS2 : ∑ m : M, Complex.normSq (g0 m) = 0 := by linarith
          refine ⟨fun m hm => Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hS1 m
              (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)),
            fun m => Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hS2 m
              (Finset.mem_univ m))⟩
        have hRA := hRest (fun m => Fg.A e3Vec m₁ m) (fun m => Fg.B e3Vec m₁ m) hReSumA hA1
        have hRE := hRest (fun m => Fg.E e3Vec m₁ m) (fun m => Fg.B e3Vec m m₁) (by linarith) hE1
        exact ⟨fun m hm => ⟨hRA.1 m hm, hRE.1 m hm⟩, fun m => ⟨hRA.2 m, hRE.2 m⟩⟩
      have hNS (z : ℂ) (hz : z * star z = 1) : Complex.normSq z = 1 := by
        have h := congrArg Complex.re hz
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h
        exact h
      have hA_fx_ns : Complex.normSq (Fg.A e3Vec fx fy) = 1 := by
        rw [hFgA3, map_mul, hNS lam hLamUnit, hNS u₀ hu₀, one_mul]
      have hE_fx_ns : Complex.normSq (Fg.E e3Vec fx fy) = 1 := by
        rw [hFgE3, map_mul, hNS lam hLamUnit, hNS u₁ hu₁, one_mul]
      have hA_fy_ns : Complex.normSq (Fg.A e3Vec fy fx) = 1 := by
        have h : Fg.A e3Vec fy fx = star (Fg.A e3Vec fx fy) :=
          (congrFun (congrFun (Fg.A_herm e3Vec).eq fy) fx).symm
        rw [h, Complex.star_def, Complex.normSq_conj]; exact hA_fx_ns
      have hE_fy_ns : Complex.normSq (Fg.E e3Vec fy fx) = 1 := by
        have h : Fg.E e3Vec fy fx = star (Fg.E e3Vec fx fy) :=
          (congrFun (congrFun (Fg.E_herm e3Vec).eq fy) fx).symm
        rw [h, Complex.star_def, Complex.normSq_conj]; exact hE_fx_ns
      obtain ⟨hFxZero, hFxB⟩ := hSatRow fx fy hA_fx_ns hE_fx_ns
      obtain ⟨hFyZero, hFyB⟩ := hSatRow fy fx hA_fy_ns hE_fy_ns
      -- Claim: `u₀ = u₁`! (Using `MX * MY = i * MZ`!)
      have hu01 : u₀ = u₁ := by
        by_contra huNe
        -- Step A: `MX|_{fx, fy} = 0` and `MY|_{fx, fy} = 0`!
        have hXY_zero (v : Fin 3 → ℝ) (hFg_ck : Fg.cK v = 0) (hFk_ck : Fk.cK v = 0) :
            Fg.A v fx fy = 0 ∧ Fg.E v fx fy = 0 := by
          let Mv : Gate := gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g
          let Bv : QMat := Matrix.of fun p q => Mv (p, fx) (q, fy)
          let c1 : ℂ := Fk.A v x y
          have hFkB0 (m₁ m₂ : M) (hm : m₁ ≠ m₂) : Fk.B v m₁ m₂ = 0 := by
            rw [Fk.hB, hFk_b v, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hm]
          have hFkE : Fk.E v x y = -Fk.A v x y := by
            have hk0 := congrFun (congrFun (Fk.hK v) x) y
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.diagonal_apply_ne _ hne_xy, zero_add, smul_eq_mul, hFk_ck,
              Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
              neg_one_mul, sub_neg_eq_add] at hk0
            linear_combination hk0
          have hRelV : Uxᴴ * Bv * Uy = c1 • pauliZ := by
            ext r s
            have h1 : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k) (r, x) (s, y) =
                (aᴴ * Mv * a) (r, x) (s, y) := by
              simp only [k, Mv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [local_col_mul_gate_block a Mv x y fx fy Ux Uy hx hy] at h1
            rw [← h1]
            rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
            · rw [← FkPkg.2.1]; simp [c1, Fk, pauliZ, Matrix.of_apply]
            · rw [← FkPkg.2.2.1, hFkB0 x y hne_xy]; simp [pauliZ, Matrix.of_apply]
            · have hSym := congrFun (congrFun (hHermK v).eq (1, x)) (0, y)
              rw [Matrix.conjTranspose_apply, ← FkPkg.2.2.1, hFkB0 y x hne_xy.symm, star_zero] at hSym
              simp [hSym.symm, pauliZ, Matrix.of_apply]
            · rw [← FkPkg.2.2.2, hFkE]; simp [c1, Fk, pauliZ, Matrix.of_apply]
          have hBv : Bv = c1 • (Ux * pauliZ * Uyᴴ) := by
            have h1 := congrArg (fun Z : QMat => Ux * Z * Uyᴴ) hRelV
            simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hUxR, Matrix.one_mul] at h1
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hUyR, Matrix.mul_one] at h1
            simpa only [Matrix.mul_assoc] using h1
          have hFgE : Fg.E v fx fy = -Fg.A v fx fy := by
            have hk0 := congrFun (congrFun (Fg.hK v) fx) fy
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.diagonal_apply_ne _ hne_f, zero_add, smul_eq_mul, hFg_ck,
              Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
              neg_one_mul, sub_neg_eq_add] at hk0
            linear_combination hk0
          have hBv_eq : Bv = Fg.A v fx fy • pauliZ := by
            ext r s
            rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
            · change (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (0, fy) = Fg.A v fx fy * pauliZ 0 0
              rw [← FgPkg.2.1]; simp [Fg, pauliZ, Matrix.of_apply]
            · change (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, fy) = Fg.A v fx fy * pauliZ 0 1
              rw [← FgPkg.2.2.1, hFgB0 v fx fy hne_f]; simp [pauliZ, Matrix.of_apply]
            · have hSym := congrFun (congrFun (hHermPauli v).eq (1, fx)) (0, fy)
              rw [Matrix.conjTranspose_apply, ← FgPkg.2.2.1, hFgB0 v fy fx hne_f.symm, star_zero] at hSym
              change (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, fx) (0, fy) = Fg.A v fx fy * pauliZ 1 0
              rw [← hSym]; simp [pauliZ, Matrix.of_apply]
            · change (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, fx) (1, fy) = Fg.A v fx fy * pauliZ 1 1
              rw [← FgPkg.2.2.2, hFgE]; simp [Fg, pauliZ, Matrix.of_apply]
          have hA0 : Fg.A v fx fy = 0 := by
            by_contra hAne
            have hc1 : c1 ≠ 0 := by
              intro hz; rw [hz, zero_smul] at hBv
              have h0 := congrFun (congrFun (hBv_eq.symm.trans hBv) 0) 0
              simp [pauliZ, Matrix.of_apply] at h0; exact hAne h0
            -- `Ux * pauliZ * Uyᴴ = (Fg.A v fx fy / c1) • pauliZ`; multiply right by `(Ux * Uyᴴ)ᴴ`!
            have hZeq : Ux * pauliZ * Uxᴴ = (Fg.A v fx fy / c1) • (pauliZ * (Ux * Uyᴴ)ᴴ) := by
              have h1 : c1 • (Ux * pauliZ * Uyᴴ) = Fg.A v fx fy • pauliZ := hBv.symm.trans hBv_eq
              have h2 := congrArg (fun Z : QMat => (c1⁻¹ • Z) * (Ux * Uyᴴ)ᴴ) h1
              dsimp only at h2
              rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul, Matrix.smul_mul] at h2
              have hLHS : (Ux * pauliZ * Uyᴴ) * (Ux * Uyᴴ)ᴴ = Ux * pauliZ * Uxᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
                  ← Matrix.mul_assoc Uyᴴ Uy, hUyL, Matrix.one_mul]
              rw [hLHS, show c1⁻¹ * Fg.A v fx fy = Fg.A v fx fy / c1 by ring] at h2
              exact h2
            have hTr0 : (Ux * pauliZ * Uxᴴ).trace = 0 := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUxL, Matrix.one_mul]
              simp [Matrix.trace, Matrix.diag_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply]
            rw [hZeq, Matrix.trace_smul, smul_eq_mul] at hTr0
            have hTrP : (pauliZ * (Ux * Uyᴴ)ᴴ).trace = star u₀ - star u₁ := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                u₀, u₁]
              ring
            rw [hTrP] at hTr0
            have hDiff0 : star u₀ - star u₁ = 0 :=
              (mul_eq_zero.mp hTr0).resolve_left (div_ne_zero hAne hc1)
            exact huNe (star_injective (sub_eq_zero.mp hDiff0))
          exact ⟨hA0, by rw [hFgE, hA0, neg_zero]⟩
        obtain ⟨hX_A, hX_E⟩ := hXY_zero e1Vec hFg_cK1 hFk_cK1
        obtain ⟨hY_A, hY_E⟩ := hXY_zero e2Vec hFg_cK2 hFk_cK2
        -- Step B: `MZ * MX = i * MY` & `MZ * MY = -i * MX` kill `Fg.B e1Vec` and `Fg.B e2Vec` at `fx` and `fy`!
        have hMZ_row0 (m : M) (r : Qubit) (h : r ≠ 0 ∨ m ≠ fy) : MZ (0, fx) (r, m) = 0 := by
          rcases qubit_cases r with rfl | rfl
          · have hm : m ≠ fy := h.resolve_left (by simp)
            change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (0, m) = 0
            rw [← pauliVec_e3, ← FgPkg.2.1]; exact (hFxZero m hm).1
          · change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, m) = 0
            rw [← pauliVec_e3, ← FgPkg.2.2.1]; exact (hFxB m).1
        have hMZ_row0y (m : M) (r : Qubit) (h : r ≠ 0 ∨ m ≠ fx) : MZ (0, fy) (r, m) = 0 := by
          rcases qubit_cases r with rfl | rfl
          · have hm : m ≠ fx := h.resolve_left (by simp)
            change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, fy) (0, m) = 0
            rw [← pauliVec_e3, ← FgPkg.2.1]; exact (hFyZero m hm).1
          · change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, fy) (1, m) = 0
            rw [← pauliVec_e3, ← FgPkg.2.2.1]; exact (hFyB m).1
        have hZX : MZ * MX = Complex.I • MY := by
          calc
            MZ * MX = gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ) * (pauliX ⊗ₖ (1 : CMatrix M M))) * g := by
              simp only [MZ, MX, Matrix.mul_assoc]
            _ = gᴴ * ((pauliZ * pauliX) ⊗ₖ (1 : CMatrix M M)) * g := by
              rw [hgR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = Complex.I • MY := by
              rw [pauliZ_mul_pauliX_eq, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
        have hZY : MZ * MY = (-Complex.I) • MX := by
          calc
            MZ * MY = gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ) * (pauliY ⊗ₖ (1 : CMatrix M M))) * g := by
              simp only [MZ, MY, Matrix.mul_assoc]
            _ = gᴴ * ((pauliZ * pauliY) ⊗ₖ (1 : CMatrix M M)) * g := by
              rw [hgR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = (-Complex.I) • MX := by
              rw [pauliZ_mul_pauliY_eq, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
        have hXY_prod : MX * MY = Complex.I • MZ := by
          have hPXY : (pauliX : QMat) * pauliY = Complex.I • pauliZ := by
            ext p q; fin_cases p <;> fin_cases q <;>
              simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply]
          calc
            MX * MY = gᴴ * ((pauliX ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ) * (pauliY ⊗ₖ (1 : CMatrix M M))) * g := by
              simp only [MX, MY, Matrix.mul_assoc]
            _ = gᴴ * ((pauliX * pauliY) ⊗ₖ (1 : CMatrix M M)) * g := by
              rw [hgR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = Complex.I • MZ := by
              rw [hPXY, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
        have hB2_fx : Fg.B e2Vec fx fx = 0 := by
          have h := congrFun (congrFun hZX (0, fx)) (1, fx)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
            Finset.sum_eq_single fy] at h
          · have hMX0 : MX (0, fy) (1, fx) = 0 := by
              change (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (0, fy) (1, fx) = 0
              rw [← pauliVec_e1, ← FgPkg.2.2.1]; exact hFgB0 e1Vec fy fx hne_f.symm
            rw [hMX0, mul_zero, Matrix.smul_apply, smul_eq_mul] at h
            have hMY0 : MY (0, fx) (1, fx) = 0 := (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
            rw [FgPkg.2.2.1, pauliVec_e2]; exact hMY0
          · intro m _ hm; rw [hMZ_row0 m 0 (Or.inr hm), zero_mul]
          · simp
          · intro r _ hr0'; apply Finset.sum_eq_zero; intro m _; rw [hMZ_row0 m r (Or.inl hr0'), zero_mul]
          · simp
        have hB1_fx : Fg.B e1Vec fx fx = 0 := by
          have h := congrFun (congrFun hZY (0, fx)) (1, fx)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
            Finset.sum_eq_single fy] at h
          · have hMY0 : MY (0, fy) (1, fx) = 0 := by
              change (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (0, fy) (1, fx) = 0
              rw [← pauliVec_e2, ← FgPkg.2.2.1]; exact hFgB0 e2Vec fy fx hne_f.symm
            rw [hMY0, mul_zero, Matrix.smul_apply, smul_eq_mul] at h
            have hMX0 : MX (0, fx) (1, fx) = 0 :=
              (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
            rw [FgPkg.2.2.1, pauliVec_e1]; exact hMX0
          · intro m _ hm; rw [hMZ_row0 m 0 (Or.inr hm), zero_mul]
          · simp
          · intro r _ hr0'; apply Finset.sum_eq_zero; intro m _; rw [hMZ_row0 m r (Or.inl hr0'), zero_mul]
          · simp
        have hB1_fy : Fg.B e1Vec fy fy = 0 := by
          have h := congrFun (congrFun hZY (0, fy)) (1, fy)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
            Finset.sum_eq_single fx] at h
          · have hMY0 : MY (0, fx) (1, fy) = 0 := by
              change (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, fy) = 0
              rw [← pauliVec_e2, ← FgPkg.2.2.1]; exact hFgB0 e2Vec fx fy hne_f
            rw [hMY0, mul_zero, Matrix.smul_apply, smul_eq_mul] at h
            have hMX0 : MX (0, fy) (1, fy) = 0 :=
              (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
            rw [FgPkg.2.2.1, pauliVec_e1]; exact hMX0
          · intro m _ hm; rw [hMZ_row0y m 0 (Or.inr hm), zero_mul]
          · simp
          · intro r _ hr0'; apply Finset.sum_eq_zero; intro m _; rw [hMZ_row0y m r (Or.inl hr0'), zero_mul]
          · simp
        have hB2_fy : Fg.B e2Vec fy fy = 0 := by
          have h := congrFun (congrFun hZX (0, fy)) (1, fy)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
            Finset.sum_eq_single fx] at h
          · have hMX0 : MX (0, fx) (1, fy) = 0 := by
              change (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, fy) = 0
              rw [← pauliVec_e1, ← FgPkg.2.2.1]; exact hFgB0 e1Vec fx fy hne_f
            rw [hMX0, mul_zero, Matrix.smul_apply, smul_eq_mul] at h
            have hMY0 : MY (0, fy) (1, fy) = 0 := (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
            rw [FgPkg.2.2.1, pauliVec_e2]; exact hMY0
          · intro m _ hm; rw [hMZ_row0y m 0 (Or.inr hm), zero_mul]
          · simp
          · intro r _ hr0'; apply Finset.sum_eq_zero; intro m _; rw [hMZ_row0y m r (Or.inl hr0'), zero_mul]
          · simp
        -- Step C: Compare `(MX * MY) (0, fx) (0, fy) = i * lam * u₀` and `(MX * MY) (1, fx) (1, fy) = i * lam * u₁`!
        have hEq0 := congrFun (congrFun hXY_prod (0, fx)) (0, fy)
        have hEq1 := congrFun (congrFun hXY_prod (1, fx)) (1, fy)
        have hSum0 : (MX * MY) (0, fx) (0, fy) = ∑ m : M, Fg.A e1Vec fx m * Fg.A e2Vec m fy := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hZero1 : ∑ m : M, MX (0, fx) (1, m) * MY (1, m) (0, fy) = 0 := by
            apply Finset.sum_eq_zero; intro m _
            have hMX0 : MX (0, fx) (1, m) = 0 := by
              change (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (1, m) = 0
              rw [← pauliVec_e1, ← FgPkg.2.2.1]
              by_cases hm : fx = m
              · subst m; exact hB1_fx
              · exact hFgB0 e1Vec fx m hm
            rw [hMX0, zero_mul]
          rw [hZero1, add_zero]
          apply Finset.sum_congr rfl; intro m _
          change (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (0, fx) (0, m) *
            (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (0, fy) = _
          rw [← pauliVec_e1, ← pauliVec_e2, ← FgPkg.2.1, ← FgPkg.2.1]
        have hSum1 : (MX * MY) (1, fx) (1, fy) = ∑ m : M, Fg.E e1Vec fx m * Fg.E e2Vec m fy := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hZero0 : ∑ m : M, MX (1, fx) (0, m) * MY (0, m) (1, fy) = 0 := by
            apply Finset.sum_eq_zero; intro m _
            have hMY0 : MY (0, m) (1, fy) = 0 := by
              change (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (1, fy) = 0
              rw [← pauliVec_e2, ← FgPkg.2.2.1]
              by_cases hm : m = fy
              · subst m; exact hB2_fy
              · exact hFgB0 e2Vec m fy hm
            rw [hMY0, mul_zero]
          rw [hZero0, zero_add]
          apply Finset.sum_congr rfl; intro m _
          change (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (1, fx) (1, m) *
            (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (1, m) (1, fy) = _
          rw [← pauliVec_e1, ← pauliVec_e2, ← FgPkg.2.2.2, ← FgPkg.2.2.2]
        have hSumsEq : ∑ m : M, Fg.A e1Vec fx m * Fg.A e2Vec m fy =
            ∑ m : M, Fg.E e1Vec fx m * Fg.E e2Vec m fy := by
          apply Finset.sum_congr rfl; intro m _
          by_cases hmx : m = fx
          · subst m; rw [hY_A, hY_E, mul_zero, mul_zero]
          · by_cases hmy : m = fy
            · subst m; rw [hX_A, hX_E, zero_mul, zero_mul]
            · have hE1 : Fg.E e1Vec fx m = -Fg.A e1Vec fx m := by
                have hk0 := congrFun (congrFun (Fg.hK e1Vec) fx) m
                simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
                  Matrix.diagonal_apply_ne _ (Ne.symm hmx), zero_add, smul_eq_mul, hFg_cK1,
                  Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
                  neg_one_mul, sub_neg_eq_add] at hk0
                linear_combination hk0
              have hE2 : Fg.E e2Vec m fy = -Fg.A e2Vec m fy := by
                have hk0 := congrFun (congrFun (Fg.hK e2Vec) m) fy
                simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
                  Matrix.diagonal_apply_ne _ hmy, zero_add, smul_eq_mul, hFg_cK2,
                  Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
                  neg_one_mul, sub_neg_eq_add] at hk0
                linear_combination hk0
              rw [hE1, hE2, neg_mul_neg]
        rw [hSum0] at hEq0; rw [hSum1] at hEq1
        have hRHS0 : (Complex.I • MZ) (0, fx) (0, fy) = Complex.I * (lam * u₀) := by
          change Complex.I * MZ (0, fx) (0, fy) = Complex.I * (lam * u₀)
          rw [show MZ (0, fx) (0, fy) = Fg.A e3Vec fx fy by rw [FgPkg.2.1, pauliVec_e3], hFgA3]
        have hRHS1 : (Complex.I • MZ) (1, fx) (1, fy) = Complex.I * (lam * u₁) := by
          change Complex.I * MZ (1, fx) (1, fy) = Complex.I * (lam * u₁)
          rw [show MZ (1, fx) (1, fy) = Fg.E e3Vec fx fy by rw [FgPkg.2.2.2, pauliVec_e3], hFgE3]
        rw [hRHS0] at hEq0; rw [hRHS1] at hEq1
        have hFinal : (Complex.I * lam) * u₀ = (Complex.I * lam) * u₁ := by
          linear_combination hEq0.symm + hSumsEq + hEq1
        exact huNe (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hLamNe) hFinal)
      -- Now plug `u₀ = u₁` into `Fg.hK e3Vec` at `(fx, fy)` and `(fx, m)`, `(fy, m)`!
      have hH_fxy : (Fg.cK e3Vec : ℂ) * H fx fy = 2 * (lam * u₀) := by
        have hk0 := congrFun (congrFun (Fg.hK e3Vec) fx) fy
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hne_f, zero_add, smul_eq_mul,
          Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk0
        rw [hFgA3, hFgE3, ← hu01] at hk0
        linear_combination -hk0
      have hH_fxy_ne : H fx fy ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hH_fxy
        exact mul_ne_zero (by norm_num) (mul_ne_zero hLamNe (left_ne_zero_of_mul_eq_one hu₀)) hH_fxy.symm
      have hH_fx_out (m : M) (hm : m ≠ fy) : H fx m = 0 := by
        by_cases hmx : m = fx
        · subst m; exact hDiag fx
        · have hk0 := congrFun (congrFun (Fg.hK e3Vec) fx) m
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.diagonal_apply_ne _ (Ne.symm hmx), zero_add, smul_eq_mul,
            Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk0
          rw [(hFxZero m hm).1, (hFxZero m hm).2, add_zero] at hk0
          exact (mul_eq_zero.mp hk0.symm).resolve_left (Complex.ofReal_ne_zero.mpr hFg_cK3)
      have hH_fy_out (m : M) (hm : m ≠ fx) : H fy m = 0 := by
        by_cases hmy : m = fy
        · subst m; exact hDiag fy
        · have hk0 := congrFun (congrFun (Fg.hK e3Vec) fy) m
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.diagonal_apply_ne _ (Ne.symm hmy), zero_add, smul_eq_mul,
            Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk0
          rw [(hFyZero m hm).1, (hFyZero m hm).2, add_zero] at hk0
          exact (mul_eq_zero.mp hk0.symm).resolve_left (Complex.ofReal_ne_zero.mpr hFg_cK3)
      have hCompF : compSet H hH (compOf H hH fx) = {fx, fy} := by
        ext m
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hm
          have hReach := (compOf_eq_iff H hH fx m).mp hm.symm
          clear hm
          induction hReach with
          | refl => exact Or.inl rfl
          | @tail a0 b0 _ hstep ih =>
            rcases ih with rfl | rfl
            · by_contra hNot
              push_neg at hNot
              exact hstep.2 (hH_fx_out b0 hNot.2)
            · by_contra hNot
              push_neg at hNot
              exact hstep.2 (hH_fy_out b0 hNot.1)
        · rintro (h | h)
          · rw [h]
          · rw [h]; exact ((compOf_eq_iff H hH fx fy).mpr (Relation.ReflTransGen.single ⟨hne_f, hH_fxy_ne⟩)).symm
      have hWeightEq : H fx fy * H fy fx = largeWeight H hH c r0 := by
        have hMulNorm : H fx fy * H fy fx = ((‖H fx fy‖ ^ 2 : ℝ) : ℂ) := by
          have hh : H fy fx = star (H fx fy) := (congrFun (congrFun hH.eq fy) fx).symm
          rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hNormU : ‖u₀‖ = 1 := by
          have hh := congrArg norm hu₀
          simp only [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hh
          nlinarith [norm_nonneg u₀]
        have hNorm1 : ‖(((Fg.cK e3Vec / 2 : ℝ) : ℂ) * H fx fy)‖ = 1 := by
          have hDiv : (((Fg.cK e3Vec / 2 : ℝ) : ℂ) * H fx fy) = lam * u₀ := by
            have h2 : (2 : ℂ) * (((Fg.cK e3Vec / 2 : ℝ) : ℂ) * H fx fy) = (Fg.cK e3Vec : ℂ) * H fx fy := by
              push_cast; ring
            exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h2.trans hH_fxy)
          rw [hDiv, norm_mul, hSatK, hNormU, one_mul]
        have hSq1 : (((Fg.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * (H fx fy * H fy fx) = 1 := by
          rw [hMulNorm]
          have hNorm2 : ((Fg.cK e3Vec / 2) ^ 2) * (‖H fx fy‖ ^ 2) = 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hNorm1
            have hSq := congrArg (· ^ 2) hNorm1
            dsimp only at hSq
            rw [mul_pow, sq_abs] at hSq; linarith
          exact_mod_cast hNorm2
        have hLw := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
        dsimp only at hLw
        have hCoeffNe : (((Fg.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) ≠ 0 :=
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_ne_zero hFg_cK3 two_ne_zero))
        exact mul_left_cancel₀ hCoeffNe (hSq1.trans hLw.symm)
      exact ⟨hH_fxy_ne, hCompF, hWeightEq⟩
    -- Apply `hMapSatEdge` to both edges `{i₁, j₁}` and `{i₂, j₂}` of `S`!
    obtain ⟨i₁, j₁, i₂, j₂, ⟨h1, hs1, hw1⟩, ⟨h2, hs2, hw2⟩, hne12, rfl⟩ := hMatch
    obtain ⟨fi₁, Ui₁, hUi₁, hci₁⟩ := hActiveLocal i₁ ⟨j₁, h1⟩
    obtain ⟨fj₁, Uj₁, hUj₁, hcj₁⟩ := hActiveLocal j₁ ⟨i₁, herm_entry_ne_zero H hH i₁ j₁ h1⟩
    obtain ⟨fi₂, Ui₂, hUi₂, hci₂⟩ := hActiveLocal i₂ ⟨j₂, h2⟩
    obtain ⟨fj₂, Uj₂, hUj₂, hcj₂⟩ := hActiveLocal j₂ ⟨i₂, herm_entry_ne_zero H hH i₂ j₂ h2⟩
    obtain ⟨hf1, hfs1, hfw1⟩ := hMapSatEdge i₁ j₁ fi₁ fj₁ Ui₁ Uj₁ h1 hw1 hUi₁ hUj₁ hci₁ hcj₁
    obtain ⟨hf2, hfs2, hfw2⟩ := hMapSatEdge i₂ j₂ fi₂ fj₂ Ui₂ Uj₂ h2 hw2 hUi₂ hUj₂ hci₂ hcj₂
    have hDisj : Disjoint ({i₁, j₁} : Finset M) {i₂, j₂} := by
      rw [← hs1, ← hs2, Finset.disjoint_left]
      intro u hu1 hu2
      exact hne12 ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hPairDisj (a0 b0 : M) (ha0 : a0 ∈ ({i₁, j₁} : Finset M)) (hb0 : b0 ∈ ({i₂, j₂} : Finset M)) :
        a0 ≠ b0 := fun h => Finset.disjoint_left.mp hDisj ha0 (h ▸ hb0)
    have hi₁₂ : i₁ ≠ i₂ := hPairDisj i₁ i₂ (by simp) (by simp)
    have hi₁j₂ : i₁ ≠ j₂ := hPairDisj i₁ j₂ (by simp) (by simp)
    have hCompNe : compOf H hH fi₁ ≠ compOf H hH fi₂ := by
      intro hEq
      have hMem : fi₁ ∈ ({fi₂, fj₂} : Finset M) := by
        rw [← hfs2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
      rcases Finset.mem_insert.mp hMem with h | h
      · exact hTargetNe i₁ i₂ fi₁ fi₂ Ui₁ Ui₂ hi₁₂ hUi₁ hci₁ hci₂ h
      · exact hTargetNe i₁ j₂ fi₁ fj₂ Ui₁ Uj₂ hi₁j₂ hUi₁ hci₁ hcj₂ (Finset.mem_singleton.mp h)
    let U : Finset M := ({fi₁, fj₁} : Finset M) ∪ {fi₂, fj₂}
    have hMatchU : Matching H hH (largeWeight H hH c r0) U :=
      ⟨fi₁, fj₁, fi₂, fj₂, ⟨hf1, hfs1, hfw1⟩, ⟨hf2, hfs2, hfw2⟩, hCompNe, rfl⟩
    -- Build `a * Qproj S * aᴴ = Qproj U` directly from the 4 local columns!
    have h4Distinct : i₁ ≠ j₁ ∧ i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₂ ≠ j₂ :=
      ⟨fun h => h1 (h ▸ hDiag i₁), hi₁₂, hi₁j₂, hPairDisj j₁ i₂ (by simp) (by simp),
       hPairDisj j₁ j₂ (by simp) (by simp), fun h => h2 (h ▸ hDiag i₂)⟩
    have hf4Distinct : fi₁ ≠ fj₁ ∧ fi₁ ≠ fi₂ ∧ fi₁ ≠ fj₂ ∧ fj₁ ≠ fi₂ ∧ fj₁ ≠ fj₂ ∧ fi₂ ≠ fj₂ :=
      ⟨hTargetNe i₁ j₁ fi₁ fj₁ Ui₁ Uj₁ h4Distinct.1 hUi₁ hci₁ hcj₁,
       hTargetNe i₁ i₂ fi₁ fi₂ Ui₁ Ui₂ h4Distinct.2.1 hUi₁ hci₁ hci₂,
       hTargetNe i₁ j₂ fi₁ fj₂ Ui₁ Uj₂ h4Distinct.2.2.1 hUi₁ hci₁ hcj₂,
       hTargetNe j₁ i₂ fj₁ fi₂ Uj₁ Ui₂ h4Distinct.2.2.2.1 hUj₁ hcj₁ hci₂,
       hTargetNe j₁ j₂ fj₁ fj₂ Uj₁ Uj₂ h4Distinct.2.2.2.2.1 hUj₁ hcj₁ hcj₂,
       hTargetNe i₂ j₂ fi₂ fj₂ Ui₂ Uj₂ h4Distinct.2.2.2.2.2 hUi₂ hci₂ hcj₂⟩
    have hSingle (x fx : M) (Ux : QMat) (hUxL : Uxᴴ * Ux = 1) (hx : LocalColumn a x fx Ux) :
        a * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * aᴴ =
          (1 : QMat) ⊗ₖ Matrix.single fx fx (1 : ℂ) := by
      have hUxR : Ux * Uxᴴ = 1 := mul_eq_one_comm.mp hUxL
      ext ⟨r, m₁⟩ ⟨s, m₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hLeft (p : Qubit) (m : M) :
          (a * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ))) (r, m₁) (p, m) =
            if m = x then (if m₁ = fx then Ux r p else 0) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        by_cases hmx : m = x
        · subst m
          rw [if_pos rfl, Finset.sum_eq_single p, Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply, hx r m₁ p]
          · intro u _ hux; simp [Matrix.kroneckerMap_apply, Ne.symm hux]
          · simp
          · intro q _ hqp; apply Finset.sum_eq_zero; intro u _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqp]
          · simp
        · rw [if_neg hmx]
          apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro u _
          simp [Matrix.kroneckerMap_apply, Ne.symm hmx]
      simp_rw [hLeft, Matrix.conjTranspose_apply]
      have hSum : ∑ p : Qubit, ∑ m : M,
          (if m = x then (if m₁ = fx then Ux r p else 0) else 0) * star (a (s, m₂) (p, m)) =
          ∑ p : Qubit, (if m₁ = fx then Ux r p else 0) * star (if m₂ = fx then Ux s p else 0) := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_eq_single x]
        · rw [if_pos rfl, hx s m₂ p]
        · intro m _ hmx; rw [if_neg hmx, zero_mul]
        · simp
      rw [hSum]
      by_cases h1f : m₁ = fx <;> by_cases h2f : m₂ = fx
      · subst m₁; subst m₂
        simp only [if_true, Matrix.kroneckerMap_apply, Matrix.single_apply, and_self, mul_one]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUxR r) s
      · simp [h1f, h2f, Matrix.kroneckerMap_apply, Ne.symm h2f]
      · simp [h1f, h2f, Matrix.kroneckerMap_apply, Ne.symm h1f]
      · simp [h1f, h2f, Matrix.kroneckerMap_apply, Ne.symm h1f]
    have hProj4 (p₁ p₂ p₃ p₄ : M)
        (hd : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄) :
        Qproj (({p₁, p₂} : Finset M) ∪ {p₃, p₄}) =
          ((1 : QMat) ⊗ₖ Matrix.single p₁ p₁ (1 : ℂ)) + ((1 : QMat) ⊗ₖ Matrix.single p₂ p₂ (1 : ℂ)) +
          ((1 : QMat) ⊗ₖ Matrix.single p₃ p₃ (1 : ℂ)) + ((1 : QMat) ⊗ₖ Matrix.single p₄ p₄ (1 : ℂ)) := by
      ext ⟨r, m₁⟩ ⟨s, m₂⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply,
        Matrix.single_apply, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hm : m₁ = m₂
      · subst m₂
        by_cases h1m : m₁ = p₁
        · subst m₁; simp [hd.1, hd.2.1, hd.2.2.1, Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1]
        · by_cases h2m : m₁ = p₂
          · subst m₁; simp [hd.1, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1, Ne.symm hd.2.2.2.1, Ne.symm hd.2.2.2.2.1]
          · by_cases h3m : m₁ = p₃
            · subst m₁; simp [hd.2.1, hd.2.1.symm, hd.2.2.2.1, hd.2.2.2.1.symm, hd.2.2.2.2.2, Ne.symm hd.2.2.2.2.2]
            · by_cases h4m : m₁ = p₄
              · subst m₁; simp [hd.2.2.1, hd.2.2.1.symm, hd.2.2.2.2.1, hd.2.2.2.2.1.symm, hd.2.2.2.2.2, hd.2.2.2.2.2.symm]
              · simp [h1m, h2m, h3m, h4m, Ne.symm h1m, Ne.symm h2m, Ne.symm h3m, Ne.symm h4m]
      · simp only [if_neg hm, mul_zero]
        have h0 (p : M) : (if p = m₁ ∧ p = m₂ then (1 : ℂ) else 0) = 0 := by
          rw [if_neg]; rintro ⟨rfl, h⟩; exact hm h
        simp [h0]
    have hMoveQ : a * Qproj (({i₁, j₁} : Finset M) ∪ {i₂, j₂}) * aᴴ = Qproj U := by
      rw [hProj4 i₁ j₁ i₂ j₂ h4Distinct, hProj4 fi₁ fj₁ fi₂ fj₂ hf4Distinct]
      simp only [Matrix.mul_add, Matrix.add_mul,
        hSingle i₁ fi₁ Ui₁ hUi₁ hci₁, hSingle j₁ fj₁ Uj₁ hUj₁ hcj₁,
        hSingle i₂ fi₂ Ui₂ hUi₂ hci₂, hSingle j₂ fj₂ Uj₂ hUj₂ hcj₂]
    exact ⟨U, Or.inr hMatchU, whole_siteA_transport a _ _ hMoveQ⟩

end ClassDAliceClosure

/-! ## Section 3: Active-Local Bob Matching-Image Site-B Alignment & `W₃` Projector Identity -/

section W3BobMatchingAlignment

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hH hDiag hNe hKern hSlice in
/-- **Exact Active-Local Bob Matching-Image Site-B Unitary Alignment Law:**
For ANY active-local Bob gate `b` (`π, V` with `LocalColumn b i (π i) (V i)` on active vertices)
and ANY two edges `(a₀, b₀)` and `(a₁, b₁)` of `H` (in particular, the two edges `E₁ = {a₀, b₀}`
and `E₂ = {a₁, b₁}` of any matching image `S_m = g(compSet d)`), the Site-B unitaries satisfy the
exact matrix alignment identity:
`(H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * ω_B * (V a₀)ᴴ) =
 (H (π a₁) (π b₁) / H a₁ b₁) • (V b₁ * ω_B * (V a₁)ᴴ)`. -/
theorem r3_g16_active_local_bob_matching_edge_alignment
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (V : M → QMat)
    (hCols : ∀ i, Active H i → LocalColumn b i (π i) (V i))
    (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (a₀ b₀ a₁ b₁ : M) (hE₀ : H a₀ b₀ ≠ 0) (hE₁ : H a₁ b₁ ≠ 0) :
    (H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * reducedA_r3 ctx.swap.ω.matrix * (V a₀)ᴴ) =
    (H (π a₁) (π b₁) / H a₁ b₁) • (V b₁ * reducedA_r3 ctx.swap.ω.matrix * (V a₁)ᴴ) := by
  obtain ⟨κ, hκ, hLaw⟩ := local_edge_law ctx H hH hDiag hNe hKern hSlice g hg hG b hb
  have hne₀ : a₀ ≠ b₀ := fun h => hE₀ (h ▸ hDiag a₀)
  have hne₁ : a₁ ≠ b₁ := fun h => hE₁ (h ▸ hDiag a₁)
  apply sub_eq_zero.mp
  apply eq_zero_of_trace_mul_eq_zero
  intro O
  obtain ⟨τ, hτ⟩ := hLaw O
  have h0 := hτ a₀ b₀ (π a₀) (π b₀) (V a₀) (V b₀) hne₀
    (hCols a₀ ⟨b₀, hE₀⟩) (hCols b₀ ⟨a₀, herm_entry_ne_zero H hH a₀ b₀ hE₀⟩) ((hGraph a₀ b₀).mpr hE₀)
  have h1 := hτ a₁ b₁ (π a₁) (π b₁) (V a₁) (V b₁) hne₁
    (hCols a₁ ⟨b₁, hE₁⟩) (hCols b₁ ⟨a₁, herm_entry_ne_zero H hH a₁ b₁ hE₁⟩) ((hGraph a₁ b₁).mpr hE₁)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  apply sub_eq_zero.mpr
  field_simp [hE₀, hE₁]
  apply mul_left_cancel₀ hκ
  linear_combination H a₁ b₁ * h0 - H a₀ b₀ * h1

include hH hDiag hNe hKern hSlice hr in
/-- **Automatic Disjointness & Step-2 Coordinate-Projector Collapse for Matchings:**
Every `Matching H hH w T` (union of two 2-vertex components) is automatically disjoint from every
large component `compSet c` (`3 ≤ card`), so `a * Qproj T * aᴴ = 1_A ⊗ P_M` immediately collapses
to `Qproj U` for a unique `H`-closed 4-vertex support `U` via Module #164's
`r3_g16_matching_commute_siteA_coord_proj`. -/
theorem r3_g16_matching_commute_siteA_coord_proj_of_matching
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (w : ℂ) (T : Finset M) (hMatch : Matching H hH w T)
    (P_M : CMatrix M M)
    (hComm : a * Qproj T * aᴴ = (1 : QMat) ⊗ₖ P_M) :
    ∃ U : Finset M, U.card = 4 ∧ (∀ i ∈ U, ∀ j ∉ U, H i j = 0) ∧
      P_M = mediatorSupportProj U ∧ a * Qproj T * aᴴ = Qproj U := by
  have hTcard : T.card = 4 :=
    r3_g16_good4_card_eq_four ctx H hH hDiag hNe hKern hSlice hr a ha hA w (Or.inr hMatch)
  have hDisj : Disjoint T (compSet H hH c) := by
    obtain ⟨i₁, j₁, i₂, j₂, ⟨h1, hs1, _⟩, ⟨h2, hs2, _⟩, _, rfl⟩ := hMatch
    rw [Finset.disjoint_left]
    intro u huT huC
    have huc : compOf H hH u = c := (Finset.mem_filter.mp huC).2
    have hCard2 (x y : M) (hxy : H x y ≠ 0) (hs : compSet H hH (compOf H hH x) = {x, y})
        (hux : u ∈ ({x, y} : Finset M)) : False := by
      have hxu : compOf H hH u = compOf H hH x := by
        rw [← hs] at hux; exact (Finset.mem_filter.mp hux).2
      have hEq : compSet H hH c = {x, y} := by rw [← huc, hxu, hs]
      have hne : x ≠ y := fun h => hxy (h ▸ hDiag x)
      rw [hEq, Finset.card_pair hne] at hc; omega
    rcases Finset.mem_union.mp huT with h | h
    · exact hCard2 i₁ j₁ h1 hs1 h
    · exact hCard2 i₂ j₂ h2 hs2 h
  obtain ⟨U, hUcard, hPM, hMove⟩ :=
    r3_g16_matching_commute_siteA_coord_proj ctx H hH hDiag hNe hKern hSlice hr c hc a ha hA
      T hTcard hDisj P_M hComm
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hMoveInv : aᴴ * Qproj U * aᴴᴴ = Qproj T := by
    rw [Matrix.conjTranspose_conjTranspose, ← hMove]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
  have hUclosed : ∀ i ∈ U, ∀ j ∉ U, H i j = 0 :=
    source_closed_of_g16_support_transport ctx H hH hDiag hNe hKern hSlice aᴴ ha' hA' U T hMoveInv
  exact ⟨U, hUcard, hUclosed, hPM, hMove⟩

include hH hDiag hNe hKern hSlice hr in
/-- **Exact 3-Step `W₃ = (localLiftA g)ᴴ * (localLiftB b) * (localLiftA g)` Projector Identity:**
For ANY active-local Bob gate `b` and ANY matching image `S_m = g(compSet d)` of a large component `d`,
the admitted 3-step conjugate `W₃ := (localLiftA g)ᴴ * (localLiftB b) * (localLiftA g) ∈ ctx.G`
satisfies `W₃ * Wproj (compSet d) * W₃ᴴ = localLiftA (gᴴ * Qproj (S_m.map π) * g)`.
In particular, whenever `gᴴ * Qproj (S_m.map π) * g = Qproj (compSet e)` for a large component `e`,
the transported matching `S_m.map π` lies unconditionally in `AliceOrbit`! -/
theorem r3_g16_w3_bob_matching_projector_identity
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) :
    ∃ π : M ≃ M,
      (∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) ∧
      (localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj (S_m.map π.toEmbedding)) ∧
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ ∈ ctx.G ∧
      W₃ * Wproj (compSet H hH d) * W₃ᴴ =
        localLiftA (gᴴ * Qproj (S_m.map π.toEmbedding) * g) ∧
      ((∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
          gᴴ * Qproj (S_m.map π.toEmbedding) * g = Qproj (compSet H hH e)) →
        AliceOrbit ctx H hH (S_m.map π.toEmbedding)) := by
  obtain ⟨π, hNorm, hMoveB⟩ := r3_g16_bob_active_support_transport ctx H hH hDiag hNe hKern
    hSlice hr g hg hG b hb hLocal
  have hSmAct : ∀ i ∈ S_m, Active H i :=
    r3_g16_alice_orbit_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG ⟨d, hd, g, hg, hMoveG⟩
  have hB_Sm : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj (S_m.map π.toEmbedding) :=
    hMoveB S_m hSmAct
  have hG_W : localLiftA g * Wproj (compSet H hH d) * (localLiftA g)ᴴ = Wproj S_m :=
    whole_siteA_transport g _ _ hMoveG
  let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
  have hW₃_mem : W₃ ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  have hW₃_proj : W₃ * Wproj (compSet H hH d) * W₃ᴴ =
      localLiftA (gᴴ * Qproj (S_m.map π.toEmbedding) * g) := by
    have hStep : W₃ * Wproj (compSet H hH d) * W₃ᴴ =
        (localLiftA g)ᴴ * Wproj (S_m.map π.toEmbedding) * localLiftA g := by
      calc
        W₃ * Wproj (compSet H hH d) * W₃ᴴ
            = (localLiftA g)ᴴ * (localLiftB b * (localLiftA g * Wproj (compSet H hH d) * (localLiftA g)ᴴ) *
                (localLiftB b)ᴴ) * localLiftA g := by
              simp only [W₃, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (localLiftA g)ᴴ * (localLiftB b * Wproj S_m * (localLiftB b)ᴴ) * localLiftA g := by rw [hG_W]
        _ = (localLiftA g)ᴴ * Wproj (S_m.map π.toEmbedding) * localLiftA g := by rw [hB_Sm]
    rw [hStep]
    have hWprojLift (T : Finset M) : Wproj T = localLiftA (Qproj T) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
    rw [hWprojLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
  refine ⟨π, hNorm, hB_Sm, hW₃_mem, hW₃_proj, ?_⟩
  rintro ⟨e, he, hEq⟩
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  refine ⟨e, he, g, hg, ?_⟩
  have h1 := congrArg (fun X : Gate => g * X * gᴴ) hEq
  dsimp only at h1
  rw [show g * (gᴴ * Qproj (S_m.map π.toEmbedding) * g) * gᴴ = Qproj (S_m.map π.toEmbedding) by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul, Matrix.mul_one]] at h1
  exact h1.symm

end W3BobMatchingAlignment

/-! ## Section 4: Unconditional `σ₁ = swap` Equatorial-B Active-Split `y ≠ 0` Exclusion -/

section SwapEquatorialSplitExclusion

/-- **Anti-Diagonal (`c = 0, ss = 1`) Contained-Frame Algebraic Lemma (`r = 0` Matter ONLY):**
When `Fi` is anti-diagonal (`c = 0, ss = 1`), the `r = 0` matter equations alone force EITHER
`(R * pauliY).trace = 0` (`y = 0`, codimension-1 orthogonal-`Y` slice) OR
`∃ ε ∈ {1, -1}, P * pauliY * Pᴴ = ε • pauliY` (`hAlign`)! -/
private theorem normalized_antidiag_Fi_forces_y_zero_or_align
    (Fi Fo P En Ew : QMat)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hEn : Enᴴ = En) (hEw : Ewᴴ = Ew)
    (r v f α β : ℂ) (hr : r * star r = 1) (hv : v * star v = 1) (hf : f * star f = 1)
    (hRank : ‖α‖ ≠ ‖β‖)
    (hN : En * Fiᴴ = star f • pauliCoordinates 0 0 1)
    (hW : Ew * Fiᴴ = star f • (((0 : ℝ) : ℂ) • pauliY - (Complex.I * ((1 : ℝ) : ℂ)) • (1 : QMat)))
    (s : ℝ) (hs' : s * s = 1 / 2)
    (hMatter : ∀ E ∈ ({En, Ew} : Finset QMat), ∀ a b,
      (frameBlock (packetConjugation (physicalFrame Fi Fo P
        (r • (pauliY * P)) (v • pauliY) s) α β E) a 0 b 0).trace = 0) :
    ((Pᴴ * pauliY * P) * pauliY).trace = 0 ∨
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ P * pauliY * Pᴴ = ε • pauliY := by
  let R := Pᴴ * pauliY * P
  let U := P * pauliY * Pᴴ
  have hR : Rᴴ = R ∧ R.trace = 0 ∧ Rᴴ * R = 1 := by
    refine ⟨by simp [R, Matrix.conjTranspose_mul, Matrix.mul_assoc, pauliY_adjoint], ?_, ?_⟩
    · rw [show R = Pᴴ * pauliY * P from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.2, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliY, Matrix.of_apply]
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliY_adjoint,
        Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hP.2, Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY, pauliY_unit, hP.1]
  obtain ⟨x, y, z0, hRnorm, hRshape⟩ := pauli_real_coordinates R hR.1 hR.2.1 hR.2.2
  by_cases hy0 : y = 0
  · left
    change (R * pauliY).trace = 0
    rw [hRshape, pauli_traceY, hy0, Complex.ofReal_zero, mul_zero]
  · right
    let A := α * star r * star f
    let B := β * star r * f
    let p := A + B
    let q := B - A
    have hUnitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ = 1 := by
      have h := congrArg norm ha
      simp only [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at h
      nlinarith [norm_nonneg a]
    have hDot : p.re * q.re + p.im * q.im ≠ 0 := by
      have hpq : p.re * q.re + p.im * q.im = ‖B‖ ^ 2 - ‖A‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm]
        simp [p, q, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
        ring
      rw [hpq, show ‖A‖ = ‖α‖ by simp [A, hUnitNorm r hr, hUnitNorm f hf],
        show ‖B‖ = ‖β‖ by simp [B, hUnitNorm r hr, hUnitNorm f hf], sub_ne_zero]
      intro hh; exact hRank (by nlinarith [norm_nonneg α, norm_nonneg β])
    have hJherm : (pauliCoordinates 0 0 1)ᴴ = pauliCoordinates 0 0 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.add_apply]
    have hL₁ : frameL (En * Fiᴴ) α β r = p • pauliCoordinates 0 0 1 := by
      rw [frameL, hN, Matrix.conjTranspose_smul, hJherm, smul_smul, smul_smul, star_star]
      dsimp only [p, A, B]; module
    have hL₂ : frameL' (En * Fiᴴ) α β r = q • pauliCoordinates 0 0 1 := by
      rw [frameL', hN, Matrix.conjTranspose_smul, hJherm, smul_smul, smul_smul, star_star]
      dsimp only [q, A, B]; module
    let Lw : QMat := (((0 : ℝ) : ℂ) * p) • pauliY + (Complex.I * ((1 : ℝ) : ℂ) * q) • (1 : QMat)
    let Lw' : QMat := (((0 : ℝ) : ℂ) * q) • pauliY + (Complex.I * ((1 : ℝ) : ℂ) * p) • (1 : QMat)
    have hL₃ : frameL (Ew * Fiᴴ) α β r = Lw := by
      rw [frameL, hW]
      simp only [Lw, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_sub, mul_one, zero_mul,
        zero_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
        star_star, show star Complex.I = -Complex.I by simp, smul_neg, neg_smul, neg_neg]
      dsimp only [q, A, B]; module
    have hL₄ : frameL' (Ew * Fiᴴ) α β r = Lw' := by
      rw [frameL', hW]
      simp only [Lw', Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_sub, mul_one, zero_mul,
        zero_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
        star_star, show star Complex.I = -Complex.I by simp, smul_neg, neg_smul, neg_neg]
      dsimp only [p, A, B]; module
    have hMatterEq (E : QMat) (hE : Eᴴ = E) (hMem : E ∈ ({En, Ew} : Finset QMat)) :
        let L := frameL (E * Fiᴴ) α β r
        let L' := frameL' (E * Fiᴴ) α β r
        (R * (L + Lᴴ)).trace = 0 ∧ (R * (L' + (L')ᴴ) * pauliY).trace = 0 := by
      let L := frameL (E * Fiᴴ) α β r
      let L' := frameL' (E * Fiᴴ) α β r
      obtain ⟨ha, _, hb⟩ := packetConjugation_coordinates Fi Fo P E hE r v α β hv s hs' 0
      have h₀ := hMatter E hMem 0 0
      have h₁ := hMatter E hMem 0 1
      rw [ha] at h₀; rw [hb] at h₁
      simp only [colorColumn, colorSign, zero_ne_one, false_and, if_false, if_true,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul] at h₀ h₁
      have hTrace (M0 : QMat) : (P * M0 * Pᴴ * pauliY).trace = (R * M0).trace := by
        have hh : (P * M0 * Pᴴ * pauliY).trace = (M0 * R).trace := by
          rw [Matrix.mul_assoc (P * M0), Matrix.mul_assoc P, Matrix.trace_mul_comm P]
          simp only [R, Matrix.mul_assoc]
        rw [hh, Matrix.trace_mul_comm]
      have hTrace' (M0 : QMat) : (pauliY * P * M0 * Pᴴ).trace = (R * M0).trace := by
        rw [Matrix.trace_mul_comm (pauliY * P * M0) Pᴴ]
        simp only [R, Matrix.mul_assoc]
      simp only [Matrix.trace_add, hTrace, hTrace'] at h₀ h₁
      have hvz : star v ≠ 0 := by intro hz; simp [hz] at hv
      have h₀' := (mul_eq_zero.mp h₀).resolve_left (by norm_num)
      have h₁' := (mul_eq_zero.mp h₁).resolve_left
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hvz) one_ne_zero) (by norm_num))
      refine ⟨by simpa only [Matrix.mul_add, Matrix.trace_add] using h₀', ?_⟩
      have hT1 : (P * L' * pauliY * Pᴴ * pauliY).trace = (R * L' * pauliY).trace := by
        simpa only [Matrix.mul_assoc] using hTrace (L' * pauliY)
      have hT2 : (pauliY * P * (L')ᴴ * pauliY * Pᴴ).trace = (R * (L')ᴴ * pauliY).trace := by
        simpa only [Matrix.mul_assoc] using hTrace' ((L')ᴴ * pauliY)
      have h₁'' : (P * L' * pauliY * Pᴴ * pauliY).trace + (pauliY * P * (L')ᴴ * pauliY * Pᴴ).trace = 0 := h₁'
      rw [hT1, hT2] at h₁''
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add] using h₁''
    obtain ⟨hmn, hmn'⟩ := hMatterEq En hEn (by simp)
    obtain ⟨hmw, hmw'⟩ := hMatterEq Ew hEw (by simp)
    change (R * (frameL (En * Fiᴴ) α β r + (frameL (En * Fiᴴ) α β r)ᴴ)).trace = 0 at hmn
    change (R * (frameL' (En * Fiᴴ) α β r + (frameL' (En * Fiᴴ) α β r)ᴴ) * pauliY).trace = 0 at hmn'
    change (R * (frameL (Ew * Fiᴴ) α β r + (frameL (Ew * Fiᴴ) α β r)ᴴ)).trace = 0 at hmw
    change (R * (frameL' (Ew * Fiᴴ) α β r + (frameL' (Ew * Fiᴴ) α β r)ᴴ) * pauliY).trace = 0 at hmw'
    rw [hL₁, hRshape] at hmn
    rw [hL₂, hRshape] at hmn'
    rw [hL₃, hRshape] at hmw
    rw [hL₄, hRshape] at hmw'
    obtain ⟨_, how, hdn, hon⟩ :=
      r3_g16_internal_odd_matter_coordinates 0 1 x y z0 p q hmw hmw' hmn hmn'
    have hpim : p.im = 0 := (mul_eq_zero.mp (by linarith : p.im * y = 0)).resolve_right hy0
    have hpreqre : p.re * q.re ≠ 0 := by simpa [hpim] using hDot
    have hpre : p.re ≠ 0 := left_ne_zero_of_mul hpreqre
    have hqre : q.re ≠ 0 := right_ne_zero_of_mul hpreqre
    have hz : z0 = 0 := (mul_eq_zero.mp (by linarith : z0 * p.re = 0)).resolve_right hpre
    have hx : x = 0 := (mul_eq_zero.mp (by linarith : x * q.re = 0)).resolve_right hqre
    have hy2 : y ^ 2 = 1 := by nlinarith [hRnorm, hx, hz]
    have hy_cases : y = 1 ∨ y = -1 := sq_eq_one_iff.mp hy2
    have hReq : R = (y : ℂ) • pauliY := by
      rw [hRshape, hx, hz]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.add_apply]
    have hUeq : P * pauliY * Pᴴ = (y : ℂ) • pauliY := by
      have h1 := congrArg (fun Z : QMat => P * Z * Pᴴ) hReq
      dsimp only [R] at h1
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hP.2, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul] at h1
      -- `pauliY = (y : ℂ) • (P * pauliY * Pᴴ)`; multiply by `(y : ℂ)` (`y^2 = 1`)!
      have h2 := congrArg ((y : ℂ) • ·) h1
      dsimp only at h2
      rw [smul_smul, show (y : ℂ) * (y : ℂ) = 1 by exact_mod_cast (by nlinarith [hy2] : y * y = 1),
        one_smul] at h2
      simpa only [Matrix.mul_assoc] using h2.symm
    rcases hy_cases with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simpa using hUeq⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hUeq⟩

/-- **Weighted Anti-Diagonal-`Fi` Contained-Frame Dichotomy (`r = 0` Matter ONLY):**
For ANY anti-diagonal unitary `Fi = Matrix.diagonal d_i * pauliX`, ANY `Fo`, and `G = physicalFrame Fi Fo P Q V s * w`,
the `r = 0` contained-frame matter readout (`hM`) forces EITHER
`((P * V * Pᴴ) * (Q * Pᴴ)).trace = 0` (`y = 0`) OR
`∃ c, c * star c = 1 ∧ P * V * Pᴴ = c • (Q * Pᴴ)` (`hAlign`)! -/
private theorem weighted_contained_antidiag_Fi_forces_orth_or_align
    (d_i : Qubit → ℂ) (hd_i : ∀ k, d_i k * star (d_i k) = 1)
    (Fo P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hDV : ∀ k, V k k = 0)
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0)
    (w : Qubit → Qubit → ℂ) (hw : ∀ t k, w t k * star (w t k) = 1)
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖)
    (G : CMatrix FrameIndex FrameIndex)
    (hG : ∀ x y, G x y = physicalFrame (Matrix.diagonal d_i * pauliX) Fo P Q V s x y * w y.2.1 y.2.2)
    (hM : ∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a, 0, k) (b, 0, k) = 0) :
    ((P * V * Pᴴ) * (Q * Pᴴ)).trace = 0 ∨
      ∃ c : ℂ, c * star c = 1 ∧ P * V * Pᴴ = c • (Q * Pᴴ) := by
  let Fi : QMat := Matrix.diagonal d_i * pauliX
  let wi (t k : Qubit) := star (w t k)
  have hwi (t k : Qubit) : wi t k * star (wi t k) = 1 := by
    dsimp only [wi]; rw [star_star, mul_comm, hw]
  let D := Matrix.diagonal (wi 0)
  let E := Matrix.diagonal (wi 1)
  let Fi₁ := D * Fi * Eᴴ
  let P₁ := P * Dᴴ
  let Q₁ := Q * Dᴴ
  let V₁ := D * V * Dᴴ
  have hD' : Dᴴ * D = 1 ∧ D * Dᴴ = 1 := unit_diagonal (wi 0) (hwi 0)
  have hDadj : (Dᴴ)ᴴ * Dᴴ = 1 ∧ Dᴴ * (Dᴴ)ᴴ = 1 := by simpa using And.intro hD'.2 hD'.1
  have hV₁ := multiplied_frame_unit (D * V) Dᴴ (multiplied_frame_unit D V hD' hV) hDadj
  have hP₁ := multiplied_frame_unit P Dᴴ hP hDadj
  have hV₁d : ∀ k, V₁ k k = 0 := diag_conjugate_diag_zero V (wi 0) hDV
  obtain ⟨di, v, hdi, hv, hVForm⟩ := anti_diagonal_unitary_gauge V₁ hV₁ hV₁d
  have hRunit := multiplied_frame_unit Q Pᴴ hQ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP.2 hP.1)
  obtain ⟨do_, r, hdo, hr, hRForm⟩ := anti_diagonal_unitary_gauge (Q * Pᴴ) hRunit hR0
  let Ai := Matrix.diagonal di
  let Ao := Matrix.diagonal do_
  let P' := Ao * P₁ * Aiᴴ
  let Fo' := Ao * Fo
  have hAi : Aiᴴ * Ai = 1 ∧ Ai * Aiᴴ = 1 := unit_diagonal di hdi
  have hAo : Aoᴴ * Ao = 1 ∧ Ao * Aoᴴ = 1 := unit_diagonal do_ hdo
  have hp' : P'ᴴ * P' = 1 ∧ P' * P'ᴴ = 1 :=
    multiplied_frame_unit (Ao * P₁) Aiᴴ (multiplied_frame_unit Ao P₁ hAo hP₁)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hAi.2 hAi.1)
  -- Express `Ai * Fi₁ * Aiᴴ` as `realColorRotation 0 1 * Matrix.diagonal z`!
  let M_fi : QMat := Ai * Fi₁ * Aiᴴ
  let z : Qubit → ℂ := fun k => if k = 0 then -(M_fi 1 0) else M_fi 0 1
  have hM10 : M_fi 1 0 = di 1 * wi 0 1 * d_i 1 * star (wi 1 0) * star (di 0) := by
    simp only [M_fi, Ai, Fi₁, D, Fi, E, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.star_apply]
    ring
  have hM01 : M_fi 0 1 = di 0 * wi 0 0 * d_i 0 * star (wi 1 1) * star (di 1) := by
    simp only [M_fi, Ai, Fi₁, D, Fi, E, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.star_apply]
    ring
  have hz (k : Qubit) : z k * star (z k) = 1 := by
    rcases qubit_cases k with rfl | rfl
    · simp only [z, if_true, hM10, star_neg, neg_mul_neg, star_mul, star_star]
      calc
        _ = (di 1 * star (di 1)) * (wi 0 1 * star (wi 0 1)) * (d_i 1 * star (d_i 1)) *
              (wi 1 0 * star (wi 1 0)) * (di 0 * star (di 0)) := by ring
        _ = 1 := by rw [hdi 1, hwi 0 1, hd_i 1, hwi 1 0, hdi 0]; ring
    · simp only [z, one_ne_zero, if_false, hM01, star_mul, star_star]
      calc
        _ = (di 0 * star (di 0)) * (wi 0 0 * star (wi 0 0)) * (d_i 0 * star (d_i 0)) *
              (wi 1 1 * star (wi 1 1)) * (di 1 * star (di 1)) := by ring
        _ = 1 := by rw [hdi 0, hwi 0 0, hd_i 0, hwi 1 1, hdi 1]; ring
  let Fi' : QMat := realColorRotation 0 1 * Matrix.diagonal z
  have hFiNew : Ai * Fi₁ * Aiᴴ = Fi' := by
    change M_fi = realColorRotation 0 1 * Matrix.diagonal z
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M_fi, Ai, Fi₁, D, Fi, E, realColorRotation, pauliX, pauliY, z,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  have hQNew : Ao * Q₁ * Aiᴴ = r • (pauliY * P') := by
    have hh : Ao * (Q * Pᴴ) * Aoᴴ = r • pauliY := hRForm
    rw [← Matrix.smul_mul, ← hh]
    simp only [P', P₁, Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
  have hG₁ (x y : FrameIndex) : G x y = physicalFrame Fi₁ Fo P₁ Q₁ V₁ s x y := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi Fo P Q V s hs (wi 0) (wi 1) (fun _ => 1)
      (fun _ => 1) (hwi 0) (fun _ => by simp) a t k d u j
    fin_cases u <;> simpa [Fi₁, P₁, Q₁, V₁, wi, D, E, Fi, hG] using h.symm
  let G' := physicalFrame Fi' Fo' P' (r • (pauliY * P')) (v • pauliY) s
  have hG' (x y : FrameIndex) :
      G' x y = (if x.2.1 = 0 then do_ x.2.2 else (1 : ℂ)) * G x y * star (di y.2.2) := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi₁ Fo P₁ Q₁ V₁ s hs di di do_ (fun _ => 1) hdi hdo a t k d u j
    have hFoEq : Ao * Fo * (Matrix.diagonal (fun _ : Qubit => (1 : ℂ)))ᴴ = Fo' := by simp [Fo']
    simp only [← show Ai = Matrix.diagonal di from rfl, ← show Ao = Matrix.diagonal do_ from rfl,
      hFiNew, hFoEq, hQNew, show Ai * V₁ * Aiᴴ = v • pauliY from hVForm, ← hG₁, ite_self] at h
    exact h
  have ho (t k : Qubit) :
      (if t = 0 then do_ k else (1 : ℂ)) * star (if t = 0 then do_ k else (1 : ℂ)) = 1 := by
    by_cases h : t = 0
    · rw [if_pos h, hdo]
    · simp [h]
  obtain ⟨f, En, Ew, hf, hEn, hEw, hEnD, hEwD, hN, hW⟩ := packet_contrasts 0 1 z hz
  let pull (F : QMat) := Aiᴴ * F * Ai
  have hPullD (F : QMat) (hF : ∀ k, F k k = 0) (k : Qubit) : pull F k k = 0 := by
    simp [pull, Ai, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, hF]
  have hMatter (F : QMat) (hF : ∀ k, F k k = 0) (a b : Qubit) :
      (frameBlock (packetConjugation G' α β F) a 0 b 0).trace = 0 := by
    have h0 : ∑ k : Qubit, packetConjugation G α β (pull F) (a, 0, k) (b, 0, k) = 0 := by
      simp only [packetConjugation_ordered]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum]
      by_cases hij : i = j
      · simp [hij, hPullD F hF]
      · simp [hM i j hij a b]
    have hEq := packetConjugation_rephase G G' α β di (fun t k => if t = 0 then do_ k else 1) ho hG' F
    simpa only [Matrix.trace, Matrix.diag_apply, frameBlock, hEq, pull] using h0
  have hVpull : Aiᴴ * pauliY * Ai = star v • V₁ := by
    have hVF : Ai * V₁ * Aiᴴ = v • pauliY := hVForm
    have h1 := congrArg (fun X : QMat => star v • (Aiᴴ * X * Ai)) hVF
    dsimp only at h1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aiᴴ Ai, hAi.1, Matrix.one_mul, Matrix.mul_one] at h1
    rw [show star v * v = 1 by rw [mul_comm]; exact hv, one_smul] at h1
    simpa only [Matrix.mul_assoc] using h1.symm
  have hRpull : Aoᴴ * pauliY * Ao = star r • (Q * Pᴴ) := by
    have hRF : Ao * (Q * Pᴴ) * Aoᴴ = r • pauliY := hRForm
    have h1 := congrArg (fun X : QMat => star r • (Aoᴴ * X * Ao)) hRF
    dsimp only at h1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul, Matrix.mul_one] at h1
    rw [show star r * r = 1 by rw [mul_comm]; exact hr, one_smul] at h1
    simpa only [Matrix.mul_assoc] using h1.symm
  rcases normalized_antidiag_Fi_forces_y_zero_or_align Fi' Fo' P' En Ew hp' hEn hEw r v f α β
      hr hv hf hRank hN hW s hs
      (fun F hF a b => by
        rcases (by simpa using hF : F = En ∨ F = Ew) with hEq | hEq <;> rw [hEq]
        · exact hMatter En hEnD a b
        · exact hMatter Ew hEwD a b) with hTr0 | ⟨ε, hε, hUeq⟩
  · left
    -- Pull `((P'ᴴ * pauliY * P') * pauliY).trace = 0` back to `((P * V * Pᴴ) * (Q * Pᴴ)).trace = 0`!
    have hPullBack : ((P'ᴴ * pauliY * P') * pauliY).trace =
        (star r * star v) * ((P * V * Pᴴ) * (Q * Pᴴ)).trace := by
      have h1 : (P'ᴴ * pauliY * P') * pauliY =
          Ai * (P₁ᴴ * (Aoᴴ * pauliY * Ao) * P₁ * (Aiᴴ * pauliY * Ai)) * Aiᴴ := by
        simp only [P', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          hAi.2, Matrix.mul_one]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAi.1, Matrix.one_mul, hRpull, hVpull]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h2 : (P₁ᴴ * (Q * Pᴴ) * P₁ * V₁).trace = ((P * V * Pᴴ) * (Q * Pᴴ)).trace := by
        have hM : P₁ᴴ * (Q * Pᴴ) * P₁ * V₁ = D * (Pᴴ * Q * V) * Dᴴ := by
          simp only [P₁, V₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, ← Matrix.mul_assoc Dᴴ D, hD'.1]
        rw [hM, Matrix.trace_mul_comm (D * (Pᴴ * Q * V)), ← Matrix.mul_assoc, hD'.1, Matrix.one_mul]
        have hRHS : ((P * V * Pᴴ) * (Q * Pᴴ)).trace = (Pᴴ * Q * V).trace := by
          have hStep : (Q * Pᴴ) * (P * V * Pᴴ) = (Q * V) * Pᴴ := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
          rw [Matrix.trace_mul_comm (P * V * Pᴴ), hStep, Matrix.trace_mul_comm (Q * V)]
          simp only [Matrix.mul_assoc]
        exact hRHS.symm
      rw [h2]; ring
    rw [hPullBack] at hTr0
    have hNe : star r * star v ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one hr))
        (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one hv))
    exact (mul_eq_zero.mp hTr0).resolve_left hNe
  · right
    let c₀ : ℂ := ε * v * star r
    have hc₀ : c₀ * star c₀ = 1 := by
      have hεu : ε * star ε = 1 := by rcases hε with rfl | rfl <;> simp
      rw [show c₀ = ε * v * star r from rfl, star_mul, star_mul, star_star]
      calc
        _ = (ε * star ε) * (v * star v) * (r * star r) := by ring
        _ = 1 := by rw [hεu, hv, hr]; ring
    refine ⟨c₀, hc₀, ?_⟩
    have h2 := congrArg (fun X : QMat => v • (Aoᴴ * X * Ao)) hUeq
    have hLHS : v • (Aoᴴ * (P' * pauliY * P'ᴴ) * Ao) = P * V * Pᴴ := by
      simp only [P', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul, Matrix.mul_one]
      have hMid : Aiᴴ * (pauliY * (Ai * P₁ᴴ)) = (Aiᴴ * pauliY * Ai) * P₁ᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hMid, hVpull]
      simp only [P₁, V₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Dᴴ D, hD'.1, Matrix.one_mul]
      rw [hv, one_smul]
    dsimp only at h2
    rw [hLHS] at h2
    rw [h2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hRpull, smul_smul]
    congr 1; dsimp only [c₀]; ring

/-- **Swapped-Chart `physicalFrame` Identity:**
Swapping the color-1 labels `(1, i) ↦ (1, 1 - i)` on the output chart of `physicalFrame Fi (Matrix.diagonal d_o) P Q V s`
replaces `Matrix.diagonal d_o` by `Matrix.diagonal d_o * pauliX` while keeping `Fi, P, Q, V, s` identically unchanged! -/
private theorem physicalFrame_swap_color1
    (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat) (s : ℝ) (x y : FrameIndex) :
    physicalFrame Fi (Matrix.diagonal d_o) P Q V s
      (x.1, x.2.1, if x.2.1 = 0 then x.2.2 else 1 - x.2.2) y =
    physicalFrame Fi (Matrix.diagonal d_o * pauliX) P Q V s x y := by
  have hPB (r i a j : Qubit) :
      phaseBasis (Matrix.diagonal d_o) s (r, if r = 0 then i else 1 - i) (a, j) =
        phaseBasis (Matrix.diagonal d_o * pauliX) s (r, i) (a, j) := by
    rcases qubit_cases r with rfl | rfl
    · simp [phaseBasis_entry]
    · fin_cases i <;> fin_cases j <;> fin_cases a <;>
        simp [phaseBasis_entry, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  rcases x with ⟨xa, xr, xi⟩
  simp only [physicalFrame, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro r1 _
  apply Finset.sum_congr rfl; intro i1 _
  congr 1
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro r2 _
  apply Finset.sum_congr rfl; intro i2 _
  simp only [Matrix.kroneckerMap_apply, hPB]

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern hSlice hr in
/-- **Unconditional Matching-Image Equatorial-B Active-Split Classification (`σ₁ = swap` + `y = 0`):**
Whenever a G16 Alice gate `g` maps a large component `compSet c` onto a matching `S_m = E₁ ∪ E₂`,
ANY admitted Equatorial-B active-split Bob gate `b` (`chart`) MUST:
1. be doubly-swapped (`σ₁ = swap`) on `S_m` (never edge-aligned: `∀ p, chart.output (p, 0) ∈ S_m →
   compOf (chart.output (p, 0)) ≠ compOf (chart.output (p, 1))`), AND
2. force EVERY matching-frame representation `physicalFrame Fi (Matrix.diagonal d_o) P Q V s` of
   `g : compSet c → S_m` to lie on the codimension-1 orthogonal-`Y` slice **`(P * Vᴴ * Qᴴ).trace = 0`**!

Equivalently, ALL `y ≠ 0` (`(P * Vᴴ * Qᴴ).trace ≠ 0`) doubly-swapped (`σ₁ = swap`) Equatorial-B
active-split configurations are unconditionally excluded (ZERO `hLarge`, ZERO `hNoThree`, ZERO `hAligned`)! -/
theorem r3_g16_matching_equatorialB_active_split_forces_swap_and_orth
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveCM : g * Qproj (compSet H hH c) * gᴴ = Qproj S_m)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    (hSatPair : ∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S')
    (Packet : Type) (chart : ActiveSplitPacketChart b S Packet) :
    (∀ p : Packet, chart.output (p, 0) ∈ S_m →
      compOf H hH (chart.output (p, 0)) ≠ compOf H hH (chart.output (p, 1))) ∧
    (∀ (e : Qubit × Qubit ≃ ↥(compSet H hH c)) (f : Qubit × Qubit ≃ ↥S_m)
       (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat) (s : ℝ),
       s * s = 1 / 2 →
       (∀ r k, compOf H hH (colorEmbedding f (0, k)) = compOf H hH (colorEmbedding f (1, k)) ∧
         compOf H hH (colorEmbedding f (0, 0)) ≠ compOf H hH (colorEmbedding f (0, 1)) ∧
         (∀ p : Packet, ∀ a : Qubit, chart.output (p, a) = (colorEmbedding e (r, k)) → a = r) ∧
         (∀ p : Packet, ∀ a : Qubit, chart.output (p, a) = (colorEmbedding f (r, k)) → a = r)) →
       (∀ a b, Fi a b ≠ 0) → (Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) →
       (∀ k, d_o k * star (d_o k) = 1) →
       (Pᴴ * P = 1 ∧ P * Pᴴ = 1) → (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) → (Vᴴ * V = 1 ∧ V * Vᴴ = 1) →
       (∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0) →
       (∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0) →
       g.submatrix (gateEmbedding f) (gateEmbedding e) =
         physicalFrame Fi (Matrix.diagonal d_o) P Q V s →
       (P * Vᴴ * Qᴴ).trace = 0) := by
  have hSat : ∀ i, Active H i → i ∈ S := fun i ⟨j, hij⟩ => (hSatPair i j hij).1
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hbL := localLiftA_unitary_left b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).1
  have hbR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  letI : Finite Packet := Finite.of_injective (fun t => (chart.input (t, 0)).val)
    (fun p q h => congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
  letI : Fintype Packet := Fintype.ofFinite Packet
  have hCov : ∀ x, Active H x → x ∈ Set.range chart.output :=
    r3_g16_active_split_chart_covers ctx H hH hDiag hNe hKern hSlice hrB g hg hG b hb S hSplit hSat chart
  obtain ⟨hOutProper, hInProper, hMargB01⟩ :=
    r3_g16_active_split_chart_proper_and_marginal ctx H hH hDiag hNe hKern hSlice hr
      c hc g hg hG b hb S S' hSplit hSplit' hSat chart
  let color : M → Qubit := fun x =>
    if hx : x ∈ Set.range chart.output then hx.choose.2 else 0
  have hOutColor (p : Packet) (r : Qubit) : color (chart.output (p, r)) = r := by
    have hm : chart.output (p, r) ∈ Set.range chart.output := ⟨(p, r), rfl⟩
    simp only [color, dif_pos hm]
    exact congrArg Prod.snd (chart.output.injective hm.choose_spec)
  have hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j := by
    intro i j hij
    obtain ⟨⟨p, r⟩, hp⟩ := hCov i ⟨j, hij⟩
    obtain ⟨⟨q, s⟩, hq⟩ := hCov j ⟨i, herm_entry_ne_zero H hH i j hij⟩
    rw [← hp, ← hq, hOutColor, hOutColor]
    intro hrs; subst s
    exact hij (by rw [← hp, ← hq]; exact hOutProper p q r)
  have hCompAct (x : M) (hx : x ∈ compSet H hH c) : Active H x :=
    r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG w (Or.inl ⟨c, hc, rfl⟩) x hx
  have hSmAct (x : M) (hx : x ∈ S_m) : Active H x :=
    r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG w (Or.inr hMatch) x hx
  have hNoCrossSm : ∀ p : Packet, chart.output (p, 0) ∈ S_m → chart.output (p, 1) ∈ S_m :=
    r3_g16_matching_no_crossing_output_packet ctx H hH hDiag hNe hKern hSlice hr hSliceB
      c hc g hg hG S_m w hMatch hMoveCM b hb S S' hSplit hSplit' hSatPair Packet chart
  -- Part 1: Dichotomy `σ₁ = id` vs `σ₁ = swap` on `S_m`, and `σ₁ = id → False` by Module #160!
  have hSwapped : ∀ p : Packet, chart.output (p, 0) ∈ S_m →
      compOf H hH (chart.output (p, 0)) ≠ compOf H hH (chart.output (p, 1)) := by
    intro p0 hp0 hSame0
    apply r3_g16_matching_equatorialB_no_aligned_active_split ctx H hH hDiag hNe hKern hSlice hr hSliceB
      c hc g hg hG S_m w hMatch hMoveCM b hb S S' hSplit hSplit' hSatPair Packet chart
    -- If one packet `p0` on `S_m` is edge-aligned, then the other packet `p` on `S_m` MUST also be!
    intro p hp
    by_cases hpp : p = p0
    · subst p; exact hSame0
    · obtain ⟨u1, v1, u2, v2, ⟨h1, hs1, _⟩, ⟨h2, hs2, _⟩, hne12, hSmEq⟩ := hMatch
      have hCompOf (x : M) (hx : x ∈ S_m) :
          compOf H hH x = compOf H hH u1 ∨ compOf H hH x = compOf H hH u2 := by
        rw [hSmEq] at hx
        rcases Finset.mem_union.mp hx with h | h
        · rw [← hs1] at h; exact Or.inl (Finset.mem_filter.mp h).2
        · rw [← hs2] at h; exact Or.inr (Finset.mem_filter.mp h).2
      -- Each 2-vertex edge `{u, v}` has one color-0 vertex and one color-1 vertex (`hProper`)!
      have hSameColorDiff (x y : M) (hx : x ∈ S_m) (hy : y ∈ S_m) (hxy : x ≠ y)
          (hcol : color x = color y) : compOf H hH x ≠ compOf H hH y := by
        intro hcEq
        have hIn (u v : M) (huv : H u v ≠ 0) (hs : compSet H hH (compOf H hH u) = {u, v})
            (hxu : compOf H hH x = compOf H hH u) : False := by
          have hxM : x ∈ ({u, v} : Finset M) := by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
          have hyM : y ∈ ({u, v} : Finset M) := by
            rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcEq.symm.trans hxu⟩
          rcases Finset.mem_insert.mp hxM with rfl | hx' <;>
            rcases Finset.mem_insert.mp hyM with rfl | hy'
          · exact hxy rfl
          · rw [Finset.mem_singleton.mp hy'] at hcol; exact hProper x v huv hcol
          · rw [Finset.mem_singleton.mp hx'] at hcol; exact hProper y v huv hcol.symm
          · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy; exact hxy rfl
        rcases hCompOf x hx with hx1 | hx2
        · exact hIn u1 v1 h1 hs1 hx1
        · exact hIn u2 v2 h2 hs2 hx2
      have h0Ne : compOf H hH (chart.output (p, 0)) ≠ compOf H hH (chart.output (p0, 0)) :=
        hSameColorDiff _ _ hp hp0 (fun h => hpp (congrArg Prod.fst (chart.output.injective h)))
          (by rw [hOutColor, hOutColor])
      have h1Ne : compOf H hH (chart.output (p, 1)) ≠ compOf H hH (chart.output (p0, 1)) :=
        hSameColorDiff _ _ (hNoCrossSm p hp) (hNoCrossSm p0 hp0)
          (fun h => hpp (congrArg Prod.fst (chart.output.injective h)))
          (by rw [hOutColor, hOutColor])
      rcases hCompOf _ hp with ha | ha <;> rcases hCompOf _ (hNoCrossSm p hp) with hb' | hb' <;>
        rcases hCompOf _ hp0 with hc0 | hc0
      · exact ha.trans hb'.symm
      · exact ha.trans hb'.symm
      · exfalso; exact h0Ne (ha.trans hc0.symm)
      · exfalso; exact h1Ne (hb'.trans (hSame0.symm.trans hc0).symm)
      · exfalso; exact h1Ne (hb'.trans (hSame0.symm.trans hc0).symm)
      · exfalso; exact h0Ne (ha.trans hc0.symm)
      · exact ha.trans hb'.symm
      · exact ha.trans hb'.symm
  refine ⟨hSwapped, ?_⟩
  -- Part 2: Prove `(P * Vᴴ * Qᴴ).trace = 0` for any matching-frame chart `(e, f, Fi, d_o, P, Q, V, s)`!
  intro e f Fi d_o P Q V s hs hChartSpec hFiNe hFi hd_o hP hQ hV hRow hCol hForm
  by_contra hTrNe
  have heCol (r k : Qubit) : color (colorEmbedding e (r, k)) = r := by
    obtain ⟨⟨p, a⟩, hp⟩ := hCov (colorEmbedding e (r, k)) (hCompAct _ (colorEmbedding_mem e (r, k)))
    have ha : a = r := (hChartSpec r k).2.2.1 p a hp
    subst ha; rw [← hp, hOutColor]
  have hfCol (r k : Qubit) : color (colorEmbedding f (r, k)) = r := by
    obtain ⟨⟨p, a⟩, hp⟩ := hCov (colorEmbedding f (r, k)) (hSmAct _ (colorEmbedding_mem f (r, k)))
    have ha : a = r := (hChartSpec r k).2.2.2 p a hp
    subst ha; rw [← hp, hOutColor]
  have hfEdge (k : Qubit) :
      compOf H hH (colorEmbedding f (0, k)) = compOf H hH (colorEmbedding f (1, k)) :=
    (hChartSpec 0 k).1
  have hfDiff : compOf H hH (colorEmbedding f (0, 0)) ≠ compOf H hH (colorEmbedding f (0, 1)) :=
    (hChartSpec 0 0).2.1
  have hMargA := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).2.1
  let α := ctx.ω.matrix (0, 0) (1, 1)
  let β := ctx.ω.matrix (0, 1) (1, 0)
  have hRank : ‖α‖ ≠ ‖β‖ := by
    have hn := equatorial_bob_offdiag_jacobian_ne_zero ctx.ω.matrix hSlice hSliceB hMargA
    have hHerm := ctx.ω.positive.isHermitian
    have hA : ctx.ω.matrix (1, 1) (0, 0) = star α :=
      (congrFun (congrFun hHerm.eq (1, 1)) (0, 0)).symm
    have hB : ctx.ω.matrix (1, 0) (0, 1) = star β :=
      (congrFun (congrFun hHerm.eq (1, 0)) (0, 1)).symm
    have hDet : (bobOffdiagJacobian ctx.ω.matrix).det = star α * α - star β * β := by
      rw [Matrix.det_fin_two]
      change ctx.ω.matrix (1, 1) (0, 0) * α - ctx.ω.matrix (1, 0) (0, 1) * β = _
      rw [hA, hB]
    intro h; apply hn
    rw [hDet, mul_comm (star α) α, mul_comm (star β) β]
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, h, sub_self]
  have hSource := odd_eq_xSource ctx.ω.matrix ctx.ω.positive.isHermitian
    (active_split_odd_support_of_marginal ctx hSlice hMargB01)
  have hDiagG := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG g hg
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hDiagG' := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG gᴴ hg'
  have hRawPostB (a_gate : Gate) (ρ : PMat) (k : M) (p q : Packet) :
      (compressedEffect ρ (localLiftA a_gate * localLiftB b) k *
        Matrix.single (chart.input (p, 0)).val (chart.input (q, 0)).val 1).trace =
      ∑ x : Qubit, ∑ v : Path, ∑ u : Path,
        (a_gate (x, k) (u.1, chart.output (p, u.2)) * chart.weight p 0 u.2) * ρ u v *
          star (a_gate (x, k) (v.1, chart.output (q, v.2)) * chart.weight q 0 v.2) := by
    rw [compressedEffect_trace_eq_diag_sum]
    simp only [conjugated_matrix_unit_entry, Fintype.sum_prod_type, Fin.sum_univ_two,
      active_siteA_siteB_chart_entry]
    norm_num
  have hPostB_odd (a_gate : Gate) (ha_gate : localLiftA a_gate ∈ ctx.G) (p q : Packet) (hpq : p ≠ q) (k : M) :
      (compressedEffect (xSource α β) (localLiftA a_gate * localLiftB b) k *
        Matrix.single (chart.input (p, 0)).val (chart.input (q, 0)).val 1).trace = 0 := by
    have h := active_split_postB_odd_population ctx H hH hDiag hNe hKern b a_gate hb ha_gate S hSplit hSat
      chart hInProper p q hpq k
    dsimp only at h
    rwa [hSource] at h
  -- Contained `r = 0` matter readout helper (identical to Module #160):
  have hContainedMatter (a_gate : Gate) (ha_gate : localLiftA a_gate ∈ ctx.G)
      (U_in U_out : Finset M) (hUoutAct : ∀ x ∈ U_out, Active H x)
      (e_in : Qubit × Qubit ≃ ↥U_in) (f_out : Qubit × Qubit ≃ ↥U_out)
      (packet : Qubit ↪ Packet)
      (he_pkt : ∀ r i, (e_in (r, i)).val = chart.output (packet i, r))
      (hf_col : ∀ r k, color (colorEmbedding f_out (r, k)) = r)
      (hCol_a : ∀ i j, i ∉ Set.range (gateEmbedding f_out) → a_gate i (gateEmbedding e_in j) = 0)
      (Gmat : CMatrix FrameIndex FrameIndex)
      (hGmat : ∀ x y, Gmat x y = a_gate (gateEmbedding f_out x) (gateEmbedding e_in y) *
        chart.weight (packet y.2.2) 0 y.2.1) :
      ∀ i j, i ≠ j → ∀ a' b', ∑ k : Qubit, orderedContrast Gmat α β i j (a', 0, k) (b', 0, k) = 0 := by
    let W : WMat := (localLiftB b)ᴴ * localLiftA a_gate * localLiftB b
    have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hb) _ ha_gate) _ hb
    have hW_entry_S (t p : Packet) (e_out e_in_q r_out r_in x y : Qubit) :
        W ((x, r_out), (chart.input (t, e_out)).val) ((y, r_in), (chart.input (p, e_in_q)).val) =
          if e_out = e_in_q then
            star (chart.weight t e_out r_out) *
              a_gate (x, chart.output (t, r_out)) (y, chart.output (p, r_in)) *
              chart.weight p e_in_q r_in
          else 0 := by
      have hLeft (z : Whole M) :
          (localLiftB b)ᴴ ((x, r_out), (chart.input (t, e_out)).val) z =
            if z = ((x, e_out), chart.output (t, r_out)) then star (chart.weight t e_out r_out) else 0 := by
        rcases z with ⟨⟨u, v⟩, m⟩
        rw [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column]
        by_cases h1 : u = x
        · subst u
          by_cases h2 : v = e_out ∧ m = chart.output (t, r_out)
          · rcases h2 with ⟨rfl, rfl⟩; simp
          · simp [h2]
        · simp [h1]
      rw [show W = (localLiftB b)ᴴ * (localLiftA a_gate * localLiftB b) by simp only [W, Matrix.mul_assoc],
        Matrix.mul_apply, Finset.sum_eq_single ((x, e_out), chart.output (t, r_out))]
      · rw [hLeft, if_pos rfl, active_siteA_siteB_chart_entry b a_gate S chart p _ e_out e_in_q r_in x y]
        split <;> ring
      · intro z _ hz; rw [hLeft z, if_neg hz, zero_mul]
      · simp
    have hW_zero_outside_S (i_pkt : Qubit) (e_in_q : Qubit) (k : M) (hk : k ∉ S) (x y : Path) :
        W (x, k) (y, (chart.input (packet i_pkt, e_in_q)).val) = 0 := by
      obtain ⟨xk, Vk, _, hVkR, hColk⟩ := hSplit.1 k hk
      have hxk_not_out : xk ∉ U_out := by
        intro hmem
        obtain ⟨⟨t, rt⟩, ht⟩ := hCov xk (hUoutAct xk hmem)
        have hUnitVk : ∃ r : Qubit, Vk 0 r ≠ 0 := by
          by_contra! h0
          have h1 := congrFun (congrFun hVkR 0) 0
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h0] at h1
        obtain ⟨r0, hr0⟩ := hUnitVk
        have hB_nz : b (0, xk) (r0, k) ≠ 0 := by rw [hColk, if_pos rfl]; exact hr0
        have hAdj := (adjointActiveSplitPacketChart b S hbR chart).column t rt 0 r0 k
        dsimp only [adjointActiveSplitPacketChart] at hAdj
        have hVal : (Equiv.ofInjective chart.output chart.output.injective (t, rt)).val = xk := ht
        rw [hVal, Matrix.conjTranspose_apply] at hAdj
        have hne : k ≠ (chart.input (t, 0)).val := fun h => hk (h ▸ (chart.input (t, 0)).property)
        rw [if_neg (fun h => hne h.2)] at hAdj
        exact hB_nz (star_eq_zero.mp hAdj)
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      rw [show W = (localLiftB b)ᴴ * (localLiftA a_gate * localLiftB b) by simp only [W, Matrix.mul_assoc],
        Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; rintro ⟨u1, u2⟩ _
      apply Finset.sum_eq_zero; intro m _
      by_cases hm : m = xk
      · subst m
        rw [active_siteA_siteB_chart_entry b a_gate S chart (packet i_pkt) xk u2 e_in_q y2 u1 y1]
        have hg0 : a_gate (u1, xk) (y1, chart.output (packet i_pkt, y2)) = 0 := by
          have hOut : chart.output (packet i_pkt, y2) = colorEmbedding e_in (y2, i_pkt) := (he_pkt y2 i_pkt).symm
          rw [hOut]
          exact hCol_a (u1, xk) (y1, y2, i_pkt) (fun h => hxk_not_out ((mem_gateEmbedding f_out _).mp h))
        simp [hg0]
      · simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hColk, hm]
    have hDiagMatter (i j : Qubit) (hij : i ≠ j) (e_q : Qubit) :
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ
          Matrix.single (chart.input (packet i, e_q)).val (chart.input (packet j, e_q)).val 1) * Wᴴ) = 0 := by
      let u := (chart.input (packet i, e_q)).val
      let w0 := (chart.input (packet j, e_q)).val
      have huw : u ≠ w0 := fun h => hij (packet.injective (congrArg Prod.fst (chart.input.injective (Subtype.ext h))))
      by_cases huAct : Active H u
      · obtain ⟨y, huy⟩ := huAct
        have hne_uy : u ≠ y := fun h => huy (h ▸ hDiag u)
        have hyS : y ∈ S := hSat y ⟨u, herm_entry_ne_zero H hH u y huy⟩
        obtain ⟨⟨py, ey⟩, hpy⟩ := chart.input.surjective ⟨y, hyS⟩
        have hpy' : (chart.input (py, ey)).val = y := congrArg Subtype.val hpy
        have he_ne_ey : e_q ≠ ey := fun h => by
          subst ey; exact huy (by rw [← hpy']; exact hInProper (packet i) py e_q)
        ext r s0
        let O : PMat := Matrix.single s0 r 1
        let Vmat := weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W)
        have hVuy : Vmat u y = 0 := by
          unfold Vmat weightedBusEffect
          apply Finset.sum_eq_zero; intro p1 _
          apply Finset.sum_eq_zero; intro p2 _
          suffices h0 : (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) (p2, u) (p1, y) = 0 by rw [h0, mul_zero]
          rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro z1 _
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : k ∈ S
          · obtain ⟨⟨tk, ek⟩, htk⟩ := chart.input.surjective ⟨k, hk⟩
            have htk' : (chart.input (tk, ek)).val = k := congrArg Subtype.val htk
            by_cases h1 : ek = e_q
            · have h2 : ek ≠ ey := fun hh => he_ne_ey (h1.symm.trans hh)
              have hRight : ((O ⊗ₖ (1 : CMatrix M M)) * W) (z1, k) (p1, y) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                apply Finset.sum_eq_zero; intro z2 _
                rw [Finset.sum_eq_single k]
                · rcases z2 with ⟨z2a, z2b⟩; rcases p1 with ⟨p1a, p1b⟩
                  rw [← htk', ← hpy', hW_entry_S tk py ek ey z2b p1b z2a p1a, if_neg h2, mul_zero]
                · intro m _ hm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
                · simp
              rw [hRight, mul_zero]
            · rcases z1 with ⟨z1a, z1b⟩; rcases p2 with ⟨p2a, p2b⟩
              rw [Matrix.conjTranspose_apply, ← htk',
                hW_entry_S tk (packet i) ek e_q z1b p2b z1a p2a, if_neg h1, star_zero, zero_mul]
          · rw [Matrix.conjTranspose_apply, hW_zero_outside_S i e_q k hk z1 p2, star_zero, zero_mul]
        have hOff := offdiag_of_phase_line H Vmat
          (r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hWmem O) u y hne_uy huy hVuy w0 u huw.symm
        have he := trace_weighted_word_observable ctx.ω.matrix W O (Matrix.single u w0 1)
        change (Vmat * Matrix.single u w0 1).trace = _ at he
        change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u w0 1) * Wᴴ) r s0 = 0
        simpa only [O, Matrix.trace_mul_single, hOff, smul_zero, Matrix.trace_single_mul, one_smul]
          using he.symm
      · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single u w0 (1 : ℂ)) := by
          rw [hKern]
          refine ⟨fun k => ?_, ?_⟩
          · by_cases hk : k = u
            · subst k; rw [Matrix.single_apply, if_neg (fun h => huw h.2.symm)]
            · rw [Matrix.single_apply, if_neg (fun h => hk h.1.symm)]
          · rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
            by_contra hnz; exact huAct ⟨w0, herm_entry_ne_zero H hH w0 u hnz⟩
        exact (ctx.hAnn W hWmem _ hKer).1
    choose χ hχUnit hχW using r3_g16_active_split_chart_signed_weights b S hSplit chart
    have hχNe (t : Packet) : χ t ≠ 0 := fun h => by simpa [h] using hχUnit t
    have hPstar (x : Path) : star (bobParity x) = bobParity x := by by_cases h : x.2 = 0 <;> simp [bobParity, h]
    have hPne (x : Path) : bobParity x ≠ 0 := by by_cases h : x.2 = 0 <;> simp [bobParity, h]
    have hSandwichFlip (t p : Packet) (x y : Path) :
        W (x, (chart.input (t, 1)).val) (y, (chart.input (p, 1)).val) =
          star (χ t) * χ p * bobParity x * bobParity y *
            W (x, (chart.input (t, 0)).val) (y, (chart.input (p, 0)).val) := by
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      rw [hW_entry_S t p 1 1 x2 y2 x1 y1, hW_entry_S t p 0 0 x2 y2 x1 y1, if_pos rfl, if_pos rfl,
        hχW t x2, hχW p y2]
      simp only [bobParity, star_mul]
      have hs0 (u : Qubit) : star (if u = 0 then (1 : ℂ) else -1) = if u = 0 then 1 else -1 := by
        fin_cases u <;> simp
      rw [hs0]; ring
    have hRawMatter (ρ : PMat) (i j : Qubit) (e_q : Qubit) (x y : Path) :
        partialTraceRight (W * (ρ ⊗ₖ
          Matrix.single (chart.input (packet i, e_q)).val (chart.input (packet j, e_q)).val (1 : ℂ)) * Wᴴ) x y =
        ∑ t : Packet,
          (W * (ρ ⊗ₖ Matrix.single (chart.input (packet i, e_q)).val (chart.input (packet j, e_q)).val (1 : ℂ)) * Wᴴ)
            (x, (chart.input (t, e_q)).val) (y, (chart.input (t, e_q)).val) := by
      let Pmat : CMatrix M M := Matrix.single (chart.input (packet i, e_q)).val (chart.input (packet j, e_q)).val 1
      change (∑ k : M, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, k) (y, k)) =
        ∑ t : Packet, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, (chart.input (t, e_q)).val) (y, (chart.input (t, e_q)).val)
      have hSplitSum :
          ∑ k : M, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, k) (y, k) =
          ∑ k : ↥S, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, k.val) (y, k.val) := by
        symm
        apply sum_embedding ⟨Subtype.val, Subtype.val_injective⟩
          (fun k : M => (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, k) (y, k))
        intro k hk
        have hkS : k ∉ S := fun h => hk ⟨⟨k, h⟩, rfl⟩
        rw [conjugated_matrix_unit_entry]
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro u _
        rw [hW_zero_outside_S i e_q k hkS x u, zero_mul, zero_mul]
      rw [hSplitSum, ← Equiv.sum_comp chart.input, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_eq_single e_q]
      · intro f0 _ hfe
        rw [conjugated_matrix_unit_entry]
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro u _
        rcases x with ⟨x1, x2⟩; rcases u with ⟨u1, u2⟩
        rw [hW_entry_S t (packet i) f0 e_q x2 u2 x1 u1, if_neg hfe, zero_mul, zero_mul]
      · simp
    have hOddMatter (i j : Qubit) (hij : i ≠ j) :
        partialTraceRight (W * (xSource α β ⊗ₖ
          Matrix.single (chart.input (packet i, 0)).val (chart.input (packet j, 0)).val (1 : ℂ)) * Wᴴ) = 0 := by
      let P0 : CMatrix M M := Matrix.single (chart.input (packet i, 0)).val (chart.input (packet j, 0)).val 1
      let P1 : CMatrix M M := Matrix.single (chart.input (packet i, 1)).val (chart.input (packet j, 1)).val 1
      let ρZ : PMat := fun u v => bobParity u * ctx.ω.matrix u v * bobParity v
      let ρodd : PMat := fun u v => (ctx.ω.matrix u v - ρZ u v) / 2
      rw [← hSource]; ext x y
      rw [hRawMatter ρodd i j 0 x y]
      have hM0 : ∑ t : Packet,
          (W * (ctx.ω.matrix ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) = 0 := by
        rw [← hRawMatter ctx.ω.matrix i j 0 x y, hDiagMatter i j hij 0]; rfl
      have hM1 : ∑ t : Packet,
          (W * (ρZ ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) = 0 := by
        have h1 := congrFun (congrFun (hDiagMatter i j hij 1) x) y
        rw [hRawMatter ctx.ω.matrix i j 1 x y] at h1
        let phase := χ (packet i) * star (χ (packet j))
        have hPhase : phase ≠ 0 := mul_ne_zero (hχNe _) (star_ne_zero.mpr (hχNe _))
        have hTerm (t : Packet) :
            (W * (ctx.ω.matrix ⊗ₖ P1) * Wᴴ) (x, (chart.input (t, 1)).val) (y, (chart.input (t, 1)).val) =
            (phase * bobParity x * bobParity y) *
              (W * (ρZ ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) := by
          simp only [P0, P1, conjugated_matrix_unit_entry, hSandwichFlip, star_mul, hPstar, star_star, ρZ, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro u _
          have hχt := hχUnit t
          calc
            _ = (χ t * star (χ t)) * ((phase * bobParity x * bobParity y) *
                (W (x, (chart.input (t, 0)).val) (u, (chart.input (packet i, 0)).val) *
                  (bobParity u * ctx.ω.matrix u v * bobParity v) *
                  star (W (y, (chart.input (t, 0)).val) (v, (chart.input (packet j, 0)).val)))) := by
                dsimp only [phase]; ring
            _ = _ := by rw [hχt, one_mul]
        rw [Finset.sum_congr rfl (fun t _ => hTerm t), ← Finset.mul_sum] at h1
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hPhase (hPne x)) (hPne y))
      have hLin (t : Packet) :
          (W * (ρodd ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) =
          ((W * (ctx.ω.matrix ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) -
            (W * (ρZ ⊗ₖ P0) * Wᴴ) (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val)) * (1 / 2) := by
        simp only [P0, conjugated_matrix_unit_entry, ρodd]
        have he0 (A0 D0 O0 Z0 : ℂ) : A0 * ((O0 - Z0) / 2) * D0 = (A0 * O0 * D0 - A0 * Z0 * D0) * (1 / 2) := by ring
        simp only [he0, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl (fun t _ => hLin t), ← Finset.sum_mul, Finset.sum_sub_distrib,
        hM0, hM1, sub_self, zero_mul]; rfl
    have hw (p : Packet) (r : Qubit) : chart.weight p 0 r * star (chart.weight p 0 r) = 1 :=
      active_chart_weight_unit b hbL S chart p 0 r
    have hEntryG (x : FrameIndex) (u : Path) (i : Qubit) :
        Gmat x (u.1, u.2, i) =
          a_gate (gateEmbedding f_out x) (u.1, chart.output (packet i, u.2)) * chart.weight (packet i) 0 u.2 := by
      rw [hGmat x (u.1, u.2, i)]
      have hh : gateEmbedding e_in (u.1, u.2, i) = (u.1, chart.output (packet i, u.2)) :=
        Prod.ext rfl (he_pkt u.2 i)
      rw [hh]
    intro i j hij a' b'
    let outPkt (k : Qubit) : Packet := (hCov (colorEmbedding f_out (0, k))
      (hUoutAct _ (colorEmbedding_mem f_out (0, k)))).choose.1
    have hout (k : Qubit) : chart.output (outPkt k, 0) = colorEmbedding f_out (0, k) := by
      let ch := (hCov (colorEmbedding f_out (0, k)) (hUoutAct _ (colorEmbedding_mem f_out (0, k)))).choose
      have hCh : chart.output ch = colorEmbedding f_out (0, k) :=
        (hCov (colorEmbedding f_out (0, k)) (hUoutAct _ (colorEmbedding_mem f_out (0, k)))).choose_spec
      have h0 : ch.2 = 0 := by rw [← hOutColor ch.1 ch.2, Prod.mk.eta, hCh, hf_col 0 k]
      have hEq : (outPkt k, (0 : Qubit)) = ch := Prod.ext rfl h0.symm
      rw [hEq, hCh]
    have hinj : Function.Injective outPkt := fun k l h =>
      congrArg Prod.snd ((colorEmbedding f_out).injective
        ((hout k).symm.trans ((congrArg (fun p => chart.output (p, 0)) h).trans (hout l))))
    let em : Qubit ↪ Packet := ⟨outPkt, hinj⟩
    let leg (t : Packet) (u : Path) (p x : Qubit) :=
      a_gate (x, chart.output (t, 0)) (u.1, chart.output (packet p, u.2)) * chart.weight (packet p) 0 u.2
    let Fsum (t : Packet) := ∑ v : Path, ∑ u : Path, leg t u i a' * xSource α β u v * star (leg t v j b')
    have hSupp (t : Packet) (hn : t ∉ Set.range em) : Fsum t = 0 := by
      have hat : chart.output (t, 0) ∉ U_out := by
        intro ht
        obtain ⟨⟨r, k⟩, hh⟩ := f_out.surjective ⟨chart.output (t, 0), ht⟩
        have hval : colorEmbedding f_out (r, k) = chart.output (t, 0) := congrArg Subtype.val hh
        have hr0 : r = 0 := (hf_col r k).symm.trans (by rw [hval, hOutColor])
        subst r
        exact hn ⟨k, congrArg Prod.fst (chart.output.injective ((hout k).trans hval))⟩
      have hz (u : Path) : leg t u i a' = 0 := by
        dsimp only [leg]
        have hOut : chart.output (packet i, u.2) = colorEmbedding e_in (u.2, i) := (he_pkt u.2 i).symm
        rw [hOut, show (u.1, colorEmbedding e_in (u.2, i)) = gateEmbedding e_in (u.1, u.2, i) from rfl,
          hCol_a _ _ (fun h => hat ((mem_gateEmbedding f_out _).mp h)), zero_mul]
      simp [Fsum, hz]
    have hEq (k : Qubit) : orderedContrast Gmat α β i j (a', 0, k) (b', 0, k) = Fsum (em k) := by
      simp only [orderedContrast, hEntryG, Fsum, leg]
      have hEm (u : Path) (idx x : Qubit) :
          a_gate (gateEmbedding f_out (x, 0, k)) (u.1, chart.output (packet idx, u.2)) =
            a_gate (x, chart.output (em k, 0)) (u.1, chart.output (packet idx, u.2)) :=
        congrArg (fun m => a_gate (x, m) _) (hout k).symm
      simp only [hEm]
    simp only [hEq, sum_embedding em Fsum hSupp]
    have hm := congrFun (congrFun (hOddMatter i j hij) (a', 0)) (b', 0)
    rw [hRawMatter (xSource α β) i j 0 (a', 0) (b', 0)] at hm
    simp only [Matrix.zero_apply] at hm
    simp_rw [conjugated_matrix_unit_entry] at hm
    have hEq' (t : Packet) (v u : Path) :
        W ((a', 0), (chart.input (t, 0)).val) (u, (chart.input (packet i, 0)).val) * xSource α β u v *
          star (W ((b', 0), (chart.input (t, 0)).val) (v, (chart.input (packet j, 0)).val)) =
        leg t u i a' * xSource α β u v * star (leg t v j b') := by
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      rw [hW_entry_S t (packet i) 0 0 0 u2 a' u1, hW_entry_S t (packet j) 0 0 0 v2 b' v1,
        if_pos rfl, if_pos rfl]
      simp only [leg, star_mul, star_star]
      calc
        _ = (chart.weight t 0 0 * star (chart.weight t 0 0)) *
            ((a_gate (a', chart.output (t, 0)) (u1, chart.output (packet i, u2)) * chart.weight (packet i) 0 u2) *
              xSource α β (u1, u2) (v1, v2) *
              (star (chart.weight (packet j) 0 v2) *
                star (a_gate (b', chart.output (t, 0)) (v1, chart.output (packet j, v2))))) := by ring
        _ = _ := by rw [hw t 0, one_mul]
    simpa only [Fsum, hEq'] using hm
  -- Native zeros for `(e, f, Fi, d_o, P, Q, V)`!
  have hForm' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f) =
      physicalFrame (Matrix.diagonal d_o) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s := by
    rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi (Matrix.diagonal d_o) P Q V s hP.1]
  have hD := restricted_native_diagonal ctx.ω.matrix g e f hMargA hDiagG
  rw [hForm] at hD
  have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e hMargA hDiagG'
  rw [hForm'] at hD'
  obtain ⟨hR_loc, hDV_loc, hDVFi_loc⟩ := matching_frame_native_zeros Fi d_o P Q V s hs
    hFi hFiNe hd_o hP hQ hV hD hD'
  -- Build the SWAPPED packet chart `f_sw : Qubit × Qubit ≃ ↥S_m` aligning with `chart.output` under `hSwapped`!
  let swEquiv : Qubit × Qubit ≃ Qubit × Qubit :=
    { toFun := fun ⟨r, i⟩ => (r, if r = 0 then i else 1 - i)
      invFun := fun ⟨r, i⟩ => (r, if r = 0 then i else 1 - i)
      left_inv := by rintro ⟨r, i⟩; fin_cases r <;> fin_cases i <;> decide
      right_inv := by rintro ⟨r, i⟩; fin_cases r <;> fin_cases i <;> decide }
  let f_sw : Qubit × Qubit ≃ ↥S_m := swEquiv.trans f
  have hFormSw : g.submatrix (gateEmbedding f_sw) (gateEmbedding e) =
      physicalFrame Fi (Matrix.diagonal d_o * pauliX) P Q V s := by
    ext x y
    change g (gateEmbedding f (x.1, x.2.1, if x.2.1 = 0 then x.2.2 else 1 - x.2.2)) (gateEmbedding e y) = _
    have h1 := congrFun (congrFun hForm (x.1, x.2.1, if x.2.1 = 0 then x.2.2 else 1 - x.2.2)) y
    dsimp only [Matrix.submatrix_apply] at h1
    rw [h1]
    exact physicalFrame_swap_color1 Fi d_o P Q V s x y
  have hFormSw' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f_sw) =
      physicalFrame (Matrix.diagonal d_o * pauliX) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s := by
    rw [← Matrix.conjTranspose_submatrix, hFormSw,
      physicalFrame_adjoint Fi (Matrix.diagonal d_o * pauliX) P Q V s hP.1]
  -- Match `f_sw` verbatim to the two output packets on `S_m` using `hSwapped`!
  let pktFun : Qubit → Packet := fun i => (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose.1
  have hpkt0 (i : Qubit) : (f_sw (0, i)).val = chart.output (pktFun i, 0) := by
    change (f (0, i)).val = _
    let ch := (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose
    have hCh : chart.output ch = (f (0, i)).val :=
      (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose_spec
    have h0 : ch.2 = 0 := by rw [← hOutColor ch.1 ch.2, Prod.mk.eta, hCh]; exact hfCol 0 i
    have hEq : (pktFun i, (0 : Qubit)) = ch := Prod.ext rfl h0.symm
    rw [hEq, hCh]
  have hpkt1 (i : Qubit) : (f_sw (1, i)).val = chart.output (pktFun i, 1) := by
    have hm0 : chart.output (pktFun i, 0) ∈ S_m := by rw [← hpkt0 i]; exact (f_sw (0, i)).property
    have hm1 : chart.output (pktFun i, 1) ∈ S_m := hNoCrossSm (pktFun i) hm0
    obtain ⟨⟨r, j⟩, hrj⟩ := f.surjective ⟨chart.output (pktFun i, 1), hm1⟩
    have hval : (f (r, j)).val = chart.output (pktFun i, 1) := congrArg Subtype.val hrj
    have hr1 : r = 1 := (hfCol r j).symm.trans (by change color (f (r, j)).val = 1; rw [hval, hOutColor])
    subst r
    have hDiffComp : compOf H hH (colorEmbedding f (0, i)) ≠ compOf H hH (colorEmbedding f (0, j)) := by
      intro hEq
      apply hSwapped (pktFun i) hm0
      calc
        compOf H hH (chart.output (pktFun i, 0)) = compOf H hH (colorEmbedding f (0, i)) :=
          congrArg (compOf H hH) (hpkt0 i).symm
        _ = compOf H hH (colorEmbedding f (0, j)) := hEq
        _ = compOf H hH (colorEmbedding f (1, j)) := hfEdge j
        _ = compOf H hH (chart.output (pktFun i, 1)) := congrArg (compOf H hH) hval
    have hj_eq : j = 1 - i := by
      fin_cases i <;> fin_cases j
      · exact (hDiffComp rfl).elim
      · rfl
      · rfl
      · exact (hDiffComp rfl).elim
    subst hj_eq
    change (f (1, 1 - i)).val = _
    exact hval
  have hpkt (r i : Qubit) : (f_sw (r, i)).val = chart.output (pktFun i, r) := by
    fin_cases r
    · exact hpkt0 i
    · exact hpkt1 i
  have hpktInj : Function.Injective pktFun := fun i j hij =>
    congrArg Prod.snd (f_sw.injective (Subtype.ext ((hpkt0 i).trans
      ((congrArg (fun p => chart.output (p, 0)) hij).trans (hpkt0 j).symm))))
  let pktM : Qubit ↪ Packet := ⟨pktFun, hpktInj⟩
  have hColSw' (i : Qubit × M) (j : FrameIndex) (hi : i ∉ Set.range (gateEmbedding e)) :
      gᴴ i (gateEmbedding f_sw j) = 0 := by
    rw [Matrix.conjTranspose_apply]
    have h0 := hRow (j.1, j.2.1, if j.2.1 = 0 then j.2.2 else 1 - j.2.2) i hi
    simpa [f_sw, swEquiv, gateEmbedding, colorEmbedding] using congrArg star h0
  let Gmat' : CMatrix FrameIndex FrameIndex := fun x y =>
    physicalFrame (Matrix.diagonal d_o * pauliX) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s x y *
      chart.weight (pktM y.2.2) 0 y.2.1
  have hGmat' (x y : FrameIndex) :
      Gmat' x y = gᴴ (gateEmbedding e x) (gateEmbedding f_sw y) * chart.weight (pktM y.2.2) 0 y.2.1 := by
    change physicalFrame (Matrix.diagonal d_o * pauliX) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s x y * _ = _
    rw [← hFormSw']; rfl
  have hM' := hContainedMatter gᴴ hg' S_m (compSet H hH c) hCompAct f_sw e pktM hpkt heCol hColSw' Gmat' hGmat'
  -- Apply `weighted_contained_antidiag_Fi_forces_orth_or_align` to `gᴴ : f_sw → e`!
  have hP' : (Pᴴ)ᴴ * Pᴴ = 1 ∧ Pᴴ * (Pᴴ)ᴴ = 1 := by simpa using And.intro hP.2 hP.1
  have hQ' : (Vᴴ * Pᴴ)ᴴ * (Vᴴ * Pᴴ) = 1 ∧ (Vᴴ * Pᴴ) * (Vᴴ * Pᴴ)ᴴ = 1 :=
    multiplied_frame_unit Vᴴ Pᴴ (by simpa using And.intro hV.2 hV.1) hP'
  have hV' : (P * Qᴴ)ᴴ * (P * Qᴴ) = 1 ∧ (P * Qᴴ) * (P * Qᴴ)ᴴ = 1 :=
    multiplied_frame_unit P Qᴴ hP (by simpa using And.intro hQ.2 hQ.1)
  have hDV' (k : Qubit) : (P * Qᴴ) k k = 0 := by
    have h1 : P * Qᴴ = (Q * Pᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [h1, Matrix.conjTranspose_apply, hR_loc k, star_zero]
  have hR0' (k : Qubit) : ((Vᴴ * Pᴴ) * (Pᴴ)ᴴ) k k = 0 := by
    have hEq : (Vᴴ * Pᴴ) * (Pᴴ)ᴴ = Vᴴ := by
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hP.1, Matrix.mul_one]
    rw [hEq]; simp [Matrix.conjTranspose_apply, hDV_loc]
  have hAlign : ∃ c₀ : ℂ, c₀ * star c₀ = 1 ∧ P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ := by
    rcases weighted_contained_antidiag_Fi_forces_orth_or_align d_o hd_o Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s hs
        hP' hQ' hV' hDV' hR0' (fun t i => chart.weight (pktM i) 0 t)
        (fun t i => active_chart_weight_unit b hbL S chart (pktM i) 0 t)
        α β hRank Gmat' (fun _ _ => rfl) hM' with hOrth | ⟨c1, hc1, hAl1⟩
    · exfalso
      apply hTrNe
      have hSimp : ((Pᴴ * (P * Qᴴ) * (Pᴴ)ᴴ) * ((Vᴴ * Pᴴ) * (Pᴴ)ᴴ)).trace = (P * Vᴴ * Qᴴ).trace := by
        have hM : (Pᴴ * (P * Qᴴ) * (Pᴴ)ᴴ) * ((Vᴴ * Pᴴ) * (Pᴴ)ᴴ) = Qᴴ * (P * Vᴴ) := by
          simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, Matrix.mul_one]
        rw [hM, Matrix.trace_mul_comm]
      exact hSimp ▸ hOrth
    · have hAl2 : Qᴴ * P = c1 • Vᴴ := by
        simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, Matrix.mul_one] using hAl1
      refine ⟨star c1, by rw [star_star, mul_comm]; exact hc1, ?_⟩
      have hAl3 := congrArg (fun X : QMat => star c1 • (P * X * Pᴴ)) hAl2
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show star c1 * c1 = 1 by rw [mul_comm]; exact hc1,
        one_smul, Matrix.mul_assoc, hP.2, Matrix.mul_one] at hAl3
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hAl3.symm
  obtain ⟨c₀, hc₀, hAlignEq⟩ := hAlign
  -- Step 3: Dichotomy on `compSet c` (`crossing` vs `contained`), yielding `False` in BOTH cases!
  rcases active_packet_component_cases chart.output (compSet H hH c)
      (fun x hx => hCov x (hCompAct x hx)) e color hOutColor heCol with
    ⟨p, q, hpq, hp0, hp1, hq1⟩ | ⟨packetC, eC, heC⟩
  · -- Case A (`compSet c` has a crossing output packet `p`): `crossing_frame_diag_U_of_dense_Fi` contradicts `hAlignEq`!
    obtain ⟨⟨a, i⟩, hi⟩ := e.surjective ⟨chart.output (p, 0), hp0⟩
    obtain ⟨⟨z, j⟩, hj⟩ := e.surjective ⟨chart.output (q, 1), hq1⟩
    have hi' : (e (a, i)).val = chart.output (p, 0) := congrArg Subtype.val hi
    have hj' : (e (z, j)).val = chart.output (q, 1) := congrArg Subtype.val hj
    have ha : a = 0 := (heCol a i).symm.trans (by change color (e (a, i)).val = 0; rw [hi', hOutColor])
    have hz : z = 1 := (heCol z j).symm.trans (by change color (e (z, j)).val = 1; rw [hj', hOutColor])
    subst a; subst z
    have hUdiag := crossing_frame_diag_U_of_dense_Fi Fi (Matrix.diagonal d_o) P Q V s hs
      hFiNe hP hQ hV hDV_loc hR_loc α β hRank i j (fun k => by
        dsimp only
        let k₀ := colorEmbedding f (0, k)
        have hOff (x u : Qubit) : g (x, k₀) (u, chart.output (p, 1)) = 0 :=
          hRow (x, 0, k) (u, chart.output (p, 1)) (fun he => hp1 ((mem_gateEmbedding e _).mp he))
        have hRead := hPostB_odd g hg p q hpq k₀
        rw [hRawPostB] at hRead
        have hWne := mul_ne_zero (chart.weight_ne p 0 0) (star_ne_zero.mpr (chart.weight_ne q 0 1))
        have hCross :
            ∑ x : Qubit,
              (α * (g (x, k₀) (0, chart.output (p, 0)) * star (g (x, k₀) (1, chart.output (q, 1)))) +
                star β * (g (x, k₀) (1, chart.output (p, 0)) * star (g (x, k₀) (0, chart.output (q, 1))))) = 0 := by
          apply (mul_eq_zero.mp ?_).resolve_left hWne
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, xSource, Prod.mk.injEq, Fin.isValue,
            zero_ne_one, one_ne_zero, false_and, and_false, true_and, and_true, if_true, if_false,
            hOff, zero_mul, mul_zero, star_mul, zero_add, add_zero] at hRead
          simp only [Fin.sum_univ_two]
          linear_combination hRead
        have hEntry (a' u' v' x' : Qubit) :
            physicalFrame Fi (Matrix.diagonal d_o) P Q V s (a', 0, k) (u', v', x') =
              g (a', k₀) (u', (e (v', x')).val) := by
          rw [← hForm]; rfl
        simp only [nativePull, hEntry, hi', hj', star_sum, star_mul, star_star]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hTermEq (x : Qubit) :
            α * (star (g (x, k₀) (1, chart.output (q, 1))) * g (x, k₀) (0, chart.output (p, 0))) +
              star β * (star (g (x, k₀) (0, chart.output (q, 1))) * g (x, k₀) (1, chart.output (p, 0))) =
            α * (g (x, k₀) (0, chart.output (p, 0)) * star (g (x, k₀) (1, chart.output (q, 1)))) +
              star β * (g (x, k₀) (1, chart.output (p, 0)) * star (g (x, k₀) (0, chart.output (q, 1)))) := by ring
        rw [Finset.sum_congr rfl (fun x _ => hTermEq x)]
        exact hCross)
    have h01_zero : (P * Vᴴ * Pᴴ) 0 1 = 0 := hUdiag 0 1 (by decide)
    rw [hAlignEq, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h01_zero
    have hRunit := multiplied_frame_unit Q Pᴴ hQ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP.2 hP.1)
    have h10_ne : (Q * Pᴴ) 1 0 ≠ 0 :=
      left_ne_zero_of_mul_eq_one (anti_diagonal_pair (Q * Pᴴ) hRunit.1 hR_loc 1)
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hc₀) (star_ne_zero.mpr h10_ne) h01_zero
  · -- Case B (`compSet c` is covered by two contained output packets): re-index `e` to `eC` (permuting colors!)
    -- Notice `e` and `eC` are both proper color charts of `compSet c`, so `eC (r, i) = e (r, σ_r i)`!
    -- Even cleaner: build `actual_phase_sectors_of_matching_pair` on `eC`? No — `eC` is just a permutation of `e`!
    -- For ANY color-preserving bijection `τ : Qubit × Qubit ≃ Qubit × Qubit`, `Fi, P, Q, V` conjugate by permutation!
    -- Even better: `eC` is directly related to `e` via `eC = (τ₀ × τ₁) ∘ e`, so `(P_C * V_Cᴴ * Q_Cᴴ).trace = (P * Vᴴ * Qᴴ).trace`
    -- OR directly: `hAlignEq` on `(e, f)` transfers to `eC` because `eC` only permutes within color 0 (`K₀`) and color 1 (`K₁`),
    -- which transforms `P ↦ P * K₀`, `Q ↦ Q * K₀`, `V ↦ K₀ᴴ * V * K₀`, leaving `P * Vᴴ * Pᴴ` and `Q * Pᴴ` IDENTICAL!
    let σ_c (r : Qubit) : Qubit → Qubit := fun i => (e.symm (eC (r, i))).2
    have hσ_col (r i : Qubit) : (e.symm (eC (r, i))).1 = r := by
      have h1 := heCol (e.symm (eC (r, i))).1 (e.symm (eC (r, i))).2
      change color (e (e.symm (eC (r, i)))).val = _ at h1
      rw [Equiv.apply_symm_apply] at h1
      have h2 : color (eC (r, i)).val = r := by rw [heC r i, hOutColor]
      exact h1.symm.trans h2
    have hσ_eq (r i : Qubit) : eC (r, i) = e (r, σ_c r i) := by
      have h1 : (r, σ_c r i) = e.symm (eC (r, i)) := Prod.ext (hσ_col r i).symm rfl
      rw [h1, Equiv.apply_symm_apply]
    have hσ_inj (r : Qubit) : Function.Injective (σ_c r) := fun i j h => by
      have h1 : eC (r, i) = eC (r, j) := by rw [hσ_eq r i, hσ_eq r j, h]
      exact congrArg Prod.snd (eC.injective h1)
    let K (r : Qubit) : QMat := fun i j => if i = σ_c r j then 1 else 0
    have hK_unit (r : Qubit) : (K r)ᴴ * K r = 1 ∧ K r * (K r)ᴴ = 1 := by
      have hL : (K r)ᴴ * K r = 1 := by
        ext i j
        simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ_c r i)]
        · by_cases hij : i = j
          · subst j; simp
          · simp [hij, (hσ_inj r).ne hij]
        · intro k _ hk; simp [hk]
        · simp
      exact ⟨hL, mul_eq_one_comm.mp hL⟩
    let FiC : QMat := (K 0)ᴴ * Fi * K 1
    let PC : QMat := P * K 0
    let QC : QMat := Q * K 0
    let VC : QMat := (K 0)ᴴ * V * K 0
    have hK0adj : ((K 0)ᴴ)ᴴ * (K 0)ᴴ = 1 ∧ (K 0)ᴴ * ((K 0)ᴴ)ᴴ = 1 := by
      simpa using And.intro (hK_unit 0).2 (hK_unit 0).1
    have hFiC : FiCᴴ * FiC = 1 ∧ FiC * FiCᴴ = 1 :=
      multiplied_frame_unit ((K 0)ᴴ * Fi) (K 1) (multiplied_frame_unit (K 0)ᴴ Fi hK0adj hFi) (hK_unit 1)
    have hFiCNe (a b : Qubit) : FiC a b ≠ 0 := by
      have hEnt : FiC a b = Fi (σ_c 0 a) (σ_c 1 b) := by
        simp only [FiC, K, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single (σ_c 1 b)]
        · rw [Finset.sum_eq_single (σ_c 0 a)]
          · simp
          · intro k _ hk; simp [hk]
          · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [hEnt]; exact hFiNe _ _
    have hPC : PCᴴ * PC = 1 ∧ PC * PCᴴ = 1 := multiplied_frame_unit P (K 0) hP (hK_unit 0)
    have hQC : QCᴴ * QC = 1 ∧ QC * QCᴴ = 1 := multiplied_frame_unit Q (K 0) hQ (hK_unit 0)
    have hVC : VCᴴ * VC = 1 ∧ VC * VCᴴ = 1 :=
      multiplied_frame_unit ((K 0)ᴴ * V) (K 0) (multiplied_frame_unit (K 0)ᴴ V hK0adj hV) (hK_unit 0)
    have hDVC : (∀ k, VC k k = 0) ∧ (∀ k, (FiCᴴ * VC * FiC) k k = 0) := by
      have hPermDiag (A : QMat) (r : Qubit) (hA : ∀ k, A k k = 0) (k : Qubit) :
          ((K r)ᴴ * A * K r) k k = 0 := by
        simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single (σ_c r k)]
        · rw [Finset.sum_eq_single (σ_c r k)]
          · simp [hA]
          · intro m _ hm; simp [hm]
          · simp
        · intro m _ hm; simp [hm]
        · simp
      refine ⟨hPermDiag V 0 hDV_loc, fun k => ?_⟩
      have hEq : FiCᴴ * VC * FiC = (K 1)ᴴ * (Fiᴴ * V * Fi) * K 1 := by
        simp only [FiC, VC, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc (K 0) (K 0)ᴴ, (hK_unit 0).2, Matrix.one_mul]
      rw [hEq]; exact hPermDiag (Fiᴴ * V * Fi) 1 hDVFi_loc k
    have hRC (k : Qubit) : (QC * PCᴴ) k k = 0 := by
      have hEq : QC * PCᴴ = Q * Pᴴ := by
        simp only [QC, PC, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (K 0) (K 0)ᴴ, (hK_unit 0).2, Matrix.one_mul]
      rw [hEq]; exact hR_loc k
    have hAlignC : PC * VCᴴ * PCᴴ = c₀ • (QC * PCᴴ)ᴴ := by
      have h1 : PC * VCᴴ * PCᴴ = P * Vᴴ * Pᴴ := by
        simp only [PC, VC, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (K 0) (K 0)ᴴ, (hK_unit 0).2, Matrix.one_mul]
      have h2 : QC * PCᴴ = Q * Pᴴ := by
        simp only [QC, PC, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (K 0) (K 0)ᴴ, (hK_unit 0).2, Matrix.one_mul]
      rw [h1, h2]; exact hAlignEq
    -- Verify `g.submatrix (gateEmbedding f) (gateEmbedding eC) = physicalFrame FiC (Matrix.diagonal d_o) PC QC VC s`!
    have hFormC : g.submatrix (gateEmbedding f) (gateEmbedding eC) =
        physicalFrame FiC (Matrix.diagonal d_o) PC QC VC s := by
      ext x ⟨ya, yr, yi⟩
      have hGateEq : gateEmbedding eC (ya, yr, yi) = gateEmbedding e (ya, yr, σ_c yr yi) :=
        Prod.ext rfl (congrArg Subtype.val (hσ_eq yr yi))
      change g (gateEmbedding f x) (gateEmbedding eC (ya, yr, yi)) = _
      rw [hGateEq]
      have hF0 := congrFun (congrFun hForm x) (ya, yr, σ_c yr yi)
      change g (gateEmbedding f x) (gateEmbedding e (ya, yr, σ_c yr yi)) = _ at hF0
      rw [hF0]
      let U_K : CMatrix FrameIndex FrameIndex := fun ⟨a1, r1, i1⟩ ⟨a2, r2, i2⟩ =>
        if a1 = a2 ∧ r1 = r2 then K r1 i1 i2 else 0
      have hRight : physicalFrame FiC (Matrix.diagonal d_o) PC QC VC s =
          physicalFrame Fi (Matrix.diagonal d_o) P Q V s * U_K := by
        let K_phase : CMatrix (Qubit × Qubit) (Qubit × Qubit) := fun ⟨r1, i1⟩ ⟨r2, i2⟩ =>
          if r1 = r2 then K r1 i1 i2 else 0
        have hUK_eq : U_K = (1 : QMat) ⊗ₖ K_phase := by
          ext ⟨a1, r1, i1⟩ ⟨a2, r2, i2⟩
          by_cases ha : a1 = a2 <;> by_cases hr' : r1 = r2 <;>
            simp [U_K, K_phase, Matrix.kroneckerMap_apply, ha, hr']
        have hPB_C : (phaseBasis FiC s)ᴴ = ((1 : QMat) ⊗ₖ (K 0)ᴴ) * (phaseBasis Fi s)ᴴ * K_phase := by
          have hStarS : star (s : ℂ) = (s : ℂ) := by simp
          ext ⟨a1, i1⟩ ⟨r2, i2⟩
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply, K_phase]
          rw [Finset.sum_eq_single r2]
          · simp only [if_true]
            have hStep (j2 : Qubit) :
                (∑ a' : Qubit, ∑ j1 : Qubit,
                  (1 : QMat) a1 a' * star (K 0 j1 i1) * star (phaseBasis Fi s (r2, j2) (a', j1))) * K r2 j2 i2 =
                (∑ j1 : Qubit, (K 0)ᴴ i1 j1 * star (phaseBasis Fi s (r2, j2) (a1, j1))) * K r2 j2 i2 := by
              congr 1
              rw [Finset.sum_eq_single a1]
              · simp only [Matrix.one_apply_eq, one_mul, Matrix.conjTranspose_apply]
              · intro a' _ ha'; apply Finset.sum_eq_zero; intro j1 _
                simp [Matrix.one_apply_ne (Ne.symm ha')]
              · simp
            simp_rw [hStep, phaseBasis_entry]
            rcases qubit_cases r2 with rfl | rfl
            · simp only [if_true, star_mul, hStarS]
              have hIn0 (j2 : Qubit) :
                  (∑ j1 : Qubit, (K 0)ᴴ i1 j1 * (star ((1 : QMat) j2 j1) * (s : ℂ))) * K 0 j2 i2 =
                  (s : ℂ) * ((K 0)ᴴ i1 j2 * K 0 j2 i2) := by
                rw [Finset.sum_eq_single j2]
                · simp; ring
                · intro j1 _ hj1; simp [Matrix.one_apply_ne (Ne.symm hj1)]
                · simp
              simp_rw [hIn0, ← Finset.mul_sum]
              have hSum : ∑ j2 : Qubit, (K 0)ᴴ i1 j2 * K 0 j2 i2 = ((K 0)ᴴ * K 0) i1 i2 := rfl
              rw [hSum, (hK_unit 0).1]
              simp [Matrix.one_apply, eq_comm]
            · simp only [one_ne_zero, if_false, star_mul, star_star, hStarS]
              have hIn1 (j2 : Qubit) :
                  (∑ j1 : Qubit, (K 0)ᴴ i1 j1 * (Fi j1 j2 * star (if a1 = 0 then (1 : ℂ) else -1) * (s : ℂ))) * K 1 j2 i2 =
                  (star (if a1 = 0 then (1 : ℂ) else -1) * (s : ℂ)) * (((K 0)ᴴ * Fi) i1 j2 * K 1 j2 i2) := by
                rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j1 _; ring
              simp_rw [hIn1, ← Finset.mul_sum]
              have hSum : ∑ j2 : Qubit, ((K 0)ᴴ * Fi) i1 j2 * K 1 j2 i2 = FiC i1 i2 := rfl
              rw [hSum]
              ring
          · intro r' _ hr'
            apply Finset.sum_eq_zero; intro j2 _; simp [hr']
          · simp
        have hSec_C : sectorGate PC QC VC = sectorGate P Q V * ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ K 0)) := by
          ext ⟨a1, r1, i1⟩ ⟨a2, r2, i2⟩
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
          rw [Finset.sum_eq_single a2, Finset.sum_eq_single r2]
          · simp only [Matrix.one_apply_eq, one_mul, sectorGate, PC, QC, VC]
            by_cases h1 : a1 = r2 ∧ r1 = a2
            · rcases h1 with ⟨rfl, rfl⟩
              simp only [and_self, if_true]
              rcases qubit_cases r1 with rfl | rfl <;> rcases qubit_cases a1 with rfl | rfl
              · simp [Matrix.mul_apply]
              · simp only [one_ne_zero, if_false, if_true]
                have hE : P * K 0 * ((K 0)ᴴ * V * K 0) = (P * V) * K 0 := by
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (K 0) (K 0)ᴴ, (hK_unit 0).2, Matrix.one_mul]
                rw [hE, Matrix.mul_apply]
              · simp [Matrix.mul_apply]
              · simp only [one_ne_zero, if_false]
                have hE : -(Q * K 0 * ((K 0)ᴴ * V * K 0)) = (-(Q * V)) * K 0 := by
                  simp only [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (K 0) (K 0)ᴴ,
                    (hK_unit 0).2, Matrix.one_mul]
                rw [hE, Matrix.mul_apply]
            · simp [h1]
          · intro r' _ hr'; apply Finset.sum_eq_zero; intro j _; simp [Matrix.one_apply_ne hr']
          · simp
          · intro a' _ ha'; apply Finset.sum_eq_zero; intro r' _; apply Finset.sum_eq_zero; intro j _
            simp [Matrix.one_apply_ne ha']
          · simp
        simp only [physicalFrame, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPB_C, hSec_C,
          hUK_eq]
        have hK0cancel : ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ K 0)) * ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ (K 0)ᴴ)) = 1 := by
          simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, (hK_unit 0).2, Matrix.one_kronecker_one]
        have hFactor : ((1 : QMat) ⊗ₖ (((1 : QMat) ⊗ₖ (K 0)ᴴ) * (phaseBasis Fi s)ᴴ * K_phase)) =
            ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ (K 0)ᴴ)) * ((1 : QMat) ⊗ₖ (phaseBasis Fi s)ᴴ) * ((1 : QMat) ⊗ₖ K_phase) := by
          simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [hFactor]
        calc
          ((1 : QMat) ⊗ₖ phaseBasis (Matrix.diagonal d_o) s) *
              (sectorGate P Q V * ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ K 0))) *
              (((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ (K 0)ᴴ)) * ((1 : QMat) ⊗ₖ (phaseBasis Fi s)ᴴ) *
                ((1 : QMat) ⊗ₖ K_phase))
              = ((1 : QMat) ⊗ₖ phaseBasis (Matrix.diagonal d_o) s) * sectorGate P Q V *
                  (((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ K 0)) * ((1 : QMat) ⊗ₖ ((1 : QMat) ⊗ₖ (K 0)ᴴ))) *
                  ((1 : QMat) ⊗ₖ (phaseBasis Fi s)ᴴ) * ((1 : QMat) ⊗ₖ K_phase) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hK0cancel, Matrix.mul_one]
      rw [hRight, Matrix.mul_apply]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ya, Finset.sum_eq_single yr, Finset.sum_eq_single (σ_c yr yi)]
      · simp [U_K, K]
      · intro j _ hj; simp [U_K, K, hj]
      · simp
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro j _; simp [U_K, hr']
      · simp
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro r' _; apply Finset.sum_eq_zero; intro j _
        simp [U_K, ha']
      · simp
    let Gmat : CMatrix FrameIndex FrameIndex := fun x y =>
      physicalFrame FiC (Matrix.diagonal d_o) PC QC VC s x y * chart.weight (packetC y.2.2) 0 y.2.1
    have hGmat (x y : FrameIndex) :
        Gmat x y = g (gateEmbedding f x) (gateEmbedding eC y) * chart.weight (packetC y.2.2) 0 y.2.1 := by
      change physicalFrame FiC (Matrix.diagonal d_o) PC QC VC s x y * _ = _
      rw [← hFormC]; rfl
    have hColC (i : Qubit × M) (j : FrameIndex) (hi : i ∉ Set.range (gateEmbedding f)) :
        g i (gateEmbedding eC j) = 0 := by
      have hGateEq : gateEmbedding eC j = gateEmbedding e (j.1, j.2.1, σ_c j.2.1 j.2.2) :=
        Prod.ext rfl (congrArg Subtype.val (hσ_eq j.2.1 j.2.2))
      rw [hGateEq]; exact hCol i _ hi
    have hM_read := hContainedMatter g hg (compSet H hH c) S_m hSmAct eC f packetC heC hfCol hColC Gmat hGmat
    exact weighted_contained_dense_Fi_aligned_false FiC (Matrix.diagonal d_o) PC QC VC s hs
      hFiC hFiCNe hPC hQC hVC hDVC hRC c₀ hc₀ hAlignC
      (fun t i => chart.weight (packetC i) 0 t)
      (fun t i => active_chart_weight_unit b hbL S chart (packetC i) 0 t)
      α β hRank Gmat (fun _ _ => rfl) hM_read

end SwapEquatorialSplitExclusion

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FourSupportClose
