import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CompleteClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16OrbitClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

/-!
# Actual Bob Orbit Transport and Large-Image Mixed-Size G16 Closure

This thin child module discharges the actual Bob orbit-transport obligation for
the strict rank-3 G16 branch across arbitrary finite bus types `B` without
requiring unitary Bob coherence (`V_C ∝ V_S`), `hLarge`, or `hNoThree`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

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
open HeadlineShadowGQuantumB2R3G16OrbitClose

open private r3_rank0_Sminus_point_A3_eq r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private liftA_mem_swap_iff weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private kronecker_support_diagonal component_inside_closed_set
  compSet_map_edge_permutation exists_two_neighbors_in_large_component
  signed_probe_zero_of_opposite_fixed_columns signed_probe_between_column_blocks
  probe_packet_of_split_or_local probe_packets_disjoint probe_packet_contraction
  SignedProbePacket SignedProbePacket.wire SignedProbePacket.inputs
  SignedProbePacket.outputs SignedProbePacket.selects SignedProbePacket.hits_wire
  reducedB_isUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport whole_siteB_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private offdiag_of_phase_line comp_projector_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
open private bobParity conjugated_matrix_unit_entry equatorial_A_diagonal_blocks_equal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum
open private sum_embedding restrict_unitary colorEmbedding gateEmbedding
  mem_gateEmbedding colorEmbedding_mem comp_gate_support supportedPhase
  supportedPhase_square_sign phase_color_restriction colorPhase restrict_pauli
  restrict_left_support restrict_kron restrict_supportProj phase_eigen_sectors
  physicalFrame physicalFrame_adjoint nativePull nativeFrame_complements
  restricted_native_diagonal colorProjector complement_has_zero_diag
  xSource odd_eq_xSource crossing_frame_false orderedContrast
  weighted_contained_frame_false from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private g16_hermitian_probe largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private Matching g16_image_shape g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private tiltedBob_columns bob_projector_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "FrameIndex" => Qubit × Qubit × Qubit
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Unconditional Literal-`pauliZ` Alignment and Class-D Large-Component Invariance -/

section UnconditionalClassD

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

private def e1Vec : Fin 3 → ℝ := ![1, 0, 0]
private def e2Vec : Fin 3 → ℝ := ![0, 1, 0]
private def e3Vec : Fin 3 → ℝ := ![0, 0, 1]

private theorem pauliVec_e1 : pauliVec e1Vec = pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [e1Vec, pauliVec, pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.of_apply]

private theorem pauliVec_e2 : pauliVec e2Vec = pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [e2Vec, pauliVec, pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.of_apply]

private theorem pauliVec_e3 : pauliVec e3Vec = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [e3Vec, pauliVec, pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.of_apply]

private theorem vec3Dot_e1_e3 : vec3Dot e1Vec e3Vec = 0 := by
  simp [vec3Dot, e1Vec, e3Vec]

private theorem vec3Dot_e2_e3 : vec3Dot e2Vec e3Vec = 0 := by
  simp [vec3Dot, e2Vec, e3Vec]

private theorem vec3Dot_e3_e3 : vec3Dot e3Vec e3Vec = 1 := by
  simp [vec3Dot, e3Vec]

private theorem pauliX_mul_pauliY : (pauliX : QMat) * pauliY = Complex.I • pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem herm_entry_ne_zero (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (i j : M) (h : H i j ≠ 0) : H j i ≠ 0 := by
  have he := congrFun (congrFun hH.eq j) i
  change star (H i j) = H j i at he
  rw [← he]
  exact star_ne_zero.mpr h

private theorem vec3_onb_expand_local {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃)
    (w : Fin 3 → ℝ) :
    w = vec3Dot w v₁ • v₁ + vec3Dot w v₂ • v₂ + vec3Dot w v₃ • v₃ := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v₁, v₂, v₃]
  have hR : R * Rᵀ = 1 := by
    obtain ⟨h11, h22, h33, h12, h13, h23, _⟩ := hONB
    have hSym (x y : Fin 3 → ℝ) : vec3Dot x y = vec3Dot y x := by
      simp only [vec3Dot]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_three]
    · simpa [vec3Dot] using h11
    · simpa [vec3Dot] using h12
    · simpa [vec3Dot] using h13
    · simpa [vec3Dot] using (hSym v₂ v₁).trans h12
    · simpa [vec3Dot] using h22
    · simpa [vec3Dot] using h23
    · simpa [vec3Dot] using (hSym v₃ v₁).trans h13
    · simpa [vec3Dot] using (hSym v₃ v₂).trans h23
    · simpa [vec3Dot] using h33
  have hRT : Rᵀ * R = 1 := mul_eq_one_comm.mp hR
  ext j
  have hDot (k : Fin 3) (j' : Fin 3) :
      v₁ k * v₁ j' + v₂ k * v₂ j' + v₃ k * v₃ j' = (1 : Matrix (Fin 3) (Fin 3) ℝ) k j' := by
    rw [← hRT]
    simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases j
  · have h0 : v₁ 0 * v₁ 0 + v₂ 0 * v₂ 0 + v₃ 0 * v₃ 0 = 1 := by simpa using hDot 0 0
    have h1 : v₁ 1 * v₁ 0 + v₂ 1 * v₂ 0 + v₃ 1 * v₃ 0 = 0 := by simpa using hDot 1 0
    have h2 : v₁ 2 * v₁ 0 + v₂ 2 * v₂ 0 + v₃ 2 * v₃ 0 = 0 := by simpa using hDot 2 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3Dot, Fin.zero_eta, Fin.isValue]
    linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2
  · have h0 : v₁ 0 * v₁ 1 + v₂ 0 * v₂ 1 + v₃ 0 * v₃ 1 = 0 := by simpa using hDot 0 1
    have h1 : v₁ 1 * v₁ 1 + v₂ 1 * v₂ 1 + v₃ 1 * v₃ 1 = 1 := by simpa using hDot 1 1
    have h2 : v₁ 2 * v₁ 1 + v₂ 2 * v₂ 1 + v₃ 2 * v₃ 1 = 0 := by simpa using hDot 2 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3Dot, Fin.mk_one, Fin.isValue]
    linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2
  · have h0 : v₁ 0 * v₁ 2 + v₂ 0 * v₂ 2 + v₃ 0 * v₃ 2 = 0 := by simpa using hDot 0 2
    have h1 : v₁ 1 * v₁ 2 + v₂ 1 * v₂ 2 + v₃ 1 * v₃ 2 = 0 := by simpa using hDot 1 2
    have h2 : v₁ 2 * v₁ 2 + v₂ 2 * v₂ 2 + v₃ 2 * v₃ 2 = 1 := by simpa using hDot 2 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3Dot, Fin.reduceFinMk, Fin.isValue]
    linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2

private theorem vec3Dot_onb_sq_sum {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃)
    (w : Fin 3 → ℝ) :
    (vec3Dot w v₁) ^ 2 + (vec3Dot w v₂) ^ 2 + (vec3Dot w v₃) ^ 2 = vec3Dot w w := by
  have hExp := vec3_onb_expand_local hONB w
  have hDot (u : Fin 3 → ℝ) (a b c : ℝ) :
      vec3Dot u (a • v₁ + b • v₂ + c • v₃) =
        a * vec3Dot u v₁ + b * vec3Dot u v₂ + c * vec3Dot u v₃ := by
    simp only [vec3Dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    (vec3Dot w v₁) ^ 2 + (vec3Dot w v₂) ^ 2 + (vec3Dot w v₃) ^ 2
        = vec3Dot w v₁ * vec3Dot w v₁ + vec3Dot w v₂ * vec3Dot w v₂ +
            vec3Dot w v₃ * vec3Dot w v₃ := by ring
    _ = vec3Dot w (vec3Dot w v₁ • v₁ + vec3Dot w v₂ • v₂ + vec3Dot w v₃ • v₃) := by
          rw [hDot w]
    _ = vec3Dot w w := by rw [← hExp]

include hDiag hNe hKern hSlice hr in
/-- For every admitted G16 gate, `F.cK` vanishes on `pauliX` and `pauliY` and is
nonzero on `pauliZ`, while `F.DK` vanishes on every active vertex for `pauliX`
and `pauliY`. Holds unconditionally without `hLarge` or `hNoThree`. -/
theorem r3_g16_xy_cK_DK_zero
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    F.cK e1Vec = 0 ∧ F.cK e2Vec = 0 ∧ F.cK e3Vec ≠ 0 ∧
      (∀ i, Active H i → F.DK e1Vec i = 0 ∧ F.DK e2Vec i = 0) := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  change F.cK e1Vec = 0 ∧ F.cK e2Vec = 0 ∧ F.cK e3Vec ≠ 0 ∧
    (∀ i, Active H i → F.DK e1Vec i = 0 ∧ F.DK e2Vec i = 0)
  obtain ⟨v₁, v₂, v₃, hONB, hc₁, hc₂, hbAll, hc₃, hNoniso, hGe3⟩ := hG
  obtain ⟨_, _, cK_fwd, _, ε_fwd, _, _, _, hck, _, _, hε, _, _, _, _, hSq, _, _, hPullZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg
      ⟨v₁, v₂, v₃, hONB, hc₁, hc₂, hbAll, hc₃, hNoniso, hGe3⟩
  obtain ⟨i₀, hi₀, j₀, _, hij₀, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH c hc
  have hi₀c : compOf H hH i₀ = c := (Finset.mem_filter.mp hi₀).2
  have hj₀c : compOf H hH j₀ = c :=
    ((compOf_eq_iff H hH i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hEdge⟩)).symm.trans hi₀c
  have hPullAt (a : Qubit) :
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (a, i₀) (a, j₀) =
        ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * H i₀ j₀ := by
    have he := congrFun (congrFun hPullZ (a, i₀)) (a, j₀)
    have hD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun i : M => if compOf H hH i = c then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = c then (1 : ℂ) else 0) := by
      ext ⟨p, x⟩ ⟨q, y⟩
      by_cases hp : p = q <;> by_cases hx : x = y <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hx]
    rw [hD, Matrix.diagonal_mul, if_pos hi₀c, one_mul] at he
    simpa [Matrix.smul_apply, Matrix.kroneckerMap_apply, hi₀c, hj₀c, Complex.ofReal_mul, mul_assoc] using he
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
  let S_H : ℝ := ∑ k : M, if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0
  have hSH_pos : 0 < S_H := by
    have hNonneg : ∀ k : M, 0 ≤ (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) := by
      intro k; split <;> positivity
    have hJ : 0 < (if compOf H hH j₀ = c then ‖H i₀ j₀‖ ^ 2 else 0) := by
      rw [if_pos hj₀c]
      exact sq_pos_of_pos (norm_pos_iff.mpr hEdge)
    exact lt_of_lt_of_le hJ (Finset.single_le_sum (fun k _ => hNonneg k) (Finset.mem_univ j₀))
  have hMulNorm (x y : M) : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
    have hHerm : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
    rw [hHerm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hSumH : S_H * (cK_fwd / 2) ^ 2 = 1 := by
    have he := congrFun (congrFun hSq i₀) i₀
    simp only [Matrix.mul_apply, Matrix.diagonal_apply_eq, hi₀c, true_and, and_true, if_true] at he
    have hTerm (k : M) :
        (if compOf H hH k = c then ((cK_fwd / 2 : ℝ) : ℂ) * H i₀ k else 0) *
        (if compOf H hH k = c then ((cK_fwd / 2 : ℝ) : ℂ) * H k i₀ else 0) =
        if compOf H hH k = c then (((cK_fwd / 2) ^ 2 * ‖H i₀ k‖ ^ 2 : ℝ) : ℂ) else 0 := by
      by_cases hk : compOf H hH k = c
      · simp only [hk, if_true]
        calc
          ((cK_fwd / 2 : ℝ) : ℂ) * H i₀ k * (((cK_fwd / 2 : ℝ) : ℂ) * H k i₀)
              = (((cK_fwd / 2 : ℝ) : ℂ) * ((cK_fwd / 2 : ℝ) : ℂ)) * (H i₀ k * H k i₀) := by ring
          _ = (((cK_fwd / 2) ^ 2 * ‖H i₀ k‖ ^ 2 : ℝ) : ℂ) := by
                rw [hMulNorm]; push_cast; ring
      · simp [hk]
    rw [Finset.sum_congr rfl fun k _ => hTerm k] at he
    have hRe := congrArg Complex.re he
    simp only [Complex.re_sum, Complex.one_re] at hRe
    have hEach : ∀ k : M, (if compOf H hH k = c then (((cK_fwd / 2) ^ 2 * ‖H i₀ k‖ ^ 2 : ℝ) : ℂ) else 0).re =
        (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (cK_fwd / 2) ^ 2 := by
      intro k
      by_cases hk : compOf H hH k = c
      · rw [if_pos hk, if_pos hk, Complex.ofReal_re, mul_comm]
      · rw [if_neg hk, if_neg hk, Complex.zero_re, zero_mul]
    simp_rw [hEach, ← Finset.sum_mul] at hRe
    exact hRe
  have hSqV3 : (F.cK v₃ / 2) ^ 2 ≤ (cK_fwd / 2) ^ 2 := by
    have hSq00 := congrFun (congrFun (F.hSq00 v₃) i₀) i₀
    have hv3_norm : vec3Dot v₃ v₃ = 1 := hONB.2.2.1
    rw [hv3_norm] at hSq00
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.ofReal_one, smul_eq_mul, mul_one] at hSq00
    have hB0 (k : M) : F.B v₃ i₀ k = 0 := by
      rw [F.hB, hbAll v₃, zero_smul, add_zero]
      by_cases hki : i₀ = k
      · subst k
        simpa [Matrix.diagonal_apply_eq] using (hGe3 c hc i₀ hi₀c).1
      · simp [Matrix.diagonal_apply_ne _ hki]
    have hBsum : ∑ k : M, F.B v₃ i₀ k * (F.B v₃)ᴴ k i₀ = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hB0 k, zero_mul]
    rw [hBsum, add_zero] at hSq00
    have hA_off (k : M) (hki : k ≠ i₀) :
        F.A v₃ i₀ k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H i₀ k :=
      (r3_rank0_Sminus_point_A3_eq F v₁ v₂ v₃ hONB hc₁ hc₂ (hbAll v₁) (hbAll v₂) hc₃ i₀
        (hNoniso c i₀ j₀ hi₀c hj₀c hEdge i₀ hi₀c) k hki.symm).1
    have hA_herm (k : M) : F.A v₃ k i₀ = star (F.A v₃ i₀ k) :=
      (congrFun (congrFun (F.A_herm v₃).eq k) i₀).symm
    have hTermA (k : M) :
        (F.A v₃ i₀ k * F.A v₃ k i₀).re =
          if k = i₀ then ‖F.A v₃ i₀ i₀‖ ^ 2
          else (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (F.cK v₃ / 2) ^ 2 := by
      rw [hA_herm k, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
      by_cases hki : k = i₀
      · simp [hki]
      · rw [if_neg hki, hA_off k hki]
        by_cases hkc : compOf H hH k = c
        · rw [if_pos hkc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
        · rw [if_neg hkc, zero_mul]
          have hHz : H i₀ k = 0 :=
            H_eq_zero_across_comp H hH (fun he => hkc (he.symm.trans hi₀c))
          simp [hHz]
    have hRe := congrArg Complex.re hSq00
    simp only [Complex.re_sum, Complex.one_re, hTermA] at hRe
    have hSplit :
        ∑ k : M, (if k = i₀ then ‖F.A v₃ i₀ i₀‖ ^ 2
          else (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (F.cK v₃ / 2) ^ 2) =
        ‖F.A v₃ i₀ i₀‖ ^ 2 + S_H * (F.cK v₃ / 2) ^ 2 := by
      have hSub := Finset.add_sum_erase Finset.univ
        (fun k : M => if k = i₀ then ‖F.A v₃ i₀ i₀‖ ^ 2
          else (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (F.cK v₃ / 2) ^ 2)
        (Finset.mem_univ i₀)
      rw [← hSub]
      dsimp only
      rw [if_pos rfl]
      congr 1
      have hRest :
          ∑ k ∈ Finset.univ.erase i₀,
            (if k = i₀ then ‖F.A v₃ i₀ i₀‖ ^ 2
              else (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (F.cK v₃ / 2) ^ 2) =
          ∑ k ∈ Finset.univ.erase i₀,
            (if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) * (F.cK v₃ / 2) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
      rw [hRest, ← Finset.sum_mul]
      congr 1
      have hDiag0 : (if compOf H hH i₀ = c then ‖H i₀ i₀‖ ^ 2 else 0) = 0 := by
        simp [hDiag i₀]
      have hAdd := Finset.add_sum_erase Finset.univ
        (fun k : M => if compOf H hH k = c then ‖H i₀ k‖ ^ 2 else 0) (Finset.mem_univ i₀)
      dsimp only at hAdd
      rw [hDiag0, zero_add] at hAdd
      exact hAdd
    rw [hSplit] at hRe
    have hLe : S_H * (F.cK v₃ / 2) ^ 2 ≤ S_H * (cK_fwd / 2) ^ 2 := by
      rw [hSumH]; nlinarith [sq_nonneg ‖F.A v₃ i₀ i₀‖]
    exact le_of_mul_le_mul_left hLe hSH_pos
  have hExp3 := vec3_onb_expand_local hONB e3Vec
  have hDotSum : (vec3Dot e3Vec v₁) ^ 2 + (vec3Dot e3Vec v₂) ^ 2 + (vec3Dot e3Vec v₃) ^ 2 = 1 := by
    rw [vec3Dot_onb_sq_sum hONB e3Vec, vec3Dot_e3_e3]
  have hc₁' : F.cK v₁ = 0 := hc₁
  have hc₂' : F.cK v₂ = 0 := hc₂
  have hCke3_dot : F.cK e3Vec = vec3Dot e3Vec v₃ * F.cK v₃ := by
    conv_lhs => rw [hExp3]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hc₁', hc₂']
    simp
  have hEpsSq : ε_fwd ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcK_pos : 0 < cK_fwd ^ 2 := sq_pos_of_ne_zero hck
  have hD3_sq : (vec3Dot e3Vec v₃) ^ 2 = 1 := by
    have hEqSq : cK_fwd ^ 2 = (vec3Dot e3Vec v₃) ^ 2 * (F.cK v₃) ^ 2 := by
      have h1 : (F.cK e3Vec) ^ 2 = (ε_fwd * cK_fwd) ^ 2 := congrArg (· ^ 2) hcKe3
      rw [hCke3_dot, mul_pow, mul_pow, hEpsSq, one_mul] at h1
      exact h1.symm
    have hV3_le : (F.cK v₃) ^ 2 ≤ cK_fwd ^ 2 := by linarith
    have hD_le : (vec3Dot e3Vec v₃) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
    have hProd_le : (vec3Dot e3Vec v₃) ^ 2 * (F.cK v₃) ^ 2 ≤ (vec3Dot e3Vec v₃) ^ 2 * cK_fwd ^ 2 :=
      mul_le_mul_of_nonneg_left hV3_le (sq_nonneg _)
    have hGe1 : 1 ≤ (vec3Dot e3Vec v₃) ^ 2 := by
      nlinarith [hEqSq, hProd_le, hcK_pos]
    linarith
  have hD1 : vec3Dot e3Vec v₁ = 0 := by
    have : (vec3Dot e3Vec v₁) ^ 2 + (vec3Dot e3Vec v₂) ^ 2 = 0 := by linarith
    nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
  have hD2 : vec3Dot e3Vec v₂ = 0 := by
    have : (vec3Dot e3Vec v₁) ^ 2 + (vec3Dot e3Vec v₂) ^ 2 = 0 := by linarith
    nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
  have he3_eq : e3Vec = vec3Dot e3Vec v₃ • v₃ := by
    simpa [hD1, hD2] using hExp3
  have hv3_eq : v₃ = vec3Dot e3Vec v₃ • e3Vec := by
    calc
      v₃ = (1 : ℝ) • v₃ := (one_smul ℝ v₃).symm
      _ = (vec3Dot e3Vec v₃ ^ 2) • v₃ := by rw [hD3_sq]
      _ = vec3Dot e3Vec v₃ • (vec3Dot e3Vec v₃ • v₃) := by rw [pow_two, mul_smul]
      _ = vec3Dot e3Vec v₃ • e3Vec := by rw [← he3_eq]
  have hDotSmul (x y : Fin 3 → ℝ) (t : ℝ) : vec3Dot x (t • y) = t * vec3Dot x y := by
    simp only [vec3Dot, Pi.smul_apply, smul_eq_mul]; ring
  have hOrth1 : vec3Dot e1Vec v₃ = 0 := by
    rw [hv3_eq, hDotSmul, vec3Dot_e1_e3, mul_zero]
  have hOrth2 : vec3Dot e2Vec v₃ = 0 := by
    rw [hv3_eq, hDotSmul, vec3Dot_e2_e3, mul_zero]
  have hExp1 : e1Vec = vec3Dot e1Vec v₁ • v₁ + vec3Dot e1Vec v₂ • v₂ := by
    simpa [hOrth1] using vec3_onb_expand_local hONB e1Vec
  have hExp2 : e2Vec = vec3Dot e2Vec v₁ • v₁ + vec3Dot e2Vec v₂ • v₂ := by
    simpa [hOrth2] using vec3_onb_expand_local hONB e2Vec
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hExp1]
    rw [map_add, map_smul, map_smul, hc₁', hc₂']
    simp
  · conv_lhs => rw [hExp2]
    rw [map_add, map_smul, map_smul, hc₁', hc₂']
    simp
  · rw [hcKe3]
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hck
  · intro i ⟨j, hij⟩
    have hComp : compOf H hH i = compOf H hH j :=
      (compOf_eq_iff H hH i j).mpr
        (Relation.ReflTransGen.single ⟨fun e => hij (e ▸ hDiag i), hij⟩)
    obtain ⟨h1, h2⟩ := hNoniso (compOf H hH i) i j rfl hComp.symm hij i rfl
    have h1' : F.DK v₁ i = 0 := h1
    have h2' : F.DK v₂ i = 0 := h2
    constructor
    · conv_lhs => rw [hExp1]
      rw [map_add, map_smul, map_smul]
      simp [h1', h2']
    · conv_lhs => rw [hExp2]
      rw [map_add, map_smul, map_smul]
      simp [h1', h2']

omit [Nonempty B] in
private theorem local_col_mul_gate_block (a M_g : Gate) (i j fi fj : M) (Ui Uj : QMat)
    (hi : ∀ r m s, a (r, m) (s, i) = if m = fi then Ui r s else 0)
    (hj : ∀ r m s, a (r, m) (s, j) = if m = fj then Uj r s else 0) :
    ∀ r s : Qubit,
      (aᴴ * M_g * a) (r, i) (s, j) =
        (Uiᴴ * (Matrix.of fun p q => M_g (p, fi) (q, fj)) * Uj) r s := by
  intro r s
  have hRight (p : Qubit) (m : M) :
      (M_g * a) (p, m) (s, j) = ∑ q : Qubit, M_g (p, m) (q, fj) * Uj q s := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    simp [hj q _ s]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_apply, hi, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hRight]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem diag_unitary_mul_pauliZ_diag_traceless (U V : QMat)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hVR : V * Vᴴ = 1)
    (hUV_diag : ∀ r s, r ≠ s → (U * Vᴴ) r s = 0)
    (hZ_diag : ∀ r s, r ≠ s → (U * pauliZ * Vᴴ) r s = 0)
    (hZ_tr : (U * pauliZ * Vᴴ).trace = 0) :
    (U * Vᴴ) 0 0 = (U * Vᴴ) 1 1 := by
  let D := U * Vᴴ
  have hD_unit : Dᴴ * D = 1 := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUL, Matrix.one_mul, hVR]
  have hD_ne (a : Qubit) : D a a ≠ 0 := by
    intro hz
    have h1 := congrFun (congrFun hD_unit a) a
    have h01 : D 0 1 = 0 := hUV_diag 0 1 (by decide)
    have h10 : D 1 0 = 0 := hUV_diag 1 0 (by decide)
    fin_cases a
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq] at h1
      have hz0 : D 0 0 = 0 := hz
      simp [hz0, h10] at h1
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq] at h1
      have hz1 : D 1 1 = 0 := hz
      simp [hz1, h01] at h1
  let Q₀ := U * pauliZ * Uᴴ
  have hQ₀_eq : U * pauliZ * Vᴴ = Q₀ * D := by
    simp only [Q₀, D, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUL, Matrix.one_mul]
  have hQ₀_diag : ∀ r s, r ≠ s → Q₀ r s = 0 := by
    intro r s hrs
    have h0 := hZ_diag r s hrs
    rw [hQ₀_eq] at h0
    have hProd : (Q₀ * D) r s = Q₀ r s * D s s := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · intro k _ hks
        change Q₀ r k * (U * Vᴴ) k s = 0
        rw [hUV_diag k s hks, mul_zero]
      · simp
    rw [hProd] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hD_ne s)
  have hQ₀_tr : Q₀.trace = 0 := by
    rw [show Q₀ = U * pauliZ * Uᴴ from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUL, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, pauliZ]
  have hQ₀_sq : Q₀ * Q₀ = 1 := by
    have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      Q₀ * Q₀ = U * (pauliZ * (Uᴴ * U) * pauliZ) * Uᴴ := by
        simp only [Q₀, Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, hZsq, Matrix.mul_one, hUR]
  have hQ₀_00_ne : Q₀ 0 0 ≠ 0 := by
    intro hz
    have h1 := congrFun (congrFun hQ₀_sq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hQ₀_diag 0 1 (by decide),
      hQ₀_diag 1 0 (by decide), hz] at h1
  have hQ₀_11 : Q₀ 1 1 = -(Q₀ 0 0) := by
    have ht : Q₀ 0 0 + Q₀ 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hQ₀_tr
    linear_combination ht
  rw [hQ₀_eq] at hZ_tr
  have h01 : D 0 1 = 0 := hUV_diag 0 1 (by decide)
  have h10 : D 1 0 = 0 := hUV_diag 1 0 (by decide)
  have hTrExp : (Q₀ * D).trace = Q₀ 0 0 * (D 0 0 - D 1 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hQ₀_diag 0 1 (by decide), hQ₀_diag 1 0 (by decide), h01, h10, hQ₀_11,
      zero_mul, add_zero, zero_add]
    ring
  rw [hTrExp] at hZ_tr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZ_tr).resolve_left hQ₀_00_ne)

include hDiag hNe hKern hSlice hr in
/-- **Unconditional Class-D Large-Component Invariance (Zero `hLarge`, Zero `hNoThree`):**
Every admitted Class-D Alice gate maps every large phase-graph component `compSet d`
onto a large phase-graph component `compSet e`. -/
theorem r3_g16_classD_maps_large_to_large
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S) :
    ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
      a * Qproj (compSet H hH d) * aᴴ = Qproj (compSet H hH e) := by
  have hAL := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hAR := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have hLoc := r3_ge3_g16A_classD_local_on_large_input ctx H hH hDiag hNe hKern hSlice hr
    d hd g a hg ha hG S haS
  have hCols : ∀ i ∈ compSet H hH d, ∃ (fi : M) (Ui : QMat),
      Uiᴴ * Ui = 1 ∧ Ui * Uiᴴ = 1 ∧ ∀ r m s, a (r, m) (s, i) = if m = fi then Ui r s else 0 :=
    fun i hi => haS.1 i (hLoc i hi)
  let f : M → M := fun i => if hi : i ∈ compSet H hH d then (hCols i hi).choose else i
  let U : M → QMat := fun i => if hi : i ∈ compSet H hH d then (hCols i hi).choose_spec.choose else 1
  have hfU (i : M) (hi : i ∈ compSet H hH d) :
      (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1 ∧
        ∀ r m s, a (r, m) (s, i) = if m = f i then U i r s else 0 := by
    have hsp := (hCols i hi).choose_spec.choose_spec
    simpa only [f, U, dif_pos hi] using hsp
  -- `f` is injective on `compSet d`.
  have hfInj : Set.InjOn f (compSet H hH d : Set M) := by
    intro i hi j hj hEq
    by_contra hij
    have hOrth := congrFun (congrFun hAL (0, i)) (0, j)
    rw [Matrix.one_apply_ne (fun h => hij (congrArg Prod.snd h)),
      Matrix.mul_apply, Fintype.sum_prod_type] at hOrth
    have hHi := (hfU i hi).2.2
    have hHj := (hfU j hj).2.2
    have hSimp :
        ∑ r : Qubit, ∑ m : M, aᴴ (0, i) (r, m) * a (r, m) (0, j) =
          ((U i)ᴴ * U j) 0 0 := by
      simp_rw [Matrix.conjTranspose_apply, hHi, hHj, hEq, apply_ite star, star_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    -- Wait: instead use `(U i)ᴴ * U j = 0`, contradicting unitarity of `U i` and `U j`!
    have hZeroMat : (U i)ᴴ * U j = 0 := by
      ext r s
      have hO := congrFun (congrFun hAL (r, i)) (s, j)
      rw [Matrix.one_apply_ne (fun h => hij (congrArg Prod.snd h)),
        Matrix.mul_apply, Fintype.sum_prod_type] at hO
      simp_rw [Matrix.conjTranspose_apply, hHi, hHj, hEq, apply_ite star, star_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hO
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hO
    have hOne := congrArg (fun X : QMat => (U i) * X * (U j)ᴴ) hZeroMat
    simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc] at hOne
    rw [(hfU i hi).2.1, Matrix.one_mul, (hfU j hj).2.1] at hOne
    exact one_ne_zero hOne
  -- `k := g * a` is admitted G16.
  let k := g * a
  have hk : localLiftA k ∈ ctx.G := by
    rw [show k = g * a from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ ha
  have hkG := g16_mul_classD ctx H hH hDiag hNe hKern hSlice hr d hd g a hg ha hG ⟨S, haS⟩ hk
  have hkL := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
  obtain ⟨hd4, _, cK_k, _, ε_k, _, U_out, _, hck_k, _, _, hε_k, _, _, _, _, _, _, hMoveK,
    hPullZK, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd k hk hkG
  -- Apply `r3_g16_xy_cK_DK_zero` to both `g` and `k`.
  let FgPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let Fg := FgPkg.1
  let FkPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk
  let Fk := FkPkg.1
  obtain ⟨hFg_cK1, hFg_cK2, hFg_cK3, _⟩ := r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr d hd g hg hG
  obtain ⟨hFk_cK1, hFk_cK2, _, hFk_DK⟩ := r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr d hd k hk hkG
  have hFg_b : ∀ v, Fg.b v = 0 := by obtain ⟨_,_,_,_,_,_,hb,_,_,_⟩ := hG; exact hb
  have hFk_b : ∀ v, Fk.b v = 0 := by obtain ⟨_,_,_,_,_,_,hb,_,_,_⟩ := hkG; exact hb
  have qb (a : Qubit) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  -- Helper: `gᴴ * (pauliVec v ⊗ 1) * g` is diagonal in Qubit at `(fi, fj)` for `fi ≠ fj`.
  have hMg_diag (v : Fin 3 → ℝ) (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d)
      (hij : i ≠ j) (r s : Qubit) (hrs : r ≠ s) :
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (r, f i) (s, f j) = 0 := by
    have hne : f i ≠ f j := fun h => hij (hfInj hi hj h)
    have hB0 (x y : M) (hxy : x ≠ y) : Fg.B v x y = 0 := by
      rw [Fg.hB, hFg_b v, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
    rcases qb r with rfl | rfl <;> rcases qb s with rfl | rfl
    · exact (hrs rfl).elim
    · rw [← FgPkg.2.2.1 v (f i) (f j)]; exact hB0 (f i) (f j) hne
    · have hHerm : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
          (pauliVec_herm v).eq, Matrix.mul_assoc]
      have he := congrFun (congrFun hHerm.eq (1, f i)) (0, f j)
      rw [Matrix.conjTranspose_apply, ← FgPkg.2.2.1 v (f j) (f i), hB0 (f j) (f i) hne.symm,
        star_zero] at he
      exact he.symm
    · exact (hrs rfl).elim
  -- Helper: trace of `(gᴴ * (pauliVec v ⊗ 1) * g)_{f i, f j}` is `Fg.cK v * H (f i) (f j)`.
  have hMg_tr (v : Fin 3 → ℝ) (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d)
      (hij : i ≠ j) :
      (Matrix.of fun p q => (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (p, f i) (q, f j)).trace =
        (Fg.cK v : ℂ) * H (f i) (f j) := by
    have hne : f i ≠ f j := fun h => hij (hfInj hi hj h)
    have hK := congrFun (congrFun (Fg.hK v) (f i)) (f j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hne, zero_add, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
      ← FgPkg.2.1, ← FgPkg.2.2.2]
    linear_combination hK
  -- Helper: `(kᴴ * (pauliZ ⊗ 1) * k)_{i, j} = (ε_k * cK_k / 2 * H i j) • 1` on `compSet d`.
  have hZk_at (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (r s : Qubit) :
      (kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k) (r, i) (s, j) =
        (1 : QMat) r s * (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) := by
    have hic : compOf H hH i = d := (Finset.mem_filter.mp hi).2
    have hjc : compOf H hH j = d := (Finset.mem_filter.mp hj).2
    have he := congrFun (congrFun hPullZK (r, i)) (s, j)
    have hD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun x : M => if compOf H hH x = d then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = d then (1 : ℂ) else 0) := by
      ext ⟨p, x⟩ ⟨q, y⟩
      by_cases hp : p = q <;> by_cases hx : x = y <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hx]
    rw [hD, Matrix.diagonal_mul, if_pos hic, one_mul] at he
    rw [he]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, hic, hjc,
      and_self, if_true, Complex.ofReal_mul]
    ring
  -- Therefore on every edge `H i j ≠ 0` of `compSet d`, `U i * (U j)ᴴ` is diagonal!
  have hUV_diag_edge (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d)
      (hEdge : H i j ≠ 0) :
      ∀ r s, r ≠ s → (U i * (U j)ᴴ) r s = 0 := by
    have hij : i ≠ j := fun e => hEdge (e ▸ hDiag i)
    let Mz := gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g
    let Bz : QMat := Matrix.of fun p q => Mz (p, f i) (q, f j)
    have hRel : (U i)ᴴ * Bz * U j = (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) • (1 : QMat) := by
      ext r s
      have h1 : (kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k) (r, i) (s, j) =
          (aᴴ * Mz * a) (r, i) (s, j) := by
        simp only [k, Mz, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [local_col_mul_gate_block a Mz i j (f i) (f j) (U i) (U j) (hfU i hi).2.2 (hfU j hj).2.2] at h1
      rw [← h1, hZk_at i j hi hj r s]
      simp [Matrix.smul_apply, mul_comm]
    have hBz : Bz = (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) • (U i * (U j)ᴴ) := by
      have h2 := congrArg (fun X : QMat => U i * X * (U j)ᴴ) hRel
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc,
        (hfU i hi).2.1, Matrix.one_mul] at h2
      rw [Matrix.mul_assoc, (hfU j hj).2.1, Matrix.mul_one] at h2
      exact h2
    have hCoeff : (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) ≠ 0 := by
      refine mul_ne_zero ?_ hEdge
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by rcases hε_k with rfl | rfl <;> norm_num)
        (div_ne_zero hck_k two_ne_zero))
    intro r s hrs
    have h0 : Bz r s = 0 := by
      simpa [Bz, Mz, pauliVec_e3] using hMg_diag e3Vec i j hi hj hij r s hrs
    rw [hBz, Matrix.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hCoeff
  -- Since `compSet d` is connected, `U i * (U j)ᴴ` is diagonal for ALL `i, j ∈ compSet d`!
  have hUV_diag_all (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      ∀ r s, r ≠ s → (U i * (U j)ᴴ) r s = 0 := by
    have hi' : compOf H hH i = d := (Finset.mem_filter.mp hi).2
    have hj' : compOf H hH j = d := (Finset.mem_filter.mp hj).2
    have hPath := (compOf_eq_iff H hH i j).mp (hi'.trans hj'.symm)
    clear hj' hj
    induction hPath with
    | refl =>
      rw [(hfU i hi).2.1]
      intro r s hrs; exact Matrix.one_apply_ne hrs
    | @tail x y hpre hstep ih =>
      have hx : x ∈ compSet H hH d := by
        have hxc := (compOf_eq_iff H hH i x).mpr hpre
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.symm.trans hi'⟩
      have hy : y ∈ compSet H hH d := by
        have hyc := (compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single hstep)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc.symm.trans (Finset.mem_filter.mp hx).2⟩
      have h1 := ih
      have h2 := hUV_diag_edge x y hx hy hstep.2
      have hMul : U i * (U y)ᴴ = (U i * (U x)ᴴ) * (U x * (U y)ᴴ) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U x)ᴴ (U x), (hfU x hx).1, Matrix.one_mul]
      rw [hMul]
      intro r s hrs
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s
      · exact (hrs rfl).elim
      · simp [h1 0 1 (by decide), h2 0 1 (by decide)]
      · simp [h1 1 0 (by decide), h2 1 0 (by decide)]
      · exact (hrs rfl).elim
  -- For `v ∈ {e1Vec, e2Vec}`, whenever `(kᴴ (pauliVec v ⊗ 1) k)_{i, j} ≠ 0` (`i ≠ j` in `compSet d`),
  -- we get `(U i * (U j)ᴴ) 0 0 = (U i * (U j)ᴴ) 1 1`!
  have hXY_eq_diag (v : Fin 3 → ℝ) (hv_cK_g : Fg.cK v = 0) (hv_cK_k : Fk.cK v = 0)
      (hv_DK_k : ∀ x, Active H x → Fk.DK v x = 0)
      (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (hij : i ≠ j)
      (hNZ : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k) (0, i) (0, j) ≠ 0) :
      (U i * (U j)ᴴ) 0 0 = (U i * (U j)ᴴ) 1 1 := by
    have hK := congrFun (congrFun (Fk.hK v) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hij, zero_add, smul_eq_mul, hv_cK_k,
      Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, sub_neg_eq_add] at hK
    have hB0 (x y : M) (hxy : x ≠ y) : Fk.B v x y = 0 := by
      rw [Fk.hB, hFk_b v, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
    let Mv := gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g
    let Bv : QMat := Matrix.of fun p q => Mv (p, f i) (q, f j)
    let c0 : ℂ := Fk.A v i j
    have hc0 : c0 ≠ 0 := by simpa [c0, FkPkg.2.1] using hNZ
    have hRel : (U i)ᴴ * Bv * U j = c0 • pauliZ := by
      ext r s
      have h1 : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k) (r, i) (s, j) =
          (aᴴ * Mv * a) (r, i) (s, j) := by
        simp only [k, Mv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [local_col_mul_gate_block a Mv i j (f i) (f j) (U i) (U j) (hfU i hi).2.2 (hfU j hj).2.2] at h1
      rw [← h1]
      rcases qb r with rfl | rfl <;> rcases qb s with rfl | rfl
      · simp only [c0, pauliZ, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, mul_one]
        exact (FkPkg.2.1 v i j).symm
      · rw [← FkPkg.2.2.1 v i j, hB0 i j hij]; simp [pauliZ]
      · have hHerm : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k).IsHermitian := by
          rw [Matrix.IsHermitian]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
            (pauliVec_herm v).eq, Matrix.mul_assoc]
        have he := congrFun (congrFun hHerm.eq (1, i)) (0, j)
        rw [Matrix.conjTranspose_apply, ← FkPkg.2.2.1 v j i, hB0 j i hij.symm, star_zero] at he
        simpa [pauliZ] using he.symm
      · rw [← FkPkg.2.2.2 v i j]
        have hE : Fk.E v i j = -Fk.A v i j := eq_neg_of_add_eq_zero_left (by linear_combination hK)
        rw [hE]
        simp [c0, pauliZ]
    have hBv : Bv = c0 • (U i * pauliZ * (U j)ᴴ) := by
      have h2 := congrArg (fun X : QMat => U i * X * (U j)ᴴ) hRel
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        (hfU i hi).2.1, Matrix.one_mul] at h2
      rw [Matrix.mul_assoc, Matrix.mul_assoc, (hfU j hj).2.1, Matrix.mul_one] at h2
      simpa only [Matrix.mul_assoc] using h2
    have hZ_diag : ∀ r s, r ≠ s → (U i * pauliZ * (U j)ᴴ) r s = 0 := by
      intro r s hrs
      have h0 : Bv r s = 0 := hMg_diag v i j hi hj hij r s hrs
      rw [hBv, Matrix.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc0
    have hZ_tr : (U i * pauliZ * (U j)ᴴ).trace = 0 := by
      have h0 : Bv.trace = 0 := by
        rw [hMg_tr v i j hi hj hij, hv_cK_g, Complex.ofReal_zero, zero_mul]
      rw [hBv, Matrix.trace_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc0
    exact diag_unitary_mul_pauliZ_diag_traceless (U i) (U j)
      (hfU i hi).1 (hfU i hi).2.1 (hfU j hj).2.1
      (hUV_diag_all i j hi hj) hZ_diag hZ_tr
  -- Define `χ i := (U i * (U i₀)ᴴ) 0 0 * star ((U i * (U i₀)ᴴ) 1 1)` on `compSet d`.
  obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH d
  let V (i : M) : QMat := U i * (U i₀)ᴴ
  let χ (i : M) : ℂ := V i 0 0 * star (V i 1 1)
  have hChi_eq_iff (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      χ i = χ j ↔ (U i * (U j)ᴴ) 0 0 = (U i * (U j)ᴴ) 1 1 := by
    have hVi_unit : (V i)ᴴ * V i = 1 := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (U i)ᴴ (U i), (hfU i hi).1, Matrix.one_mul,
        (hfU i₀ hi₀).2.1]
    have hVj_unit : (V j)ᴴ * V j = 1 := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (U j)ᴴ (U j), (hfU j hj).1, Matrix.one_mul,
        (hfU i₀ hi₀).2.1]
    have hVi_d := hUV_diag_all i i₀ hi hi₀
    have hVj_d := hUV_diag_all j i₀ hj hi₀
    have hUnitEntry (W : QMat) (hW : Wᴴ * W = 1) (hWd : ∀ r s, r ≠ s → W r s = 0) (a : Qubit) :
        star (W a a) * W a a = 1 := by
      have h1 := congrFun (congrFun hW a) a
      fin_cases a <;>
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hWd 0 1 (by decide), hWd 1 0 (by decide)] using h1
    have hVi0 := hUnitEntry (V i) hVi_unit hVi_d 0
    have hVi1 := hUnitEntry (V i) hVi_unit hVi_d 1
    have hVj0 := hUnitEntry (V j) hVj_unit hVj_d 0
    have hVj1 := hUnitEntry (V j) hVj_unit hVj_d 1
    have hProd : U i * (U j)ᴴ = V i * (V j)ᴴ := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (U i₀)ᴴ (U i₀), (hfU i₀ hi₀).1, Matrix.one_mul]
    have hE0 : (U i * (U j)ᴴ) 0 0 = V i 0 0 * star (V j 0 0) := by
      have h01 : V i 0 1 = 0 := hVi_d 0 1 (by decide)
      rw [hProd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, h01, zero_mul, add_zero]
    have hE1 : (U i * (U j)ᴴ) 1 1 = V i 1 1 * star (V j 1 1) := by
      have h10 : V i 1 0 = 0 := hVi_d 1 0 (by decide)
      rw [hProd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, h10, zero_mul, zero_add]
    rw [hE0, hE1]
    constructor
    · intro hEq
      have h1 : V i 0 0 * star (V i 1 1) = V j 0 0 * star (V j 1 1) := hEq
      calc
        V i 0 0 * star (V j 0 0)
            = (V i 0 0 * star (V i 1 1)) * (V i 1 1 * star (V j 0 0)) := by
                linear_combination -(V i 0 0 * star (V j 0 0)) * hVi1
        _ = (V j 0 0 * star (V j 1 1)) * (V i 1 1 * star (V j 0 0)) := by rw [h1]
        _ = V i 1 1 * star (V j 1 1) := by
                linear_combination (V i 1 1 * star (V j 1 1)) * hVj0
    · intro hEq
      calc
        V i 0 0 * star (V i 1 1)
            = (V i 0 0 * star (V j 0 0)) * (V j 0 0 * star (V i 1 1)) := by
                linear_combination -(V i 0 0 * star (V i 1 1)) * hVj0
        _ = (V i 1 1 * star (V j 1 1)) * (V j 0 0 * star (V i 1 1)) := by rw [hEq]
        _ = V j 0 0 * star (V j 1 1) := by
                linear_combination (V j 0 0 * star (V j 1 1)) * hVi1
  -- Show `χ i = χ j` for every edge `H i j ≠ 0` in `compSet d` via `X_k * Y_k = i • Z_k`!
  have hChi_edge (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d)
      (hEdge : H i j ≠ 0) : χ i = χ j := by
    by_contra hNeChi
    let Xk : Gate := kᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * k
    let Yk : Gate := kᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * k
    let Zk : Gate := kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k
    have hCommK (P : QMat) :
        Qproj (compSet H hH d) * (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k) =
          (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k) * Qproj (compSet H hH d) := by
      rw [component_projection_eq H hH d] at hMoveK
      have hMoveK' : k * Qproj (compSet H hH d) * kᴴ = Qproj U_out := hMoveK
      have hPullP : kᴴ * Qproj U_out * k = Qproj (compSet H hH d) := by
        rw [← hMoveK']
        calc
          kᴴ * (k * Qproj (compSet H hH d) * kᴴ) * k
              = (kᴴ * k) * Qproj (compSet H hH d) * (kᴴ * k) := by simp only [Matrix.mul_assoc]
          _ = Qproj (compSet H hH d) := by rw [hkL, Matrix.one_mul, Matrix.mul_one]
      have hCommU : Qproj U_out * (P ⊗ₖ (1 : CMatrix M M)) = (P ⊗ₖ (1 : CMatrix M M)) * Qproj U_out := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      calc
        Qproj (compSet H hH d) * (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k)
            = (kᴴ * Qproj U_out * k) * (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k) := by rw [hPullP]
        _ = kᴴ * (Qproj U_out * (P ⊗ₖ (1 : CMatrix M M))) * k := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc k kᴴ,
                localLiftA_unitary_right k (ctx.hG_unit _ hk).2, Matrix.one_mul]
        _ = kᴴ * ((P ⊗ₖ (1 : CMatrix M M)) * Qproj U_out) * k := by rw [hCommU]
        _ = (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k) * (kᴴ * Qproj U_out * k) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc k kᴴ,
                localLiftA_unitary_right k (ctx.hG_unit _ hk).2, Matrix.one_mul]
        _ = _ := by rw [hPullP]
    have hOutZero (P : QMat) (x y : M) (hx : x ∈ compSet H hH d) (hy : y ∉ compSet H hH d)
        (r s : Qubit) : (kᴴ * (P ⊗ₖ (1 : CMatrix M M)) * k) (r, x) (s, y) = 0 := by
      have he := congrFun (congrFun (hCommK P) (r, x)) (s, y)
      rw [kronecker_support_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        if_pos hx, if_neg hy, one_mul, mul_zero] at he
      exact he
    have hXY_prod : Xk * Yk = Complex.I • Zk := by
      have hkR := localLiftA_unitary_right k (ctx.hG_unit _ hk).2
      calc
        Xk * Yk = kᴴ * ((pauliX ⊗ₖ (1 : CMatrix M M)) * (k * kᴴ) *
            (pauliY ⊗ₖ (1 : CMatrix M M))) * k := by simp only [Xk, Yk, Matrix.mul_assoc]
        _ = kᴴ * ((pauliX * pauliY) ⊗ₖ (1 : CMatrix M M)) * k := by
              rw [hkR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = Complex.I • Zk := by
              rw [pauliX_mul_pauliY, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    have hZeroBlock (v : Fin 3 → ℝ) (hv_cK_g : Fg.cK v = 0) (hv_cK_k : Fk.cK v = 0)
        (hv_DK_k : ∀ x, Active H x → Fk.DK v x = 0)
        (x y : M) (hx : x ∈ compSet H hH d) (hy : y ∈ compSet H hH d)
        (hNeXY : χ x ≠ χ y) (r s : Qubit) :
        (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k) (r, x) (s, y) = 0 := by
      have hxy : x ≠ y := fun e => hNeXY (congrArg χ e)
      have h00 : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k) (0, x) (0, y) = 0 := by
        by_contra hnz
        exact hNeXY ((hChi_eq_iff x y hx hy).mpr
          (hXY_eq_diag v hv_cK_g hv_cK_k hv_DK_k x y hx hy hxy hnz))
      have hB0 (u w : M) (huw : u ≠ w) : Fk.B v u w = 0 := by
        rw [Fk.hB, hFk_b v, zero_smul, add_zero, Matrix.diagonal_apply_ne _ huw]
      have hK := congrFun (congrFun (Fk.hK v) x) y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hxy, zero_add, smul_eq_mul, hv_cK_k,
        Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul, sub_neg_eq_add] at hK
      rcases qb r with rfl | rfl <;> rcases qb s with rfl | rfl
      · exact h00
      · rw [← FkPkg.2.2.1 v x y]; exact hB0 x y hxy
      · have hHerm : (kᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * k).IsHermitian := by
          rw [Matrix.IsHermitian]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
            (pauliVec_herm v).eq, Matrix.mul_assoc]
        have he := congrFun (congrFun hHerm.eq (1, x)) (0, y)
        rw [Matrix.conjTranspose_apply, ← FkPkg.2.2.1 v y x, hB0 y x hxy.symm, star_zero] at he
        exact he.symm
      · rw [← FkPkg.2.2.2 v x y]
        rw [← FkPkg.2.1 v x y] at h00
        linear_combination hK - h00
    have hProd0 : (Xk * Yk) (0, i) (0, j) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro m _
      dsimp only [Xk, Yk]
      by_cases hm : m ∈ compSet H hH d
      · by_cases h1 : χ i = χ m
        · have h2 : χ m ≠ χ j := fun e => hNeChi (h1.trans e)
          have hz := hZeroBlock e2Vec hFg_cK2 hFk_cK2 (fun x hx => (hFk_DK x hx).2) m j hm hj h2 r 0
          rw [pauliVec_e2] at hz
          rw [hz, mul_zero]
        · have hz := hZeroBlock e1Vec hFg_cK1 hFk_cK1 (fun x hx => (hFk_DK x hx).1) i m hi hm h1 0 r
          rw [pauliVec_e1] at hz
          rw [hz, zero_mul]
      · rw [hOutZero pauliX i m hi hm 0 r, zero_mul]
    rw [hXY_prod, Matrix.smul_apply, smul_eq_mul] at hProd0
    change Complex.I * (kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k) (0, i) (0, j) = 0 at hProd0
    rw [hZk_at i j hi hj 0 0, Matrix.one_apply_eq, one_mul] at hProd0
    have hCoeff : Complex.I * (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (mul_ne_zero ?_ hEdge)
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by rcases hε_k with rfl | rfl <;> norm_num)
        (div_ne_zero hck_k two_ne_zero))
    exact hCoeff hProd0
  -- Hence every edge `H i j ≠ 0` in `compSet d` maps to an edge `H (f i) (f j) ≠ 0`!
  have hEdgeMap (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d)
      (hEdge : H i j ≠ 0) : H (f i) (f j) ≠ 0 := by
    have hij : i ≠ j := fun e => hEdge (e ▸ hDiag i)
    have hEqDiag : (U i * (U j)ᴴ) 0 0 = (U i * (U j)ᴴ) 1 1 :=
      (hChi_eq_iff i j hi hj).mp (hChi_edge i j hi hj hEdge)
    have hUV_unit : (U i * (U j)ᴴ)ᴴ * (U i * (U j)ᴴ) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U i)ᴴ (U i), (hfU i hi).1, Matrix.one_mul, (hfU j hj).2.1]
    have hD0_ne : (U i * (U j)ᴴ) 0 0 ≠ 0 := by
      let D := U i * (U j)ᴴ
      change D 0 0 ≠ 0
      intro hz
      have h1 := congrFun (congrFun (show Dᴴ * D = 1 from hUV_unit) 0) 0
      have h10 : D 1 0 = 0 := hUV_diag_all i j hi hj 1 0 (by decide)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq] at h1
      simp [hz, h10] at h1
    have hTrUV : (U i * (U j)ᴴ).trace ≠ 0 := by
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, ← hEqDiag]
      exact mul_ne_zero two_ne_zero hD0_ne |> fun h => by simpa [two_mul] using h
    let Mz := gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g
    let Bz : QMat := Matrix.of fun p q => Mz (p, f i) (q, f j)
    have hRel : (U i)ᴴ * Bz * U j = (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) • (1 : QMat) := by
      ext r s
      have h1 : (kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * k) (r, i) (s, j) =
          (aᴴ * Mz * a) (r, i) (s, j) := by
        simp only [k, Mz, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [local_col_mul_gate_block a Mz i j (f i) (f j) (U i) (U j) (hfU i hi).2.2 (hfU j hj).2.2] at h1
      rw [← h1, hZk_at i j hi hj r s]
      simp [Matrix.smul_apply, mul_comm]
    have hBz : Bz = (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) • (U i * (U j)ᴴ) := by
      have h2 := congrArg (fun X : QMat => U i * X * (U j)ᴴ) hRel
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc,
        (hfU i hi).2.1, Matrix.one_mul] at h2
      rw [Matrix.mul_assoc, (hfU j hj).2.1, Matrix.mul_one] at h2
      exact h2
    have hTrEq : (Fg.cK e3Vec : ℂ) * H (f i) (f j) =
        (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) * (U i * (U j)ᴴ).trace := by
      have h1 := hMg_tr e3Vec i j hi hj hij
      rw [pauliVec_e3] at h1
      change Bz.trace = _ at h1
      rw [← h1, hBz, Matrix.trace_smul, smul_eq_mul]
    intro h0
    rw [h0, mul_zero] at hTrEq
    have hCoeff : (((ε_k * (cK_k / 2) : ℝ) : ℂ) * H i j) ≠ 0 := by
      refine mul_ne_zero ?_ hEdge
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by rcases hε_k with rfl | rfl <;> norm_num)
        (div_ne_zero hck_k two_ne_zero))
    exact mul_ne_zero hCoeff hTrUV hTrEq.symm
  -- Therefore `T := (compSet d).image f` is contained in a single component `e := compOf (f i₀)`.
  let T : Finset M := (compSet H hH d).image f
  let e : GraphComp H hH := compOf H hH (f i₀)
  have hSub : T ⊆ compSet H hH e := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hPath := (compOf_eq_iff H hH i₀ i).mp
      ((Finset.mem_filter.mp hi₀).2.trans (Finset.mem_filter.mp hi).2.symm)
    have hImgComp : compOf H hH (f i₀) = compOf H hH (f i) := by
      clear hi hy
      induction hPath with
      | refl => rfl
      | @tail x z hpre hstep ih =>
        have hx : x ∈ compSet H hH d := by
          have hxc := (compOf_eq_iff H hH i₀ x).mpr hpre
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.symm.trans (Finset.mem_filter.mp hi₀).2⟩
        have hz : z ∈ compSet H hH d := by
          have hzc := (compOf_eq_iff H hH x z).mpr (Relation.ReflTransGen.single hstep)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc.symm.trans (Finset.mem_filter.mp hx).2⟩
        have hEf := hEdgeMap x z hx hz hstep.2
        have hNeF : f x ≠ f z := fun he => hEf (he ▸ hDiag (f x))
        exact ih.trans ((compOf_eq_iff H hH (f x) (f z)).mpr
          (Relation.ReflTransGen.single ⟨hNeF, hEf⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hImgComp.symm⟩
  have hTcard : T.card = 4 := by
    rw [Finset.card_image_of_injOn hfInj, hd4]
  have heGe3 : 3 ≤ (compSet H hH e).card := by
    have hLe := Finset.card_le_card hSub
    omega
  have he4 : (compSet H hH e).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice e heGe3 g hg hG).1
  have hTeq : T = compSet H hH e := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨e, heGe3, ?_⟩
  rw [← hTeq]
  ext ⟨r, x⟩ ⟨s, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hLeft (p : Qubit) (i : M) :
      (a * Qproj (compSet H hH d)) (r, x) (p, i) =
        if i ∈ compSet H hH d then (if x = f i then U i r p else 0) else 0 := by
    rw [kronecker_support_diagonal, Matrix.mul_diagonal]
    dsimp only
    by_cases hi : i ∈ compSet H hH d
    · rw [if_pos hi, if_pos hi, mul_one, (hfU i hi).2.2]
    · rw [if_neg hi, if_neg hi, mul_zero]
  simp_rw [hLeft, Matrix.conjTranspose_apply]
  by_cases hx : x ∈ T
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hTerm (p : Qubit) (j : M) :
        (if j ∈ compSet H hH d then (if f i = f j then U j r p else 0) else 0) *
          star (a (s, y) (p, j)) =
        if j = i then U i r p * star (if y = f i then U i s p else 0) else 0 := by
      by_cases hji : j = i
      · subst j; simp [hi, (hfU i hi).2.2]
      · by_cases hj : j ∈ compSet H hH d
        · have hne : f i ≠ f j := fun h => hji (hfInj hi hj h).symm
          simp [hj, hne, hji]
        · simp [hj, hji]
    simp_rw [hTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hy : y = f i
    · subst y
      have hU := congrFun (congrFun (hfU i hi).2.1 r) s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hU
      rw [kronecker_support_diagonal, Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst s; simpa [hx] using hU
      · simpa [hrs] using hU
    · have hne : (r, f i) ≠ (s, y) := fun h => hy (congrArg Prod.snd h).symm
      rw [kronecker_support_diagonal, Matrix.diagonal_apply_ne _ hne]
      simp [hy]
  · have hZero (p : Qubit) (j : M) :
        (if j ∈ compSet H hH d then (if x = f j then U j r p else 0) else 0) *
          star (a (s, y) (p, j)) = 0 := by
      by_cases hj : j ∈ compSet H hH d
      · have hne : x ≠ f j := fun h => hx (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
        simp [hj, hne]
      · simp [hj]
    simp only [hZero, Finset.sum_const_zero, kronecker_support_diagonal, Matrix.diagonal_apply]
    by_cases he : (r, x) = (s, y)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      simp [hx]
    · simp [he]

include hDiag hNe hKern hSlice hr in
/-- **Unconditional `AliceOrbit` Shape Classification (Zero `hLarge`, Zero `hNoThree`):**
Every `AliceOrbit` support `S` is either a large phase-graph component or a 2-edge
matching of some large component's weight. -/
theorem r3_g16_alice_orbit_shape_uncond
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    {S : Finset M} (hS : AliceOrbit ctx H hH S) :
    (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ S = compSet H hH d) ∨
      ∃ (d : GraphComp H hH) (r : M), 3 ≤ (compSet H hH d).card ∧
        r ∈ compSet H hH d ∧ Matching H hH (largeWeight H hH d r) S := by
  obtain ⟨d, hd, a, ha, hMove⟩ := hS
  obtain ⟨r, hrd⟩ := compSet_nonempty H hH d
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd a ha with hDa | hGa
  · have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
      (fun v => (hDa v).1) (fun v => (hDa v).2)).1
    obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
      d hd g a hg ha hG _ hU
    exact Or.inl ⟨e, he, coordinate_support_injective (hMove.symm.trans hE)⟩
  · obtain ⟨T, hT, hShape⟩ :=
      g16_image_shape ctx H hH hDiag hNe hKern hSlice hr d hd r hrd a ha hGa
    rw [coordinate_support_injective (hMove.symm.trans hT)]
    exact hShape.imp id (fun hm => ⟨d, r, hd, hrd, hm⟩)

include hH hDiag hNe hKern hSlice hr in
/-- Every vertex in an `AliceOrbit` support is active (`Active H i`), unconditionally
without `hLarge` or `hNoThree`. -/
theorem r3_g16_alice_orbit_all_active
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    {S : Finset M} (hS : AliceOrbit ctx H hH S) :
    ∀ i ∈ S, Active H i := by
  rcases r3_g16_alice_orbit_shape_uncond ctx H hH hDiag hNe hKern hSlice hr g hg hG hS with
    ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, hm⟩
  · intro i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
    by_contra hIso
    have h0 : ∀ j, H i j = 0 := fun j => by by_contra h; exact hIso ⟨j, h⟩
    have hic : compOf H hH i = d := (Finset.mem_filter.mp hi).2
    have he := congrFun (congrFun hSq i) i
    simp [Matrix.mul_apply, hic, h0] at he
  · obtain ⟨i₁, j₁, i₂, j₂, ⟨h1, hs1, _⟩, ⟨h2, hs2, _⟩, _, rfl⟩ := hm
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rw [← hs1] at h
      have hxc : compOf H hH x = compOf H hH i₁ := (Finset.mem_filter.mp h).2
      rw [hs1] at h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨j₁, h1⟩
      · rw [Finset.mem_singleton.mp h']; exact ⟨i₁, herm_entry_ne_zero H hH i₁ j₁ h1⟩
    · rw [← hs2] at h
      rw [hs2] at h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨j₂, h2⟩
      · rw [Finset.mem_singleton.mp h']; exact ⟨i₂, herm_entry_ne_zero H hH i₂ j₂ h2⟩

include hDiag hNe hKern hSlice hr in
/-- Whenever `g` maps every large component to a large component (allowing arbitrarily
many equal-weight 2-vertex components and arbitrarily many isolated spectators),
every `AliceOrbit` support is a large component. -/
theorem r3_g16_alice_orbit_all_large_of_largeImage
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hLargeImg : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
        g * Qproj (compSet H hH d) * gᴴ = Qproj (compSet H hH e))
    {S : Finset M} (hS : AliceOrbit ctx H hH S) :
    ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧ S = compSet H hH e := by
  let Large := {d : GraphComp H hH // 3 ≤ (compSet H hH d).card}
  haveI : Finite (GraphComp H hH) :=
    Finite.of_surjective (compOf H hH) (fun c =>
      let hne := compSet_nonempty H hH c
      ⟨hne.choose, (Finset.mem_filter.mp hne.choose_spec).2⟩)
  let φ : Large → Large := fun d => ⟨(hLargeImg d.1 d.2).choose, (hLargeImg d.1 d.2).choose_spec.1⟩
  have hφ_move (d : Large) :
      g * Qproj (compSet H hH d.1) * gᴴ = Qproj (compSet H hH (φ d).1) :=
    (hLargeImg d.1 d.2).choose_spec.2
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ hEq
    have h1 : g * Qproj (compSet H hH d₁.1) * gᴴ = g * Qproj (compSet H hH d₂.1) * gᴴ := by
      rw [hφ_move d₁, hφ_move d₂, hEq]
    have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have h2 : Qproj (compSet H hH d₁.1) = Qproj (compSet H hH d₂.1) := by
      have h3 := congrArg (fun X : Gate => gᴴ * X * g) h1
      dsimp only at h3
      have hSide (S : Finset M) : gᴴ * (g * Qproj S * gᴴ) * g = Qproj S := by
        calc
          gᴴ * (g * Qproj S * gᴴ) * g = (gᴴ * g) * Qproj S * (gᴴ * g) := by
              simp only [Matrix.mul_assoc]
          _ = Qproj S := by rw [hgL, Matrix.one_mul, Matrix.mul_one]
      rw [hSide, hSide] at h3
      exact h3
    exact Subtype.ext (comp_projector_injective H hH h2)
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  obtain ⟨d, hd, a, ha, hMove⟩ := hS
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd a ha with hDa | hGa
  · have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
      (fun v => (hDa v).1) (fun v => (hDa v).2)).1
    obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
      d hd g a hg ha hG _ hU
    exact ⟨e, he, coordinate_support_injective (hMove.symm.trans hE)⟩
  · obtain ⟨d', hd'⟩ := hφ_surj ⟨d, hd⟩
    have hd'_eq : (φ d').1 = d := congrArg Subtype.val hd'
    have hPre : g * Qproj (compSet H hH d'.1) * gᴴ = Qproj (compSet H hH d) := by
      have hm := hφ_move d'
      rw [hd'_eq] at hm
      exact hm
    have hag : localLiftA (a * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ ha _ hg
    obtain ⟨U, hU⟩ := r3_ge3_g16A_pair_is_splitOrLocal ctx H hH hDiag hNe hKern hSlice hr
      g hg hG d hd a ha hGa
    obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
      d'.1 d'.2 g (a * g) hg hag hG U hU
    have hEq : (a * g) * Qproj (compSet H hH d'.1) * (a * g)ᴴ = Qproj S := by
      rw [Matrix.conjTranspose_mul]
      calc
        a * g * Qproj (compSet H hH d'.1) * (gᴴ * aᴴ)
            = a * (g * Qproj (compSet H hH d'.1) * gᴴ) * aᴴ := by
                simp only [Matrix.mul_assoc]
        _ = a * Qproj (compSet H hH d) * aᴴ := by rw [hPre]
        _ = Qproj S := hMove
    exact ⟨e, he, coordinate_support_injective (hEq.symm.trans hE)⟩

end UnconditionalClassD

/-! ## Section 2: Zero-Coherence Bob-Intertwined Z-Conjugation & Cross-Order Clock Alignment -/

section IntertwiningAndClock

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

omit [Nonempty B] in
/-- **Zero-Coherence Bob-Intertwined `Z`-Conjugation Identity:**
For any monomial Bob gate `b` (with arbitrary sitewise unitaries `V i`) and any Alice
gate `q` mapping a support `C` to `S` (`q * Qproj C * qᴴ = Qproj S`), conjugating
`(pauliZ ⊗ 1) ⊗ 1` by `W := (localLiftA q)ᴴ * localLiftB b * localLiftA q` acts purely
on `C` as `localLiftA (qᴴ * (pauliZ ⊗ 1) * q)` intertwined with `b`, independent of
coherence across components. -/
theorem r3_g16_monomial_bob_intertwines_Z_on_large
    (q b : Gate) (hqL : qᴴ * q = 1) (hbL : bᴴ * b = 1)
    (C S : Finset M) (hMove : q * Qproj C * qᴴ = Qproj S)
    (π : M ≃ M) (V : M → QMat)
    (hCols : ∀ p j r i, b (p, j) (r, i) = if j = π i then V i p r else 0)
    (D_B : QMat) (hD_comm : ∀ i ∈ S, (V i)ᴴ * D_B * V i = 1) :
    let W : WMat := localLiftB b * localLiftA q
    Wᴴ * ((pauliZ ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * W * Wproj C =
      (((localLiftA q)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * localLiftA q)) * Wproj C := by
  dsimp only
  have hCommB : localLiftB b * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) =
      ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * localLiftB b := by
    ext ⟨⟨a, p⟩, j⟩ ⟨⟨c, r⟩, i⟩
    simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, pauliZ, Matrix.one_apply]
    fin_cases a <;> fin_cases c <;> simp
  have hB_pull_S :
      (localLiftB b)ᴴ * (((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * localLiftB b * Wproj S =
        Wproj S := by
    ext ⟨⟨a, p⟩, i⟩ ⟨⟨c, r⟩, j⟩
    have hD : Wproj S = Matrix.diagonal (fun x : Whole M => if x.2 ∈ S then (1 : ℂ) else 0) := by
      ext ⟨u, x⟩ ⟨v, y⟩
      by_cases hu : u = v <;> by_cases hx : x = y <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, hu, hx]
    rw [hD, Matrix.mul_diagonal]
    by_cases hj : j ∈ S
    · rw [if_pos hj, mul_one]
      have hRight (u : Qubit) (v : Qubit) (m : M) :
          ((((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) ((u, v), m) ((c, r), j) =
            if u = c ∧ m = π j then (D_B * V j) v r else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hInner (p : Path) :
            ∑ k : M, (((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) ((u, v), m) (p, k) *
              localLiftB b (p, k) ((c, r), j) =
            if u = c ∧ m = π j ∧ p.1 = u then D_B v p.2 * V j p.2 r else 0 := by
          rw [Finset.sum_eq_single (π j)]
          · rcases p with ⟨p1, p2⟩
            by_cases huc : u = c
            · subst c
              by_cases hm : m = π j
              · subst m
                by_cases hp : p1 = u
                · subst p1; simp [Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols]
                · simp [Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols, hp]
              · simp [Matrix.kroneckerMap_apply, hm]
            · by_cases hp : p1 = c
              · subst p1; simp [Matrix.kroneckerMap_apply, huc]
              · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hp, huc]
          · intro k _ hk
            rcases p with ⟨p1, p2⟩
            have h0 : localLiftB b ((p1, p2), k) ((c, r), j) = 0 := by
              simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hCols, hk]
            rw [h0, mul_zero]
          · simp
        simp_rw [hInner]
        by_cases huc : u = c
        · subst c
          by_cases hm : m = π j
          · subst m
            rw [if_pos ⟨rfl, rfl⟩, Fintype.sum_prod_type, Finset.sum_eq_single u]
            · simp [Matrix.mul_apply]
            · intro x _ hx; simp [hx]
            · simp
          · rw [if_neg (fun h => hm h.2)]
            simp [hm]
        · rw [if_neg (fun h => huc h.1)]
          simp [huc]
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      have hOuter (qPath : Path) :
          ∑ m : M, (localLiftB b)ᴴ ((a, p), i) (qPath, m) *
              ((((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) (qPath, m) ((c, r), j) =
            if a = c ∧ i = j ∧ qPath.1 = a then star (V i qPath.2 p) * (D_B * V j) qPath.2 r else 0 := by
        rw [Finset.sum_eq_single (π j)]
        · rcases qPath with ⟨q1, q2⟩
          rw [hRight q1 q2 (π j), Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
            hCols]
          by_cases hac : a = c
          · subst c
            by_cases hij : i = j
            · subst j
              by_cases hq1 : q1 = a <;> simp [hq1]
            · have hpi : π j ≠ π i := fun h => hij (π.injective h).symm
              simp [hij, hpi]
          · by_cases hq1 : q1 = a
            · subst q1; simp [hac]
            · simp [hac, hq1]
        · intro m _ hm
          rcases qPath with ⟨q1, q2⟩
          rw [hRight q1 q2 m, if_neg (fun h => hm h.2), mul_zero]
        · simp
      simp_rw [hOuter]
      by_cases hac : a = c
      · subst c
        by_cases hij : i = j
        · subst j
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · have hEq : (∑ y : Qubit, if a = a ∧ i = i ∧ a = a then star (V i y p) * (D_B * V i) y r else 0) =
                ((V i)ᴴ * D_B * V i) p r := by
              rw [Matrix.mul_assoc]
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [hEq, hD_comm i hj]
            by_cases hpr : p = r
            · subst r; simp [hj]
            · simp [hpr]
          · intro x _ hx; simp [hx]
          · simp
        · simp [hij]
      · simp [hac]
    · rw [if_neg hj, mul_zero, Matrix.diagonal_apply]
      by_cases he : ((a, p), i) = ((c, r), j)
      · rw [he, if_pos rfl, if_neg hj]
      · simp [he]
  have hQ_move : localLiftA q * Wproj C = Wproj S * localLiftA q := by
    have hW : localLiftA q * Wproj C * (localLiftA q)ᴴ = Wproj S :=
      whole_siteA_transport q C S hMove
    rw [← hW, Matrix.mul_assoc (localLiftA q * Wproj C),
      HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, hqL, localLiftA_one, Matrix.mul_one]
  have hZ_split : ((pauliZ ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M) : WMat) =
      ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * (((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hB_comm_Z : (localLiftB b)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) =
      ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * (localLiftB b)ᴴ := by
    have hU : localLiftB b * (localLiftB b)ᴴ = 1 := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftB_mul, mul_eq_one_comm.mp hbL, localLiftB_one]
    have hUL : (localLiftB b)ᴴ * localLiftB b = 1 := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftB_mul, hbL, localLiftB_one]
    calc
      (localLiftB b)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M))
          = (localLiftB b)ᴴ * (((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) *
              (localLiftB b)ᴴ := by simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = (localLiftB b)ᴴ * (localLiftB b * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M))) *
              (localLiftB b)ᴴ := by rw [hCommB]
      _ = _ := by simp only [← Matrix.mul_assoc, hUL, Matrix.one_mul]
  calc
    (localLiftB b * localLiftA q)ᴴ * ((pauliZ ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) *
        (localLiftB b * localLiftA q) * Wproj C
        = (localLiftA q)ᴴ * ((localLiftB b)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M))) *
            (((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * localLiftB b * (localLiftA q * Wproj C) := by
            rw [Matrix.conjTranspose_mul, hZ_split]; simp only [Matrix.mul_assoc]
    _ = (localLiftA q)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) *
            ((localLiftB b)ᴴ * (((1 : QMat) ⊗ₖ D_B) ⊗ₖ (1 : CMatrix M M)) * localLiftB b * Wproj S) *
            localLiftA q := by
            rw [hQ_move, hB_comm_Z]; simp only [Matrix.mul_assoc]
    _ = (localLiftA q)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) *
            (Wproj S * localLiftA q) := by
            rw [hB_pull_S]; simp only [Matrix.mul_assoc]
    _ = (localLiftA q)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) *
            (localLiftA q * Wproj C) := by rw [← hQ_move]
    _ = ((localLiftA q)ᴴ * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * localLiftA q) * Wproj C := by
            simp only [Matrix.mul_assoc]

end IntertwiningAndClock

/-! ## Section 3: Mixed-Size Equatorial-B Active-Split Exclusion on Any Large-to-Large Image Pair
(Zero `hLarge`, Zero `hTwo`, Zero `hNoThree`, arbitrary 2-vertex components & isolated spectators) -/

section MixedEquatorialSplit

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern hSlice in
/-- **Unconditional G16 Pauli–`ω` Contraction (Zero `Active H` / `hLarge` condition):**
For EVERY pair `k ≠ l` (active or isolated!), contracting `ctx.ω.matrix` with the
G16 phase-probe operator `gᴴ * (P ⊗ 1) * g` yields `σ s r * (κ * H k l)`. -/
private theorem g16_pauli_omega_contraction_uncond
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ (P : QMat) (κ : ℂ), κ ≠ 0 ∧
      ∀ (k l : M), k ≠ l → ∀ (r s : Qubit),
        ∑ a : Qubit, ∑ d : Qubit,
          ctx.ω.matrix (d, s) (a, r) * (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (d, l) =
            reducedA_r3 ctx.swap.ω.matrix s r * (κ * H k l) := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  obtain ⟨v₁, v₂, v₃, _, _, _, hbAll, hc₃, _, _⟩ := hG
  refine ⟨pauliVec v₃, ((F.cK v₃ / 2 : ℝ) : ℂ),
    Complex.ofReal_ne_zero.mpr (div_ne_zero hc₃ two_ne_zero), ?_⟩
  intro k l hkl r s
  have hB0 (x y : M) (hxy : x ≠ y) : F.B v₃ x y = 0 := by
    rw [F.hB, hbAll v₃, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
  have h01 : (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (0, k) (1, l) = 0 := by
    rw [← Fpkg.2.2.1 v₃ k l]; exact hB0 k l hkl
  have h10 : (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (1, k) (0, l) = 0 := by
    have hHerm : (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        (pauliVec_herm v₃).eq, Matrix.mul_assoc]
    have he := congrFun (congrFun hHerm.eq (1, k)) (0, l)
    rw [Matrix.conjTranspose_apply, ← Fpkg.2.2.1 v₃ l k, hB0 l k hkl.symm, star_zero] at he
    exact he.symm
  have hSumAE :
      (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (0, k) (0, l) +
        (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (1, k) (1, l) =
      (F.cK v₃ : ℂ) * H k l := by
    have hK := congrFun (congrFun (F.hK v₃) k) l
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hkl, zero_add, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
    rw [← Fpkg.2.1 v₃ k l, ← Fpkg.2.2.2 v₃ k l]
    linear_combination hK
  have hEqω : ctx.ω.matrix (0, s) (0, r) = ctx.ω.matrix (1, s) (1, r) :=
    equatorial_A_diagonal_blocks_equal ctx.ω.matrix hSlice s r
  have hSig : reducedA_r3 ctx.swap.ω.matrix s r = 2 * ctx.ω.matrix (0, s) (0, r) := by
    change ∑ a : Qubit, ctx.ω.matrix (a, s) (a, r) = _
    rw [Fin.sum_univ_two, ← hEqω]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h01, h10, mul_zero, mul_zero,
    add_zero, zero_add, ← hEqω, ← mul_add, hSumAE, hSig]
  push_cast
  ring

/-- Exact evaluation of `weightedBusEffect` for `W = localLiftA g * localLiftB b` on
two distinct packets of an `ActiveSplitPacketChart`, requiring zero `Active H` condition. -/
private theorem active_split_probe_formula
    (g b : Gate) (S : Set M) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (P O : QMat) (κ : ℂ)
    (hContr : ∀ (k l : M), k ≠ l → ∀ (r s : Qubit),
      ∑ a : Qubit, ∑ d : Qubit,
        ctx.ω.matrix (d, s) (a, r) * (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (d, l) =
          reducedA_r3 ctx.swap.ω.matrix s r * (κ * H k l))
    (p q : Packet) (hpq : p ≠ q) (e f : Qubit) :
    let W := localLiftA g * localLiftB b
    weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W)
      (chart.input (p, e)).val (chart.input (q, f)).val =
    O e f * ∑ r : Qubit, ∑ s : Qubit,
      star (chart.weight p e r) * (κ * H (chart.output (p, r)) (chart.output (q, s))) *
        chart.weight q f s * reducedA_r3 ctx.swap.ω.matrix s r := by
  dsimp only
  let G := localLiftA g
  let U := localLiftB b
  have hCol (t : Packet) (c_in r x : Qubit) (v : Path) (m : M) :
      U (v, m) ((x, r), (chart.input (t, c_in)).val) =
        if v = (x, c_in) ∧ m = chart.output (t, r) then chart.weight t c_in r else 0 := by
    rcases v with ⟨v1, v2⟩
    simp only [U, HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column, Prod.mk.injEq]
    by_cases h1 : v1 = x <;> simp [h1]
  have hMid (a d r s : Qubit) :
      ((G * U)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * U))
        ((a, r), (chart.input (p, e)).val) ((d, s), (chart.input (q, f)).val) =
      O e f * star (chart.weight p e r) * chart.weight q f s *
        (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, chart.output (p, r)) (d, chart.output (q, s)) := by
    let Y : WMat := Gᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * G
    have hY_eq : (G * U)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * U) = Uᴴ * Y * U := by
      simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hY_apply (u1 u2 : Qubit) (v1 v2 : Qubit) (m1 m2 : M) :
        Y ((u1, v1), m1) ((u2, v2), m2) =
          O v1 v2 * (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (u1, m1) (u2, m2) := by
      have hComm : Gᴴ * (((1 : QMat) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) =
          (((1 : QMat) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * Gᴴ := by
        simpa only [G, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using
          (localLiftA_comm_siteB gᴴ O)
      have hSplit : ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M) : WMat) =
          (((1 : QMat) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * localLiftA (P ⊗ₖ (1 : CMatrix M M)) := by
        rw [localLiftA_kronecker]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hProd : Y = (((1 : QMat) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          localLiftA (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) := by
        dsimp only [Y]
        rw [hSplit, ← Matrix.mul_assoc, hComm, Matrix.mul_assoc, Matrix.mul_assoc]
        congr 1
        simp only [G, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          HeadlineShadowGQFTExclusion.localLiftA_mul, Matrix.mul_assoc]
      rw [hProd, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (u1, v2)]
      · rw [Finset.sum_eq_single m1]
        · simp [Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
        · intro m _ hm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
        · simp
      · intro z _ hz
        apply Finset.sum_eq_zero; intro m _
        rcases z with ⟨z1, z2⟩
        by_cases h1 : z1 = u1
        · subst z1
          have h2 : z2 ≠ v2 := fun h => hz (Prod.ext rfl h)
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h2]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm h1)]
      · simp
    rw [hY_eq, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    have hRight (v : Path) (m : M) :
        (Y * U) (v, m) ((d, s), (chart.input (q, f)).val) =
          Y (v, m) ((d, f), chart.output (q, s)) * chart.weight q f s := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (d, f)]
      · rw [Finset.sum_eq_single (chart.output (q, s))]
        · rw [hCol q f s d (d, f) (chart.output (q, s)), if_pos ⟨rfl, rfl⟩]
        · intro k _ hk; rw [hCol q f s d (d, f) k, if_neg (fun h => hk h.2), mul_zero]
        · simp
      · intro z _ hz
        apply Finset.sum_eq_zero; intro k _
        rw [hCol q f s d z k, if_neg (fun h => hz h.1), mul_zero]
      · simp
    rw [Finset.sum_eq_single (a, e)]
    · rw [Finset.sum_eq_single (chart.output (p, r))]
      · rw [Matrix.conjTranspose_apply, hCol p e r a (a, e) (chart.output (p, r)), if_pos ⟨rfl, rfl⟩,
          hRight, hY_apply]
        ring
      · intro m _ hm
        rw [Matrix.conjTranspose_apply, hCol p e r a (a, e) m, if_neg (fun h => hm h.2),
          star_zero, zero_mul]
      · simp
    · intro z _ hz
      apply Finset.sum_eq_zero; intro m _
      rw [Matrix.conjTranspose_apply, hCol p e r a z m, if_neg (fun h => hz h.1),
        star_zero, zero_mul]
    · simp
  unfold weightedBusEffect
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    ∑ a : Qubit, ∑ r : Qubit, ∑ d : Qubit, ∑ s : Qubit,
        ctx.ω.matrix (d, s) (a, r) *
          ((G * U)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * U))
            ((a, r), (chart.input (p, e)).val) ((d, s), (chart.input (q, f)).val)
        = ∑ r : Qubit, ∑ s : Qubit, ∑ a : Qubit, ∑ d : Qubit,
            (O e f * star (chart.weight p e r) * chart.weight q f s) *
              (ctx.ω.matrix (d, s) (a, r) *
                (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, chart.output (p, r)) (d, chart.output (q, s))) := by
          rw [Finset.sum_comm]
          have h1 : ∀ r : Qubit,
              (∑ a : Qubit, ∑ d : Qubit, ∑ s : Qubit,
                ctx.ω.matrix (d, s) (a, r) *
                  ((G * U)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * U))
                    ((a, r), (chart.input (p, e)).val) ((d, s), (chart.input (q, f)).val)) =
              ∑ s : Qubit, ∑ a : Qubit, ∑ d : Qubit,
                (O e f * star (chart.weight p e r) * chart.weight q f s) *
                  (ctx.ω.matrix (d, s) (a, r) *
                    (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, chart.output (p, r)) (d, chart.output (q, s))) := by
            intro r
            have hSwap1 : ∀ a : Qubit,
                (∑ d : Qubit, ∑ s : Qubit,
                  ctx.ω.matrix (d, s) (a, r) *
                    ((G * U)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * U))
                      ((a, r), (chart.input (p, e)).val) ((d, s), (chart.input (q, f)).val)) =
                ∑ s : Qubit, ∑ d : Qubit,
                  (O e f * star (chart.weight p e r) * chart.weight q f s) *
                    (ctx.ω.matrix (d, s) (a, r) *
                      (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, chart.output (p, r)) (d, chart.output (q, s))) := by
              intro a
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro d _
              rw [hMid a d r s]; ring
            simp_rw [hSwap1]
            exact Finset.sum_comm
          exact Finset.sum_congr rfl fun r _ => h1 r
    _ = O e f * ∑ r : Qubit, ∑ s : Qubit,
          star (chart.weight p e r) * (κ * H (chart.output (p, r)) (chart.output (q, s))) *
            chart.weight q f s * reducedA_r3 ctx.swap.ω.matrix s r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          have hne : chart.output (p, r) ≠ chart.output (q, s) :=
            fun h => hpq (congrArg Prod.fst (chart.output.injective h))
          simp_rw [← Finset.mul_sum, hContr _ _ hne r s]
          ring

omit [Nonempty B] in
/-- Adjoint active split packet chart for `bᴴ` on `Set.range chart.output`, swapping
input and output slots. -/
private def adjointActiveSplitPacketChart
    (b : Gate) (S : Set M) (hbR : b * bᴴ = 1) {Packet : Type}
    (chart : ActiveSplitPacketChart b S Packet) :
    ActiveSplitPacketChart bᴴ (Set.range chart.output) Packet where
  input := Equiv.ofInjective chart.output chart.output.injective
  output := chart.input.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  weight p a r := star (chart.weight p r a)
  weight_ne p a r := by simpa using chart.weight_ne p r a
  column := by
    intro p a r v j
    have hVal : (Equiv.ofInjective chart.output chart.output.injective (p, a)).val =
        chart.output (p, a) := rfl
    rw [hVal, Matrix.conjTranspose_apply]
    by_cases hj : j ∈ S
    · obtain ⟨⟨q, s⟩, hq⟩ := chart.input.surjective ⟨j, hj⟩
      have hqj : (chart.input (q, s)).val = j := congrArg Subtype.val hq
      have hColAt := chart.column q s v r (chart.output (p, a))
      rw [hqj] at hColAt
      rw [hColAt]
      dsimp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coeFn_mk]
      by_cases h : v = a ∧ j = (chart.input (p, r)).val
      · rcases h with ⟨rfl, hEq⟩
        have hqp : q = p ∧ s = r := by
          have := chart.input.injective (Subtype.ext (hqj.trans hEq))
          exact Prod.mk.inj this
        rcases hqp with ⟨rfl, rfl⟩
        simp [hqj]
      · have hNeg : ¬ (r = s ∧ chart.output (p, a) = chart.output (q, v)) := by
          rintro ⟨hrs, hOut⟩
          have hOut' := Prod.mk.inj (chart.output.injective hOut)
          exact h ⟨hOut'.2.symm, by rw [← hqj, ← hOut'.1, hrs]⟩
        rw [if_neg hNeg, if_neg h, star_zero]
    · -- `j ∉ S`: since `b` is unitary and rows `(r, chart.output (p, a))` are saturated by `S`,
      -- `b (r, chart.output (p, a)) (v, j) = 0`!
      have hne : j ≠ (chart.input (p, r)).val := fun h => hj (h ▸ (chart.input (p, r)).property)
      rw [if_neg (fun h => hne h.2)]
      suffices h0 : b (r, chart.output (p, a)) (v, j) = 0 by simp [h0]
      -- Norm of row `(r, chart.output (p, a))` equals 1, already saturated by `(a, chart.input (p, r))`!
      have hNorm := congrFun (congrFun hbR (r, chart.output (p, a))) (r, chart.output (p, a))
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hNorm
      have hUnitW : chart.weight p r a * star (chart.weight p r a) = 1 := by
        have hbL : bᴴ * b = 1 := mul_eq_one_comm.mp hbR
        have hh := congrFun (congrFun hbL (a, (chart.input (p, r)).val))
          (a, (chart.input (p, r)).val)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at hh
        have hInner (x : Qubit) :
            ∑ k : M, bᴴ (a, (chart.input (p, r)).val) (x, k) *
              b (x, k) (a, (chart.input (p, r)).val) =
            if x = r then star (chart.weight p r a) * chart.weight p r a else 0 := by
          by_cases hxr : x = r <;> simp [Matrix.conjTranspose_apply, chart.column, hxr]
        simp_rw [hInner, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
        simpa only [mul_comm] using hh
      have hAt : b (r, chart.output (p, a)) (a, (chart.input (p, r)).val) = chart.weight p r a := by
        rw [chart.column, if_pos ⟨rfl, rfl⟩]
      have hNonneg : ∀ z : Qubit × M, 0 ≤ (b (r, chart.output (p, a)) z *
          star (b (r, chart.output (p, a)) z)).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact sq_nonneg _
      have hRe := congrArg Complex.re hNorm
      simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
      let z₀ : Qubit × M := (a, (chart.input (p, r)).val)
      have hSplit := Finset.add_sum_erase Finset.univ
        (fun z : Qubit × M => (b (r, chart.output (p, a)) z *
          star (b (r, chart.output (p, a)) z)).re) (Finset.mem_univ z₀)
      rw [← hSplit] at hRe
      have hZ0 : (b (r, chart.output (p, a)) z₀ * star (b (r, chart.output (p, a)) z₀)).re = 1 := by
        simp only [z₀, hAt, hUnitW, Complex.one_re]
      dsimp only at hRe
      rw [hZ0] at hRe
      have hRestZero : ∑ z ∈ Finset.univ.erase z₀,
          (b (r, chart.output (p, a)) z * star (b (r, chart.output (p, a)) z)).re = 0 := by
        linarith
      have hEach := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hNonneg z)).mp hRestZero
      have hMem : (v, j) ∈ Finset.univ.erase z₀ :=
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd h), Finset.mem_univ _⟩
      have hSq := hEach (v, j) hMem
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hSq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)

include hDiag hNe hKern hSlice hr in
/-- In an active-split Equatorial-B Bob chart (`Active H ⊆ S`), the output slot coloring
is a proper 2-coloring of ALL edges of `H`, without `hLarge` or `hNoThree`. -/
private theorem active_split_output_proper_uncond
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (S : Set M) (hSplit : IsR3SplitOrLocal b S)
    (hSat : ∀ i, Active H i → i ∈ S)
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet) :
    ∀ p q : Packet, ∀ r : Qubit,
      H (chart.output (p, r)) (chart.output (q, r)) = 0 := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hDiagPos (r : Qubit) : σ r r ≠ 0 := by
    let v : Qubit → ℂ := fun i => if i = r then 1 else 0
    have hv : v ≠ 0 := fun h => by have := congrFun h r; simp [v] at this
    have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v hv
    intro hZ
    change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
    simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hZ] at hp
  obtain ⟨P, κ, hκ, hContr⟩ :=
    g16_pauli_omega_contraction_uncond ctx H hH hDiag hNe hKern hSlice g hg hG
  choose χ hχUnit hχW using r3_g16_active_split_chart_signed_weights b S hSplit chart
  have hχNe (t : Packet) : χ t ≠ 0 := fun h => by simpa [h] using hχUnit t
  let W : WMat := localLiftA g * localLiftB b
  have hW : W ∈ ctx.G := ctx.hG_mul _ hg _ hb
  -- For any `p ≠ q`, evaluate the 4 Hadamard combinations `M p q r s`.
  let Mval (p q : Packet) (r s : Qubit) : ℂ :=
    star (chart.weight p 0 r) * (κ * H (chart.output (p, r)) (chart.output (q, s))) *
      chart.weight q 0 s * σ s r
  have hFin2 (x : Qubit) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hEval (p q : Packet) (hpq : p ≠ q) (e f : Qubit) :
      weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ Matrix.single e f 1) ⊗ₖ (1 : CMatrix M M)) * W)
        (chart.input (p, e)).val (chart.input (q, f)).val =
      (if e = 0 then (1 : ℂ) else star (χ p)) * (if f = 0 then (1 : ℂ) else χ q) *
        (Mval p q 0 0 +
          (if f = 0 then (1 : ℂ) else -1) * Mval p q 0 1 +
          (if e = 0 then (1 : ℂ) else -1) * Mval p q 1 0 +
          (if e = 0 then (1 : ℂ) else -1) * (if f = 0 then (1 : ℂ) else -1) * Mval p q 1 1) := by
    have h1 := active_split_probe_formula ctx H g b S chart P (Matrix.single e f 1) κ hContr p q hpq e f
    dsimp only at h1
    rw [h1]
    simp only [Matrix.single_apply_same, one_mul, Fin.sum_univ_two]
    have hL (r : Qubit) : star (chart.weight p e r) =
        (if e = 0 then (1 : ℂ) else star (χ p)) * (if e = 0 then (1 : ℂ) else if r = 0 then 1 else -1) *
          star (chart.weight p 0 r) := by
      rcases hFin2 e with rfl | rfl
      · simp
      · rw [hχW p r]
        rcases hFin2 r with rfl | rfl <;> simp [star_mul] <;> ring
    have hR (s : Qubit) : chart.weight q f s =
        (if f = 0 then (1 : ℂ) else χ q) * (if f = 0 then (1 : ℂ) else if s = 0 then 1 else -1) *
          chart.weight q 0 s := by
      rcases hFin2 f with rfl | rfl
      · simp
      · rw [hχW q s]
        rcases hFin2 s with rfl | rfl <;> simp
    rcases hFin2 e with rfl | rfl <;> rcases hFin2 f with rfl | rfl <;>
      (rw [hL 0, hL 1, hR 0, hR 1];
       simp only [Mval, Fin.isValue, one_ne_zero, if_true, if_false];
       ring)
  have hFactorNe (p q : Packet) (e f : Qubit) :
      (if e = 0 then (1 : ℂ) else star (χ p)) * (if f = 0 then (1 : ℂ) else χ q) ≠ 0 := by
    fin_cases e <;> fin_cases f <;> simp [hχNe]
  -- Case split: do active vertices hit BOTH input colors 0 and 1, or only ONE?
  by_cases hBoth :
      (∃ x : M, ∃ hx : Active H x, (chart.input.symm ⟨x, hSat x hx⟩).2 = 0) ∧
      (∃ y : M, ∃ hy : Active H y, (chart.input.symm ⟨y, hSat y hy⟩).2 = 1)
  · obtain ⟨⟨x, ⟨x', hx'⟩, hx0⟩, ⟨y, ⟨y', hy'⟩, hy1⟩⟩ := hBoth
    have hCol0 (a v : Qubit) (m : M) (hv : v ≠ 0) : b (v, m) (a, x) = 0 := by
      let t := chart.input.symm ⟨x, hSat x ⟨x', hx'⟩⟩
      have hEq : (chart.input (t.1, 0)).val = x := by
        have ht : (t.1, (0 : Qubit)) = t := Prod.ext rfl hx0.symm
        rw [ht]
        exact congrArg Subtype.val (chart.input.apply_symm_apply ⟨x, hSat x ⟨x', hx'⟩⟩)
      rw [← hEq, chart.column, if_neg (fun h => hv h.1)]
    have hCol1 (a v : Qubit) (m : M) (hv : v ≠ 1 - (0 : Qubit)) : b (v, m) (a, y) = 0 := by
      let t := chart.input.symm ⟨y, hSat y ⟨y', hy'⟩⟩
      have hEq : (chart.input (t.1, 1)).val = y := by
        have ht : (t.1, (1 : Qubit)) = t := Prod.ext rfl hy1.symm
        rw [ht]
        exact congrArg Subtype.val (chart.input.apply_symm_apply ⟨y, hSat y ⟨y', hy'⟩⟩)
      rw [← hEq, chart.column, if_neg (fun h => hv (by simpa using h.1))]
    have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern
      g b hg hb x x' y y' hx' hy' 0 hCol0 hCol1
    intro p q r
    by_cases hpq : p = q
    · subst q; exact hDiag _
    · have hS (e f : Qubit) :
          Mval p q 0 0 +
            (if f = 0 then (1 : ℂ) else -1) * Mval p q 0 1 +
            (if e = 0 then (1 : ℂ) else -1) * Mval p q 1 0 +
            (if e = 0 then (1 : ℂ) else -1) * (if f = 0 then (1 : ℂ) else -1) * Mval p q 1 1 = 0 := by
        have hne : (chart.input (p, e)).val ≠ (chart.input (q, f)).val :=
          fun h => hpq (congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
        have hz := hZero P (Matrix.single e f 1) _ _ hne
        rw [hEval p q hpq e f] at hz
        exact (mul_eq_zero.mp hz).resolve_left (hFactorNe p q e f)
      have h00 := hS 0 0
      have h01 := hS 0 1
      have h10 := hS 1 0
      have h11 := hS 1 1
      simp only [Fin.isValue, one_ne_zero, if_true, if_false] at h00 h01 h10 h11
      have hM00 : Mval p q 0 0 = 0 := by linear_combination (h00 + h01 + h10 + h11) / 4
      have hM11 : Mval p q 1 1 = 0 := by linear_combination (h00 - h01 - h10 + h11) / 4
      have hMrr : Mval p q r r = 0 := by
        rcases hFin2 r with rfl | rfl
        · exact hM00
        · exact hM11
      dsimp only [Mval] at hMrr
      have h1 := (mul_eq_zero.mp hMrr).resolve_right (hDiagPos r)
      have h2 := (mul_eq_zero.mp h1).resolve_right (chart.weight_ne q 0 r)
      have h3 := (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (chart.weight_ne p 0 r))
      exact (mul_eq_zero.mp h3).resolve_left hκ
  · -- All active vertices share a single input color `a₀ : Qubit`!
    obtain ⟨x₀, hx₀, y₀, _, _, _, _, hEdge₀, _⟩ := exists_two_neighbors_in_large_component H hH c hc
    let a₀ : Qubit := (chart.input.symm ⟨x₀, hSat x₀ ⟨y₀, hEdge₀⟩⟩).2
    have hAllSame (u : M) (hu : Active H u) : (chart.input.symm ⟨u, hSat u hu⟩).2 = a₀ := by
      by_contra hDiff
      apply hBoth
      rcases hFin2 a₀ with ha0 | ha0
      · have hu1 : (chart.input.symm ⟨u, hSat u hu⟩).2 = 1 := by
          rcases hFin2 (chart.input.symm ⟨u, hSat u hu⟩).2 with h0 | h1
          · exact (hDiff (h0.trans ha0.symm)).elim
          · exact h1
        exact ⟨⟨x₀, ⟨y₀, hEdge₀⟩, ha0⟩, ⟨u, hu, hu1⟩⟩
      · have hu0 : (chart.input.symm ⟨u, hSat u hu⟩).2 = 0 := by
          rcases hFin2 (chart.input.symm ⟨u, hSat u hu⟩).2 with h0 | h1
          · exact h0
          · exact (hDiff (h1.trans ha0.symm)).elim
        exact ⟨⟨u, hu, hu0⟩, ⟨x₀, ⟨y₀, hEdge₀⟩, ha0⟩⟩
    -- Every `chart.input (p, 1 - a₀)` is isolated!
    have hIsoOther (p : Packet) (z : M) : H (chart.input (p, 1 - a₀)).val z = 0 := by
      by_contra hne
      have hEq := hAllSame _ ⟨z, hne⟩
      have hSym : chart.input.symm ⟨(chart.input (p, 1 - a₀)).val, hSat _ ⟨z, hne⟩⟩ = (p, 1 - a₀) := by
        apply chart.input.injective
        exact Subtype.ext (congrArg Subtype.val (chart.input.apply_symm_apply _))
      rw [hSym] at hEq
      change 1 - a₀ = a₀ at hEq
      rcases hFin2 a₀ with ha0 | ha0 <;> rw [ha0] at hEq <;> exact (by decide : ¬ ((1 : Qubit) - _ = _)) hEq
    have hIsoOtherR (p : Packet) (z : M) : H z (chart.input (p, 1 - a₀)).val = 0 := by
      by_contra hne
      exact herm_entry_ne_zero H hH _ _ hne (hIsoOther p z)
    -- Therefore for every `p ≠ q`, the 3 pairs touching `1 - a₀` have `weightedBusEffect = 0`!
    have hThreeZero (p q : Packet) (hpq : p ≠ q) (e f : Qubit) (hNotBoth : ¬ (e = a₀ ∧ f = a₀)) :
        Mval p q 0 0 +
          (if f = 0 then (1 : ℂ) else -1) * Mval p q 0 1 +
          (if e = 0 then (1 : ℂ) else -1) * Mval p q 1 0 +
          (if e = 0 then (1 : ℂ) else -1) * (if f = 0 then (1 : ℂ) else -1) * Mval p q 1 1 = 0 := by
      obtain ⟨δ, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (P ⊗ₖ Matrix.single e f 1)
      have hne : (chart.input (p, e)).val ≠ (chart.input (q, f)).val :=
        fun h => hpq (congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
      have hH0 : H (chart.input (p, e)).val (chart.input (q, f)).val = 0 := by
        by_cases he : e = a₀
        · have hfne : f ≠ a₀ := fun hf => hNotBoth ⟨he, hf⟩
          have hf : f = 1 - a₀ := by
            rcases hFin2 a₀ with ha0 | ha0 <;> rcases hFin2 f with hf0 | hf0 <;>
              rw [ha0, hf0] at hfne ⊢ <;> first | exact (hfne rfl).elim | decide
          rw [hf]; exact hIsoOtherR q _
        · have he' : e = 1 - a₀ := by
            rcases hFin2 a₀ with ha0 | ha0 <;> rcases hFin2 e with he0 | he0 <;>
              rw [ha0, he0] at he ⊢ <;> first | exact (he rfl).elim | decide
          rw [he']; exact hIsoOther p _
      have hz : weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ Matrix.single e f 1) ⊗ₖ (1 : CMatrix M M)) * W)
          (chart.input (p, e)).val (chart.input (q, f)).val = 0 := by
        have hAt := congrFun (congrFun ht (chart.input (p, e)).val) (chart.input (q, f)).val
        simpa [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, hH0] using hAt
      rw [hEval p q hpq e f] at hz
      exact (mul_eq_zero.mp hz).resolve_left (hFactorNe p q e f)
    -- All four `Mval p q r s` are equal up to sign `(if a₀ = 0 then 1 else (-1)^(r+s))`!
    have hMrel (p q : Packet) (hpq : p ≠ q) :
        Mval p q 0 0 = Mval p q 1 1 ∧
        Mval p q 0 1 = (if a₀ = 0 then (1 : ℂ) else -1) * Mval p q 0 0 ∧
        Mval p q 1 0 = (if a₀ = 0 then (1 : ℂ) else -1) * Mval p q 0 0 := by
      rcases hFin2 a₀ with ha0 | ha0
      · have h01 := hThreeZero p q hpq 0 1 (by simp [ha0])
        have h10 := hThreeZero p q hpq 1 0 (by simp [ha0])
        have h11 := hThreeZero p q hpq 1 1 (by simp [ha0])
        simp only [Fin.isValue, one_ne_zero, if_true, if_false, ha0, one_mul] at h01 h10 h11 ⊢
        refine ⟨by linear_combination (h01 + h10) / 2,
          by linear_combination -(h01 + h11) / 2,
          by linear_combination -(h10 + h11) / 2⟩
      · have h00 := hThreeZero p q hpq 0 0 (by simp [ha0])
        have h01 := hThreeZero p q hpq 0 1 (by simp [ha0])
        have h10 := hThreeZero p q hpq 1 0 (by simp [ha0])
        simp only [Fin.isValue, one_ne_zero, if_true, if_false, ha0] at h00 h01 h10 ⊢
        refine ⟨by linear_combination (h01 + h10) / 2,
          by linear_combination (h00 + h10) / 2,
          by linear_combination (h00 + h01) / 2⟩
    by_cases hSig01 : σ 0 1 = 0
    · -- `σ 0 1 = 0` immediately forces `Mval p q 1 0 = 0`, hence `Mval p q 0 0 = Mval p q 1 1 = 0`!
      intro p q r
      by_cases hpq : p = q
      · subst q; exact hDiag _
      · obtain ⟨hEq, _, h10⟩ := hMrel p q hpq
        have hZ10 : Mval p q 1 0 = 0 := by simp [Mval, hSig01]
        rw [hZ10] at h10
        have hM00 : Mval p q 0 0 = 0 := by
          have hs : (if a₀ = 0 then (1 : ℂ) else -1) ≠ 0 := by
            rcases hFin2 a₀ with ha0 | ha0 <;> simp [ha0]
          exact (mul_eq_zero.mp h10.symm).resolve_left hs
        have hMrr : Mval p q r r = 0 := by
          rcases hFin2 r with rfl | rfl
          · exact hM00
          · exact hEq.symm.trans hM00
        dsimp only [Mval] at hMrr
        have h1 := (mul_eq_zero.mp hMrr).resolve_right (hDiagPos r)
        have h2 := (mul_eq_zero.mp h1).resolve_right (chart.weight_ne q 0 r)
        have h3 := (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (chart.weight_ne p 0 r))
        exact (mul_eq_zero.mp h3).resolve_left hκ
    · -- `σ 0 1 ≠ 0`: every `σ s r ≠ 0`, yielding 6 vertices in a single connected component of `H`!
      exfalso
      have hSig10 : σ 1 0 ≠ 0 := by
        intro h0
        have hHerm := (reducedA_r3_posSemidef ctx.swap.ω).isHermitian
        have he := congrFun (congrFun hHerm.eq 0) 1
        change star (σ 1 0) = σ 0 1 at he
        simp [h0] at he
        exact hSig01 he.symm
      have hSigAll (s r : Qubit) : σ s r ≠ 0 := by
        fin_cases s <;> fin_cases r
        · exact hDiagPos 0
        · exact hSig01
        · exact hSig10
        · exact hDiagPos 1
      obtain ⟨δ, z, hzEq⟩ :=
        r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (P ⊗ₖ Matrix.single a₀ a₀ 1)
      have hValAt (p q : Packet) (hpq : p ≠ q) :
          z * H (chart.input (p, a₀)).val (chart.input (q, a₀)).val =
            (if a₀ = 0 then (1 : ℂ) else star (χ p)) * (if a₀ = 0 then (1 : ℂ) else χ q) *
              (4 * Mval p q 0 0) := by
        have hne : (chart.input (p, a₀)).val ≠ (chart.input (q, a₀)).val :=
          fun h => hpq (congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
        have h1 := congrFun (congrFun hzEq (chart.input (p, a₀)).val) (chart.input (q, a₀)).val
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add,
          Matrix.smul_apply, smul_eq_mul] at h1
        change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ Matrix.single a₀ a₀ 1) ⊗ₖ (1 : CMatrix M M)) * W)
          (chart.input (p, a₀)).val (chart.input (q, a₀)).val = _ at h1
        rw [hEval p q hpq a₀ a₀] at h1
        obtain ⟨hEq, h01, h10⟩ := hMrel p q hpq
        rw [← h1]
        congr 1
        rcases hFin2 a₀ with ha0 | ha0 <;>
          simp only [ha0, Fin.isValue, one_ne_zero, if_true, if_false] at h01 h10 ⊢ <;>
          rw [← hEq, h01, h10] <;> ring
      -- Step A: Find an edge in `compSet c` between two distinct output packets `p₀ ≠ q₀`, forcing `z ≠ 0`.
      obtain ⟨u, hu, v₁, v₂, huv₁, huv₂, hv₁₂, hEv₁, hEv₂⟩ :=
        exists_two_neighbors_in_large_component H hH c hc
      have hCov := r3_g16_active_split_chart_covers ctx H hH hDiag hNe hKern hSlice hrB
        g hg hG b hb S hSplit hSat chart
      obtain ⟨⟨p₀, r₀⟩, hp₀⟩ := hCov u ⟨v₁, hEv₁⟩
      obtain ⟨⟨q₁, s₁⟩, hq₁⟩ := hCov v₁ ⟨u, herm_entry_ne_zero H hH _ _ hEv₁⟩
      obtain ⟨⟨q₂, s₂⟩, hq₂⟩ := hCov v₂ ⟨u, herm_entry_ne_zero H hH _ _ hEv₂⟩
      have hDiffPkt : ∃ (q₀ : Packet) (s₀ : Qubit), p₀ ≠ q₀ ∧ H (chart.output (p₀, r₀)) (chart.output (q₀, s₀)) ≠ 0 := by
        by_cases h1 : p₀ = q₁
        · refine ⟨q₂, s₂, ?_, by rw [hp₀, hq₂]; exact hEv₂⟩
          intro h2
          have hs1 : s₁ ≠ r₀ := fun hs => huv₁ (by rw [← hp₀, ← hq₁, h1, hs])
          have hs2 : s₂ ≠ r₀ := fun hs => huv₂ (by rw [← hp₀, ← hq₂, h2, hs])
          have hsEq : s₁ = s₂ := by
            revert hs1 hs2
            fin_cases r₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> decide
          exact hv₁₂ (by rw [← hq₁, ← hq₂, ← h1, h2, hsEq])
        · exact ⟨q₁, s₁, h1, by rw [hp₀, hq₁]; exact hEv₁⟩
      obtain ⟨q₀, s₀, hp₀q₀, hE₀⟩ := hDiffPkt
      have hM00_ne : Mval p₀ q₀ 0 0 ≠ 0 := by
        obtain ⟨hEq, h01, h10⟩ := hMrel p₀ q₀ hp₀q₀
        have hMrs_ne : Mval p₀ q₀ r₀ s₀ ≠ 0 := by
          dsimp only [Mval]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (chart.weight_ne p₀ 0 r₀))
            (mul_ne_zero hκ hE₀)) (chart.weight_ne q₀ 0 s₀)) (hSigAll s₀ r₀)
        intro h0
        rw [h0, mul_zero] at h01 h10
        fin_cases r₀ <;> fin_cases s₀
        · exact hMrs_ne h0
        · exact hMrs_ne h01
        · exact hMrs_ne h10
        · exact hMrs_ne (hEq.symm.trans h0)
      have hzNe : z ≠ 0 := by
        intro hz0
        have hv := hValAt p₀ q₀ hp₀q₀
        rw [hz0, zero_mul] at hv
        exact mul_ne_zero (hFactorNe p₀ q₀ a₀ a₀) (mul_ne_zero (by norm_num) hM00_ne) hv.symm
      -- Step B: Take `u` and its two neighbors `v₁, v₂` on the INPUT side of `chart`!
      -- All three have input color `a₀`, so they belong to three distinct packets `px, py1, py2`!
      have hInAt (m : M) (hm : Active H m) :
          ∃ p : Packet, (chart.input (p, a₀)).val = m := by
        let t := chart.input.symm ⟨m, hSat m hm⟩
        refine ⟨t.1, ?_⟩
        have ht : (t.1, a₀) = t := Prod.ext rfl (hAllSame m hm).symm
        rw [ht]
        exact congrArg Subtype.val (chart.input.apply_symm_apply ⟨m, hSat m hm⟩)
      obtain ⟨px, hpx⟩ := hInAt u ⟨v₁, hEv₁⟩
      obtain ⟨py1, hpy1⟩ := hInAt v₁ ⟨u, herm_entry_ne_zero H hH _ _ hEv₁⟩
      obtain ⟨py2, hpy2⟩ := hInAt v₂ ⟨u, herm_entry_ne_zero H hH _ _ hEv₂⟩
      have hpx1 : px ≠ py1 := fun h => huv₁ (by rw [← hpx, ← hpy1, h])
      have hpx2 : px ≠ py2 := fun h => huv₂ (by rw [← hpx, ← hpy2, h])
      have hp12 : py1 ≠ py2 := fun h => hv₁₂ (by rw [← hpy1, ← hpy2, h])
      have hAllEdges (py : Packet) (hpy : px ≠ py) (hE : H (chart.input (px, a₀)).val (chart.input (py, a₀)).val ≠ 0) :
          ∀ r s : Qubit, H (chart.output (px, r)) (chart.output (py, s)) ≠ 0 := by
        have hv := hValAt px py hpy
        have hM00 : Mval px py 0 0 ≠ 0 := by
          intro h0
          rw [h0, mul_zero, mul_zero] at hv
          exact mul_ne_zero hzNe hE hv
        obtain ⟨hEq, h01, h10⟩ := hMrel px py hpy
        intro r s
        have hMrs : Mval px py r s ≠ 0 := by
          have hs : (if a₀ = 0 then (1 : ℂ) else -1) ≠ 0 := by
            rcases hFin2 a₀ with ha0 | ha0 <;> simp [ha0]
          rcases hFin2 r with rfl | rfl <;> rcases hFin2 s with rfl | rfl
          · exact hM00
          · rw [h01]; exact mul_ne_zero hs hM00
          · rw [h10]; exact mul_ne_zero hs hM00
          · rw [← hEq]; exact hM00
        intro hH0
        apply hMrs
        simp [Mval, hH0]
      have hE1 := hAllEdges py1 hpx1 (by rw [hpx, hpy1]; exact hEv₁)
      have hE2 := hAllEdges py2 hpx2 (by rw [hpx, hpy2]; exact hEv₂)
      let eComp := compOf H hH (chart.output (px, 0))
      have hConn (x y : M) (h : H x y ≠ 0) : compOf H hH x = compOf H hH y :=
        (compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single ⟨fun e => h (e ▸ hDiag x), h⟩)
      have hSixSub :
          ({chart.output (px, 0), chart.output (px, 1), chart.output (py1, 0),
            chart.output (py1, 1), chart.output (py2, 0), chart.output (py2, 1)} : Finset M) ⊆
          compSet H hH eComp := by
        have c01 : compOf H hH (chart.output (py1, 0)) = eComp := (hConn _ _ (hE1 0 0)).symm
        have c02 : compOf H hH (chart.output (py1, 1)) = eComp := (hConn _ _ (hE1 0 1)).symm
        have c03 : compOf H hH (chart.output (px, 1)) = eComp :=
          (hConn _ _ (hE1 1 0)).trans c01
        have c04 : compOf H hH (chart.output (py2, 0)) = eComp := (hConn _ _ (hE2 0 0)).symm
        have c05 : compOf H hH (chart.output (py2, 1)) = eComp := (hConn _ _ (hE2 0 1)).symm
        simp [Finset.insert_subset_iff, compSet, eComp, c01, c02, c03, c04, c05]
      have hPairNe (a b : Packet) (r s : Qubit) (h : a ≠ b ∨ r ≠ s) :
          chart.output (a, r) ≠ chart.output (b, s) := by
        intro he
        have hp := Prod.mk.inj (chart.output.injective he)
        rcases h with h | h
        · exact h hp.1
        · exact h hp.2
      have hSixCard :
          ({chart.output (px, 0), chart.output (px, 1), chart.output (py1, 0),
            chart.output (py1, 1), chart.output (py2, 0), chart.output (py2, 1)} : Finset M).card = 6 := by
        simp [Finset.card_insert_of_notMem, hPairNe, hpx1, hpx2, hp12]
      have hBound : 6 ≤ (compSet H hH eComp).card := by
        rw [← hSixCard]; exact Finset.card_le_card hSixSub
      have hFour := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice eComp (by omega) g hg hG).1
      omega

include hDiag hNe hKern hSlice hr in
/-- Both input and output slot colorings of an active-split Equatorial-B Bob chart
are proper 2-colorings of `H`, AND `reducedA_r3 ctx.swap.ω.matrix 0 1 = 0`.
Holds unconditionally without `hLarge` or `hNoThree`! -/
private theorem r3_g16_active_split_chart_proper_and_marginal
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    (hSat : ∀ i, Active H i → i ∈ S)
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet) :
    (∀ p q : Packet, ∀ r : Qubit, H (chart.output (p, r)) (chart.output (q, r)) = 0) ∧
    (∀ p q : Packet, ∀ a : Qubit, H (chart.input (p, a)).val (chart.input (q, a)).val = 0) ∧
    reducedA_r3 ctx.swap.ω.matrix 0 1 = 0 := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hb' : localLiftB bᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hb
  have hbR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hOutProper := active_split_output_proper_uncond ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG b hb S hSplit hSat chart
  -- Show `Set.range chart.output = S'` so `adjointActiveSplitPacketChart` satisfies `IsR3SplitOrLocal bᴴ`.
  have hRangeEq : Set.range chart.output = S' := by
    ext y
    constructor
    · rintro ⟨⟨p, r⟩, rfl⟩
      by_contra hy
      obtain ⟨v, V, _, _, hCol⟩ := hSplit'.1 (chart.output (p, r)) hy
      have hHit (a : Qubit) : (chart.input (p, a)).val = v := by
        by_contra hne
        have h0 := congrArg star (hCol r (chart.input (p, a)).val a)
        simp only [Matrix.conjTranspose_apply, star_star, if_neg hne, star_zero] at h0
        rw [chart.column, if_pos ⟨rfl, rfl⟩] at h0
        exact chart.weight_ne p a r h0
      have h01 : (0 : Qubit) = 1 :=
        congrArg Prod.snd (chart.input.injective (Subtype.ext ((hHit 0).trans (hHit 1).symm)))
      exact zero_ne_one h01
    · intro hy
      by_contra hNot
      -- `y ∈ S'` means `bᴴ` splits at `y`, so `bᴴ` has two distinct nonzero entries in column `(0, y)`.
      -- Check if `y` is hit by `b` from some `u ∉ S`: if `u ∉ S`, `b` is local at `u` so `bᴴ` is local at `y`,
      -- contradicting `y ∈ S'`.
      have hRow := congrFun (congrFun hbR (0, y)) (0, y)
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hRow
      obtain ⟨⟨a, u⟩, _, hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (fun z => by rw [z] at hRow; exact zero_ne_one hRow)
      have huHit : b (0, y) (a, u) ≠ 0 := left_ne_zero_of_mul hHit
      by_cases hu : u ∈ S
      · obtain ⟨⟨p, e⟩, he⟩ := chart.input.surjective ⟨u, hu⟩
        have he' : (chart.input (p, e)).val = u := congrArg Subtype.val he
        rw [← he', chart.column] at huHit
        by_cases h : (0 : Qubit) = e ∧ y = chart.output (p, a)
        · exact hNot ⟨(p, a), h.2.symm⟩
        · exact huHit (if_neg h)
      · obtain ⟨x, U, hUL, hUR, hColU⟩ := hSplit.1 u hu
        have hxy : y = x := by
          by_contra hne; exact huHit (by simp [hColU, hne])
        subst x
        have hRows := (r3_3B2_g_row_sat b hbR S hSplit).1 u hu y U hUR hColU
        -- Hence `bᴴ` is local at `y` sending `y → u`, contradicting `y ∈ S'`!
        obtain ⟨_, p, m₀, m₁, f₀, f₁, _, _, _, _, hm, hf₀, hf₁, _, _, _, h₀, h₁, _, _⟩ := hSplit'.2 y hy
        have hNZ (z : ℂ) (hz : z * star z = 1) : z ≠ 0 := fun h => by simp [h] at hz
        have hColAdj (v : Qubit) (k : M) (r : Qubit) (hku : k ≠ u) : bᴴ (v, k) (r, y) = 0 := by
          rw [Matrix.conjTranspose_apply, hRows r v k hku, star_zero]
        have hm0 : m₀ = u := by
          by_contra hne
          have h0 := hColAdj p m₀ 0 hne
          rw [h₀, if_pos ⟨rfl, rfl⟩] at h0
          exact hNZ f₀ hf₀ h0
        have hm1 : m₁ = u := by
          by_contra hne
          have h1 := hColAdj p m₁ 1 hne
          rw [h₁, if_pos ⟨rfl, rfl⟩] at h1
          exact hNZ f₁ hf₁ h1
        exact hm (hm0.trans hm1.symm)
  have hSplitAdj : IsR3SplitOrLocal bᴴ (Set.range chart.output) := hRangeEq.symm ▸ hSplit'
  have hSatAdj : ∀ i, Active H i → i ∈ Set.range chart.output :=
    r3_g16_active_split_chart_covers ctx H hH hDiag hNe hKern hSlice hrB g hg hG b hb S hSplit hSat chart
  have hInProper := active_split_output_proper_uncond ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG bᴴ hb' (Set.range chart.output) hSplitAdj hSatAdj
    (adjointActiveSplitPacketChart b S hbR chart)
  -- Since `H ≠ 0` and `hInProper` holds, both input colors 0 and 1 contain an active vertex!
  -- Now fire `signed_probe_zero_of_opposite_fixed_columns` + `active_split_probe_formula` to get `σ 0 1 = 0`!
  refine ⟨hOutProper, hInProper, ?_⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, H x y ≠ 0 := by
    by_contra! hz; exact hNe (Matrix.ext hz)
  have hxS : x ∈ S := hSat x ⟨y, hxy⟩
  have hyS : y ∈ S := hSat y ⟨x, herm_entry_ne_zero H hH x y hxy⟩
  obtain ⟨⟨px, ex⟩, hpx⟩ := chart.input.surjective ⟨x, hxS⟩
  obtain ⟨⟨py, ey⟩, hpy⟩ := chart.input.surjective ⟨y, hyS⟩
  have hpx' : (chart.input (px, ex)).val = x := congrArg Subtype.val hpx
  have hpy' : (chart.input (py, ey)).val = y := congrArg Subtype.val hpy
  have hexey : ex ≠ ey := by
    intro heq; subst ey
    exact hxy (by rw [← hpx', ← hpy']; exact hInProper px py ex)
  obtain ⟨x0, x0', hx0', x1, x1', hx1', hCol0, hCol1⟩ :
      ∃ (x0 x0' : M), H x0 x0' ≠ 0 ∧
      ∃ (x1 x1' : M), H x1 x1' ≠ 0 ∧
        (∀ a v m, v ≠ (0 : Qubit) → b (v, m) (a, x0) = 0) ∧
        (∀ a v m, v ≠ 1 - (0 : Qubit) → b (v, m) (a, x1) = 0) := by
    fin_cases ex <;> fin_cases ey
    · exact (hexey rfl).elim
    · refine ⟨x, y, hxy, y, x, herm_entry_ne_zero H hH x y hxy, ?_, ?_⟩
      · intro a v m hv; rw [← hpx', chart.column, if_neg (fun h => hv h.1)]
      · intro a v m hv; rw [← hpy', chart.column, if_neg (fun h => hv (by simpa using h.1))]
    · refine ⟨y, x, herm_entry_ne_zero H hH x y hxy, x, y, hxy, ?_, ?_⟩
      · intro a v m hv; rw [← hpy', chart.column, if_neg (fun h => hv h.1)]
      · intro a v m hv; rw [← hpx', chart.column, if_neg (fun h => hv (by simpa using h.1))]
    · exact (hexey rfl).elim
  have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern
    g b hg hb x0 x0' x1 x1' hx0' hx1' 0 hCol0 hCol1
  obtain ⟨P, κ, hκ, hContr⟩ :=
    g16_pauli_omega_contraction_uncond ctx H hH hDiag hNe hKern hSlice g hg hG
  choose χ hχUnit hχW using r3_g16_active_split_chart_signed_weights b S hSplit chart
  have hχNe (t : Packet) : χ t ≠ 0 := fun h => by simpa [h] using hχUnit t
  -- Pick an edge in `compSet c` between two distinct output packets `p₀ ≠ q₀`!
  obtain ⟨u, _, v₁, v₂, huv₁, huv₂, hv₁₂, hEv₁, hEv₂⟩ :=
    exists_two_neighbors_in_large_component H hH c hc
  obtain ⟨⟨p₀, r₀⟩, hp₀⟩ := hSatAdj u ⟨v₁, hEv₁⟩
  obtain ⟨⟨q₁, s₁⟩, hq₁⟩ := hSatAdj v₁ ⟨u, herm_entry_ne_zero H hH _ _ hEv₁⟩
  obtain ⟨⟨q₂, s₂⟩, hq₂⟩ := hSatAdj v₂ ⟨u, herm_entry_ne_zero H hH _ _ hEv₂⟩
  have hDiffPkt : ∃ (p q : Packet), p ≠ q ∧ H (chart.output (p, 1)) (chart.output (q, 0)) ≠ 0 := by
    have hPick : ∃ (q₀ : Packet) (s₀ : Qubit), p₀ ≠ q₀ ∧ H (chart.output (p₀, r₀)) (chart.output (q₀, s₀)) ≠ 0 := by
      by_cases h1 : p₀ = q₁
      · refine ⟨q₂, s₂, ?_, by rw [hp₀, hq₂]; exact hEv₂⟩
        intro h2
        have hs1 : s₁ ≠ r₀ := fun hs => huv₁ (by rw [← hp₀, ← hq₁, h1, hs])
        have hs2 : s₂ ≠ r₀ := fun hs => huv₂ (by rw [← hp₀, ← hq₂, h2, hs])
        have hsEq : s₁ = s₂ := by fin_cases r₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp_all
        exact hv₁₂ (by rw [← hq₁, ← hq₂, ← h1, h2, hsEq])
      · exact ⟨q₁, s₁, h1, by rw [hp₀, hq₁]; exact hEv₁⟩
    obtain ⟨q₀, s₀, hpq, hE⟩ := hPick
    have hrs : r₀ ≠ s₀ := fun h => hE (h ▸ hOutProper p₀ q₀ r₀)
    fin_cases r₀ <;> fin_cases s₀
    · exact (hrs rfl).elim
    · exact ⟨q₀, p₀, hpq.symm, herm_entry_ne_zero H hH _ _ hE⟩
    · exact ⟨p₀, q₀, hpq, hE⟩
    · exact (hrs rfl).elim
  obtain ⟨p, q, hpq, hEdge10⟩ := hDiffPkt
  let Mval (r s : Qubit) : ℂ :=
    star (chart.weight p 0 r) * (κ * H (chart.output (p, r)) (chart.output (q, s))) *
      chart.weight q 0 s * reducedA_r3 ctx.swap.ω.matrix s r
  have hS (e f : Qubit) :
      Mval 0 0 +
        (if f = 0 then (1 : ℂ) else -1) * Mval 0 1 +
        (if e = 0 then (1 : ℂ) else -1) * Mval 1 0 +
        (if e = 0 then (1 : ℂ) else -1) * (if f = 0 then (1 : ℂ) else -1) * Mval 1 1 = 0 := by
    have hne : (chart.input (p, e)).val ≠ (chart.input (q, f)).val :=
      fun h => hpq (congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
    have hz := hZero P (Matrix.single e f 1) _ _ hne
    have h1 := active_split_probe_formula ctx H g b S chart P (Matrix.single e f 1) κ hContr p q hpq e f
    dsimp only at h1
    rw [h1] at hz
    have hFin2 (x : Qubit) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    simp only [Matrix.single_apply_same, one_mul, Fin.sum_univ_two] at hz
    have hL (r : Qubit) : star (chart.weight p e r) =
        (if e = 0 then (1 : ℂ) else star (χ p)) * (if e = 0 then (1 : ℂ) else if r = 0 then 1 else -1) *
          star (chart.weight p 0 r) := by
      rcases hFin2 e with rfl | rfl
      · simp
      · rw [hχW p r]; rcases hFin2 r with rfl | rfl <;> simp [star_mul] <;> ring
    have hR (s : Qubit) : chart.weight q f s =
        (if f = 0 then (1 : ℂ) else χ q) * (if f = 0 then (1 : ℂ) else if s = 0 then 1 else -1) *
          chart.weight q 0 s := by
      rcases hFin2 f with rfl | rfl
      · simp
      · rw [hχW q s]; rcases hFin2 s with rfl | rfl <;> simp
    have hFac : (if e = 0 then (1 : ℂ) else star (χ p)) * (if f = 0 then (1 : ℂ) else χ q) ≠ 0 := by
      fin_cases e <;> fin_cases f <;> simp [hχNe]
    apply (mul_eq_zero.mp ?_).resolve_left hFac
    rw [← hz]
    rcases hFin2 e with rfl | rfl <;> rcases hFin2 f with rfl | rfl <;>
      (rw [hL 0, hL 1, hR 0, hR 1];
       simp only [Mval, Fin.isValue, one_ne_zero, if_true, if_false];
       ring)
  have h00 := hS 0 0
  have h01 := hS 0 1
  have h10 := hS 1 0
  have h11 := hS 1 1
  simp only [Fin.isValue, one_ne_zero, if_true, if_false] at h00 h01 h10 h11
  have hM10 : Mval 1 0 = 0 := by linear_combination (h00 + h01 - h10 - h11) / 4
  dsimp only [Mval] at hM10
  exact (mul_eq_zero.mp hM10).resolve_left
    (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (chart.weight_ne p 0 1)) (mul_ne_zero hκ hEdge10))
      (chart.weight_ne q 0 0))

include hSlice in
/-- Odd-source support for an active-split chart once `reducedA_r3 ctx.swap.ω.matrix 0 1 = 0`. -/
private theorem active_split_odd_support_of_marginal
    (hMarg : reducedA_r3 ctx.swap.ω.matrix 0 1 = 0)
    (x y : Path) (hSame : x.1 = y.1 ∨ x.2 = y.2) :
    (ctx.ω.matrix x y - bobParity x * ctx.ω.matrix x y * bobParity y) / 2 = 0 := by
  obtain ⟨a, r⟩ := x
  obtain ⟨d, s⟩ := y
  have hD (u t : Qubit) :
      bobParity (u, t) * ctx.ω.matrix (u, t) (d, t) * bobParity (d, t) =
        ctx.ω.matrix (u, t) (d, t) := by
    by_cases h : t = 0 <;> simp [bobParity, h]
  rcases hSame with ha | hb'
  · change a = d at ha
    subst d
    by_cases hrs : r = s
    · subst s; simp [hD]
    have hEq := equatorial_A_diagonal_blocks_equal ctx.ω.matrix hSlice 0 1
    have h0 : ctx.ω.matrix (0, 0) (0, 1) = 0 := by
      change reducedA_r3 (swapPathMatrix ctx.ω.matrix) 0 1 = 0 at hMarg
      simp only [reducedA_r3, Fin.sum_univ_two, swapPathMatrix, Matrix.submatrix_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, ← hEq] at hMarg
      linear_combination hMarg / 2
    have hA (t : Qubit) : ctx.ω.matrix (t, 0) (t, 1) = 0 := by
      fin_cases t
      · exact h0
      · exact hEq.symm.trans h0
    have hB (t : Qubit) : ctx.ω.matrix (t, 1) (t, 0) = 0 := by
      have hh := congrFun (congrFun ctx.ω.positive.isHermitian.eq (t, 1)) (t, 0)
      change star (ctx.ω.matrix (t, 0) (t, 1)) = ctx.ω.matrix (t, 1) (t, 0) at hh
      simpa only [hA, star_zero] using hh.symm
    have hz : ctx.ω.matrix (a, r) (a, s) = 0 := by
      fin_cases r <;> fin_cases s
      · exact (hrs rfl).elim
      · exact hA a
      · exact hB a
      · exact (hrs rfl).elim
    simp [hz]
  · change r = s at hb'
    subst s
    simp [hD]

omit [Nonempty B] in
private theorem active_siteA_siteB_chart_entry
    (b a : Gate) (S : Set M) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (p : Packet) (k : M) (e f r x y : Qubit) :
    (localLiftA a * localLiftB b) ((x, e), k) ((y, r), (chart.input (p, f)).val) =
      if e = f then a (x, k) (y, chart.output (p, r)) * chart.weight p f r else 0 := by
  rw [Matrix.mul_apply]
  have hB (z : Whole M) : localLiftB b z ((y, r), (chart.input (p, f)).val) =
      if z = ((y, f), chart.output (p, r)) then chart.weight p f r else 0 := by
    rcases z with ⟨⟨u, v⟩, w⟩
    simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column, Prod.mk.injEq]
    by_cases h : u = y <;> simp [h]
  simp [hB, mul_ite, HeadlineShadowGQFTExclusion.localLiftA_apply]

include hH hDiag hNe hKern in
/-- Active-split lift of `r3_g16_postB_odd_population` (zero `hLarge`!). -/
private theorem active_split_postB_odd_population
    (b a : Gate) (hb : localLiftB b ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (S : Set M) (hSplit : IsR3SplitOrLocal b S) (hSat : ∀ i, Active H i → i ∈ S)
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (hInProper : ∀ p q : Packet, ∀ e : Qubit, H (chart.input (p, e)).val (chart.input (q, e)).val = 0)
    (p q : Packet) (hpq : p ≠ q) (k : M) :
    let V := localLiftA a * localLiftB b
    let ωodd : PMat := fun u v => (ctx.ω.matrix u v - bobParity u * ctx.ω.matrix u v * bobParity v) / 2
    (compressedEffect ωodd V k *
      Matrix.single (chart.input (p, 0)).val (chart.input (q, 0)).val 1).trace = 0 := by
  let V := localLiftA a * localLiftB b
  let ω := ctx.ω.matrix
  let probe (p q : Packet) (e f : Qubit) :=
    Matrix.single (chart.input (p, e)).val (chart.input (q, f)).val (1 : ℂ)
  have hEntry (p : Packet) (e f r x y : Qubit) :
      V ((x, e), k) ((y, r), (chart.input (p, f)).val) =
        if e = f then a (x, k) (y, chart.output (p, r)) * chart.weight p f r else 0 :=
    active_siteA_siteB_chart_entry b a S chart p k e f r x y
  have hSeed (p q : Packet) (e f : Qubit) (hef : e ≠ f) :
      (compressedEffect ω V k * probe p q e f).trace = 0 := by
    rw [compressedEffect_trace_eq_diag_sum]
    apply Finset.sum_eq_zero; rintro ⟨x, c⟩ _
    rw [conjugated_matrix_unit_entry]
    apply Finset.sum_eq_zero; rintro ⟨v, s⟩ _
    apply Finset.sum_eq_zero; rintro ⟨u, r⟩ _
    rw [hEntry p c e r x u, hEntry q c f s x v]
    by_cases hce : c = e
    · have hcf : c ≠ f := fun h => hef (hce.symm.trans h)
      simp [hcf]
    · simp [hce]
  have hDiagPop (e : Qubit) : (compressedEffect ω V k * probe p q e e).trace = 0 := by
    have hV : V ∈ ctx.G := ctx.hG_mul _ ha _ hb
    have hL := mem_L_complex_of_ann_kern H hDiag hNe (compressedEffect ω V k)
      (fun X hXd hTrH => (ctx.hAnn V hV X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 k)
    obtain ⟨i, j, hij⟩ : ∃ i j, H i j ≠ 0 := by by_contra! hz; exact hNe (Matrix.ext hz)
    have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
    have hiS : i ∈ S := hSat i ⟨j, hij⟩
    have hjS : j ∈ S := hSat j ⟨i, herm_entry_ne_zero H hH i j hij⟩
    obtain ⟨⟨m, e'⟩, hm⟩ := chart.input.surjective ⟨i, hiS⟩
    obtain ⟨⟨n, f'⟩, hn⟩ := chart.input.surjective ⟨j, hjS⟩
    have hm' : (chart.input (m, e')).val = i := congrArg Subtype.val hm
    have hn' : (chart.input (n, f')).val = j := congrArg Subtype.val hn
    have hef : e' ≠ f' := fun h => by
      subst f'; exact hij (by rw [← hm', ← hn']; exact hInProper m n e')
    have hZ : compressedEffect ω V k i j = 0 := by
      have hs := hSeed n m f' e' hef.symm
      simpa [probe, hm', hn', Matrix.trace_mul_single] using hs
    have hOff := offdiag_of_phase_line H _ hL i j hne hij hZ
      (chart.input (q, e)).val (chart.input (p, e)).val
      (fun h => hpq.symm (congrArg Prod.fst (chart.input.injective (Subtype.ext h))))
    simpa [probe, Matrix.trace_mul_single] using hOff
  let coeff (e : Qubit) (x : Qubit) (u : Path) :=
    a (x, k) (u.1, chart.output (p, u.2)) * chart.weight p e u.2
  let coeff' (e : Qubit) (x : Qubit) (v : Path) :=
    a (x, k) (v.1, chart.output (q, v.2)) * chart.weight q e v.2
  have hSum (ρ : PMat) (e : Qubit) :
      (compressedEffect ρ V k * probe p q e e).trace =
        ∑ x : Qubit, ∑ v : Path, ∑ u : Path, coeff e x u * ρ u v * star (coeff' e x v) := by
    simp only [compressedEffect_trace_eq_diag_sum, probe, conjugated_matrix_unit_entry,
      Fintype.sum_prod_type, Fin.sum_univ_two, coeff, coeff', hEntry]
    fin_cases e <;> simp
  choose χ hUnit hWeights using r3_g16_active_split_chart_signed_weights b S hSplit chart
  have hPstar (x : Path) : star (bobParity x) = bobParity x := by
    by_cases h : x.2 = 0 <;> simp [bobParity, h]
  have hL (x : Qubit) (u : Path) : coeff 1 x u = χ p * bobParity u * coeff 0 x u := by
    simp only [coeff, hWeights, bobParity]; ring
  have hR (x : Qubit) (v : Path) : coeff' 1 x v = χ q * bobParity v * coeff' 0 x v := by
    simp only [coeff', hWeights, bobParity]; ring
  have hχ (t : Packet) : χ t ≠ 0 := fun ht => by simpa [ht] using hUnit t
  have h0 := hDiagPop 0
  have h1 := hDiagPop 1
  rw [hSum] at h0 h1
  let factor := χ p * star (χ q)
  have hEq (x : Qubit) (v u : Path) :
      coeff 1 x u * ω u v * star (coeff' 1 x v) =
        factor * (coeff 0 x u * (bobParity u * ω u v * bobParity v) * star (coeff' 0 x v)) := by
    rw [hL, hR]; simp only [star_mul, hPstar, factor]; ring
  simp only [hEq, ← Finset.mul_sum] at h1
  have hParity := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hχ p) (star_ne_zero.mpr (hχ q)))
  let ρodd : PMat := fun u v => (ω u v - bobParity u * ω u v * bobParity v) / 2
  change (compressedEffect ρodd V k * probe p q 0 0).trace = 0
  rw [hSum]
  rw [show (∑ x : Qubit, ∑ v : Path, ∑ u : Path, coeff 0 x u * ρodd u v * star (coeff' 0 x v)) =
      ((∑ x : Qubit, ∑ v : Path, ∑ u : Path, coeff 0 x u * ω u v * star (coeff' 0 x v)) -
        (∑ x : Qubit, ∑ v : Path, ∑ u : Path,
          coeff 0 x u * (bobParity u * ω u v * bobParity v) * star (coeff' 0 x v))) * (1 / 2) by
      have he (A D u v : ℂ) : A * ((u - v) / 2) * D = (A * u * D - A * v * D) * (1 / 2) := by ring
      simp only [ρodd, he, ← Finset.sum_mul, Finset.sum_sub_distrib],
    h0, hParity, sub_self, zero_mul]

include hDiag hNe hKern hSlice hr in
private theorem color_card_of_large
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (color : M → Qubit) (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j) :
    ((compSet H hH c).filter fun i => color i = 0).card = 2 ∧
    ((compSet H hH c).filter fun i => color i = 1).card = 2 := by
  obtain ⟨hFour, _, t, _, _, _, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  let S := compSet H hH c
  let side (a : Qubit) := S.filter fun i => color i = a
  let K : CMatrix M M := fun i j =>
    if compOf H hH i = c ∧ compOf H hH j = c then ((t / 2 : ℝ) : ℂ) * H i j else 0
  let P : CMatrix M M := Matrix.diagonal fun i => if compOf H hH i = c then 1 else 0
  change K * K = P at hSq
  have hOpp (a : Qubit) : ∀ v : Qubit, v ≠ a ↔ v = 1 - a := fun v => by
    fin_cases a <;> fin_cases v <;> decide
  have hRow (a : Qubit) (i : M) (hi : i ∈ side a) :
      ∑ j ∈ side (1 - a), K i j * K j i = 1 := by
    have hic := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hia := (Finset.mem_filter.mp hi).2
    have he := congrFun (congrFun hSq i) i
    change (K * K) i i = P i i at he
    rw [Matrix.mul_apply, show P i i = 1 by simp [P, hic]] at he
    rw [← he]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    suffices K i j = 0 by rw [this, zero_mul]
    by_cases hjc : compOf H hH j = c
    · have hja : color j = a := by
        by_contra hn
        exact hj (Finset.mem_filter.mpr ⟨by simp [S, compSet, hjc], (hOpp _ _).mp hn⟩)
      have hz : H i j = 0 := by
        by_contra hn; exact hProper _ _ hn (hia.trans hja.symm)
      simp [K, hz]
    · simp [K, hjc]
  have hBalance : ((side 0).card : ℂ) = ((side 1).card : ℂ) := calc
    _ = ∑ i ∈ side 0, ∑ j ∈ side 1, K i j * K j i := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      exact Finset.sum_congr rfl fun i hi => (hRow 0 i hi).symm
    _ = ∑ j ∈ side 1, ∑ i ∈ side 0, K j i * K i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      exact Finset.sum_congr rfl fun j hj => hRow 1 j hj
  have hNat : (side 0).card = (side 1).card := by exact_mod_cast hBalance
  have hPart : (side 0).card + (side 1).card = 4 := by
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun i => color i = 0)
    have hp (i : M) : color i ≠ 0 ↔ color i = 1 := by
      have h := hOpp 0 (color i)
      rwa [show (1 - 0 : Qubit) = 1 by decide] at h
    simpa only [side, hp, S, hFour] using he
  change (side 0).card = 2 ∧ (side 1).card = 2
  omega

include hDiag hNe hKern hSlice hr in
private theorem color_chart_of_large
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (color : M → Qubit) (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j) :
    ∃ e : Qubit × Qubit ≃ ↥(compSet H hH c), ∀ a i, color (e (a, i) : M) = a := by
  let S := compSet H hH c
  obtain ⟨h0, h1⟩ := color_card_of_large ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG color hProper
  have hCard (a : Qubit) : (S.filter fun i => color i = a).card = 2 := by
    fin_cases a
    · exact h0
    · exact h1
  let f (a : Qubit) := (Finset.equivFinOfCardEq (hCard a)).symm
  let value (p : Qubit × Qubit) : ↥S :=
    ⟨(f p.1 p.2).val, (Finset.mem_filter.mp (f p.1 p.2).property).1⟩
  have hColor (p : Qubit × Qubit) : color (value p).val = p.1 :=
    (Finset.mem_filter.mp (f p.1 p.2).property).2
  have hInj : Function.Injective value := by
    rintro ⟨a, i⟩ ⟨d, j⟩ h
    have hT : a = d :=
      (hColor (a, i)).symm.trans ((congrArg (fun z : ↥S => color z.val) h).trans (hColor (d, j)))
    subst d
    have hij := (f a).injective (Subtype.ext (congrArg (fun z : ↥S => z.val) h))
    exact Prod.ext rfl hij
  have hSurj : Function.Surjective value := by
    rintro ⟨j, hj⟩
    let l : ↥(S.filter fun i => color i = color j) := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    refine ⟨(color j, (f (color j)).symm l), Subtype.ext ?_⟩
    exact congrArg (fun z : ↥(S.filter fun i => color i = color j) => z.val)
      ((f (color j)).apply_symm_apply l)
  exact ⟨Equiv.ofBijective value ⟨hInj, hSurj⟩, fun a i => hColor (a, i)⟩

include hDiag hNe hKern hSlice hr in
private theorem opposite_colors_edge_of_large
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (color : M → Qubit) (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c)
    (hOpp : color i ≠ color j) : H i j ≠ 0 := by
  obtain ⟨hFour, _, t, _, _, _, _, _, ht, _, _, _, _, _, _, _, hSq, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  have hasNeighbor (u : M) (hu : u ∈ compSet H hH c) : ∃ v, H u v ≠ 0 := by
    by_contra! h0
    have huc : compOf H hH u = c := (Finset.mem_filter.mp hu).2
    have he := congrFun (congrFun hSq u) u
    simp [Matrix.mul_apply, huc, h0] at he
  have twoNeighbors (u : M) (hu : u ∈ compSet H hH c) : ∃ v w, v ≠ w ∧ H u v ≠ 0 ∧ H u w ≠ 0 := by
    obtain ⟨v, hv⟩ := hasNeighbor u hu
    by_contra! h
    have hOnly (z : M) (hz : z ≠ v) : H u z = 0 := h v z (Ne.symm hz) hv
    have huv : u ≠ v := fun e => hv (e ▸ hDiag u)
    have huc : compOf H hH u = c := (Finset.mem_filter.mp hu).2
    have hvc : compOf H hH v = c :=
      ((compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨huv, hv⟩)).symm.trans huc
    let K : CMatrix M M := fun a b => if compOf H hH a = c ∧ compOf H hH b = c
      then ((t / 2 : ℝ) : ℂ) * H a b else 0
    let P : CMatrix M M := Matrix.diagonal (fun a => if compOf H hH a = c then 1 else 0)
    change K * K = P at hSq
    have ht' : ((t / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero ht two_ne_zero)
    have hClosed (a : M) (ha : a ∈ ({u, v} : Finset M)) (b : M) (hb : b ∉ ({u, v} : Finset M)) :
        H a b = 0 := by
      have hbu : b ≠ u := fun e => hb (by simp [e])
      have hbv : b ≠ v := fun e => hb (by simp [e])
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hOnly b hbv
      · rw [Finset.mem_singleton.mp ha]
        by_cases hbc : compOf H hH b = c
        · have he := congrFun (congrFun hSq u) b
          change (K * K : CMatrix M M) u b = P u b at he
          rw [Matrix.mul_apply, Finset.sum_eq_single v] at he
          · have hProd : (((t / 2 : ℝ) : ℂ) * H u v) * (((t / 2 : ℝ) : ℂ) * H v b) = 0 := by
              simpa [K, P, huc, hvc, hbc, Matrix.diagonal_apply_ne _ (Ne.symm hbu)] using he
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left
              (mul_ne_zero ht' hv))).resolve_left ht'
          · intro z _ hz; simp [K, hOnly z hz]
          · simp
        · exact H_eq_zero_across_comp H hH (fun e => hbc (e.symm.trans hvc))
    have hBound := Finset.card_le_card
      (component_inside_closed_set H hH {u, v} hClosed u (by simp))
    rw [huc, Finset.card_pair huv] at hBound
    omega
  intro hMissing
  obtain ⟨x, y, hxy, hx, hy⟩ := twoNeighbors i hi
  obtain ⟨z, hz⟩ := hasNeighbor j hj
  have hColor₂ (a b d : Qubit) (h₁ : a ≠ b) (h₂ : a ≠ d) : b = d := by
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  have hcx : color x = color j := hColor₂ _ _ _ (hProper _ _ hx) hOpp
  have hcy : color y = color j := hColor₂ _ _ _ (hProper _ _ hy) hOpp
  have hcz : color z = color i := hColor₂ _ _ _ (hProper _ _ hz) hOpp.symm
  have hzi : z ≠ i := fun e => by
    subst z; exact hz (by
      have he := congrFun (congrFun hH.eq j) i
      simp [Matrix.conjTranspose_apply, hMissing] at he; exact he.symm)
  have hxj : x ≠ j := fun e => hx (e ▸ hMissing)
  have hyj : y ≠ j := fun e => hy (e ▸ hMissing)
  have hix : i ≠ x := fun e => hOpp ((congrArg color e).trans hcx)
  have hiy : i ≠ y := fun e => hOpp ((congrArg color e).trans hcy)
  have hij : i ≠ j := fun e => hOpp (congrArg color e)
  have hzx : z ≠ x := fun e => hOpp (hcz.symm.trans ((congrArg color e).trans hcx))
  have hzy : z ≠ y := fun e => hOpp (hcz.symm.trans ((congrArg color e).trans hcy))
  have hzj : z ≠ j := fun e => hOpp (hcz.symm.trans (congrArg color e))
  have hm (a b : M) (he : H a b ≠ 0) : compOf H hH a = compOf H hH b :=
    (compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨fun en => he (en ▸ hDiag a), he⟩)
  have hic : compOf H hH i = c := (Finset.mem_filter.mp hi).2
  have hjc : compOf H hH j = c := (Finset.mem_filter.mp hj).2
  have hSub : ({i, z, x, y, j} : Finset M) ⊆ compSet H hH c := by
    simp [Finset.insert_subset_iff, compSet, hic, hjc, (hm _ _ hx).symm.trans hic,
      (hm _ _ hy).symm.trans hic, (hm _ _ hz).symm.trans hjc]
  have hFive : ({i, z, x, y, j} : Finset M).card = 5 := by
    simp [Finset.card_insert_of_notMem, Ne.symm hzi, hix, hiy, hij, hzx, hzy, hzj, hxy, hxj, hyj]
  have h := Finset.card_le_card hSub
  rw [hFive, hFour] at h
  omega

include hDiag hNe hKern hSlice hr in
/-- `hLarge`-free lift of `actual_phase_sectors` for a single large-to-large image pair `(c, d)`. -/
private theorem actual_phase_sectors_of_large_pair
    (c d : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (hd : 3 ≤ (compSet H hH d).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hMoveCD : g * Qproj (compSet H hH c) * gᴴ = Qproj (compSet H hH d))
    (e : Qubit × Qubit ≃ ↥(compSet H hH c))
    (color : M → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (hColor : ∀ a i, color (colorEmbedding e (a, i)) = a)
    (s : ℝ) (hs : s * s = 1 / 2) :
    ∃ (f : Qubit × Qubit ≃ ↥(compSet H hH d)) (Fi Fo P Q V : QMat),
      (∀ a i, color (colorEmbedding f (a, i)) = a) ∧
      (∀ i j, Fi i j ≠ 0) ∧ (∀ i j, Fo i j ≠ 0) ∧
      (Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) ∧ (Foᴴ * Fo = 1 ∧ Fo * Foᴴ = 1) ∧
      (Pᴴ * P = 1 ∧ P * Pᴴ = 1) ∧ (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0) ∧
      (∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0) ∧
      g.submatrix (gateEmbedding f) (gateEmbedding e) =
        physicalFrame Fi Fo P Q V s := by
  obtain ⟨_, _, ti, tOut, ei, eo, T, _, hti, hto, _, hei, heo, _, _, _, hSquareI, hSquareO, hMove,
    hPullZ, _, hPushZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  rw [component_projection_eq H hH c] at hMove
  have hTeq : T = compSet H hH d := coordinate_support_injective (hMove.symm.trans hMoveCD)
  subst T
  obtain ⟨f, hf⟩ := color_chart_of_large ctx H hH hDiag hNe hKern hSlice hr d hd g hg hG color hProper
  let S := compSet H hH c
  let T := compSet H hH d
  let Ki := supportedPhase H S (ti / 2)
  let Ko := supportedPhase H T (tOut / 2)
  have heSq : Ki * Ki = mediatorSupportProj S := by
    change supportedPhase H S _ * supportedPhase H S _ = _
    unfold supportedPhase
    simpa [S, mediatorSupportProj, compSet] using hSquareI
  have hfSq : Ko * Ko = mediatorSupportProj T := by
    change supportedPhase H T _ * supportedPhase H T _ = _
    unfold supportedPhase
    simpa [T, mediatorSupportProj, Matrix.of_apply] using hSquareO
  have hUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 :=
    ⟨localLiftA_unitary_left g (ctx.hG_unit _ hg).1, localLiftA_unitary_right g (ctx.hG_unit _ hg).2⟩
  obtain ⟨hRow, hCol⟩ := comp_gate_support g S T e f hUnit.1 hMoveCD
  let A := g.submatrix (gateEmbedding f) (gateEmbedding e)
  have hA := restrict_unitary (gateEmbedding f) (gateEmbedding e) g hUnit.1 hUnit.2 hRow hCol
  have hScaleNe (ε t : ℝ) (hε : ε = 1 ∨ ε = -1) (ht : t ≠ 0) : ε * (t / 2) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [ht]
  have hOppEdge (q : GraphComp H hH) (hq : 3 ≤ (compSet H hH q).card)
      (eqChart : Qubit × Qubit ≃ ↥(compSet H hH q))
      (hColQ : ∀ a i, color (colorEmbedding eqChart (a, i)) = a) (i j : Qubit) :
      H (colorEmbedding eqChart (0, i)) (colorEmbedding eqChart (1, j)) ≠ 0 :=
    opposite_colors_edge_of_large ctx H hH hDiag hNe hKern hSlice hr q hq g hg hG color hProper
      _ _ (colorEmbedding_mem eqChart (0, i)) (colorEmbedding_mem eqChart (1, j))
      (by rw [hColQ, hColQ]; decide)
  obtain ⟨Fi, hFiL, hFiR, hFiNe, hFi⟩ :=
    phase_color_restriction H hH S e color hColor hProper _ (hScaleNe ei ti hei hti)
      (supportedPhase_square_sign H S _ ei hei heSq) (hOppEdge c hc e hColor)
  obtain ⟨Fo, hFoL, hFoR, hFoNe, hFo⟩ :=
    phase_color_restriction H hH T f color hf hProper _ (hScaleNe eo tOut heo hto)
      (supportedPhase_square_sign H T _ eo heo hfSq) (hOppEdge d hd f hf)
  have hRestrictZ := restrict_pauli e f g hRow hCol pauliZ (1 : CMatrix M M)
  have hMul (U : Finset M) (t ε : ℝ) :
      (ε : ℂ) • ((1 : QMat) ⊗ₖ supportedPhase H U t) =
        (1 : QMat) ⊗ₖ supportedPhase H U (ε * t) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, supportedPhase,
      Complex.ofReal_mul]
    split <;> ring
  have hRawI : ((1 : QMat) ⊗ₖ mediatorSupportProj S) *
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
      (1 : QMat) ⊗ₖ supportedPhase H S (ei * (ti / 2)) := by
    rw [← hMul]; unfold supportedPhase
    simpa [S, mediatorSupportProj, compSet] using hPullZ
  have hRawO : ((1 : QMat) ⊗ₖ mediatorSupportProj T) *
      (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
      (1 : QMat) ⊗ₖ supportedPhase H T (eo * (tOut / 2)) := by
    rw [← hMul]; unfold supportedPhase
    simpa [T, mediatorSupportProj, Matrix.of_apply] using hPushZ
  have hZ1 : Aᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      (1 : QMat) ⊗ₖ colorPhase Fi := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding e) (gateEmbedding e)) hRawI
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.1, restrict_kron, hFi,
      Matrix.submatrix_one _ (colorEmbedding f).injective] at hh
    exact hh
  have hZ2 : A * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Aᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fo := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding f) (gateEmbedding f)) hRawO
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.2, restrict_kron, hFo,
      Matrix.submatrix_one _ (colorEmbedding e).injective] at hh
    exact hh
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hG' := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
  obtain ⟨_, _, _, _, _, _, _, J', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPushX, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd gᴴ hg' hG'
  have hRawX : gᴴ * (pauliX ⊗ₖ mediatorSupportProj T) * g = pauliZ ⊗ₖ J' := by
    simpa [T, mediatorSupportProj, compSet] using hPushX
  have hX : Aᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      pauliZ ⊗ₖ J'.submatrix (colorEmbedding e) (colorEmbedding e) := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding e) (gateEmbedding e)) hRawX
    dsimp only at hh
    rw [(restrict_pauli e f g hRow hCol pauliX _).1, restrict_supportProj, restrict_kron] at hh
    exact hh
  obtain ⟨P, Q, V, hP, hQ, hV, hForm⟩ :=
    phase_eigen_sectors A hA.1 hA.2 Fi Fo ⟨hFiL, hFiR⟩ ⟨hFoL, hFoR⟩ hZ1 hZ2 _ hX s hs
  exact ⟨f, Fi, Fo, P, Q, V, hf, hFiNe, hFoNe, ⟨hFiL, hFiR⟩, ⟨hFoL, hFoR⟩,
    hP, hQ, hV, hRow, hCol, hForm⟩

omit [Fintype B] [Nonempty B] in
private theorem active_packet_component_cases
    {Packet : Type} (out : Packet × Qubit ↪ M) (S : Finset M)
    (hCov : ∀ x ∈ S, x ∈ Set.range out) (e : Qubit × Qubit ≃ ↥S)
    (color : M → Qubit)
    (hOutColor : ∀ p r, color (out (p, r)) = r)
    (hColor : ∀ a i, color (e (a, i)).val = a) :
    (∃ p q : Packet, p ≠ q ∧ out (p, 0) ∈ S ∧ out (p, 1) ∉ S ∧ out (q, 1) ∈ S) ∨
      ∃ (packet : Qubit ↪ Packet) (chart : Qubit × Qubit ≃ ↥S),
        ∀ a i, (chart (a, i)).val = out (packet i, a) := by
  let inv (x : ↥S) : Packet × Qubit := (hCov x.val x.property).choose
  have hInv (x : ↥S) : out (inv x) = x.val := (hCov x.val x.property).choose_spec
  let p (i : Qubit) := (inv (e (0, i))).1
  let q (i : Qubit) := (inv (e (1, i))).1
  have hp (i : Qubit) : out (p i, 0) = (e (0, i)).val := by
    have hC : (inv (e (0, i))).2 = 0 := by
      rw [← hOutColor (inv (e (0, i))).1 (inv (e (0, i))).2, Prod.mk.eta, hInv, hColor 0 i]
    have hEq : (p i, (0 : Qubit)) = inv (e (0, i)) := Prod.ext rfl hC.symm
    rw [hEq, hInv]
  have hq (i : Qubit) : out (q i, 1) = (e (1, i)).val := by
    have hC : (inv (e (1, i))).2 = 1 := by
      rw [← hOutColor (inv (e (1, i))).1 (inv (e (1, i))).2, Prod.mk.eta, hInv, hColor 1 i]
    have hEq : (q i, (1 : Qubit)) = inv (e (1, i)) := Prod.ext rfl hC.symm
    rw [hEq, hInv]
  have hPinj : Function.Injective p := fun i j h =>
    congrArg Prod.snd (e.injective (Subtype.ext
      ((hp i).symm.trans ((congrArg (fun x => out (x, 0)) h).trans (hp j)))))
  by_cases h : ∃ i : Qubit, out (p i, 1) ∉ S
  · obtain ⟨i, hi⟩ := h
    have hq1 : out (q 0, 1) ∈ S := hq 0 ▸ (e (1, 0)).property
    exact Or.inl ⟨p i, q 0, fun h => hi (h.symm ▸ hq1), hp i ▸ (e (0, i)).property, hi, hq1⟩
  · have hs (a i : Qubit) : out (p i, a) ∈ S := by
      fin_cases a
      · exact hp i ▸ (e (0, i)).property
      · exact Classical.byContradiction fun hi => h ⟨i, hi⟩
    let chart (x : Qubit × Qubit) : ↥S := ⟨out (p x.2, x.1), hs x.1 x.2⟩
    have hInj : Function.Injective chart := by
      intro i j hh
      have hh' := Prod.mk.inj (out.injective (congrArg Subtype.val hh))
      exact Prod.ext hh'.2 (hPinj hh'.1)
    have hSur : Function.Surjective chart := by
      have hs' : Function.Surjective (e.symm ∘ chart) :=
        Finite.injective_iff_surjective.mp (e.symm.injective.comp hInj)
      intro a
      obtain ⟨i, hi⟩ := hs' (e.symm a)
      exact ⟨i, e.symm.injective hi⟩
    exact Or.inr ⟨⟨p, hPinj⟩, Equiv.ofBijective chart ⟨hInj, hSur⟩, fun _ _ => rfl⟩

omit [Nonempty B] in
private theorem active_chart_weight_unit (b : Gate) (hb : bᴴ * b = 1)
    (S : Set M) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (p : Packet) (a r : Qubit) :
    chart.weight p a r * star (chart.weight p a r) = 1 := by
  have hh := congrFun (congrFun hb (r, (chart.input (p, a)).val)) (r, (chart.input (p, a)).val)
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_prod_type] at hh
  have h (x : Qubit) :
      ∑ k : M, bᴴ (r, (chart.input (p, a)).val) (x, k) * b (x, k) (r, (chart.input (p, a)).val) =
        if x = a then star (chart.weight p a r) * chart.weight p a r else 0 := by
    by_cases hxa : x = a <;> simp [Matrix.conjTranspose_apply, chart.column, hxa]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
  simpa only [mul_comm] using hh

include hDiag hNe hKern hSlice hr in
/-- **Mixed-Size Equatorial-B Active-Split Exclusion (Zero `hLarge`, Zero `hTwo`, Zero `hNoThree`):**
Whenever `g` maps at least ONE large component `c` onto a large component `d`, NO admitted
Equatorial-B Bob letter `b` can be active-split (`∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S'`),
even in the presence of arbitrarily many equal-weight 2-vertex components and arbitrarily
many isolated spectators! -/
theorem r3_g16_mixed_equatorialB_no_active_split_of_large_image
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c d : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (hd : 3 ≤ (compSet H hH d).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hMoveCD : g * Qproj (compSet H hH c) * gᴴ = Qproj (compSet H hH d))
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    (hSatPair : ∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S') : False := by
  have hSat : ∀ i, Active H i → i ∈ S := fun i ⟨j, hij⟩ => (hSatPair i j hij).1
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hbL := localLiftA_unitary_left b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).1
  have hbR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  obtain ⟨Packet, ⟨chart⟩⟩ := activeSplitPacketChart_of_split_or_local b hbL S hSplit
  letI : Finite Packet := Finite.of_injective (fun t => (chart.input (t, 0)).val)
    (fun p q h => congrArg Prod.fst (chart.input.injective (Subtype.ext h)))
  letI : Fintype Packet := Fintype.ofFinite Packet
  have hCov : ∀ x, Active H x → x ∈ Set.range chart.output :=
    r3_g16_active_split_chart_covers ctx H hH hDiag hNe hKern hSlice hrB g hg hG b hb S hSplit hSat chart
  obtain ⟨hOutProper, hInProper, hMargB01⟩ :=
    r3_g16_active_split_chart_proper_and_marginal ctx H hH hDiag hNe hKern hSlice hr
      c hc g hg hG b hb S S' hSplit hSplit' hSat chart
  -- Define `color : M → Qubit` using `chart.output` on `Set.range chart.output`.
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
  have hCompAct (q : GraphComp H hH) (hq : 3 ≤ (compSet H hH q).card) (x : M)
      (hx : x ∈ compSet H hH q) : Active H x := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice q hq g hg hG
    by_contra hIso
    have h0 : ∀ y, H x y = 0 := fun y => by by_contra h; exact hIso ⟨y, h⟩
    have he := congrFun (congrFun hSq x) x
    simp [Matrix.mul_apply, (Finset.mem_filter.mp hx).2, h0] at he
  have hMargA := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).2.1
  -- Transverse norm inequality `‖α‖ ≠ ‖β‖` (uses ONLY `hMargA`, zero `hLarge`!).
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
    intro h
    apply hn
    rw [hDet, mul_comm (star α) α, mul_comm (star β) β]
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, h, sub_self]
  have hSource := odd_eq_xSource ctx.ω.matrix ctx.ω.positive.isHermitian
    (active_split_odd_support_of_marginal ctx hSlice hMargB01)
  -- Native A population diagonal for both `g` and `gᴴ` (ZERO `hLarge`, ZERO `hTwo`!).
  have hDiagG := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG g hg
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hDiagG' := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG gᴴ hg'
  -- Raw postB population formula for `ActiveSplitPacketChart`.
  have hRawPostB (ρ : PMat) (k : M) (p q : Packet) :
      (compressedEffect ρ (localLiftA g * localLiftB b) k *
        Matrix.single (chart.input (p, 0)).val (chart.input (q, 0)).val 1).trace =
      ∑ x : Qubit, ∑ v : Path, ∑ u : Path,
        (g (x, k) (u.1, chart.output (p, u.2)) * chart.weight p 0 u.2) * ρ u v *
          star (g (x, k) (v.1, chart.output (q, v.2)) * chart.weight q 0 v.2) := by
    rw [compressedEffect_trace_eq_diag_sum]
    simp only [conjugated_matrix_unit_entry, Fintype.sum_prod_type, Fin.sum_univ_two,
      active_siteA_siteB_chart_entry]
    norm_num
  -- PostB odd population readout for any `p ≠ q`.
  have hPostB_odd (p q : Packet) (hpq : p ≠ q) (k : M) :
      (compressedEffect (xSource α β) (localLiftA g * localLiftB b) k *
        Matrix.single (chart.input (p, 0)).val (chart.input (q, 0)).val 1).trace = 0 := by
    have h := active_split_postB_odd_population ctx H hH hDiag hNe hKern b g hb hg S hSplit hSat
      chart hInProper p q hpq k
    dsimp only at h
    rwa [hSource] at h
  -- Extract color chart on `c` and split into crossing vs contained!
  obtain ⟨e, he⟩ := color_chart_of_large ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG color hProper
  let s := Real.sqrt (1 / 2)
  have hs : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  rcases active_packet_component_cases chart.output (compSet H hH c)
      (fun x hx => hCov x (hCompAct c hc x hx)) e color hOutColor he with
    ⟨p, q, hpq, hp0, hp1, hq1⟩ | ⟨packet, e', he'⟩
  · -- **Branch 1: Crossing output packet → fires `crossing_frame_false`!**
    obtain ⟨f, Fi, Fo, P, Q, V, hf, hFiNe, hFoNe, hFi, hFo, hP, hQ, hV, hRow, _, hForm⟩ :=
      actual_phase_sectors_of_large_pair ctx H hH hDiag hNe hKern hSlice hr c d hc hd g hg hG
        hMoveCD e color hProper he s hs
    have hD := restricted_native_diagonal ctx.ω.matrix g e f hMargA hDiagG
    rw [hForm] at hD
    have hComp (r k : Qubit) := nativeFrame_complements Fi Fo P Q V s hs
      hFi hFo.1 hFiNe hP.2 hQ.2 hD r k
    have hR := complement_has_zero_diag Fo (Q * Pᴴ) hFo.1 hComp
    have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e hMargA hDiagG'
    have hForm' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f) =
        physicalFrame Fo Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s := by
      rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi Fo P Q V s hP.1]
    rw [hForm'] at hD'
    have hQ' : (Vᴴ * Pᴴ) * (Vᴴ * Pᴴ)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, hV.1]
    have hComp' (r k : Qubit) :
        colorProjector Fi r k + (Vᴴ)ᴴ * colorProjector Fi r k * Vᴴ = 1 := by
      have hh := nativeFrame_complements Fo Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s hs
        hFo hFi.1 hFoNe (by simpa using hP.1) hQ' hD' r k
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hP.1, Matrix.mul_one] using hh
    have hDV (i : Qubit) : V i i = 0 := star_eq_zero.mp ((complement_has_zero_diag Fi Vᴴ hFi.1 hComp').1 i)
    obtain ⟨⟨a, i⟩, hi⟩ := e.surjective ⟨chart.output (p, 0), hp0⟩
    obtain ⟨⟨z, j⟩, hj⟩ := e.surjective ⟨chart.output (q, 1), hq1⟩
    have hi' : (e (a, i)).val = chart.output (p, 0) := congrArg Subtype.val hi
    have hj' : (e (z, j)).val = chart.output (q, 1) := congrArg Subtype.val hj
    have ha : a = 0 := (he a i).symm.trans (by rw [hi', hOutColor])
    have hz : z = 1 := (he z j).symm.trans (by rw [hj', hOutColor])
    subst a; subst z
    apply crossing_frame_false Fi Fo P Q V s hs hFiNe hFoNe hFo hP hQ hV hDV hR α β hRank i j
    intro r k
    dsimp only
    let k₀ := colorEmbedding f (r, k)
    have hOff (x u : Qubit) : g (x, k₀) (u, chart.output (p, 1)) = 0 :=
      hRow (x, r, k) (u, chart.output (p, 1)) (fun he => hp1 ((mem_gateEmbedding e _).mp he))
    have hRead := hPostB_odd p q hpq k₀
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
        physicalFrame Fi Fo P Q V s (a', r, k) (u', v', x') =
          g (a', k₀) (u', (e (v', x')).val) := by
      rw [← hForm]; rfl
    simp only [nativePull, hEntry, hi', hj', star_sum, star_mul, star_star]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hTermEq (x : Qubit) :
        α * (star (g (x, k₀) (1, chart.output (q, 1))) * g (x, k₀) (0, chart.output (p, 0))) +
          star β * (star (g (x, k₀) (0, chart.output (q, 1))) * g (x, k₀) (1, chart.output (p, 0))) =
        α * (g (x, k₀) (0, chart.output (p, 0)) * star (g (x, k₀) (1, chart.output (q, 1)))) +
          star β * (g (x, k₀) (1, chart.output (p, 0)) * star (g (x, k₀) (0, chart.output (q, 1)))) := by
      ring
    rw [Finset.sum_congr rfl (fun x _ => hTermEq x)]
    exact hCross
  · -- **Branch 2: Two contained output packets in `compSet c` → fires `weighted_contained_frame_false`!**
    have he'Color (a i : Qubit) : color (colorEmbedding e' (a, i)) = a := by
      change color (e' (a, i)).val = a
      rw [he' a i, hOutColor]
    obtain ⟨f, Fi, Fo, P, Q, V, hf, hFiNe, hFoNe, hFi, hFo, hP, hQ, hV, _, hCol, hForm⟩ :=
      actual_phase_sectors_of_large_pair ctx H hH hDiag hNe hKern hSlice hr c d hc hd g hg hG
        hMoveCD e' color hProper he'Color s hs
    have hD := restricted_native_diagonal ctx.ω.matrix g e' f hMargA hDiagG
    rw [hForm] at hD
    have hComp (r k : Qubit) := nativeFrame_complements Fi Fo P Q V s hs
      hFi hFo.1 hFiNe hP.2 hQ.2 hD r k
    have hR := complement_has_zero_diag Fo (Q * Pᴴ) hFo.1 hComp
    have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e' hMargA hDiagG'
    have hForm' : gᴴ.submatrix (gateEmbedding e') (gateEmbedding f) =
        physicalFrame Fo Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s := by
      rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi Fo P Q V s hP.1]
    rw [hForm'] at hD'
    have hQ' : (Vᴴ * Pᴴ) * (Vᴴ * Pᴴ)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, hV.1]
    have hComp' (r k : Qubit) :
        colorProjector Fi r k + (Vᴴ)ᴴ * colorProjector Fi r k * Vᴴ = 1 := by
      have hh := nativeFrame_complements Fo Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s hs
        hFo hFi.1 hFoNe (by simpa using hP.1) hQ' hD' r k
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hP.1, Matrix.mul_one] using hh
    have hDV' := complement_has_zero_diag Fi Vᴴ hFi.1 hComp'
    have hDV : (∀ i, V i i = 0) ∧ (∀ i, (Fiᴴ * V * Fi) i i = 0) := by
      refine ⟨fun i => star_eq_zero.mp (hDV'.1 i), fun i => ?_⟩
      have hh := hDV'.2 i
      have he : (Fiᴴ * V * Fi)ᴴ = Fiᴴ * Vᴴ * Fi := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← he, Matrix.conjTranspose_apply] at hh
      exact star_eq_zero.mp hh
    -- Key sandwich property on contained packets `packet i` (`i : Qubit`):
    -- Since `chart.output (packet i, r) ∈ compSet c`, `g` maps them strictly into `compSet d ⊆ Set.range chart.output`,
    -- so `W = (localLiftB b)ᴴ * localLiftA g * localLiftB b` maps `chart.input (packet i, e)` strictly into `S`!
    let W : WMat := (localLiftB b)ᴴ * localLiftA g * localLiftB b
    have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hb) _ hg) _ hb
    have hW_entry_S (t p : Packet) (e_out e_in r_out r_in x y : Qubit) :
        W ((x, r_out), (chart.input (t, e_out)).val) ((y, r_in), (chart.input (p, e_in)).val) =
          if e_out = e_in then
            star (chart.weight t e_out r_out) *
              g (x, chart.output (t, r_out)) (y, chart.output (p, r_in)) *
              chart.weight p e_in r_in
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
      rw [show W = (localLiftB b)ᴴ * (localLiftA g * localLiftB b) by simp only [W, Matrix.mul_assoc],
        Matrix.mul_apply, Finset.sum_eq_single ((x, e_out), chart.output (t, r_out))]
      · rw [hLeft, if_pos rfl, active_siteA_siteB_chart_entry b g S chart p _ e_out e_in r_in x y]
        split <;> ring
      · intro z _ hz; rw [hLeft z, if_neg hz, zero_mul]
      · simp
    -- For `p = packet i`, `W ((x, r_out), k) ((y, r_in), in(p, e)) = 0` whenever `k ∉ S`!
    have hW_zero_outside_S (i_pkt : Qubit) (e_in : Qubit) (k : M) (hk : k ∉ S) (x y : Path) :
        W (x, k) (y, (chart.input (packet i_pkt, e_in)).val) = 0 := by
      obtain ⟨xk, Vk, _, _, hColk⟩ := hSplit.1 k hk
      have hxk_not_d : xk ∉ compSet H hH d := by
        intro hmem
        obtain ⟨⟨t, rt⟩, ht⟩ := hCov xk (hCompAct d hd xk hmem)
        -- Row `(0, xk)` of `b` is saturated by `chart` on `S`, contradicting `b` local at `k ∉ S`!
        have hUnitVk : ∃ r : Qubit, Vk 0 r ≠ 0 := by
          by_contra! h0
          have h1 := congrFun (congrFun ‹Vk * Vkᴴ = 1› 0) 0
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
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      rw [show W = (localLiftB b)ᴴ * (localLiftA g * localLiftB b) by simp only [W, Matrix.mul_assoc],
        Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; rintro ⟨u1, u2⟩ _
      apply Finset.sum_eq_zero; intro m _
      by_cases hm : m = xk
      · subst m
        rw [active_siteA_siteB_chart_entry b g S chart (packet i_pkt) xk u2 e_in y2 u1 y1]
        have hg0 : g (u1, xk) (y1, chart.output (packet i_pkt, y2)) = 0 := by
          have hOut : chart.output (packet i_pkt, y2) = colorEmbedding e' (y2, i_pkt) := (he' y2 i_pkt).symm
          rw [hOut]
          exact hCol (u1, xk) (y1, y2, i_pkt) (fun h => hxk_not_d ((mem_gateEmbedding f _).mp h))
        simp [hg0]
      · simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hColk, hm]
    -- Therefore for `i ≠ j` in `Qubit` and any `e : Qubit`,
    -- `partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single (in(packet i, e)) (in(packet j, e)) 1) * Wᴴ) = 0`!
    have hDiagMatter (i j : Qubit) (hij : i ≠ j) (e : Qubit) :
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ
          Matrix.single (chart.input (packet i, e)).val (chart.input (packet j, e)).val 1) * Wᴴ) = 0 := by
      let u := (chart.input (packet i, e)).val
      let w := (chart.input (packet j, e)).val
      have huw : u ≠ w := fun h => hij (packet.injective (congrArg Prod.fst (chart.input.injective (Subtype.ext h))))
      by_cases huAct : Active H u
      · -- Case `Active H u`: pick `y` with `H u y ≠ 0`; then `weightedBusEffect ω (Wᴴ (O ⊗ 1) W) u y = 0`!
        obtain ⟨y, huy⟩ := huAct
        have hne_uy : u ≠ y := fun h => huy (h ▸ hDiag u)
        have hyS : y ∈ S := hSat y ⟨u, herm_entry_ne_zero H hH u y huy⟩
        obtain ⟨⟨py, ey⟩, hpy⟩ := chart.input.surjective ⟨y, hyS⟩
        have hpy' : (chart.input (py, ey)).val = y := congrArg Subtype.val hpy
        have he_ne_ey : e ≠ ey := fun h => by
          subst ey; exact huy (by rw [← hpy']; exact hInProper (packet i) py e)
        ext r s
        let O : PMat := Matrix.single s r 1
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
            by_cases h1 : ek = e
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
                hW_entry_S tk (packet i) ek e z1b p2b z1a p2a, if_neg h1, star_zero, zero_mul]
          · rw [Matrix.conjTranspose_apply, hW_zero_outside_S i e k hk z1 p2, star_zero, zero_mul]
        have hOff := offdiag_of_phase_line H Vmat
          (r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hWmem O) u y hne_uy huy hVuy w u huw.symm
        have he := trace_weighted_word_observable ctx.ω.matrix W O (Matrix.single u w 1)
        change (Vmat * Matrix.single u w 1).trace = _ at he
        change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u w 1) * Wᴴ) r s = 0
        simpa only [O, Matrix.trace_mul_single, hOff, smul_zero, Matrix.trace_single_mul, one_smul]
          using he.symm
      · -- Case `¬ Active H u`: `Matrix.single u w 1` is directly in `InQuantumShadowKernel`!
        have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single u w (1 : ℂ)) := by
          rw [hKern]
          refine ⟨fun k => ?_, ?_⟩
          · by_cases hk : k = u
            · subst k; rw [Matrix.single_apply, if_neg (fun h => huw h.2.symm)]
            · rw [Matrix.single_apply, if_neg (fun h => hk h.1.symm)]
          · rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
            by_contra hnz
            exact huAct ⟨w, herm_entry_ne_zero H hH w u hnz⟩
        exact (ctx.hAnn W hWmem _ hKer).1
    -- Odd-source sandwich matter readout on `(packet i, packet j)` (`i ≠ j`)!
    choose χ hχUnit hχW using r3_g16_active_split_chart_signed_weights b S hSplit chart
    have hχNe (t : Packet) : χ t ≠ 0 := fun h => by simpa [h] using hχUnit t
    have hPstar (x : Path) : star (bobParity x) = bobParity x := by
      by_cases h : x.2 = 0 <;> simp [bobParity, h]
    have hPne (x : Path) : bobParity x ≠ 0 := by
      by_cases h : x.2 = 0 <;> simp [bobParity, h]
    have hSandwichFlip (t p : Packet) (x y : Path) :
        W (x, (chart.input (t, 1)).val) (y, (chart.input (p, 1)).val) =
          star (χ t) * χ p * bobParity x * bobParity y *
            W (x, (chart.input (t, 0)).val) (y, (chart.input (p, 0)).val) := by
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      rw [hW_entry_S t p 1 1 x2 y2 x1 y1, hW_entry_S t p 0 0 x2 y2 x1 y1, if_pos rfl, if_pos rfl,
        hχW t x2, hχW p y2]
      simp only [bobParity, star_mul]
      have hs (u : Qubit) : star (if u = 0 then (1 : ℂ) else -1) = if u = 0 then 1 else -1 := by
        fin_cases u <;> simp
      rw [hs]
      ring
    have hRawMatter (ρ : PMat) (i j : Qubit) (e : Qubit) (x y : Path) :
        partialTraceRight (W * (ρ ⊗ₖ
          Matrix.single (chart.input (packet i, e)).val (chart.input (packet j, e)).val (1 : ℂ)) * Wᴴ) x y =
        ∑ t : Packet,
          (W * (ρ ⊗ₖ Matrix.single (chart.input (packet i, e)).val (chart.input (packet j, e)).val (1 : ℂ)) * Wᴴ)
            (x, (chart.input (t, e)).val) (y, (chart.input (t, e)).val) := by
      let Pmat : CMatrix M M := Matrix.single (chart.input (packet i, e)).val (chart.input (packet j, e)).val 1
      change (∑ k : M, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, k) (y, k)) =
        ∑ t : Packet, (W * (ρ ⊗ₖ Pmat) * Wᴴ) (x, (chart.input (t, e)).val) (y, (chart.input (t, e)).val)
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
        rw [hW_zero_outside_S i e k hkS x u, zero_mul, zero_mul]
      rw [hSplitSum, ← Equiv.sum_comp chart.input, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_eq_single e]
      · intro f _ hfe
        rw [conjugated_matrix_unit_entry]
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro u _
        rcases x with ⟨x1, x2⟩; rcases u with ⟨u1, u2⟩
        rw [hW_entry_S t (packet i) f e x2 u2 x1 u1, if_neg hfe, zero_mul, zero_mul]
      · simp
    have hOddMatter (i j : Qubit) (hij : i ≠ j) :
        partialTraceRight (W * (xSource α β ⊗ₖ
          Matrix.single (chart.input (packet i, 0)).val (chart.input (packet j, 0)).val (1 : ℂ)) * Wᴴ) = 0 := by
      let P0 : CMatrix M M := Matrix.single (chart.input (packet i, 0)).val (chart.input (packet j, 0)).val 1
      let P1 : CMatrix M M := Matrix.single (chart.input (packet i, 1)).val (chart.input (packet j, 1)).val 1
      let ρZ : PMat := fun u v => bobParity u * ctx.ω.matrix u v * bobParity v
      let ρodd : PMat := fun u v => (ctx.ω.matrix u v - ρZ u v) / 2
      have hOddEq : ρodd = xSource α β := hSource
      rw [← hOddEq]
      ext x y
      rw [hRawMatter ρodd i j 0 x y]
      have hM0 : ∑ t : Packet,
          (W * (ctx.ω.matrix ⊗ₖ P0) * Wᴴ)
            (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) = 0 := by
        rw [← hRawMatter ctx.ω.matrix i j 0 x y, hDiagMatter i j hij 0]; rfl
      have hM1 : ∑ t : Packet,
          (W * (ρZ ⊗ₖ P0) * Wᴴ)
            (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) = 0 := by
        have h1 := congrFun (congrFun (hDiagMatter i j hij 1) x) y
        rw [hRawMatter ctx.ω.matrix i j 1 x y] at h1
        let phase := χ (packet i) * star (χ (packet j))
        have hPhase : phase ≠ 0 := mul_ne_zero (hχNe _) (star_ne_zero.mpr (hχNe _))
        have hTerm (t : Packet) :
            (W * (ctx.ω.matrix ⊗ₖ P1) * Wᴴ)
              (x, (chart.input (t, 1)).val) (y, (chart.input (t, 1)).val) =
            (phase * bobParity x * bobParity y) *
              (W * (ρZ ⊗ₖ P0) * Wᴴ)
                (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) := by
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
          (W * (ρodd ⊗ₖ P0) * Wᴴ)
            (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) =
          ((W * (ctx.ω.matrix ⊗ₖ P0) * Wᴴ)
              (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val) -
            (W * (ρZ ⊗ₖ P0) * Wᴴ)
              (x, (chart.input (t, 0)).val) (y, (chart.input (t, 0)).val)) * (1 / 2) := by
        simp only [P0, conjugated_matrix_unit_entry, ρodd]
        have he (A D O Z : ℂ) : A * ((O - Z) / 2) * D = (A * O * D - A * Z * D) * (1 / 2) := by ring
        simp only [he, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl (fun t _ => hLin t), ← Finset.sum_mul, Finset.sum_sub_distrib,
        hM0, hM1, sub_self, zero_mul]
      rfl
    -- Build weighted frame matrix `G` and fire `weighted_contained_frame_false`!
    have hw (p : Packet) (r : Qubit) : chart.weight p 0 r * star (chart.weight p 0 r) = 1 :=
      active_chart_weight_unit b hbL S chart p 0 r
    let G : CMatrix FrameIndex FrameIndex := fun x y =>
      physicalFrame Fi Fo P Q V s x y * chart.weight (packet y.2.2) 0 y.2.1
    have hG_eq (x y : FrameIndex) :
        G x y = g (gateEmbedding f x) (gateEmbedding e' y) * chart.weight (packet y.2.2) 0 y.2.1 := by
      change physicalFrame Fi Fo P Q V s x y * _ = _
      rw [← hForm]; rfl
    have hEntryG (x : FrameIndex) (u : Path) (i : Qubit) :
        G x (u.1, u.2, i) =
          g (gateEmbedding f x) (u.1, chart.output (packet i, u.2)) * chart.weight (packet i) 0 u.2 := by
      rw [hG_eq x (u.1, u.2, i)]
      have hh : gateEmbedding e' (u.1, u.2, i) = (u.1, chart.output (packet i, u.2)) :=
        Prod.ext rfl (he' u.2 i)
      rw [hh]
    have hM_read : ∀ i j, i ≠ j → ∀ a' b', ∑ k : Qubit, orderedContrast G α β i j (a', 0, k) (b', 0, k) = 0 := by
      intro i j hij a' b'
      let outPkt (k : Qubit) : Packet := (hCov (colorEmbedding f (0, k))
        (hCompAct d hd _ (colorEmbedding_mem f (0, k)))).choose.1
      have hout (k : Qubit) : chart.output (outPkt k, 0) = colorEmbedding f (0, k) := by
        let ch := (hCov (colorEmbedding f (0, k))
          (hCompAct d hd _ (colorEmbedding_mem f (0, k)))).choose
        have hCh : chart.output ch = colorEmbedding f (0, k) :=
          (hCov (colorEmbedding f (0, k))
            (hCompAct d hd _ (colorEmbedding_mem f (0, k)))).choose_spec
        have h0 : ch.2 = 0 := by
          rw [← hOutColor ch.1 ch.2, Prod.mk.eta, hCh, hf 0 k]
        have hEq : (outPkt k, (0 : Qubit)) = ch := Prod.ext rfl h0.symm
        rw [hEq, hCh]
      have hinj : Function.Injective outPkt := fun k l h =>
        congrArg Prod.snd ((colorEmbedding f).injective
          ((hout k).symm.trans ((congrArg (fun p => chart.output (p, 0)) h).trans (hout l))))
      let em : Qubit ↪ Packet := ⟨outPkt, hinj⟩
      let leg (t : Packet) (u : Path) (p x : Qubit) :=
        g (x, chart.output (t, 0)) (u.1, chart.output (packet p, u.2)) * chart.weight (packet p) 0 u.2
      let Fsum (t : Packet) := ∑ v : Path, ∑ u : Path, leg t u i a' * xSource α β u v * star (leg t v j b')
      have hSupp (t : Packet) (hn : t ∉ Set.range em) : Fsum t = 0 := by
        have hat : chart.output (t, 0) ∉ compSet H hH d := by
          intro ht
          obtain ⟨⟨r, k⟩, hh⟩ := f.surjective ⟨chart.output (t, 0), ht⟩
          have hval : colorEmbedding f (r, k) = chart.output (t, 0) := congrArg Subtype.val hh
          have hr0 : r = 0 := (hf r k).symm.trans (by rw [hval, hOutColor])
          subst r
          exact hn ⟨k, congrArg Prod.fst (chart.output.injective ((hout k).trans hval))⟩
        have hz (u : Path) : leg t u i a' = 0 := by
          dsimp only [leg]
          have hOut : chart.output (packet i, u.2) = colorEmbedding e' (u.2, i) := (he' u.2 i).symm
          rw [hOut, show (u.1, colorEmbedding e' (u.2, i)) = gateEmbedding e' (u.1, u.2, i) from rfl,
            hCol _ _ (fun h => hat ((mem_gateEmbedding f _).mp h)), zero_mul]
        simp [Fsum, hz]
      have hEq (k : Qubit) : orderedContrast G α β i j (a', 0, k) (b', 0, k) = Fsum (em k) := by
        simp only [orderedContrast, hEntryG, Fsum, leg]
        have hEm (u : Path) (idx x : Qubit) :
            g (gateEmbedding f (x, 0, k)) (u.1, chart.output (packet idx, u.2)) =
              g (x, chart.output (em k, 0)) (u.1, chart.output (packet idx, u.2)) :=
          congrArg (fun m => g (x, m) _) (hout k).symm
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
              ((g (a', chart.output (t, 0)) (u1, chart.output (packet i, u2)) * chart.weight (packet i) 0 u2) *
                xSource α β (u1, u2) (v1, v2) *
                (star (chart.weight (packet j) 0 v2) *
                  star (g (b', chart.output (t, 0)) (v1, chart.output (packet j, v2))))) := by ring
          _ = _ := by rw [hw t 0, one_mul]
      simpa only [Fsum, hEq'] using hm
    have hP_read : ∀ i j, i ≠ j → ∀ r k, ∑ a' : Qubit, orderedContrast G α β i j (a', r, k) (a', r, k) = 0 := by
      intro i j hij r k
      have hp := hPostB_odd (packet i) (packet j) (fun h => hij (packet.injective h)) (colorEmbedding f (r, k))
      rw [hRawPostB] at hp
      simpa only [orderedContrast, hEntryG] using hp
    exact weighted_contained_frame_false Fi Fo P Q V s hs hFi hFo hFiNe hFoNe hP hQ hV hDV hR
      (fun t i => chart.weight (packet i) 0 t) (fun t i => hw (packet i) t) α β hRank
      G (fun _ _ => rfl) hM_read hP_read

end MixedEquatorialSplit

/-! ## Section 4: Uniform Actual-Bob Orbit Transport and Downstream Consumer Composition -/

section ActualBobOrbitReturn

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hH hDiag hNe hKern hSlice hr in
/-- **Uniform Actual-Bob Orbit Transport (`r3_g16_actual_bob_aliceOrbit_transport`):**
Discharges the exact `hBob` callback required by
`HeadlineShadowGQuantumB2R3G16TiltedUncond.r3_g16_terminal_false_of_alice_orbit_transport`
across BOTH Tilted-B and Equatorial-B Bob slices in the large-image mixed-size regime
(allowing arbitrarily many equal-weight 2-vertex components and arbitrarily many isolated
spectators; zero `hLarge`, zero `hNoThree`, zero Bob unitary coherence). -/
theorem r3_g16_actual_bob_aliceOrbit_transport
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hLargeImg : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
        g * Qproj (compSet H hH d) * gᴴ = Qproj (compSet H hH e))
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S : Finset M) (hS : AliceOrbit ctx H hH S) :
    ∃ U : Finset M, AliceOrbit ctx H hH U ∧
      localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj U := by
  obtain ⟨e, he, rfl⟩ := r3_g16_alice_orbit_all_large_of_largeImage ctx H hH hDiag hNe hKern
    hSlice hr g hg hG hLargeImg hS
  have hActiveE : ∀ i ∈ compSet H hH e, Active H i :=
    r3_g16_alice_orbit_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG hS
  rcases hBobSlice with hEqB | ⟨lam, hlo, hhi, hTiltB⟩
  · -- Equatorial-B: `r3_g16_equatorialB_active_split_saturated` splits into active-local vs active-split;
    -- active-split is unconditionally excluded by `r3_g16_mixed_equatorialB_no_active_split_of_large_image`!
    obtain ⟨S_sp, S_sp', hSp, hSp', hDich⟩ := r3_g16_equatorialB_active_split_saturated ctx H hH
      hDiag hNe hKern hSlice hr c hc g hg hG hEqB b hb
    rcases hDich with hAllLocal | hAllSplit
    · have hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U := by
        intro i ⟨j, hij⟩
        obtain ⟨k, U, hUL, _, hCols⟩ := hSp.1 i (hAllLocal i j hij).1
        exact ⟨k, U, hUL, hCols⟩
      obtain ⟨π, hNorm, hMove⟩ := r3_g16_bob_active_support_transport ctx H hH hDiag hNe hKern
        hSlice hr g hg hG b hb hLocal
      have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
        norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
      obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH e
      have hImg : (compSet H hH e).map π.toEmbedding = compSet H hH (compOf H hH (π i₀)) := by
        simpa only [(Finset.mem_filter.mp hi₀).2] using compSet_map_edge_permutation H hH π hGraph i₀
      have hLargeImgE : 3 ≤ (compSet H hH (compOf H hH (π i₀))).card := by
        rw [← hImg, Finset.card_map]; exact he
      refine ⟨(compSet H hH e).map π.toEmbedding, ?_, hMove (compSet H hH e) hActiveE⟩
      refine ⟨compOf H hH (π i₀), hLargeImgE, 1, by simpa only [localLiftA_one] using ctx.hG_one, ?_⟩
      rw [hImg]; simp
    · obtain ⟨d_img, hd_img, hMoveCD⟩ := hLargeImg c hc
      exact (r3_g16_mixed_equatorialB_no_active_split_of_large_image ctx H hH hDiag hNe hKern
        hSlice hr hEqB c d_img hc hd_img g hg hG hMoveCD b hb S_sp S_sp' hSp hSp' hAllSplit).elim
  · -- Tilted-B: monomial Bob permutation preserves large components directly!
    obtain ⟨π, V, hV, hCols⟩ := tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc
      lam hlo hhi hTiltB b hb
    exact ⟨(compSet H hH e).map π.toEmbedding,
      r3_g16_bob_permutation_preserves_large_alice_orbit ctx H hH hDiag hNe hKern hSlice
        g hg hG b hb π V hV hCols e he,
      bob_projector_transport ctx b hb π V hCols (compSet H hH e)⟩

include hH hDiag hNe hKern hSlice hr in
/-- Direct composition of `r3_g16_actual_bob_aliceOrbit_transport` with the frozen consumer
`HeadlineShadowGQuantumB2R3G16TiltedUncond.r3_g16_terminal_false_of_alice_orbit_transport`:
closes BOTH Tilted-B and Equatorial-B in the mixed-size large-image G16 regime! -/
theorem r3_g16_mixed_largeImage_false
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hLargeImg : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
        g * Qproj (compSet H hH d) * gᴴ = Qproj (compSet H hH e))
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False :=
  r3_g16_terminal_false_of_alice_orbit_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG word hWord hT (fun b hb =>
      r3_g16_actual_bob_aliceOrbit_transport ctx H hH hDiag hNe hKern hSlice hr c hc
        g hg hG hLargeImg hBobSlice b (hWord _ hb))

include hH hDiag hNe hKern hSlice hr in
/-- Native threshold exclusion for BOTH Tilted-B and Equatorial-B in the mixed-size
large-image G16 regime (arbitrary equal-weight 2-vertex components and arbitrary isolated
spectators; strictly generalizes `quantum_strict_b2_r3_g16_allLarge_not_gie` and `NoThree`). -/
theorem quantum_strict_b2_r3_g16_mixed_largeImage_not_gie (m : Model)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hLargeImg : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
        g * Qproj (compSet H hH d) * gᴴ = Qproj (compSet H hH e))
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_mixed_largeImage_false ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
    hLargeImg hBobSlice word hWord hT).elim

include hH hDiag hNe hKern hSlice hr in
/-- Direct bridge showing the all-large exclusion (`quantum_strict_b2_r3_g16_allLarge_not_gie`)
composes cleanly with our mixed-size large-image exclusion without narrowing quantifiers. -/
theorem quantum_strict_b2_r3_g16_allLarge_or_mixed_largeImage_not_gie (m : Model)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hRegime :
      (∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card) ∨
      (∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
        ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
          g * Qproj (compSet H hH d) * gᴴ = Qproj (compSet H hH e)))
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρ : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hRegime with hAllLarge | hLargeImg
  · exact quantum_strict_b2_r3_g16_allLarge_not_gie ctx H hH hDiag hNe hKern hSlice hr
      hAllLarge g hg hG m hBobSlice word hWord hT ρ hOut
  · exact quantum_strict_b2_r3_g16_mixed_largeImage_not_gie ctx H hH hDiag hNe hKern hSlice hr
      m c hc g hg hG hLargeImg hBobSlice word hWord hT

end ActualBobOrbitReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
