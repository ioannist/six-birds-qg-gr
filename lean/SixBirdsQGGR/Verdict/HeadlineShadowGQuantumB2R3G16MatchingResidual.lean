import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

/-!
# Matching-Image Residual Progress for Strict Rank-3 G16

This thin child module imports frozen Module #155
(`HeadlineShadowGQuantumB2R3G16ActualBobOrbit`) without modifying any frozen
upstream Lean file and establishes:
1. **Unconditional Matching-Image No-Crossing Theorem (`r3_g16_matching_no_crossing_output_packet`):**
   Whenever a G16 Alice gate `g` maps a large component `compSet c` onto a matching
   `S_m = E₁ ∪ E₂`, every output packet of any admitted Equatorial-B active-split
   Bob letter `b` entering `S_m` is contained in `S_m` (zero crossing output packets).
2. **Matching-Image Edge-Aligned Equatorial-B Split Exclusion
   (`r3_g16_matching_equatorialB_no_aligned_active_split`):**
   No admitted Equatorial-B active-split Bob letter `b` whose contained output packets
   on `S_m` align with the matching edges `E₁, E₂` can exist (reducing the entire
   Equatorial-B active-split matching residual to the codimension-3 doubly-swapped
   `σ₁ = swap` locus).
3. **Unconditional G16 Index-2 Product Law & Exact `AliceOrbit` Characterization
   (`r3_g16_mul_g16_classD`, `r3_g16_alice_orbit_eq_large_or_g_image`):**
   The product `gᴴ * a` of ANY two G16 Alice gates is unconditionally Class D (zero
   `hLarge`, zero `hNoThree`, zero `hLargeImg`), so `AliceOrbit` consists exclusively
   of large components and images `g(compSet d)` of large components under any fixed
   G16 gate `g`.
4. **Unconditional Exact Matching-Edge `pauliZ` Law (`r3_g16_matching_edge_Z_exact`):**
   Via parallelogram-law saturation of `hSq00`, `hSq11`, and `hK`, on every saturated
   edge `(x, y)` with `‖((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y‖ = 1`, `gᴴ (pauliZ ⊗ 1) g`
   restricts exactly to `((F.cK e3Vec / 2 : ℝ) : ℂ) • (1 ⊗ H|_{{x, y}})` with zero
   diagonal, zero `B`, and zero leakage outside `{x, y}`.
5. **Exact Subcase-I `sliceSubspaceA_r3` Hyperplane & `Tr_A` Obstructions
   (`r3_sliceSubspaceA_orth_eq_smul_pauliZ`, `r3_g16_subcaseI_slice_obstruction`,
   `r3_g16_matching_edge_traceA_not_in_perp_kernel`):**
   Formalizes the exact `sliceSubspaceA_r3` hyperplane orthogonality obstruction
   against `Gᴴ (1_A ⊗ Π_{E₁}) G` and proves that `Tr_A(Gᴴ (1_A ⊗ colorPhase(Fo)|_{E₁}) G)`
   never lies in `span(Diag, colorPhase Fi)`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingResidual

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

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private liftA_mem_swap_iff weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private kronecker_support_diagonal component_inside_closed_set
  compSet_map_edge_permutation exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport whole_siteB_transport
  component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private offdiag_of_phase_line comp_projector_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
open private bobParity conjugated_matrix_unit_entry pauliCoordinates realColorRotation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum
open private sum_embedding restrict_unitary restrict_mul colorEmbedding gateEmbedding
  mem_gateEmbedding colorEmbedding_mem comp_gate_support supportedPhase
  supportedPhase_square_sign phase_color_restriction colorPhase restrict_pauli
  restrict_left_support restrict_kron restrict_supportProj phase_eigen_sectors
  phaseBasis phaseBasis_spec phaseBasis_entry sectorGate
  physicalFrame physicalFrame_adjoint nativePull nativeFrame_average nativeFrame_complements
  restricted_native_diagonal colorProjector colorProjector_trace colorColumn colorSign
  complement_has_zero_diag xSource odd_eq_xSource orderedContrast
  unit_diagonal anti_diagonal_pair phase_average_anti_diagonal
  anti_diagonal_product_diagonal anti_diagonal_mul_edge_norm trace_colorProjector_mul
  crossing_frame_pair multiplied_frame_unit diag_conjugate_diag_zero two_color_gauge
  physicalFrame_rephase frameBlock frameL frameL' packetConjugation packetConjugation_ordered
  packetConjugation_coordinates pauliY_adjoint pauliY_unit pauli_real_coordinates
  pauli_traceY packetConjugation_rephase offdiag_weighted_contrast packet_contrasts
  qubit_cases phase_unitary_of_square colorPhase_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private Matching EdgePair NoThree matching_unique matching_map g16_image_shape
  g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private tiltedBob_columns bob_projector_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
open private e1Vec e2Vec e3Vec pauliVec_e1 pauliVec_e2 pauliVec_e3 herm_entry_ne_zero
  adjointActiveSplitPacketChart r3_g16_active_split_chart_proper_and_marginal
  active_split_odd_support_of_marginal active_siteA_siteB_chart_entry
  active_split_postB_odd_population color_chart_of_large opposite_colors_edge_of_large
  active_packet_component_cases active_chart_weight_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "FrameIndex" => Qubit × Qubit × Qubit

/-! ## Section 1: Diagonal-`Fi` / Dense-`Fo` Crossing and Contained Frame Algebra -/

section MatchingFrameAlgebra

/-- Every anti-diagonal `2×2` unitary matrix can be gauged by a diagonal unitary
into a unit scalar multiple of `pauliY`. -/
private theorem anti_diagonal_unitary_gauge (V : QMat)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hDV : ∀ i, V i i = 0) :
    ∃ (d : Qubit → ℂ) (v : ℂ),
      (∀ i, d i * star (d i) = 1) ∧ v * star v = 1 ∧
      Matrix.diagonal d * V * (Matrix.diagonal d)ᴴ = v • pauliY := by
  have h01 : V 0 1 * star (V 0 1) = 1 := anti_diagonal_pair V hV.1 hDV 0
  have h10 : V 1 0 * star (V 1 0) = 1 := anti_diagonal_pair V hV.1 hDV 1
  have h01_ne : V 0 1 ≠ 0 := left_ne_zero_of_mul_eq_one h01
  have h10_ne : V 1 0 ≠ 0 := left_ne_zero_of_mul_eq_one h10
  have hNorm (x : ℂ) (hx : x * star x = 1) : ‖x‖ = 1 := by
    have h := congrArg norm hx
    simp only [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at h
    nlinarith [norm_nonneg x]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(V 0 1 / V 1 0)) (by decide : 0 < 2)
  have huNorm : ‖u‖ = 1 := by
    have h := congrArg norm hu
    simp only [norm_pow, norm_neg, norm_div, hNorm _ h01, hNorm _ h10, div_one] at h
    nlinarith [norm_nonneg u]
  have huUnit : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, huNorm]; norm_num
  have huNe : u ≠ 0 := left_ne_zero_of_mul_eq_one huUnit
  let d : Qubit → ℂ := fun i => if i = 0 then 1 else u
  have hd (i : Qubit) : d i * star (d i) = 1 := by
    fin_cases i
    · simp [d]
    · simpa [d] using huUnit
  let v : ℂ := Complex.I * (V 0 1 * star u)
  have hv : v * star v = 1 := by
    rw [show v = Complex.I * (V 0 1 * star u) from rfl, star_mul, star_mul,
      show star Complex.I = -Complex.I by simp, star_star]
    calc
      _ = -(Complex.I * Complex.I) * (V 0 1 * star (V 0 1)) * (u * star u) := by ring
      _ = 1 := by rw [Complex.I_mul_I, h01, huUnit]; norm_num
  refine ⟨d, v, hd, hv, ?_⟩
  have hRel : u * V 1 0 = -(V 0 1 * star u) := by
    have h1 : u * u * V 1 0 = -(V 0 1) := by
      have hh : u ^ 2 * V 1 0 = -(V 0 1) := by
        rw [hu, neg_mul, div_mul_cancel₀ _ h10_ne]
      simpa only [pow_two] using hh
    calc
      u * V 1 0 = (u * u * V 1 0) * star u := by
        calc
          u * V 1 0 = (u * V 1 0) * (u * star u) := by rw [huUnit, mul_one]
          _ = (u * u * V 1 0) * star u := by ring
      _ = -(V 0 1 * star u) := by rw [h1]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      d, hDV, pauliY, v, Matrix.smul_apply, Matrix.of_apply, hRel]
  · ring_nf; simp [pow_two, Complex.I_mul_I]
  · ring_nf; simp [pow_two, Complex.I_mul_I]

/-- Variant of `crossing_frame_false` when `Fi` is a diagonal unitary (`Fi = Matrix.diagonal d_i`),
`Fo` is dense (`hFoNe`), and `i ≠ j` (so `‖(V * Fi) i j‖ = ‖(Vᴴ * Fi) i j‖ = 1 ≠ 0`). -/
private theorem crossing_frame_false_of_diag_Fi
    (d_i : Qubit → ℂ) (hd_i : ∀ k, d_i k * star (d_i k) = 1)
    (Fo P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFoNe : ∀ a b, Fo a b ≠ 0) (hFo : Foᴴ * Fo = 1 ∧ Fo * Foᴴ = 1)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hDV : ∀ k, V k k = 0)
    (hR : (∀ k, (Q * Pᴴ) k k = 0) ∧ (∀ k, (Foᴴ * (Q * Pᴴ) * Fo) k k = 0))
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖) (i j : Qubit) (hij : i ≠ j)
    (hRead : ∀ r k, let G := physicalFrame (Matrix.diagonal d_i) Fo P Q V s
      α * star (nativePull G r k 0 0 i 1 1 j) +
      star β * star (nativePull G r k 1 0 i 0 1 j) = 0) : False := by
  let Fi : QMat := Matrix.diagonal d_i
  let R := Q * Pᴴ
  let U := P * Vᴴ * Pᴴ
  have hUV : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV.1, hP.2]
  have hTrU : U.trace = 0 := by
    rw [show U = P * Vᴴ * Pᴴ from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag_apply, hDV]
  have h1i : (1 - i : Qubit) = j := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  have hFi_ne : Fi (1 - i) j ≠ 0 := by
    rw [h1i]
    simpa [Fi, Matrix.diagonal_apply_eq] using left_ne_zero_of_mul_eq_one (hd_i j)
  have hNeEdges := anti_diagonal_mul_edge_norm V Fi hV hDV i j
  have hReturn (r k : Qubit) :
      ((colorColumn Fo r)ᴴ * (R * U) * colorColumn Fo r) k k = 0 := by
    let E := colorProjector Fo r k
    let A := Pᴴ * E * Q
    have hTrA : A.trace = 0 := by
      rw [show A = Pᴴ * E * Q from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q * Pᴴ) E]
      change (E * R).trace = 0
      rw [trace_colorProjector_mul]
      fin_cases r
      · simpa [colorColumn] using hR.1 k
      · simpa [colorColumn] using hR.2 k
    let coeff := (A * Vᴴ).trace
    have hAvg : A + Vᴴ * A * V = coeff • V := phase_average_anti_diagonal V A hV.1 hDV hTrA
    have hAvg' : Aᴴ + Vᴴ * Aᴴ * V = star coeff • Vᴴ := by
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hAvg
    have hh := hRead r k
    dsimp only at hh
    obtain ⟨hl, hr⟩ := crossing_frame_pair Fi Fo P Q V s hs r k i j
    change nativePull (physicalFrame Fi Fo P Q V s) r k 0 0 i 1 1 j =
      (colorSign r 1 / 4) * ((A + Vᴴ * A * V) * Fi) i j at hl
    change nativePull (physicalFrame Fi Fo P Q V s) r k 1 0 i 0 1 j =
      (colorSign r 1 / 4) * ((Aᴴ + Vᴴ * Aᴴ * V) * Fi) i j at hr
    rw [hl, hr, hAvg, hAvg'] at hh
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, star_mul, star_star] at hh
    have hEq :
        star (colorSign r 1 / 4) *
          ((star β * star ((Vᴴ * Fi) i j)) * coeff +
           (α * star ((V * Fi) i j)) * star coeff) = 0 := by linear_combination hh
    have hS : star (colorSign r 1 / 4) ≠ 0 := by fin_cases r <;> simp [colorSign]
    have hMods : ‖star β * star ((Vᴴ * Fi) i j)‖ ≠ ‖α * star ((V * Fi) i j)‖ := by
      simp only [norm_mul, Complex.star_def, Complex.norm_conj, hNeEdges.1, hNeEdges.2]
      exact fun he => hRank (mul_right_cancel₀ (norm_ne_zero_iff.mpr hFi_ne) he.symm)
    have hcoeff := r3_g16_odd_orientation_injective _ _ coeff hMods ((mul_eq_zero.mp hEq).resolve_left hS)
    calc
      _ = (E * (R * U)).trace := (trace_colorProjector_mul Fo _ r k).symm
      _ = coeff := by
        dsimp only [coeff, A, E, R, U]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
        rw [Matrix.trace_mul_comm Pᴴ, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := hcoeff
  have hRunit : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q, hQ.1, Matrix.one_mul, hP.2]
  have hD (F : QMat) (hF : Fᴴ * F = 1 ∧ F * Fᴴ = 1)
      (hZ : ∀ k, (Fᴴ * R * F) k k = 0) (hA : ∀ k, (Fᴴ * (R * U) * F) k k = 0) :
      ∀ a b, a ≠ b → (Fᴴ * U * F) a b = 0 := by
    have he : (Fᴴ * R * F)ᴴ * (Fᴴ * (R * U) * F) = Fᴴ * U * F := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc F Fᴴ, hF.2, Matrix.one_mul, ← Matrix.mul_assoc Rᴴ R, hRunit, Matrix.mul_assoc]
    rw [← he]
    exact anti_diagonal_product_diagonal _ _ (fun k => by simp [Matrix.conjTranspose_apply, hZ]) hA
  have hUdiag : ∀ a b, a ≠ b → U a b = 0 := by
    simpa [colorColumn] using hD 1 (by simp) (by simpa using hR.1)
      (fun k => by simpa [colorColumn] using hReturn 0 k)
  have hUF : (Foᴴ * U * Fo) 0 1 = 0 :=
    hD Fo hFo hR.2 (fun k => by simpa [colorColumn] using hReturn 1 k) 0 1 (by decide)
  have he := r3_g16_diagonal_in_two_color_bases U Fo hFo.1 (hFoNe 0 0) (hFoNe 0 1) hUdiag hUF
  have h0 : U 0 0 = 0 := by
    have hh := congrArg Matrix.trace he
    rw [hTrU, Matrix.trace_smul, Matrix.trace_one] at hh
    norm_num at hh
    exact hh
  have hz : U = 0 := by simpa [h0] using he
  rw [hz, Matrix.zero_mul] at hUV
  exact zero_ne_one hUV

/-- The `r = 0` leg of `crossing_frame_false` (never using `Fo`!): when `Fi` is dense (`hFiNe`),
any crossing output packet forces `U = P * Vᴴ * Pᴴ` to be diagonal. -/
private theorem crossing_frame_diag_U_of_dense_Fi
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFiNe : ∀ a b, Fi a b ≠ 0)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hDV : ∀ k, V k k = 0)
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0)
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖) (i j : Qubit)
    (hRead0 : ∀ k, let G := physicalFrame Fi Fo P Q V s
      α * star (nativePull G 0 k 0 0 i 1 1 j) +
      star β * star (nativePull G 0 k 1 0 i 0 1 j) = 0) :
    ∀ a b, a ≠ b → (P * Vᴴ * Pᴴ) a b = 0 := by
  let R := Q * Pᴴ
  let U := P * Vᴴ * Pᴴ
  have hNeEdges := anti_diagonal_mul_edge_norm V Fi hV hDV i j
  have hReturn0 (k : Qubit) : (R * U) k k = 0 := by
    let E := colorProjector Fo 0 k
    let A := Pᴴ * E * Q
    have hTrA : A.trace = 0 := by
      rw [show A = Pᴴ * E * Q from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q * Pᴴ) E]
      change (E * R).trace = 0
      rw [trace_colorProjector_mul]
      simpa [colorColumn] using hR0 k
    let coeff := (A * Vᴴ).trace
    have hAvg : A + Vᴴ * A * V = coeff • V := phase_average_anti_diagonal V A hV.1 hDV hTrA
    have hAvg' : Aᴴ + Vᴴ * Aᴴ * V = star coeff • Vᴴ := by
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hAvg
    have hh := hRead0 k
    dsimp only at hh
    obtain ⟨hl, hr⟩ := crossing_frame_pair Fi Fo P Q V s hs 0 k i j
    change nativePull (physicalFrame Fi Fo P Q V s) 0 k 0 0 i 1 1 j =
      (colorSign 0 1 / 4) * ((A + Vᴴ * A * V) * Fi) i j at hl
    change nativePull (physicalFrame Fi Fo P Q V s) 0 k 1 0 i 0 1 j =
      (colorSign 0 1 / 4) * ((Aᴴ + Vᴴ * Aᴴ * V) * Fi) i j at hr
    rw [hl, hr, hAvg, hAvg'] at hh
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, star_mul, star_star] at hh
    have hEq :
        star (colorSign 0 1 / 4) *
          ((star β * star ((Vᴴ * Fi) i j)) * coeff +
           (α * star ((V * Fi) i j)) * star coeff) = 0 := by linear_combination hh
    have hS : star (colorSign 0 1 / 4) ≠ 0 := by simp [colorSign]
    have hMods : ‖star β * star ((Vᴴ * Fi) i j)‖ ≠ ‖α * star ((V * Fi) i j)‖ := by
      simp only [norm_mul, Complex.star_def, Complex.norm_conj, hNeEdges.1, hNeEdges.2]
      exact fun he => hRank (mul_right_cancel₀ (norm_ne_zero_iff.mpr (hFiNe _ _)) he.symm)
    have hcoeff := r3_g16_odd_orientation_injective _ _ coeff hMods ((mul_eq_zero.mp hEq).resolve_left hS)
    have h1 : ((colorColumn Fo 0)ᴴ * (R * U) * colorColumn Fo 0) k k = 0 := by
      calc
        _ = (E * (R * U)).trace := (trace_colorProjector_mul Fo _ 0 k).symm
        _ = coeff := by
          dsimp only [coeff, A, E, R, U]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
          rw [Matrix.trace_mul_comm Pᴴ, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = 0 := hcoeff
    simpa [colorColumn] using h1
  have hRunit : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q, hQ.1, Matrix.one_mul, hP.2]
  have he : Rᴴ * (R * U) = U := by rw [← Matrix.mul_assoc, hRunit, Matrix.one_mul]
  change ∀ a b : Qubit, a ≠ b → U a b = 0
  rw [← he]
  exact anti_diagonal_product_diagonal _ _ (fun k => by simp [Matrix.conjTranspose_apply, R, hR0]) hReturn0

/-- **Step 2 Core Algebraic Lemma (`c = 1, ss = 0`, dense `Fo`):**
When `Fi = Matrix.diagonal z` (diagonal unitary, `c = 1, ss = 0`) and `Fo = realColorRotation C S`
with `C ≠ 0, S ≠ 0`, the contained-frame matter (`r = 0`) and population (`t = 0, 1`) readouts
force `P * pauliY * Pᴴ = ± pauliY` (`U = ± pauliY`). -/
private theorem normalized_diag_Fi_forces_U_eq_pm_Y
    (Fi P En Ew : QMat) (C S : ℝ)
    (hC : C ≠ 0) (hS : S ≠ 0)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hEn : Enᴴ = En) (hEw : Ewᴴ = Ew)
    (r v f α β : ℂ) (hr : r * star r = 1) (hv : v * star v = 1) (hf : f * star f = 1)
    (hRank : ‖α‖ ≠ ‖β‖)
    (hN : En * Fiᴴ = star f • pauliCoordinates 1 0 0)
    (hW : Ew * Fiᴴ = star f • ((1 : ℝ) • pauliY - (Complex.I * (0 : ℝ)) • (1 : QMat)))
    (s : ℝ) (hs' : s * s = 1 / 2)
    (hMatter : ∀ E ∈ ({En, Ew} : Finset QMat), ∀ a b,
      (frameBlock (packetConjugation (physicalFrame Fi (realColorRotation C S) P
        (r • (pauliY * P)) (v • pauliY) s) α β E) a 0 b 0).trace = 0)
    (hPop : ∀ t k : Qubit, ∑ a : Qubit,
      packetConjugation (physicalFrame Fi (realColorRotation C S) P
        (r • (pauliY * P)) (v • pauliY) s) α β Ew (a, t, k) (a, t, k) = 0) :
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
  have hU : Uᴴ = U ∧ U.trace = 0 ∧ Uᴴ * U = 1 := by
    refine ⟨by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc, pauliY_adjoint], ?_, ?_⟩
    · rw [show U = P * pauliY * Pᴴ from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.1, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliY, Matrix.of_apply]
    · simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliY_adjoint,
        Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY, pauliY_unit, hP.2]
  obtain ⟨x, y, z, hRnorm, hRshape⟩ := pauli_real_coordinates R hR.1 hR.2.1 hR.2.2
  obtain ⟨u, w, j, hUnorm, hUshape⟩ := pauli_real_coordinates U hU.1 hU.2.1 hU.2.2
  have hyw : y = w := by
    have he : (R * pauliY).trace = (U * pauliY).trace := by
      change ((Pᴴ * pauliY * P) * pauliY).trace = ((P * pauliY * Pᴴ) * pauliY).trace
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ pauliY, ← Matrix.mul_assoc P pauliY, Matrix.trace_mul_comm (Pᴴ * pauliY)]
    rw [hRshape, hUshape, pauli_traceY, pauli_traceY] at he
    exact Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)
  let A := α * star r * star f
  let B := β * star r * f
  let p := A + B
  let q := B - A
  have hUnitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ = 1 := by
    have h := congrArg norm ha
    simp only [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at h
    nlinarith [norm_nonneg a]
  have hnA : ‖A‖ = ‖α‖ := by simp [A, hUnitNorm r hr, hUnitNorm f hf]
  have hnB : ‖B‖ = ‖β‖ := by simp [B, hUnitNorm r hr, hUnitNorm f hf]
  have hDot : p.re * q.re + p.im * q.im ≠ 0 := by
    have hpq : p.re * q.re + p.im * q.im = ‖B‖ ^ 2 - ‖A‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [p, q, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hpq, hnA, hnB, sub_ne_zero]
    intro hh; exact hRank (by nlinarith [norm_nonneg α, norm_nonneg β])
  have hJherm : (pauliCoordinates 1 0 0)ᴴ = pauliCoordinates 1 0 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.add_apply]
  have hL₁ : frameL (En * Fiᴴ) α β r = p • pauliCoordinates 1 0 0 := by
    rw [frameL, hN, Matrix.conjTranspose_smul, hJherm, smul_smul, smul_smul, star_star]
    dsimp only [p, A, B]; module
  have hL₂ : frameL' (En * Fiᴴ) α β r = q • pauliCoordinates 1 0 0 := by
    rw [frameL', hN, Matrix.conjTranspose_smul, hJherm, smul_smul, smul_smul, star_star]
    dsimp only [q, A, B]; module
  have hW' : Ew * Fiᴴ = star f • pauliY := by simpa using hW
  let Lw : QMat := p • pauliY
  let Lw' : QMat := q • pauliY
  have hL₃ : frameL (Ew * Fiᴴ) α β r = Lw := by
    rw [frameL, hW']
    simp only [Lw, Matrix.conjTranspose_smul, pauliY_adjoint, star_star]
    dsimp only [p, A, B]; module
  have hL₄ : frameL' (Ew * Fiᴴ) α β r = Lw' := by
    rw [frameL', hW']
    simp only [Lw', Matrix.conjTranspose_smul, pauliY_adjoint, star_star]
    dsimp only [q, A, B]; module
  have hMatterEq (E : QMat) (hE : Eᴴ = E) (hMem : E ∈ ({En, Ew} : Finset QMat)) :
      let L := frameL (E * Fiᴴ) α β r
      let L' := frameL' (E * Fiᴴ) α β r
      (R * (L + Lᴴ)).trace = 0 ∧ (R * (L' + (L')ᴴ) * pauliY).trace = 0 := by
    let L := frameL (E * Fiᴴ) α β r
    let L' := frameL' (E * Fiᴴ) α β r
    obtain ⟨ha, _, hb⟩ := packetConjugation_coordinates Fi (realColorRotation C S) P E hE r v α β hv s hs' 0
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
    have h₁' := (mul_eq_zero.mp h₁).resolve_left (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hvz) one_ne_zero) (by norm_num))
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
  have hLw1 : Lw = (((1 : ℝ) : ℂ) * p) • pauliY + (Complex.I * ((0 : ℝ) : ℂ) * q) • (1 : QMat) := by
    simp [Lw]
  have hLw1' : Lw' = (((1 : ℝ) : ℂ) * q) • pauliY + (Complex.I * ((0 : ℝ) : ℂ) * p) • (1 : QMat) := by
    simp [Lw']
  rw [hLw1] at hmw
  rw [hLw1'] at hmw'
  -- Extract the 3 real matter equations: `x * p.re = 0`, `y * p.re = 0`, `z * q.re = 0`!
  obtain ⟨hdw, _, hdn, hon⟩ :=
    r3_g16_internal_odd_matter_coordinates 1 0 x y z p q hmw hmw' hmn hmn'
  have hxp : x * p.re = 0 := by linarith
  have hyp : y * p.re = 0 := by linarith
  have hzq : z * q.re = 0 := by linarith
  -- Extract the population equations from `hPop` for `Ew` at `t = 0, k = 0, 1` and `t = 1, k = 0`!
  let Nmat : QMat := (p • pauliCoordinates u w j) * pauliY
  have hPopEq (t k : Qubit) :
      ((colorColumn (realColorRotation C S) t)ᴴ * (Nmat + Nmatᴴ) *
        colorColumn (realColorRotation C S) t) k k = 0 := by
    obtain ⟨h0, h1, _⟩ :=
      packetConjugation_coordinates Fi (realColorRotation C S) P Ew hEw r v α β hv s hs' t
    have hYcomm : pauliY * Lw * pauliY = Lw := by
      simp [Lw, pauliY_unit]
    have hYcomm' : pauliY * Lwᴴ * pauliY = Lwᴴ := by
      simpa only [Matrix.conjTranspose_mul, pauliY_adjoint, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose hYcomm
    have hN' : P * Lw * Pᴴ * pauliY = Nmat := by
      have hpl : P * Lw * Pᴴ = p • U := by
        simp only [Lw, U, Matrix.mul_smul, Matrix.smul_mul]
      rw [hpl, hUshape]
    have hN'' : pauliY * P * Lwᴴ * Pᴴ = Nmatᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliY_adjoint,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose hN'
    let A0 := packetConjugation (physicalFrame Fi (realColorRotation C S) P
      (r • (pauliY * P)) (v • pauliY) s) α β Ew
    have h : frameBlock A0 0 t 0 t k k + frameBlock A0 1 t 1 t k k = 0 := by
      simpa only [A0, frameBlock, Fin.sum_univ_two] using hPop t k
    rw [h0, h1, hL₃] at h
    have hc₁ : P * pauliY * Lw * pauliY = P * Lw := by
      simpa only [Matrix.mul_assoc] using congrArg (P * ·) hYcomm
    have hc₂ : pauliY * P * pauliY * Lwᴴ * pauliY = pauliY * P * Lwᴴ := by
      simpa only [Matrix.mul_assoc] using congrArg ((pauliY * P) * ·) hYcomm'
    rw [hc₁, hc₂, hN', hN''] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    rcases qubit_cases t with rfl | rfl
    · have hne : (colorSign 0 1 / 4 : ℂ) ≠ 0 := by simp [colorSign]
      have h2 : (colorSign 0 1 / 4 : ℂ) * (2 * ((colorColumn (realColorRotation C S) 0)ᴴ *
          (Nmat + Nmatᴴ) * colorColumn (realColorRotation C S) 0) k k) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)).resolve_left (by norm_num)
    · have hne : (colorSign 1 1 / 4 : ℂ) ≠ 0 := by simp [colorSign]
      have h2 : (colorSign 1 1 / 4 : ℂ) * (2 * ((colorColumn (realColorRotation C S) 1)ᴴ *
          (Nmat + Nmatᴴ) * colorColumn (realColorRotation C S) 1) k k) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)).resolve_left (by norm_num)
  have hh00 : (Nmat + Nmatᴴ) 0 0 = 0 := by simpa [colorColumn] using hPopEq 0 0
  have hh01 : (Nmat + Nmatᴴ) 1 1 = 0 := by simpa [colorColumn] using hPopEq 0 1
  have hh10 : ((realColorRotation C S)ᴴ * (Nmat + Nmatᴴ) * realColorRotation C S) 0 0 = 0 := by
    simpa [colorColumn] using hPopEq 1 0
  have hwp_up0 : w * p.re - u * p.im = 0 := by
    have hre := congrArg Complex.re hh00
    simp only [Nmat, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply] at hre
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] at hre
    linarith
  have hwp_up1 : w * p.re + u * p.im = 0 := by
    have hre := congrArg Complex.re hh01
    simp only [Nmat, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply] at hre
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] at hre
    linarith
  have hwp : w * p.re = 0 := by linarith
  have hup : u * p.im = 0 := by linarith
  have hjp : j * p.im = 0 := by
    have hre := congrArg Complex.re hh10
    simp only [Nmat, realColorRotation, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, pauliCoordinates, pauliX, pauliY, pauliZ,
      Matrix.of_apply] at hre
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] at hre
    have hCS : (4 : ℝ) * C * S * (j * p.im) = 0 := by
      linear_combination -hre + (2 * C ^ 2 + 2 * S ^ 2) * hwp + (-2 * C ^ 2 + 2 * S ^ 2) * hup
    have h4CS : (4 : ℝ) * C * S ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hC) hS
    exact (mul_eq_zero.mp hCS).resolve_left h4CS
  -- Show `p.re = 0`!
  have hpre : p.re = 0 := by
    by_contra hne
    have hx : x = 0 := (mul_eq_zero.mp hxp).resolve_right hne
    have hy : y = 0 := (mul_eq_zero.mp hyp).resolve_right hne
    have hw : w = 0 := hyw ▸ hy
    have hz_ne : z ≠ 0 := by intro hz0; rw [hx, hy, hz0] at hRnorm; norm_num at hRnorm
    have hqre : q.re = 0 := (mul_eq_zero.mp hzq).resolve_left hz_ne
    have hpim : p.im = 0 := by
      by_contra hpi
      have hu : u = 0 := (mul_eq_zero.mp hup).resolve_right hpi
      have hj : j = 0 := (mul_eq_zero.mp hjp).resolve_right hpi
      rw [hu, hw, hj] at hUnorm; norm_num at hUnorm
    exact hDot (by simp [hqre, hpim])
  -- Since `p.re = 0` and `hDot` holds, `p.im ≠ 0`, forcing `u = j = 0` and `w = ±1`!
  have hpim : p.im ≠ 0 := by intro h0; exact hDot (by simp [hpre, h0])
  have hu : u = 0 := (mul_eq_zero.mp hup).resolve_right hpim
  have hj : j = 0 := (mul_eq_zero.mp hjp).resolve_right hpim
  have hw2 : w ^ 2 = 1 := by nlinarith [hUnorm, hu, hj]
  have hw_cases : w = 1 ∨ w = -1 := sq_eq_one_iff.mp hw2
  rcases hw_cases with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [show P * pauliY * Pᴴ = U from rfl, hUshape, hu, hj]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.add_apply]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show P * pauliY * Pᴴ = U from rfl, hUshape, hu, hj]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.add_apply]

/-- **Step 2 Weighted Wrapper (`Fi` diagonal unitary, `Fo` dense):**
For `G = physicalFrame (Matrix.diagonal d_i) Fo P Q V s * w`, contained-frame matter (`r = 0`)
and population (`r = 0, 1`) readouts force `∃ c, c * star c = 1 ∧ P * V * Pᴴ = c • (Q * Pᴴ)`. -/
private theorem weighted_contained_diag_Fi_forces_align
    (d_i : Qubit → ℂ) (hd_i : ∀ k, d_i k * star (d_i k) = 1)
    (Fo P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFo : Foᴴ * Fo = 1 ∧ Fo * Foᴴ = 1) (hFoNe : ∀ a b, Fo a b ≠ 0)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hDV : ∀ k, V k k = 0)
    (hR : (∀ k, (Q * Pᴴ) k k = 0) ∧ (∀ k, (Foᴴ * (Q * Pᴴ) * Fo) k k = 0))
    (w : Qubit → Qubit → ℂ) (hw : ∀ t k, w t k * star (w t k) = 1)
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖)
    (G : CMatrix FrameIndex FrameIndex)
    (hG : ∀ x y, G x y = physicalFrame (Matrix.diagonal d_i) Fo P Q V s x y * w y.2.1 y.2.2)
    (hM : ∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a, 0, k) (b, 0, k) = 0)
    (hPop : ∀ i j, i ≠ j → ∀ r k, ∑ a : Qubit, orderedContrast G α β i j (a, r, k) (a, r, k) = 0) :
    ∃ c : ℂ, c * star c = 1 ∧ P * V * Pᴴ = c • (Q * Pᴴ) := by
  let Fi : QMat := Matrix.diagonal d_i
  have hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1 := unit_diagonal d_i hd_i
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
  have hE' : Eᴴ * E = 1 ∧ E * Eᴴ = 1 := unit_diagonal (wi 1) (hwi 1)
  have hDadj : (Dᴴ)ᴴ * Dᴴ = 1 ∧ Dᴴ * (Dᴴ)ᴴ = 1 := by simpa using And.intro hD'.2 hD'.1
  have hV₁ := multiplied_frame_unit (D * V) Dᴴ (multiplied_frame_unit D V hD' hV) hDadj
  have hP₁ := multiplied_frame_unit P Dᴴ hP hDadj
  have hV₁d : ∀ k, V₁ k k = 0 := diag_conjugate_diag_zero V (wi 0) hDV
  obtain ⟨di, v, hdi, hv, hVForm⟩ := anti_diagonal_unitary_gauge V₁ hV₁ hV₁d
  have hRunit := multiplied_frame_unit Q Pᴴ hQ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP.2 hP.1)
  obtain ⟨do_, vo, C, S, r, hdo, hvo, hC, hS, _, hr, hFoForm, hRForm⟩ :=
    two_color_gauge Fo (Q * Pᴴ) hFo hFoNe hRunit hR.1 hR.2
  let Ai := Matrix.diagonal di
  let Ao := Matrix.diagonal do_
  let Bo := Matrix.diagonal vo
  let P' := Ao * P₁ * Aiᴴ
  have hAi : Aiᴴ * Ai = 1 ∧ Ai * Aiᴴ = 1 := unit_diagonal di hdi
  have hAo : Aoᴴ * Ao = 1 ∧ Ao * Aoᴴ = 1 := unit_diagonal do_ hdo
  have hBo : Boᴴ * Bo = 1 ∧ Bo * Boᴴ = 1 := unit_diagonal vo hvo
  have hp' : P'ᴴ * P' = 1 ∧ P' * P'ᴴ = 1 :=
    multiplied_frame_unit (Ao * P₁) Aiᴴ (multiplied_frame_unit Ao P₁ hAo hP₁)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hAi.2 hAi.1)
  let z : Qubit → ℂ := fun k => di k * wi 0 k * d_i k * star (wi 1 k) * star (di k)
  have hz (k : Qubit) : z k * star (z k) = 1 := by
    simp only [z, star_mul, star_star]
    calc
      _ = (di k * star (di k)) * (di k * star (di k)) * (wi 0 k * star (wi 0 k)) *
            (d_i k * star (d_i k)) * (wi 1 k * star (wi 1 k)) := by ring
      _ = 1 := by rw [hdi, hwi 0, hd_i, hwi 1]; ring
  let Fi' : QMat := realColorRotation 1 0 * Matrix.diagonal z
  let Fo' : QMat := realColorRotation C S
  have hRC10 : realColorRotation 1 0 = (1 : QMat) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [realColorRotation]
  have hFiNew : Ai * Fi₁ * Aiᴴ = Fi' := by
    rw [show Fi' = realColorRotation 1 0 * Matrix.diagonal z from rfl, hRC10, Matrix.one_mul]
    ext a b
    by_cases hab : a = b
    · subst b
      simp only [Ai, Fi₁, D, Fi, E, z, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply]
      ring
    · simp only [Ai, Fi₁, D, Fi, E, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hab, mul_zero, zero_mul]
  have hFoNew : Ao * Fo * Boᴴ = Fo' := by
    rw [show Ao * Fo = Fo' * Bo from hFoForm, Matrix.mul_assoc, hBo.2, Matrix.mul_one]
  have hQNew : Ao * Q₁ * Aiᴴ = r • (pauliY * P') := by
    have hh : Ao * (Q * Pᴴ) * Aoᴴ = r • pauliY := hRForm
    rw [← Matrix.smul_mul, ← hh]
    simp only [P', P₁, Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
  have hG₁ (x y : FrameIndex) : G x y = physicalFrame Fi₁ Fo P₁ Q₁ V₁ s x y := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi Fo P Q V s hs (wi 0) (wi 1) (fun _ => 1)
      (fun _ => 1) (hwi 0) (fun _ => by simp) a t k d u j
    fin_cases u <;> simpa [Fi₁, P₁, Q₁, V₁, wi, D, E, hG] using h.symm
  let G' := physicalFrame Fi' Fo' P' (r • (pauliY * P')) (v • pauliY) s
  have hG' (x y : FrameIndex) :
      G' x y = (if x.2.1 = 0 then do_ x.2.2 else vo x.2.2) * G x y * star (di y.2.2) := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi₁ Fo P₁ Q₁ V₁ s hs di di do_ vo hdi hdo a t k d u j
    simp only [← show Ai = Matrix.diagonal di from rfl, ← show Ao = Matrix.diagonal do_ from rfl,
      ← show Bo = Matrix.diagonal vo from rfl, hFiNew, hFoNew, hQNew,
      show Ai * V₁ * Aiᴴ = v • pauliY from hVForm, ← hG₁, ite_self] at h
    exact h
  have ho (t k : Qubit) :
      (if t = 0 then do_ k else vo k) * star (if t = 0 then do_ k else vo k) = 1 := by
    by_cases h : t = 0
    · rw [if_pos h, hdo]
    · rw [if_neg h, hvo]
  obtain ⟨f, En, Ew, hf, hEn, hEw, hEnD, hEwD, hN, hW⟩ := packet_contrasts 1 0 z hz
  let pull (F : QMat) := Aiᴴ * F * Ai
  have hPullD (F : QMat) (hF : ∀ k, F k k = 0) (k : Qubit) : pull F k k = 0 := by
    simp [pull, Ai, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, hF]
  have hRead (F : QMat) (hF : ∀ k, F k k = 0) :
      (∀ a b, (frameBlock (packetConjugation G' α β F) a 0 b 0).trace = 0) ∧
      ∀ t k : Qubit, ∑ a : Qubit, packetConjugation G' α β F (a, t, k) (a, t, k) = 0 := by
    have hh := offdiag_weighted_contrast G α β hM hPop (pull F) (hPullD F hF)
    have hEq := packetConjugation_rephase G G' α β di (fun t k => if t = 0 then do_ k else vo k) ho hG' F
    exact ⟨fun a b => by simpa only [Matrix.trace, Matrix.diag_apply, frameBlock, hEq, pull] using hh.1 a b,
      fun t k => by simpa only [hEq, pull] using hh.2 t k⟩
  obtain ⟨ε, hε, hUeq⟩ := normalized_diag_Fi_forces_U_eq_pm_Y Fi' P' En Ew C S hC hS hp'
    hEn hEw r v f α β hr hv hf hRank hN hW s hs
    (fun F hF a b => by
      rcases (by simpa using hF : F = En ∨ F = Ew) with hEq | hEq <;> rw [hEq]
      · exact (hRead En hEnD).1 a b
      · exact (hRead Ew hEwD).1 a b)
    (hRead Ew hEwD).2
  -- Pull `P' * pauliY * P'ᴴ = ε • pauliY` back to `P * V * Pᴴ = (ε * v * star r) • (Q * Pᴴ)`!
  let c₀ : ℂ := ε * v * star r
  have hc₀ : c₀ * star c₀ = 1 := by
    have hεu : ε * star ε = 1 := by rcases hε with rfl | rfl <;> simp
    rw [show c₀ = ε * v * star r from rfl, star_mul, star_mul, star_star]
    calc
      _ = (ε * star ε) * (v * star v) * (r * star r) := by ring
      _ = 1 := by rw [hεu, hv, hr]; ring
  refine ⟨c₀, hc₀, ?_⟩
  have hVpull : Aiᴴ * pauliY * Ai = star v • V₁ := by
    have hVF : Ai * V₁ * Aiᴴ = v • pauliY := hVForm
    have h1 := congrArg (fun X : QMat => star v • (Aiᴴ * X * Ai)) hVF
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aiᴴ Ai, hAi.1, Matrix.one_mul, Matrix.mul_one] at h1
    rw [show star v * v = 1 by rw [mul_comm]; exact hv, one_smul] at h1
    simpa only [Matrix.mul_assoc] using h1.symm
  have hRpull : Aoᴴ * pauliY * Ao = star r • (Q * Pᴴ) := by
    have hRF : Ao * (Q * Pᴴ) * Aoᴴ = r • pauliY := hRForm
    have h1 := congrArg (fun X : QMat => star r • (Aoᴴ * X * Ao)) hRF
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul, Matrix.mul_one] at h1
    rw [show star r * r = 1 by rw [mul_comm]; exact hr, one_smul] at h1
    simpa only [Matrix.mul_assoc] using h1.symm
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
  congr 1
  dsimp only [c₀]
  ring

/-- **Step 3B Core Algebraic Lemma (`Fi` dense, `r = 0` matter ONLY — NEVER uses `Fo`!):**
When `Fi` is dense (`hFiNe`), the `r = 0` contained-frame matter readout (`hM`) together with
the Step-2 alignment `P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ` (`|c₀| = 1`) yields `False`! -/
private theorem weighted_contained_dense_Fi_aligned_false
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) (hFiNe : ∀ a b, Fi a b ≠ 0)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hDV : (∀ k, V k k = 0) ∧ (∀ k, (Fiᴴ * V * Fi) k k = 0))
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0)
    (c₀ : ℂ) (hc₀ : c₀ * star c₀ = 1) (hAlign : P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ)
    (w : Qubit → Qubit → ℂ) (hw : ∀ t k, w t k * star (w t k) = 1)
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖)
    (G : CMatrix FrameIndex FrameIndex)
    (hG : ∀ x y, G x y = physicalFrame Fi Fo P Q V s x y * w y.2.1 y.2.2)
    (hM : ∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a, 0, k) (b, 0, k) = 0) :
    False := by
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
  have hE' : Eᴴ * E = 1 ∧ E * Eᴴ = 1 := unit_diagonal (wi 1) (hwi 1)
  have hDadj : (Dᴴ)ᴴ * Dᴴ = 1 ∧ Dᴴ * (Dᴴ)ᴴ = 1 := by simpa using And.intro hD'.2 hD'.1
  have hEadj : (Eᴴ)ᴴ * Eᴴ = 1 ∧ Eᴴ * (Eᴴ)ᴴ = 1 := by simpa using And.intro hE'.2 hE'.1
  have hFi₁ := multiplied_frame_unit (D * Fi) Eᴴ (multiplied_frame_unit D Fi hD' hFi) hEadj
  have hV₁ := multiplied_frame_unit (D * V) Dᴴ (multiplied_frame_unit D V hD' hV) hDadj
  have hP₁ := multiplied_frame_unit P Dᴴ hP hDadj
  have hFNe (a b : Qubit) : Fi₁ a b ≠ 0 := by
    simp only [Fi₁, D, E, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one (hwi 0 a)) (hFiNe _ _))
      (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hwi 1 b)))
  have hVG : Fi₁ᴴ * V₁ * Fi₁ = E * (Fiᴴ * V * Fi) * Eᴴ := by
    simp only [Fi₁, V₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ D, hD'.1, Matrix.one_mul]
  have hV₁d := diag_conjugate_diag_zero V (wi 0) hDV.1
  have hV₁df (k : Qubit) : (Fi₁ᴴ * V₁ * Fi₁) k k = 0 := by
    rw [hVG]; exact diag_conjugate_diag_zero _ (wi 1) hDV.2 k
  obtain ⟨di, vi, c, ss, v, hdi, hvi, hc, hss, _, hv, hFiForm, hVForm⟩ :=
    two_color_gauge Fi₁ V₁ hFi₁ hFNe hV₁ hV₁d hV₁df
  have hRunit := multiplied_frame_unit Q Pᴴ hQ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP.2 hP.1)
  obtain ⟨do_, r, hdo, hr, hRForm⟩ := anti_diagonal_unitary_gauge (Q * Pᴴ) hRunit hR0
  let Ai := Matrix.diagonal di
  let Ao := Matrix.diagonal do_
  let P' := Ao * P₁ * Aiᴴ
  let z := fun k => vi k * star (di k)
  let Fi' := realColorRotation c ss * Matrix.diagonal z
  let Fo' := Ao * Fo
  have hAi : Aiᴴ * Ai = 1 ∧ Ai * Aiᴴ = 1 := unit_diagonal di hdi
  have hAo : Aoᴴ * Ao = 1 ∧ Ao * Aoᴴ = 1 := unit_diagonal do_ hdo
  have hp' : P'ᴴ * P' = 1 ∧ P' * P'ᴴ = 1 :=
    multiplied_frame_unit (Ao * P₁) Aiᴴ (multiplied_frame_unit Ao P₁ hAo hP₁)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hAi.2 hAi.1)
  have hz (k : Qubit) : z k * star (z k) = 1 := by
    simp only [z, star_mul, star_star]
    calc
      _ = (vi k * star (vi k)) * (di k * star (di k)) := by ring
      _ = 1 := by rw [hvi, hdi, one_mul]
  obtain ⟨f, En, Ew, hf, hEn, hEw, hEnD, hEwD, hN, hW⟩ := packet_contrasts c ss z hz
  have hFiNew : Ai * Fi₁ * Aiᴴ = Fi' := by
    rw [show Ai * Fi₁ = realColorRotation c ss * Matrix.diagonal vi from hFiForm]
    change (realColorRotation c ss * Matrix.diagonal vi) * (Matrix.diagonal di)ᴴ =
      realColorRotation c ss * Matrix.diagonal z
    rw [Matrix.mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rfl
  have hQNew : Ao * Q₁ * Aiᴴ = r • (pauliY * P') := by
    have hh : Ao * (Q * Pᴴ) * Aoᴴ = r • pauliY := hRForm
    rw [← Matrix.smul_mul, ← hh]
    simp only [P', P₁, Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc Aoᴴ Ao, hAo.1, Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
  have hG₁ (x y : FrameIndex) : G x y = physicalFrame Fi₁ Fo P₁ Q₁ V₁ s x y := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi Fo P Q V s hs (wi 0) (wi 1) (fun _ => 1)
      (fun _ => 1) (hwi 0) (fun _ => by simp) a t k d u j
    fin_cases u <;> simpa [Fi₁, P₁, Q₁, V₁, wi, D, E, hG] using h.symm
  let G' := physicalFrame Fi' Fo' P' (r • (pauliY * P')) (v • pauliY) s
  have hG' (x y : FrameIndex) :
      G' x y = (if x.2.1 = 0 then do_ x.2.2 else (1 : ℂ)) * G x y * star (di y.2.2) := by
    obtain ⟨a, t, k⟩ := x; obtain ⟨d, u, j⟩ := y
    have h := physicalFrame_rephase Fi₁ Fo P₁ Q₁ V₁ s hs di di do_ (fun _ => 1) hdi hdo a t k d u j
    have hFoEq : Ao * Fo * (Matrix.diagonal (fun _ : Qubit => (1 : ℂ)))ᴴ = Fo' := by
      simp [Fo']
    simp only [← show Ai = Matrix.diagonal di from rfl, ← show Ao = Matrix.diagonal do_ from rfl,
      hFiNew, hFoEq, hQNew, show Ai * V₁ * Aiᴴ = v • pauliY from hVForm, ← hG₁, ite_self] at h
    exact h
  have ho (t k : Qubit) :
      (if t = 0 then do_ k else (1 : ℂ)) * star (if t = 0 then do_ k else (1 : ℂ)) = 1 := by
    by_cases h : t = 0
    · rw [if_pos h, hdo]
    · simp [h]
  -- Extract `r = 0` matter readout on `G'` for `Ew` (`hReadM Ew`)!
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
  -- Compute `R = P'ᴴ * pauliY * P'` and show `y ≠ 0` from `hAlign`!
  let R := P'ᴴ * pauliY * P'
  let U := P' * pauliY * P'ᴴ
  have hR : Rᴴ = R ∧ R.trace = 0 ∧ Rᴴ * R = 1 := by
    refine ⟨by simp [R, Matrix.conjTranspose_mul, Matrix.mul_assoc, pauliY_adjoint], ?_, ?_⟩
    · rw [show R = P'ᴴ * pauliY * P' from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hp'.2, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliY, Matrix.of_apply]
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliY_adjoint,
        Matrix.mul_assoc, ← Matrix.mul_assoc P' P'ᴴ, hp'.2, Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY, pauliY_unit, hp'.1]
  have hU : Uᴴ = U ∧ U.trace = 0 ∧ Uᴴ * U = 1 := by
    refine ⟨by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc, pauliY_adjoint], ?_, ?_⟩
    · rw [show U = P' * pauliY * P'ᴴ from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hp'.1, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliY, Matrix.of_apply]
    · simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliY_adjoint,
        Matrix.mul_assoc, ← Matrix.mul_assoc P'ᴴ P', hp'.1, Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY, pauliY_unit, hp'.2]
  obtain ⟨x, y, z0, _, hRshape⟩ := pauli_real_coordinates R hR.1 hR.2.1 hR.2.2
  have hU_align : U = (v * c₀ * star r) • pauliY := by
    have hV1adj : Ai * V₁ᴴ * Aiᴴ = star v • pauliY := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliY_adjoint, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hVForm
    have hRadj : Ao * (Q * Pᴴ)ᴴ * Aoᴴ = star r • pauliY := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliY_adjoint, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hRForm
    have hP1V1 : P₁ * V₁ᴴ * P₁ᴴ = P * Vᴴ * Pᴴ := by
      simp only [P₁, V₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Dᴴ D, hD'.1, Matrix.one_mul]
    calc
      U = v • (P' * (star v • pauliY) * P'ᴴ) := by
        simp only [U, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hv, one_smul]
      _ = v • (Ao * (P₁ * V₁ᴴ * P₁ᴴ) * Aoᴴ) := by
        rw [← hV1adj]
        simp only [P', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Aiᴴ Ai, hAi.1, Matrix.one_mul]
      _ = v • (Ao * (c₀ • (Q * Pᴴ)ᴴ) * Aoᴴ) := by rw [hP1V1, hAlign]
      _ = (v * c₀ * star r) • pauliY := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, hRadj, smul_smul]; congr 1; ring
  have hy_ne : y ≠ 0 := by
    have he : (R * pauliY).trace = (U * pauliY).trace := by
      change ((P'ᴴ * pauliY * P') * pauliY).trace = ((P' * pauliY * P'ᴴ) * pauliY).trace
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P'ᴴ pauliY, ← Matrix.mul_assoc P' pauliY, Matrix.trace_mul_comm (P'ᴴ * pauliY)]
    rw [hRshape, pauli_traceY, hU_align, Matrix.smul_mul, pauliY_unit, Matrix.trace_smul,
      Matrix.trace_one] at he
    intro hy0
    rw [hy0, Complex.ofReal_zero, mul_zero] at he
    have hne : (v * c₀ * star r) * (2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hv)
        (left_ne_zero_of_mul_eq_one hc₀)) (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one hr))) (by norm_num)
    exact hne (by simpa [smul_eq_mul, mul_comm] using he.symm)
  -- Now fire the `Ew` `r = 0` matter equations (identical to `normalized_internal_frame_false` L1922–1928)!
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
  let Lw := (c * p) • pauliY + (Complex.I * ss * q) • (1 : QMat)
  let Lw' := (c * q) • pauliY + (Complex.I * ss * p) • (1 : QMat)
  have hL₃ : frameL (Ew * Fi'ᴴ) α β r = Lw := by
    rw [frameL, hW]
    simp only [Lw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, pauliY_adjoint,
      Matrix.conjTranspose_one, star_star, star_mul, show star Complex.I = -Complex.I by simp,
      show star (ss : ℂ) = (ss : ℂ) by simp, show star (c : ℂ) = (c : ℂ) by simp]
    dsimp only [p, q, A, B]; module
  have hL₄ : frameL' (Ew * Fi'ᴴ) α β r = Lw' := by
    rw [frameL', hW]
    simp only [Lw', Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, pauliY_adjoint,
      Matrix.conjTranspose_one, star_star, star_mul, show star Complex.I = -Complex.I by simp,
      show star (ss : ℂ) = (ss : ℂ) by simp, show star (c : ℂ) = (c : ℂ) by simp]
    dsimp only [p, q, A, B]; module
  obtain ⟨ha, _, hb⟩ := packetConjugation_coordinates Fi' Fo' P' Ew hEw r v α β hv s hs 0
  have h₀ := hMatter Ew hEwD 0 0
  have h₁ := hMatter Ew hEwD 0 1
  rw [ha] at h₀; rw [hb] at h₁
  simp only [colorColumn, colorSign, zero_ne_one, false_and, if_false, if_true,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul] at h₀ h₁
  have hTrace (M0 : QMat) : (P' * M0 * P'ᴴ * pauliY).trace = (R * M0).trace := by
    have hh : (P' * M0 * P'ᴴ * pauliY).trace = (M0 * R).trace := by
      rw [Matrix.mul_assoc (P' * M0), Matrix.mul_assoc P', Matrix.trace_mul_comm P']
      simp only [R, Matrix.mul_assoc]
    rw [hh, Matrix.trace_mul_comm]
  have hTrace' (M0 : QMat) : (pauliY * P' * M0 * P'ᴴ).trace = (R * M0).trace := by
    rw [Matrix.trace_mul_comm (pauliY * P' * M0) P'ᴴ]
    simp only [R, Matrix.mul_assoc]
  simp only [Matrix.trace_add, hTrace, hTrace'] at h₀ h₁
  have hvz : star v ≠ 0 := by intro hz0; simp [hz0] at hv
  have h₀' := (mul_eq_zero.mp h₀).resolve_left (by norm_num)
  have h₁' := (mul_eq_zero.mp h₁).resolve_left (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hvz) one_ne_zero) (by norm_num))
  have hmw : (R * (Lw + Lwᴴ)).trace = 0 := by
    rw [← hL₃]; simpa only [Matrix.mul_add, Matrix.trace_add] using h₀'
  have hmw' : (R * (Lw' + (Lw')ᴴ) * pauliY).trace = 0 := by
    rw [← hL₄]
    have hT1 : (P' * frameL' (Ew * Fi'ᴴ) α β r * pauliY * P'ᴴ * pauliY).trace =
        (R * frameL' (Ew * Fi'ᴴ) α β r * pauliY).trace := by
      simpa only [Matrix.mul_assoc] using hTrace (frameL' (Ew * Fi'ᴴ) α β r * pauliY)
    have hT2 : (pauliY * P' * (frameL' (Ew * Fi'ᴴ) α β r)ᴴ * pauliY * P'ᴴ).trace =
        (R * (frameL' (Ew * Fi'ᴴ) α β r)ᴴ * pauliY).trace := by
      simpa only [Matrix.mul_assoc] using hTrace' ((frameL' (Ew * Fi'ᴴ) α β r)ᴴ * pauliY)
    rw [hT1, hT2] at h₁'
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add] using h₁'
  rw [hRshape] at hmw hmw'
  have hdw : c * p.re * y = 0 := by
    have hre := congrArg Complex.re hmw
    simp only [Lw, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.one_apply, pauliCoordinates,
      pauliX, pauliY, pauliZ, Matrix.of_apply, zero_ne_one, one_ne_zero, if_false] at hre
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] at hre
    linarith
  have how : ss * p.im * y = 0 := by
    have hre := congrArg Complex.re hmw'
    simp only [Lw', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.one_apply, pauliCoordinates,
      pauliX, pauliY, pauliZ, Matrix.of_apply, zero_ne_one, one_ne_zero, if_false] at hre
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] at hre
    linarith
  have hpr : p.re = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hdw).resolve_right hy_ne)).resolve_left hc
  have hpi : p.im = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp how).resolve_right hy_ne)).resolve_left hss
  exact hDot (by simp [hpr, hpi])

end MatchingFrameAlgebra

/-! ## Section 2: Unconditional Equatorial-B Active-Split Exclusion and Active-Local Bob Transport -/

section UnconditionalEquatorialSplit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern hSlice hr in
/-- `physicalFrame` decomposition for a G16 Alice gate mapping a large component `compSet c`
onto a matching `S_m = E₁ ∪ E₂` of two equal-weight 2-vertex components (`Fi` dense, `Fo = Matrix.diagonal d_o`),
together with `hR0 : ∀ k, (Q * Pᴴ) k k = 0` and `hDV : (∀ k, V k k = 0) ∧ (∀ k, (Fiᴴ * V * Fi) k k = 0)`. -/
private theorem actual_phase_sectors_of_matching_pair
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveCM : g * Qproj (compSet H hH c) * gᴴ = Qproj S_m)
    (e : Qubit × Qubit ≃ ↥(compSet H hH c))
    (color : M → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (hColor : ∀ a i, color (colorEmbedding e (a, i)) = a)
    (s : ℝ) (hs : s * s = 1 / 2) :
    ∃ (f : Qubit × Qubit ≃ ↥S_m) (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat),
      (∀ a i, color (colorEmbedding f (a, i)) = a) ∧
      (∀ i, compOf H hH (colorEmbedding f (0, i)) = compOf H hH (colorEmbedding f (1, i))) ∧
      (compOf H hH (colorEmbedding f (0, 0)) ≠ compOf H hH (colorEmbedding f (0, 1))) ∧
      (∀ a b, Fi a b ≠ 0) ∧ (Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) ∧
      (∀ k, d_o k * star (d_o k) = 1) ∧
      (Pᴴ * P = 1 ∧ P * Pᴴ = 1) ∧ (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0) ∧
      (∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0) ∧
      g.submatrix (gateEmbedding f) (gateEmbedding e) =
        physicalFrame Fi (Matrix.diagonal d_o) P Q V s := by
  obtain ⟨_, _, ti, tOut, ei, eo, T, J_X, hti, hto, _, hei, heo, _, _, _, hSquareI, hSquareO, hMove,
    hPullZ, _, hPushZ, _, _, _, _, _, hPushX, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  rw [component_projection_eq H hH c] at hMove
  have hTeq : T = S_m := coordinate_support_injective (hMove.symm.trans hMoveCM)
  subst T
  -- Build a proper color chart `f : Qubit × Qubit ≃ ↥S_m` aligning `(0, k)` and `(1, k)` on each edge!
  obtain ⟨u1, v1, u2, v2, ⟨huv1, hset1, _⟩, ⟨huv2, hset2, _⟩, hne12, rfl⟩ := hMatch
  have orient (x y : M) (hxy : H x y ≠ 0) :
      ∃ a b : M, ({x, y} : Finset M) = {a, b} ∧ color a = 0 ∧ color b = 1 ∧ H a b ≠ 0 := by
    have hne := hProper x y hxy
    have hq (q : Qubit) : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hq (color x) with hx0 | hx1 <;> rcases hq (color y) with hy0 | hy1
    · exact (hne (hx0.trans hy0.symm)).elim
    · exact ⟨x, y, rfl, hx0, hy1, hxy⟩
    · exact ⟨y, x, Finset.pair_comm x y, hy0, hx1, herm_entry_ne_zero H hH x y hxy⟩
    · exact (hne (hx1.trans hy1.symm)).elim
  obtain ⟨a0, b0, hpair0, ha0, hb0, hab0⟩ := orient u1 v1 huv1
  obtain ⟨a1, b1, hpair1, ha1, hb1, hab1⟩ := orient u2 v2 huv2
  have hcomp0 : compOf H hH a0 = compOf H hH u1 := by
    have hm : a0 ∈ ({u1, v1} : Finset M) := by rw [hpair0]; simp
    rw [← hset1] at hm; exact (Finset.mem_filter.mp hm).2
  have hcomp1 : compOf H hH a1 = compOf H hH u2 := by
    have hm : a1 ∈ ({u2, v2} : Finset M) := by rw [hpair1]; simp
    rw [← hset2] at hm; exact (Finset.mem_filter.mp hm).2
  have hcompB0 : compOf H hH b0 = compOf H hH u1 := by
    have hm : b0 ∈ ({u1, v1} : Finset M) := by rw [hpair0]; simp
    rw [← hset1] at hm; exact (Finset.mem_filter.mp hm).2
  have hcompB1 : compOf H hH b1 = compOf H hH u2 := by
    have hm : b1 ∈ ({u2, v2} : Finset M) := by rw [hpair1]; simp
    rw [← hset2] at hm; exact (Finset.mem_filter.mp hm).2
  let S_m : Finset M := ({u1, v1} : Finset M) ∪ {u2, v2}
  have hSmEq : S_m = {a0, b0} ∪ {a1, b1} := by simp only [S_m, hpair0, hpair1]
  have hmem (x : Qubit × Qubit) : (match x with | (0, 0) => a0 | (0, 1) => a1 | (1, 0) => b0 | (1, 1) => b1) ∈ S_m := by
    rcases x with ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [hSmEq]
  let fval : Qubit × Qubit → ↥S_m := fun x =>
    ⟨match x with | (0, 0) => a0 | (0, 1) => a1 | (1, 0) => b0 | (1, 1) => b1, hmem x⟩
  have ha0b0 : a0 ≠ b0 := fun h => by have := ha0.symm.trans (congrArg color h |>.trans hb0); exact zero_ne_one this
  have ha1b1 : a1 ≠ b1 := fun h => by have := ha1.symm.trans (congrArg color h |>.trans hb1); exact zero_ne_one this
  have hdisj (x y : M) (hx : compOf H hH x = compOf H hH u1) (hy : compOf H hH y = compOf H hH u2) : x ≠ y :=
    fun h => hne12 (hx.symm.trans ((congrArg (compOf H hH) h).trans hy))
  have hfInj : Function.Injective fval := by
    rintro ⟨r1, k1⟩ ⟨r2, k2⟩ h
    have hv := congrArg Subtype.val h
    fin_cases r1 <;> fin_cases k1 <;> fin_cases r2 <;> fin_cases k2 <;>
      first | rfl | exact (ha0b0 hv).elim | exact (ha0b0 hv.symm).elim
            | exact (ha1b1 hv).elim | exact (ha1b1 hv.symm).elim
            | exact (hdisj _ _ hcomp0 hcomp1 hv).elim | exact (hdisj _ _ hcomp0 hcomp1 hv.symm).elim
            | exact (hdisj _ _ hcomp0 hcompB1 hv).elim | exact (hdisj _ _ hcomp0 hcompB1 hv.symm).elim
            | exact (hdisj _ _ hcompB0 hcomp1 hv).elim | exact (hdisj _ _ hcompB0 hcomp1 hv.symm).elim
            | exact (hdisj _ _ hcompB0 hcompB1 hv).elim | exact (hdisj _ _ hcompB0 hcompB1 hv.symm).elim
  have hfSur : Function.Surjective fval := by
    rintro ⟨x, hx⟩
    rw [hSmEq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(1, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(1, 1), rfl⟩
  let f : Qubit × Qubit ≃ ↥S_m := Equiv.ofBijective fval ⟨hfInj, hfSur⟩
  have hfColor (a i : Qubit) : color (colorEmbedding f (a, i)) = a := by
    fin_cases a <;> fin_cases i <;> simp [colorEmbedding, f, fval, ha0, hb0, ha1, hb1]
  -- Phase restriction on `compSet c` (`Fi` dense) and on `S_m` (`Fo = Matrix.diagonal d_o`)!
  let S := compSet H hH c
  let Ki := supportedPhase H S (ti / 2)
  let Ko := supportedPhase H S_m (tOut / 2)
  have heSq : Ki * Ki = mediatorSupportProj S := by
    change supportedPhase H S _ * supportedPhase H S _ = _
    unfold supportedPhase; simpa [S, mediatorSupportProj, compSet] using hSquareI
  have hfSq : Ko * Ko = mediatorSupportProj S_m := by
    change supportedPhase H S_m _ * supportedPhase H S_m _ = _
    unfold supportedPhase; simpa [S_m, mediatorSupportProj, Matrix.of_apply] using hSquareO
  have hUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 :=
    ⟨localLiftA_unitary_left g (ctx.hG_unit _ hg).1, localLiftA_unitary_right g (ctx.hG_unit _ hg).2⟩
  obtain ⟨hRow, hCol⟩ := comp_gate_support g S S_m e f hUnit.1 hMoveCM
  let A := g.submatrix (gateEmbedding f) (gateEmbedding e)
  have hA := restrict_unitary (gateEmbedding f) (gateEmbedding e) g hUnit.1 hUnit.2 hRow hCol
  have hScaleNe (ε t : ℝ) (hε : ε = 1 ∨ ε = -1) (ht : t ≠ 0) : ε * (t / 2) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [ht]
  have hOppEdge (i j : Qubit) : H (colorEmbedding e (0, i)) (colorEmbedding e (1, j)) ≠ 0 :=
    opposite_colors_edge_of_large ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG color hProper
      _ _ (colorEmbedding_mem e (0, i)) (colorEmbedding_mem e (1, j))
      (by rw [hColor, hColor]; decide)
  obtain ⟨Fi, hFiL, hFiR, hFiNe, hFi⟩ :=
    phase_color_restriction H hH S e color hColor hProper _ (hScaleNe ei ti hei hti)
      (supportedPhase_square_sign H S _ ei hei heSq) hOppEdge
  -- Build `Fo = Matrix.diagonal d_o` on `S_m`!
  let sOut : ℝ := eo * (tOut / 2)
  let d_o : Qubit → ℂ := fun k => (sOut : ℂ) * H (colorEmbedding f (0, k)) (colorEmbedding f (1, k))
  let Fo : QMat := Matrix.diagonal d_o
  have hCross01 : H a0 b1 = 0 := H_eq_zero_across_comp H hH (fun heq => hne12 (hcomp0.symm.trans (heq.trans hcompB1)))
  have hCross10 : H a1 b0 = 0 := H_eq_zero_across_comp H hH (fun heq => hne12 (hcompB0.symm.trans (heq.symm.trans hcomp1)))
  have hSameZero (a i j : Qubit) : H (colorEmbedding f (a, i)) (colorEmbedding f (a, j)) = 0 := by
    by_contra hn; exact hProper _ _ hn ((hfColor a i).trans (hfColor a j).symm)
  have hFoEq : (supportedPhase H S_m sOut).submatrix (colorEmbedding f) (colorEmbedding f) = colorPhase Fo := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.submatrix_apply, colorPhase_entry]
    have hEnt : supportedPhase H S_m sOut (colorEmbedding f (a, i)) (colorEmbedding f (b, j)) =
        (sOut : ℂ) * H (colorEmbedding f (a, i)) (colorEmbedding f (b, j)) := by
      simp [supportedPhase, colorEmbedding_mem]
    rw [hEnt]
    have hH10 (i j : Qubit) : H (colorEmbedding f (1, i)) (colorEmbedding f (0, j)) =
        star (H (colorEmbedding f (0, j)) (colorEmbedding f (1, i))) :=
      (congrFun (congrFun hH.eq (colorEmbedding f (1, i))) (colorEmbedding f (0, j))).symm
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
    · simp [hSameZero]
    · rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
        simp [Fo, d_o, colorEmbedding, f, fval, hCross01, hCross10,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
    · rw [hH10]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
        simp [Fo, d_o, colorEmbedding, f, fval, hCross01, hCross10,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
    · simp [hSameZero]
  have hFoSq : colorPhase Fo * colorPhase Fo = 1 := by
    have hh := congrArg (fun X : CMatrix M M => X.submatrix (colorEmbedding f) (colorEmbedding f))
      (supportedPhase_square_sign H S_m (tOut / 2) eo heo hfSq)
    have hSubMul : (supportedPhase H S_m sOut * supportedPhase H S_m sOut).submatrix (colorEmbedding f) (colorEmbedding f) =
        (supportedPhase H S_m sOut).submatrix (colorEmbedding f) (colorEmbedding f) *
          (supportedPhase H S_m sOut).submatrix (colorEmbedding f) (colorEmbedding f) := by
      refine restrict_mul (colorEmbedding f) (colorEmbedding f) (colorEmbedding f) _ _ ?_
      intro i j k hk
      have hk' : k ∉ S_m := fun hs => hk ⟨f.symm ⟨k, hs⟩, by simp [colorEmbedding]⟩
      simp [supportedPhase, hk']
    dsimp only at hh
    change (supportedPhase H S_m sOut * supportedPhase H S_m sOut).submatrix (colorEmbedding f) (colorEmbedding f) =
      (mediatorSupportProj S_m).submatrix (colorEmbedding f) (colorEmbedding f) at hh
    rw [hSubMul, hFoEq, restrict_supportProj] at hh
    exact hh
  obtain ⟨hFoL, hFoR⟩ := phase_unitary_of_square Fo hFoSq
  have hd_o (k : Qubit) : d_o k * star (d_o k) = 1 := by
    have h1 := congrFun (congrFun hFoR k) k
    fin_cases k <;> simpa [Fo, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne] using h1
  -- Extract `hZ1`, `hZ2`, and `hX` directly on `A` (using `r3_g16_xy_cK_DK_zero` for `hX`!)
  have hRestrictZ := restrict_pauli e f g hRow hCol pauliZ (1 : CMatrix M M)
  have hMul (U : Finset M) (t ε : ℝ) :
      (ε : ℂ) • ((1 : QMat) ⊗ₖ supportedPhase H U t) = (1 : QMat) ⊗ₖ supportedPhase H U (ε * t) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, supportedPhase, Complex.ofReal_mul]
    split <;> ring
  have hRawI : ((1 : QMat) ⊗ₖ mediatorSupportProj S) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
      (1 : QMat) ⊗ₖ supportedPhase H S (ei * (ti / 2)) := by
    rw [← hMul]; unfold supportedPhase; simpa [S, mediatorSupportProj, compSet] using hPullZ
  have hRawO : ((1 : QMat) ⊗ₖ mediatorSupportProj S_m) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
      (1 : QMat) ⊗ₖ supportedPhase H S_m sOut := by
    rw [← hMul]; unfold supportedPhase; simpa [S_m, sOut, mediatorSupportProj, Matrix.of_apply] using hPushZ
  have hZ1 : Aᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      (1 : QMat) ⊗ₖ colorPhase Fi := by
    have hh := congrArg (fun G0 : Gate => G0.submatrix (gateEmbedding e) (gateEmbedding e)) hRawI
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.1, restrict_kron, hFi,
      Matrix.submatrix_one _ (colorEmbedding f).injective] at hh
    exact hh
  have hZ2 : A * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Aᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fo := by
    have hh := congrArg (fun G0 : Gate => G0.submatrix (gateEmbedding f) (gateEmbedding f)) hRawO
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.2, restrict_kron, hFoEq,
      Matrix.submatrix_one _ (colorEmbedding e).injective] at hh
    exact hh
  -- Apply `phase_eigen_sectors` to `Aᴴ` directly using `hPushX` from `r3_g16_comp_structure`,
  -- then pull back to `A` via `physicalFrame_adjoint`!
  have hRawX : g * (pauliX ⊗ₖ mediatorSupportProj S) * gᴴ = pauliZ ⊗ₖ J_X := by
    simpa [S, mediatorSupportProj, compSet] using hPushX
  have hX_adj : (Aᴴ)ᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Aᴴ =
      pauliZ ⊗ₖ J_X.submatrix (colorEmbedding f) (colorEmbedding f) := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hh := congrArg (fun G0 : Gate => G0.submatrix (gateEmbedding f) (gateEmbedding f)) hRawX
    dsimp only at hh
    rw [(restrict_pauli e f g hRow hCol pauliX (mediatorSupportProj S)).2, restrict_supportProj,
      restrict_kron] at hh
    exact hh
  have hZ1_adj : (Aᴴ)ᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Aᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fo := by simpa only [Matrix.conjTranspose_conjTranspose] using hZ2
  have hZ2_adj : Aᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * (Aᴴ)ᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fi := by simpa only [Matrix.conjTranspose_conjTranspose] using hZ1
  have hA_adj_L : (Aᴴ)ᴴ * Aᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hA.2
  have hA_adj_R : Aᴴ * (Aᴴ)ᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hA.1
  obtain ⟨P', Q', V', hP', hQ', hV', hForm'⟩ :=
    phase_eigen_sectors Aᴴ hA_adj_L hA_adj_R Fo Fi ⟨hFoL, hFoR⟩ ⟨hFiL, hFiR⟩ hZ1_adj hZ2_adj
      (J_X.submatrix (colorEmbedding f) (colorEmbedding f)) hX_adj s hs
  let P : QMat := P'ᴴ
  let Q : QMat := V'ᴴ * P'ᴴ
  let V : QMat := P' * Q'ᴴ
  have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by simpa [P] using And.intro hP'.2 hP'.1
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 :=
    multiplied_frame_unit V'ᴴ P'ᴴ (by simpa using And.intro hV'.2 hV'.1) hP
  have hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1 :=
    multiplied_frame_unit P' Q'ᴴ hP' (by simpa using And.intro hQ'.2 hQ'.1)
  have hForm : A = physicalFrame Fi Fo P Q V s := by
    have hF' : Aᴴ = physicalFrame Fo Fi P' Q' V' s := hForm'
    have hh := congrArg Matrix.conjTranspose hF'
    rw [Matrix.conjTranspose_conjTranspose, physicalFrame_adjoint Fo Fi P' Q' V' s hP'.1] at hh
    exact hh
  have hfEdge (i : Qubit) : compOf H hH (colorEmbedding f (0, i)) = compOf H hH (colorEmbedding f (1, i)) := by
    fin_cases i
    · change compOf H hH a0 = compOf H hH b0; exact hcomp0.trans hcompB0.symm
    · change compOf H hH a1 = compOf H hH b1; exact hcomp1.trans hcompB1.symm
  have hfDiff : compOf H hH (colorEmbedding f (0, 0)) ≠ compOf H hH (colorEmbedding f (0, 1)) := by
    change compOf H hH a0 ≠ compOf H hH a1
    rw [hcomp0, hcomp1]; exact hne12
  exact ⟨f, Fi, d_o, P, Q, V, hfColor, hfEdge, hfDiff, hFiNe, ⟨hFiL, hFiR⟩, hd_o, hP, hQ, hV, hRow, hCol, hForm⟩

/-- Extracting `hR0 : ∀ k, (Q * Pᴴ) k k = 0` and `hDV : (∀ k, V k k = 0) ∧ (∀ k, (Fiᴴ * V * Fi) k k = 0)`
from `restricted_native_diagonal` on BOTH `g` (`Fi` dense, `Fo` diagonal unitary) and `gᴴ`! -/
private theorem matching_frame_native_zeros
    (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) (hFiNe : ∀ a b, Fi a b ≠ 0)
    (hd_o : ∀ k, d_o k * star (d_o k) = 1)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hD : ∀ r k t u i j, (t, i) ≠ (u, j) →
      ∑ d : Qubit, nativePull (physicalFrame Fi (Matrix.diagonal d_o) P Q V s) r k d t i d u j = 0)
    (hD' : ∀ r k t u i j, (t, i) ≠ (u, j) →
      ∑ d : Qubit, nativePull (physicalFrame (Matrix.diagonal d_o) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s) r k d t i d u j = 0) :
    (∀ k, (Q * Pᴴ) k k = 0) ∧ (∀ k, V k k = 0) ∧ (∀ k, (Fiᴴ * V * Fi) k k = 0) := by
  let Fo : QMat := Matrix.diagonal d_o
  have hFo : Foᴴ * Fo = 1 ∧ Fo * Foᴴ = 1 := unit_diagonal d_o hd_o
  have hComp (r k : Qubit) := nativeFrame_complements Fi Fo P Q V s hs hFi hFo.1 hFiNe hP.2 hQ.2 hD r k
  have hR0 : ∀ k, (Q * Pᴴ) k k = 0 := (complement_has_zero_diag Fo (Q * Pᴴ) hFo.1 hComp).1
  -- For `gᴴ` (`Fi' = Fo` diagonal, `Fo' = Fi` dense, `V' = P * Qᴴ = (Q * Pᴴ)ᴴ` anti-diagonal unitary!),
  -- `nativeFrame_average` gives `D = (V')ᴴ * D * V'` and `D` diagonal, hence `D = 1`!
  let P' := Pᴴ
  let Q' := Vᴴ * Pᴴ
  let V' := P * Qᴴ
  have hV'diag (k : Qubit) : V' k k = 0 := by
    have h1 : V' = (Q * Pᴴ)ᴴ := by simp [V', Matrix.conjTranspose_mul]
    rw [h1, Matrix.conjTranspose_apply, hR0 k, star_zero]
  have hV'unit : V'ᴴ * V' = 1 ∧ V' * V'ᴴ = 1 :=
    multiplied_frame_unit P Qᴴ hP (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hQ.2 hQ.1)
  have hComp' (r k : Qubit) : colorProjector Fi r k + V * colorProjector Fi r k * Vᴴ = 1 := by
    let E := colorProjector Fi r k
    let D := P'ᴴ * E * P' + Q'ᴴ * E * Q'
    have hh (t u i j : Qubit) (h : (t, i) ≠ (u, j)) :
        ((colorColumn Fo t)ᴴ *
          (D + (colorSign t 1 * colorSign u 1) • (V'ᴴ * D * V')) * colorColumn Fo u) i j = 0 := by
      have hz := hD' r k t u i j h
      rw [nativeFrame_average Fo Fi P' Q' V' s hs] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    have he : (D - V'ᴴ * D * V') * Fo = 0 := by
      ext i j
      have ht := hh 0 1 i j (fun h => zero_ne_one (congrArg Prod.fst h))
      simpa [colorColumn, colorSign, sub_eq_add_neg] using ht
    have hComm : D = V'ᴴ * D * V' := by
      have h1 := congrArg (· * Foᴴ) he
      change ((D - V'ᴴ * D * V') * Fo) * Foᴴ = (0 : QMat) * Foᴴ at h1
      rw [Matrix.mul_assoc, hFo.2, Matrix.mul_one, Matrix.zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hDdiag (i j : Qubit) (hij : i ≠ j) : D i j = 0 := by
      have ht := hh 0 0 i j (fun h => hij (congrArg Prod.snd h))
      simp [colorColumn, colorSign, ← hComm, Matrix.add_apply] at ht
      exact ht
    have hD01eq : D 0 0 = D 1 1 := by
      have h01u : V' 0 1 * star (V' 0 1) = 1 := anti_diagonal_pair V' hV'unit.1 hV'diag 0
      have h10u : V' 1 0 * star (V' 1 0) = 1 := anti_diagonal_pair V' hV'unit.1 hV'diag 1
      have hc0 := congrFun (congrFun hComm 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hV'diag,
        hDdiag 1 0 (by decide), star_zero, zero_mul, mul_zero,
        zero_add] at hc0
      -- `hc0 : D 0 0 = star (V' 1 0) * D 1 1 * V' 1 0`
      calc
        D 0 0 = star (V' 1 0) * D 1 1 * V' 1 0 := hc0
        _ = (V' 1 0 * star (V' 1 0)) * D 1 1 := by ring
        _ = D 1 1 := by rw [h10u, one_mul]
    have hDtr : D.trace = 2 := by
      have hEtr : E.trace = 1 := colorProjector_trace Fi hFi.1 r k
      have hT1 : (P'ᴴ * E * P').trace = 1 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show P' * P'ᴴ = 1 by simpa [P'] using hP.1,
          Matrix.one_mul, hEtr]
      have hT2 : (Q'ᴴ * E * Q').trace = 1 := by
        have hQQ : Q' * Q'ᴴ = 1 := by
          simp only [Q', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, hV.1]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul, hEtr]
      rw [show D = P'ᴴ * E * P' + Q'ᴴ * E * Q' from rfl, Matrix.trace_add, hT1, hT2]
      norm_num
    have hD00 : D 0 0 = 1 := by
      have ht : D 0 0 + D 1 1 = 2 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hDtr
      rw [← hD01eq] at ht
      linear_combination ht / 2
    have hDone : D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hD00, ← hD01eq, hDdiag 0 1 (by decide), hDdiag 1 0 (by decide)]
    have hPconj := congrArg (fun X : QMat => Pᴴ * X * P) hDone
    have hSimp : Pᴴ * D * P = E + V * E * Vᴴ := by
      simp only [D, P', Q', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul]
      simp only [← Matrix.mul_assoc, Matrix.mul_one]
    dsimp only at hPconj
    rw [hSimp, Matrix.mul_one, hP.1] at hPconj
    exact hPconj
  have hDV' := complement_has_zero_diag Fi Vᴴ hFi.1 (fun r k => by simpa using hComp' r k)
  refine ⟨hR0, fun k => star_eq_zero.mp (hDV'.1 k), fun k => ?_⟩
  have hh := hDV'.2 k
  have he : (Fiᴴ * V * Fi)ᴴ = Fiᴴ * Vᴴ * Fi := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← he, Matrix.conjTranspose_apply] at hh
  exact star_eq_zero.mp hh

include hDiag hNe hKern hSlice hr in
/-- **Step 1 (100% Unconditional Matching-Image No-Crossing Theorem — Zero `hLarge`, Zero `hNoThree`):**
Whenever `g` maps a large component `compSet c` onto a matching `S_m = E₁ ∪ E₂` of two equal-weight
2-vertex components, EVERY output packet of any admitted Equatorial-B active-split Bob letter `b`
that enters `S_m` is contained in `S_m` (zero crossing output packets on `S_m`). -/
theorem r3_g16_matching_no_crossing_output_packet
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
    ∀ p : Packet, chart.output (p, 0) ∈ S_m → chart.output (p, 1) ∈ S_m := by
  have hSat : ∀ i, Active H i → i ∈ S := fun i ⟨j, hij⟩ => (hSatPair i j hij).1
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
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
  have hSmAct (x : M) (hx : x ∈ S_m) : Active H x := by
    obtain ⟨u1, v1, u2, v2, ⟨huv1, _, _⟩, ⟨huv2, _, _⟩, _, hEq⟩ := hMatch
    rw [hEq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | (hx | hx) <;> rw [hx]
    · exact ⟨v1, huv1⟩
    · exact ⟨u1, herm_entry_ne_zero H hH u1 v1 huv1⟩
    · exact ⟨v2, huv2⟩
    · exact ⟨u2, herm_entry_ne_zero H hH u2 v2 huv2⟩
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
  let s := Real.sqrt (1 / 2)
  have hs : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨e0, he0⟩ := color_chart_of_large ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG color hProper
  obtain ⟨f0, Fi0, d_o0, P0, Q0, V0, hf0, _, _, hFi0Ne, hFi0, hd_o0, hP0, hQ0, hV0, _, hCol0, hForm0⟩ :=
    actual_phase_sectors_of_matching_pair ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
      S_m w hMatch hMoveCM e0 color hProper he0 s hs
  have hForm0' : gᴴ.submatrix (gateEmbedding e0) (gateEmbedding f0) =
      physicalFrame (Matrix.diagonal d_o0) Fi0 P0ᴴ (V0ᴴ * P0ᴴ) (P0 * Q0ᴴ) s := by
    rw [← Matrix.conjTranspose_submatrix, hForm0, physicalFrame_adjoint Fi0 (Matrix.diagonal d_o0) P0 Q0 V0 s hP0.1]
  have hD0 := restricted_native_diagonal ctx.ω.matrix g e0 f0 hMargA hDiagG
  rw [hForm0] at hD0
  have hD0' := restricted_native_diagonal ctx.ω.matrix gᴴ f0 e0 hMargA hDiagG'
  rw [hForm0'] at hD0'
  obtain ⟨hR0, hDV0, hDV0Fi⟩ := matching_frame_native_zeros Fi0 d_o0 P0 Q0 V0 s hs
    hFi0 hFi0Ne hd_o0 hP0 hQ0 hV0 hD0 hD0'
  intro p hp0
  by_contra hp1
  obtain ⟨⟨a, i⟩, hi⟩ := f0.surjective ⟨chart.output (p, 0), hp0⟩
  have hi' : (f0 (a, i)).val = chart.output (p, 0) := congrArg Subtype.val hi
  have ha : a = 0 := (hf0 a i).symm.trans (by change color (f0 (a, i)).val = 0; rw [hi', hOutColor])
  subst a
  let j : Qubit := 1 - i
  have hij : i ≠ j := by fin_cases i <;> decide
  obtain ⟨⟨q, z⟩, hq⟩ := hCov (f0 (1, j)).val (hSmAct _ (f0 (1, j)).property)
  have hz : z = 1 := (hOutColor q z).symm.trans (by rw [hq]; exact hf0 1 j)
  subst z
  have hpq : p ≠ q := fun heq => hp1 (by rw [heq, hq]; exact (f0 (1, j)).property)
  have hq1 : chart.output (q, 1) = (f0 (1, j)).val := hq
  have hP0' : (P0ᴴ)ᴴ * P0ᴴ = 1 ∧ P0ᴴ * (P0ᴴ)ᴴ = 1 := by simpa using And.intro hP0.2 hP0.1
  have hQ0' : (V0ᴴ * P0ᴴ)ᴴ * (V0ᴴ * P0ᴴ) = 1 ∧ (V0ᴴ * P0ᴴ) * (V0ᴴ * P0ᴴ)ᴴ = 1 :=
    multiplied_frame_unit V0ᴴ P0ᴴ (by simpa using And.intro hV0.2 hV0.1) hP0'
  have hV0' : (P0 * Q0ᴴ)ᴴ * (P0 * Q0ᴴ) = 1 ∧ (P0 * Q0ᴴ) * (P0 * Q0ᴴ)ᴴ = 1 :=
    multiplied_frame_unit P0 Q0ᴴ hP0 (by simpa using And.intro hQ0.2 hQ0.1)
  have hDV0' (k : Qubit) : (P0 * Q0ᴴ) k k = 0 := by
    have h1 : P0 * Q0ᴴ = (Q0 * P0ᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [h1, Matrix.conjTranspose_apply, hR0 k, star_zero]
  have hR0' : (∀ k, ((V0ᴴ * P0ᴴ) * (P0ᴴ)ᴴ) k k = 0) ∧
      (∀ k, (Fi0ᴴ * ((V0ᴴ * P0ᴴ) * (P0ᴴ)ᴴ) * Fi0) k k = 0) := by
    have hEq : (V0ᴴ * P0ᴴ) * (P0ᴴ)ᴴ = V0ᴴ := by
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hP0.1, Matrix.mul_one]
    rw [hEq]
    refine ⟨fun k => by simp [Matrix.conjTranspose_apply, hDV0], fun k => ?_⟩
    have h1 : Fi0ᴴ * V0ᴴ * Fi0 = (Fi0ᴴ * V0 * Fi0)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, Matrix.conjTranspose_apply, hDV0Fi k, star_zero]
  apply crossing_frame_false_of_diag_Fi d_o0 hd_o0 Fi0 P0ᴴ (V0ᴴ * P0ᴴ) (P0 * Q0ᴴ) s hs
    hFi0Ne hFi0 hP0' hQ0' hV0' hDV0' hR0' α β hRank i j hij
  intro r k
  dsimp only
  let k₀ := colorEmbedding e0 (r, k)
  have hOff (x u : Qubit) : gᴴ (x, k₀) (u, chart.output (p, 1)) = 0 := by
    rw [Matrix.conjTranspose_apply]
    have h0 : g (u, chart.output (p, 1)) (x, k₀) = 0 :=
      hCol0 (u, chart.output (p, 1)) (x, r, k) (fun he => hp1 ((mem_gateEmbedding f0 _).mp he))
    rw [h0, star_zero]
  have hRead := hPostB_odd gᴴ hg' p q hpq k₀
  rw [hRawPostB] at hRead
  have hWne := mul_ne_zero (chart.weight_ne p 0 0) (star_ne_zero.mpr (chart.weight_ne q 0 1))
  have hCross :
      ∑ x : Qubit,
        (α * (gᴴ (x, k₀) (0, chart.output (p, 0)) * star (gᴴ (x, k₀) (1, chart.output (q, 1)))) +
          star β * (gᴴ (x, k₀) (1, chart.output (p, 0)) * star (gᴴ (x, k₀) (0, chart.output (q, 1))))) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hWne
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, xSource, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, false_and, and_false, true_and, and_true, if_true, if_false,
      hOff, zero_mul, mul_zero, star_mul, zero_add, add_zero] at hRead
    simp only [Fin.sum_univ_two]
    linear_combination hRead
  have hEntry (a' u' v' x' : Qubit) :
      physicalFrame (Matrix.diagonal d_o0) Fi0 P0ᴴ (V0ᴴ * P0ᴴ) (P0 * Q0ᴴ) s (a', r, k) (u', v', x') =
        gᴴ (a', k₀) (u', (f0 (v', x')).val) := by
    rw [← hForm0']; rfl
  simp only [nativePull, hEntry, hi', ← hq1, star_sum, star_mul, star_star]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hTermEq (x : Qubit) :
      α * (star (gᴴ (x, k₀) (1, chart.output (q, 1))) * gᴴ (x, k₀) (0, chart.output (p, 0))) +
        star β * (star (gᴴ (x, k₀) (0, chart.output (q, 1))) * gᴴ (x, k₀) (1, chart.output (p, 0))) =
      α * (gᴴ (x, k₀) (0, chart.output (p, 0)) * star (gᴴ (x, k₀) (1, chart.output (q, 1)))) +
        star β * (gᴴ (x, k₀) (1, chart.output (p, 0)) * star (gᴴ (x, k₀) (0, chart.output (q, 1)))) := by
    ring
  rw [Finset.sum_congr rfl (fun x _ => hTermEq x)]
  exact hCross

include hDiag hNe hKern hSlice hr in
/-- **Matching-Image Equatorial-B Edge-Aligned Active-Split Exclusion (Zero `hLarge`, Zero `hNoThree`):**
Whenever `g` maps a large component `compSet c` onto a matching `S_m = E₁ ∪ E₂` of two equal-weight
2-vertex components, NO admitted Equatorial-B active-split Bob letter `b` whose contained output
packets on `S_m` align with the matching edges `E₁, E₂` (`hAligned`) can exist! -/
theorem r3_g16_matching_equatorialB_no_aligned_active_split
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
    (Packet : Type) (chart : ActiveSplitPacketChart b S Packet)
    (hAligned : ∀ p : Packet, chart.output (p, 0) ∈ S_m →
      compOf H hH (chart.output (p, 0)) = compOf H hH (chart.output (p, 1))) : False := by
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
  have hCompAct (x : M) (hx : x ∈ compSet H hH c) : Active H x := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
    by_contra hIso
    have h0 : ∀ y, H x y = 0 := fun y => by by_contra h; exact hIso ⟨y, h⟩
    have he := congrFun (congrFun hSq x) x
    simp [Matrix.mul_apply, (Finset.mem_filter.mp hx).2, h0] at he
  have hSmAct (x : M) (hx : x ∈ S_m) : Active H x := by
    obtain ⟨u1, v1, u2, v2, ⟨huv1, _, _⟩, ⟨huv2, _, _⟩, _, hEq⟩ := hMatch
    rw [hEq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | (hx | hx) <;> rw [hx]
    · exact ⟨v1, huv1⟩
    · exact ⟨u1, herm_entry_ne_zero H hH u1 v1 huv1⟩
    · exact ⟨v2, huv2⟩
    · exact ⟨u2, herm_entry_ne_zero H hH u2 v2 huv2⟩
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
  -- Helper: given a color chart `e_in` on `U_in` covered by contained packets `packet` and an image `U_out`
  -- with all vertices of `U_out` active, derive `hM_read` (`r = 0`) and `hP_read` (`r = 0, 1`) on `a_gate`!
  have hContainedReadouts (a_gate : Gate) (ha_gate : localLiftA a_gate ∈ ctx.G)
      (U_in U_out : Finset M) (hUoutAct : ∀ x ∈ U_out, Active H x)
      (e_in : Qubit × Qubit ≃ ↥U_in) (f_out : Qubit × Qubit ≃ ↥U_out)
      (packet : Qubit ↪ Packet)
      (he_pkt : ∀ r i, (e_in (r, i)).val = chart.output (packet i, r))
      (hf_col : ∀ r k, color (colorEmbedding f_out (r, k)) = r)
      (hCol_a : ∀ i j, i ∉ Set.range (gateEmbedding f_out) → a_gate i (gateEmbedding e_in j) = 0)
      (Gmat : CMatrix FrameIndex FrameIndex)
      (hGmat : ∀ x y, Gmat x y = a_gate (gateEmbedding f_out x) (gateEmbedding e_in y) *
        chart.weight (packet y.2.2) 0 y.2.1) :
      (∀ i j, i ≠ j → ∀ a' b', ∑ k : Qubit, orderedContrast Gmat α β i j (a', 0, k) (b', 0, k) = 0) ∧
      (∀ i j, i ≠ j → ∀ r k, ∑ a' : Qubit, orderedContrast Gmat α β i j (a', r, k) (a', r, k) = 0) := by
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
    constructor
    · intro i j hij a' b'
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
    · intro i j hij r k
      have hp := hPostB_odd a_gate ha_gate (packet i) (packet j) (fun h => hij (packet.injective h))
        (colorEmbedding f_out (r, k))
      rw [hRawPostB] at hp
      simpa only [orderedContrast, hEntryG] using hp
  -- Extract color chart `e0` on `compSet c` and build `physicalFrame` for `g : c → S_m`!
  let s := Real.sqrt (1 / 2)
  have hs : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨e0, he0⟩ := color_chart_of_large ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG color hProper
  -- **STEP 1:** Use `r3_g16_matching_no_crossing_output_packet` to rule out crossing output packets on `S_m`!
  obtain ⟨f0, Fi0, d_o0, P0, Q0, V0, hf0, hf0Edge, hf0Diff, hFi0Ne, hFi0, hd_o0, hP0, hQ0, hV0,
      hRow0, hCol0, hForm0⟩ :=
    actual_phase_sectors_of_matching_pair ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
      S_m w hMatch hMoveCM e0 color hProper he0 s hs
  have hNoCrossSm : ∀ p : Packet, chart.output (p, 0) ∈ S_m → chart.output (p, 1) ∈ S_m :=
    r3_g16_matching_no_crossing_output_packet ctx H hH hDiag hNe hKern hSlice hr hSliceB
      c hc g hg hG S_m w hMatch hMoveCM b hb S S' hSplit hSplit' hSatPair Packet chart
  -- Helper: from ANY `physicalFrame Fi (Matrix.diagonal d_o) P Q V s` for `g : c → S_m` (with chart `e` on `c`
  -- and edge-aligned chart `f` on `S_m`), **STEP 2** proves `∃ c₀, c₀ * star c₀ = 1 ∧ P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ`!
  have hStep2Align (e : Qubit × Qubit ≃ ↥(compSet H hH c)) (f : Qubit × Qubit ≃ ↥S_m)
      (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat)
      (heCol : ∀ r k, color (colorEmbedding e (r, k)) = r)
      (hfCol : ∀ r k, color (colorEmbedding f (r, k)) = r)
      (hfEdge : ∀ i, compOf H hH (colorEmbedding f (0, i)) = compOf H hH (colorEmbedding f (1, i)))
      (hfDiff : compOf H hH (colorEmbedding f (0, 0)) ≠ compOf H hH (colorEmbedding f (0, 1)))
      (hFiNe : ∀ a b, Fi a b ≠ 0) (hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1)
      (hd_o : ∀ k, d_o k * star (d_o k) = 1)
      (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
      (hRow : ∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0)
      (hCol : ∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0)
      (hForm : g.submatrix (gateEmbedding f) (gateEmbedding e) =
        physicalFrame Fi (Matrix.diagonal d_o) P Q V s) :
      (∀ k, (Q * Pᴴ) k k = 0) ∧ ((∀ k, V k k = 0) ∧ (∀ k, (Fiᴴ * V * Fi) k k = 0)) ∧
      ∃ c₀ : ℂ, c₀ * star c₀ = 1 ∧ P * Vᴴ * Pᴴ = c₀ • (Q * Pᴴ)ᴴ := by
    have hForm' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f) =
        physicalFrame (Matrix.diagonal d_o) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s := by
      rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi (Matrix.diagonal d_o) P Q V s hP.1]
    have hD := restricted_native_diagonal ctx.ω.matrix g e f hMargA hDiagG
    rw [hForm] at hD
    have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e hMargA hDiagG'
    rw [hForm'] at hD'
    obtain ⟨hR_loc, hDV_loc, hDVFi_loc⟩ := matching_frame_native_zeros Fi d_o P Q V s hs
      hFi hFiNe hd_o hP hQ hV hD hD'
    refine ⟨hR_loc, ⟨hDV_loc, hDVFi_loc⟩, ?_⟩
    -- Build the exact contained packet embedding `pktM : Qubit ↪ Packet` matching `f` verbatim!
    let pktFun : Qubit → Packet := fun i => (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose.1
    have hpkt0 (i : Qubit) : (f (0, i)).val = chart.output (pktFun i, 0) := by
      let ch := (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose
      have hCh : chart.output ch = (f (0, i)).val :=
        (hCov (f (0, i)).val (hSmAct _ (f (0, i)).property)).choose_spec
      have h0 : ch.2 = 0 := by rw [← hOutColor ch.1 ch.2, Prod.mk.eta, hCh]; exact hfCol 0 i
      have hEq : (pktFun i, (0 : Qubit)) = ch := Prod.ext rfl h0.symm
      rw [hEq, hCh]
    have hpkt1 (i : Qubit) : (f (1, i)).val = chart.output (pktFun i, 1) := by
      have hm0 : chart.output (pktFun i, 0) ∈ S_m := by rw [← hpkt0 i]; exact (f (0, i)).property
      have hm1 : chart.output (pktFun i, 1) ∈ S_m := hNoCrossSm (pktFun i) hm0
      obtain ⟨⟨r, j⟩, hrj⟩ := f.surjective ⟨chart.output (pktFun i, 1), hm1⟩
      have hval : (f (r, j)).val = chart.output (pktFun i, 1) := congrArg Subtype.val hrj
      have hr1 : r = 1 := (hfCol r j).symm.trans (by change color (f (r, j)).val = 1; rw [hval, hOutColor])
      subst r
      have hSameComp : compOf H hH (colorEmbedding f (0, i)) = compOf H hH (colorEmbedding f (0, j)) := by
        calc
          compOf H hH (colorEmbedding f (0, i)) = compOf H hH (chart.output (pktFun i, 0)) :=
            congrArg (compOf H hH) (hpkt0 i)
          _ = compOf H hH (chart.output (pktFun i, 1)) := hAligned (pktFun i) hm0
          _ = compOf H hH (colorEmbedding f (1, j)) := congrArg (compOf H hH) hval.symm
          _ = compOf H hH (colorEmbedding f (0, j)) := (hfEdge j).symm
      have hij : i = j := by
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hfDiff hSameComp).elim
        · exact (hfDiff hSameComp.symm).elim
        · rfl
      subst j; exact hval
    have hpkt (r i : Qubit) : (f (r, i)).val = chart.output (pktFun i, r) := by
      fin_cases r
      · exact hpkt0 i
      · exact hpkt1 i
    have hpktInj : Function.Injective pktFun := fun i j hij =>
      congrArg Prod.snd (f.injective (Subtype.ext ((hpkt0 i).trans ((congrArg (fun p => chart.output (p, 0)) hij).trans (hpkt0 j).symm))))
    let pktM : Qubit ↪ Packet := ⟨pktFun, hpktInj⟩
    have hCol' (i : Qubit × M) (j : FrameIndex) (hi : i ∉ Set.range (gateEmbedding e)) :
        gᴴ i (gateEmbedding f j) = 0 := by
      rw [Matrix.conjTranspose_apply, hRow j i hi, star_zero]
    let Gmat' : CMatrix FrameIndex FrameIndex := fun x y =>
      physicalFrame (Matrix.diagonal d_o) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s x y *
        chart.weight (pktM y.2.2) 0 y.2.1
    have hGmat' (x y : FrameIndex) :
        Gmat' x y = gᴴ (gateEmbedding e x) (gateEmbedding f y) * chart.weight (pktM y.2.2) 0 y.2.1 := by
      change physicalFrame (Matrix.diagonal d_o) Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s x y * _ = _
      rw [← hForm']; rfl
    obtain ⟨hM', hPop'⟩ := hContainedReadouts gᴴ hg' S_m (compSet H hH c) hCompAct f e pktM hpkt heCol hCol' Gmat' hGmat'
    have hP' : (Pᴴ)ᴴ * Pᴴ = 1 ∧ Pᴴ * (Pᴴ)ᴴ = 1 := by simpa using And.intro hP.2 hP.1
    have hQ' : (Vᴴ * Pᴴ)ᴴ * (Vᴴ * Pᴴ) = 1 ∧ (Vᴴ * Pᴴ) * (Vᴴ * Pᴴ)ᴴ = 1 :=
      multiplied_frame_unit Vᴴ Pᴴ (by simpa using And.intro hV.2 hV.1) hP'
    have hV' : (P * Qᴴ)ᴴ * (P * Qᴴ) = 1 ∧ (P * Qᴴ) * (P * Qᴴ)ᴴ = 1 :=
      multiplied_frame_unit P Qᴴ hP (by simpa using And.intro hQ.2 hQ.1)
    have hDV' (k : Qubit) : (P * Qᴴ) k k = 0 := by
      have h1 : P * Qᴴ = (Q * Pᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
      rw [h1, Matrix.conjTranspose_apply, hR_loc k, star_zero]
    have hR' : (∀ k, ((Vᴴ * Pᴴ) * (Pᴴ)ᴴ) k k = 0) ∧
        (∀ k, (Fiᴴ * ((Vᴴ * Pᴴ) * (Pᴴ)ᴴ) * Fi) k k = 0) := by
      have hEq : (Vᴴ * Pᴴ) * (Pᴴ)ᴴ = Vᴴ := by
        simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hP.1, Matrix.mul_one]
      rw [hEq]
      refine ⟨fun k => by simp [Matrix.conjTranspose_apply, hDV_loc], fun k => ?_⟩
      have h1 : Fiᴴ * Vᴴ * Fi = (Fiᴴ * V * Fi)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, Matrix.conjTranspose_apply, hDVFi_loc k, star_zero]
    obtain ⟨c1, hc1, hAl1⟩ := weighted_contained_diag_Fi_forces_align d_o hd_o Fi Pᴴ (Vᴴ * Pᴴ) (P * Qᴴ) s hs
      hFi hFiNe hP' hQ' hV' hDV' hR' (fun t i => chart.weight (pktM i) 0 t)
      (fun t i => active_chart_weight_unit b hbL S chart (pktM i) 0 t) α β hRank Gmat' (fun _ _ => rfl) hM' hPop'
    -- `hAl1 : Pᴴ * (P * Qᴴ) * P = c1 • ((Vᴴ * Pᴴ) * P)`, i.e., `Qᴴ * P = c1 • Vᴴ`!
    have hAl2 : Qᴴ * P = c1 • Vᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pᴴ P, hP.1, Matrix.one_mul, Matrix.mul_one] using hAl1
    refine ⟨star c1, by rw [star_star, mul_comm]; exact hc1, ?_⟩
    have hAl3 := congrArg (fun X : QMat => star c1 • (P * X * Pᴴ)) hAl2
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show star c1 * c1 = 1 by rw [mul_comm]; exact hc1,
      one_smul, Matrix.mul_assoc, hP.2, Matrix.mul_one] at hAl3
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hAl3.symm
  -- **STEP 3:** Dichotomy on `compSet c` (`crossing` vs `contained`)!
  rcases active_packet_component_cases chart.output (compSet H hH c)
      (fun x hx => hCov x (hCompAct x hx)) e0 color hOutColor he0 with
    ⟨p, q, hpq, hp0, hp1, hq1⟩ | ⟨packetC, eC, heC⟩
  · -- Case A (`compSet c` has a crossing output packet `p`): `U_G` is diagonal, contradicting `hAlign`!
    obtain ⟨hR_loc, ⟨hDV_loc, _⟩, c₀, hc₀, hAlign⟩ :=
      hStep2Align e0 f0 Fi0 d_o0 P0 Q0 V0 he0 hf0 hf0Edge hf0Diff hFi0Ne hFi0 hd_o0 hP0 hQ0 hV0 hRow0 hCol0 hForm0
    obtain ⟨⟨a, i⟩, hi⟩ := e0.surjective ⟨chart.output (p, 0), hp0⟩
    obtain ⟨⟨z, j⟩, hj⟩ := e0.surjective ⟨chart.output (q, 1), hq1⟩
    have hi' : (e0 (a, i)).val = chart.output (p, 0) := congrArg Subtype.val hi
    have hj' : (e0 (z, j)).val = chart.output (q, 1) := congrArg Subtype.val hj
    have ha : a = 0 := (he0 a i).symm.trans (by rw [hi', hOutColor])
    have hz : z = 1 := (he0 z j).symm.trans (by rw [hj', hOutColor])
    subst a; subst z
    have hUdiag := crossing_frame_diag_U_of_dense_Fi Fi0 (Matrix.diagonal d_o0) P0 Q0 V0 s hs
      hFi0Ne hP0 hQ0 hV0 hDV_loc hR_loc α β hRank i j (fun k => by
        dsimp only
        let k₀ := colorEmbedding f0 (0, k)
        have hOff (x u : Qubit) : g (x, k₀) (u, chart.output (p, 1)) = 0 :=
          hRow0 (x, 0, k) (u, chart.output (p, 1)) (fun he => hp1 ((mem_gateEmbedding e0 _).mp he))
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
            physicalFrame Fi0 (Matrix.diagonal d_o0) P0 Q0 V0 s (a', 0, k) (u', v', x') =
              g (a', k₀) (u', (e0 (v', x')).val) := by
          rw [← hForm0]; rfl
        simp only [nativePull, hEntry, hi', hj', star_sum, star_mul, star_star]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hTermEq (x : Qubit) :
            α * (star (g (x, k₀) (1, chart.output (q, 1))) * g (x, k₀) (0, chart.output (p, 0))) +
              star β * (star (g (x, k₀) (0, chart.output (q, 1))) * g (x, k₀) (1, chart.output (p, 0))) =
            α * (g (x, k₀) (0, chart.output (p, 0)) * star (g (x, k₀) (1, chart.output (q, 1)))) +
              star β * (g (x, k₀) (1, chart.output (p, 0)) * star (g (x, k₀) (0, chart.output (q, 1)))) := by ring
        rw [Finset.sum_congr rfl (fun x _ => hTermEq x)]
        exact hCross)
    have h01_zero : (P0 * V0ᴴ * P0ᴴ) 0 1 = 0 := hUdiag 0 1 (by decide)
    rw [hAlign, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h01_zero
    have hRunit := multiplied_frame_unit Q0 P0ᴴ hQ0
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP0.2 hP0.1)
    have h10_ne : (Q0 * P0ᴴ) 1 0 ≠ 0 :=
      left_ne_zero_of_mul_eq_one (anti_diagonal_pair (Q0 * P0ᴴ) hRunit.1 hR_loc 1)
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hc₀) (star_ne_zero.mpr h10_ne) h01_zero
  · -- Case B (`compSet c` is covered by two contained output packets): `hM` (`r = 0`) + `hAlign` → `False`!
    have heCCol (a i : Qubit) : color (colorEmbedding eC (a, i)) = a := by
      change color (eC (a, i)).val = a; rw [heC a i, hOutColor]
    obtain ⟨fC, FiC, d_oC, PC, QC, VC, hfC, hfCEdge, hfCDiff, hFiCNe, hFiC, hd_oC, hPC, hQC, hVC,
        hRowC, hColC, hFormC⟩ :=
      actual_phase_sectors_of_matching_pair ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
        S_m w hMatch hMoveCM eC color hProper heCCol s hs
    obtain ⟨hRC, hDVC, c₀, hc₀, hAlignC⟩ :=
      hStep2Align eC fC FiC d_oC PC QC VC heCCol hfC hfCEdge hfCDiff hFiCNe hFiC hd_oC hPC hQC hVC hRowC hColC hFormC
    let Gmat : CMatrix FrameIndex FrameIndex := fun x y =>
      physicalFrame FiC (Matrix.diagonal d_oC) PC QC VC s x y * chart.weight (packetC y.2.2) 0 y.2.1
    have hGmat (x y : FrameIndex) :
        Gmat x y = g (gateEmbedding fC x) (gateEmbedding eC y) * chart.weight (packetC y.2.2) 0 y.2.1 := by
      change physicalFrame FiC (Matrix.diagonal d_oC) PC QC VC s x y * _ = _
      rw [← hFormC]; rfl
    obtain ⟨hM_read, _⟩ := hContainedReadouts g hg (compSet H hH c) S_m hSmAct eC fC packetC heC hfC hColC Gmat hGmat
    exact weighted_contained_dense_Fi_aligned_false FiC (Matrix.diagonal d_oC) PC QC VC s hs
      hFiC hFiCNe hPC hQC hVC hDVC hRC c₀ hc₀ hAlignC
      (fun t i => chart.weight (packetC i) 0 t)
      (fun t i => active_chart_weight_unit b hbL S chart (packetC i) 0 t)
      α β hRank Gmat (fun _ _ => rfl) hM_read

end UnconditionalEquatorialSplit

/-! ## Section 3: Unconditional G16 Index-2 Law, `AliceOrbit` Characterization, Exact Edge `pauliZ` Law, and Subcase-I Obstructions -/

section MatchingOrbitAndEdgeLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern hSlice hr in
/-- **Unconditional G16 Index-2 Product Law (Zero `hLarge`, Zero `hNoThree`, Zero `hLargeImg`):**
For ANY two G16 Alice gates `g, a` (`localLiftA g, localLiftA a ∈ ctx.G`), the product `gᴴ * a`
is unconditionally Class D (`∀ v, Fga.cK v = 0 ∧ Fga.b v = 0`). -/
theorem r3_g16_mul_g16_classD
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (hga : localLiftA (gᴴ * a) ∈ ctx.G) :
    let Fga := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (gᴴ * a) hga).1
    ∀ v, Fga.cK v = 0 ∧ Fga.b v = 0 := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd (gᴴ * a) hga with hD | hGA
  · exact hD
  · exfalso
    have haL := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
    have haR := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
    obtain ⟨_, _, cKa, _, εa, _, Ta, _, hcKa, _, _, hεa, _, hTaCard, hTaAct, _, hKaSq, _, hMoveA,
        hPullZA, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
    obtain ⟨_, _, cKga, _, εga, _, _, _, hcKga, _, _, hεga, _, _, _, _, hKgaSq, _, _, hPullZGA, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd (gᴴ * a) hga hGA
    let Pd : CMatrix M M := Matrix.diagonal (fun i => if compOf H hH i = d then (1 : ℂ) else 0)
    let PTa : CMatrix M M := Matrix.diagonal (fun k => if k ∈ Ta then (1 : ℂ) else 0)
    let Ka : CMatrix M M := fun i j =>
      if compOf H hH i = d ∧ compOf H hH j = d then ((cKa / 2 : ℝ) : ℂ) * H i j else 0
    let Kga : CMatrix M M := fun i j =>
      if compOf H hH i = d ∧ compOf H hH j = d then ((cKga / 2 : ℝ) : ℂ) * H i j else 0
    -- Compare `Ka^2 = Pd = Kga^2` at any `i₀ ∈ compSet d` to get `cKga = ± cKa`!
    obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH d
    have hi₀d : compOf H hH i₀ = d := (Finset.mem_filter.mp hi₀).2
    let Hsq : ℂ := ∑ k : M, if compOf H hH k = d then H i₀ k * H k i₀ else 0
    have hEvalSq (K0 : CMatrix M M) (c0 : ℝ)
        (hKdef : ∀ i j, K0 i j = if compOf H hH i = d ∧ compOf H hH j = d then
          ((c0 / 2 : ℝ) : ℂ) * H i j else 0)
        (hSq : K0 * K0 = Pd) :
        (((c0 / 2 : ℝ) : ℂ) * ((c0 / 2 : ℝ) : ℂ)) * Hsq = 1 := by
      have h0 := congrFun (congrFun hSq i₀) i₀
      rw [Matrix.mul_apply] at h0
      simp only [Pd, Matrix.diagonal_apply_eq, hi₀d, if_true] at h0
      rw [← h0, show Hsq = ∑ k : M, if compOf H hH k = d then H i₀ k * H k i₀ else 0 from rfl,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [hKdef i₀ k, hKdef k i₀]
      by_cases hk : compOf H hH k = d <;> simp [hi₀d, hk]; ring
    have h1 := hEvalSq Ka cKa (fun _ _ => rfl) hKaSq
    have h2 := hEvalSq Kga cKga (fun _ _ => rfl) hKgaSq
    have hHsqNe : Hsq ≠ 0 := fun hz => by rw [hz, mul_zero] at h1; exact zero_ne_one h1
    have hEqC : (((cKga / 2 : ℝ) : ℂ) * ((cKga / 2 : ℝ) : ℂ)) =
        (((cKa / 2 : ℝ) : ℂ) * ((cKa / 2 : ℝ) : ℂ)) :=
      mul_right_cancel₀ hHsqNe (h2.trans h1.symm)
    have hEqR : cKga ^ 2 = cKa ^ 2 := by
      have hr0 := congrArg Complex.re hEqC
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr0
      nlinarith
    have hSign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ cKga = σ * cKa := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEqR with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    obtain ⟨σ, hσ, hKratio⟩ := hSign
    have hKgaEq : Kga = (σ : ℂ) • Ka := by
      ext i j
      by_cases h : compOf H hH i = d ∧ compOf H hH j = d
      · simp only [Kga, Ka, Matrix.smul_apply, smul_eq_mul, if_pos h, hKratio]
        push_cast; ring
      · simp [Kga, Ka, h]
    -- Push `hPullZA` forward by `a · aᴴ` to get `a * (1 ⊗ Ka) * aᴴ = εa • (pauliZ ⊗ PTa)`!
    have hεaSq : (εa : ℂ) * (εa : ℂ) = 1 := by rcases hεa with rfl | rfl <;> norm_num
    have hPushKa : a * ((1 : QMat) ⊗ₖ Ka) * aᴴ = (εa : ℂ) • (pauliZ ⊗ₖ PTa) := by
      have h3 := congrArg (fun X : Gate => (εa : ℂ) • (a * X * aᴴ)) hPullZA
      dsimp only at h3
      have hLHS : (εa : ℂ) • (a * (((1 : QMat) ⊗ₖ Pd) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ) =
          (εa : ℂ) • (pauliZ ⊗ₖ PTa) := by
        have hMove' : a * ((1 : QMat) ⊗ₖ Pd) * aᴴ = (1 : QMat) ⊗ₖ PTa := hMoveA
        have hAssoc : a * (((1 : QMat) ⊗ₖ Pd) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ =
            (a * ((1 : QMat) ⊗ₖ Pd) * aᴴ) * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (a * aᴴ)) := by
          simp only [Matrix.mul_assoc]
        rw [hAssoc, hMove', haR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hRHS : (εa : ℂ) • (a * ((εa : ℂ) • ((1 : QMat) ⊗ₖ Ka)) * aᴴ) = a * ((1 : QMat) ⊗ₖ Ka) * aᴴ := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hεaSq, one_smul]
      rw [hLHS, hRHS] at h3
      exact h3.symm
    -- Push `hPullZGA` forward by `a · aᴴ` to get `(1 ⊗ PTa) * (g * (pauliZ ⊗ 1) * gᴴ) = ± (pauliZ ⊗ PTa)`!
    have hPushG : ((1 : QMat) ⊗ₖ PTa) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
        ((εga * σ * εa : ℝ) : ℂ) • (pauliZ ⊗ₖ PTa) := by
      have h4 := congrArg (fun X : Gate => a * X * aᴴ) hPullZGA
      dsimp only at h4
      have hLHS : a * (((1 : QMat) ⊗ₖ Pd) * ((gᴴ * a)ᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * a))) * aᴴ =
          ((1 : QMat) ⊗ₖ PTa) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
        have hAdj : (gᴴ * a)ᴴ = aᴴ * g := by simp [Matrix.conjTranspose_mul]
        rw [hAdj]
        have hAssoc : a * (((1 : QMat) ⊗ₖ Pd) * (aᴴ * g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * a))) * aᴴ =
            (a * ((1 : QMat) ⊗ₖ Pd) * aᴴ) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (a * aᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [hAssoc, hMoveA, haR, Matrix.mul_one]
      have hRHS : a * ((εga : ℂ) • ((1 : QMat) ⊗ₖ Kga)) * aᴴ =
          ((εga * σ * εa : ℝ) : ℂ) • (pauliZ ⊗ₖ PTa) := by
        have hKronSmul : (1 : QMat) ⊗ₖ Kga = (σ : ℂ) • ((1 : QMat) ⊗ₖ Ka) := by
          ext ⟨r1, i1⟩ ⟨r2, i2⟩
          simp [hKgaEq, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hKronSmul, smul_smul, Matrix.mul_smul, Matrix.smul_mul, hPushKa, smul_smul]
        congr 1; push_cast; ring
      rw [hLHS, hRHS] at h4
      exact h4
    -- Pick an edge `(m, n)` inside `Ta` (`m ≠ n`, `H m n ≠ 0`) and contradict `Finv.cK e3Vec ≠ 0`!
    have hTaNonempty : Ta.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm⟩ := hTaNonempty
    obtain ⟨n, _, hmn⟩ := hTaAct m hm
    have hne : m ≠ n := fun h => hmn (by rw [h]; exact hDiag n)
    have hEntryZero (r : Qubit) : (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) (r, m) (r, n) = 0 := by
      have h5 := congrFun (congrFun hPushG (r, m)) (r, n)
      have hL : (((1 : QMat) ⊗ₖ PTa) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) (r, m) (r, n) =
          (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) (r, m) (r, n) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single m]
          · simp [PTa, Matrix.kroneckerMap_apply, hm]
          · intro k _ hkm; simp [PTa, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hkm)]
          · simp
        · intro q _ hqr; apply Finset.sum_eq_zero; intro k _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)]
        · simp
      rw [hL] at h5
      simpa [PTa, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hne] using h5
    have hg' : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    have hG' := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
    let FinvPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg'
    let Finv := FinvPkg.1
    have hcKe3 : Finv.cK e3Vec ≠ 0 :=
      (r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr d hd gᴴ hg' hG').2.2.1
    have hA0 : Finv.A e3Vec m n = 0 := by
      rw [FinvPkg.2.1 e3Vec, Matrix.conjTranspose_conjTranspose, pauliVec_e3]
      exact hEntryZero 0
    have hE0 : Finv.E e3Vec m n = 0 := by
      rw [FinvPkg.2.2.2 e3Vec, Matrix.conjTranspose_conjTranspose, pauliVec_e3]
      exact hEntryZero 1
    have hKmn := congrFun (congrFun (Finv.hK e3Vec) m) n
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      hA0, hE0, Matrix.diagonal_apply_ne _ hne, zero_add, sub_zero, mul_zero] at hKmn
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcKe3) hmn hKmn.symm

include hDiag hNe hKern hSlice hr in
/-- **Unconditional Exact `AliceOrbit` Characterization (Zero `hLarge`, Zero `hNoThree`, Zero `hLargeImg`):**
For ANY fixed G16 Alice gate `g`, a mediator support `S` belongs to `AliceOrbit ctx H hH` if and only if
either `S = compSet d` for some large component `d`, or `S` is the image `g(compSet d)` of some large
component `d` under the SINGLE fixed gate `g`! -/
theorem r3_g16_alice_orbit_eq_large_or_g_image
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Finset M) :
    AliceOrbit ctx H hH S ↔
      (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ S = compSet H hH d) ∨
      (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧
        g * Qproj (compSet H hH d) * gᴴ = Qproj S) := by
  have hgL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  constructor
  · rintro ⟨d, hd, a, ha, hMove⟩
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd a ha with hDa | hGa
    · have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
        (fun v => (hDa v).1) (fun v => (hDa v).2)).1
      obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
        d hd g a hg ha hG _ hU
      exact Or.inl ⟨e, he, coordinate_support_injective (hMove.symm.trans hE)⟩
    · have hga : localLiftA (gᴴ * a) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ hg' _ ha
      have hDga := r3_g16_mul_g16_classD ctx H hH hDiag hNe hKern hSlice hr d hd g a hg ha hG hGa hga
      have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd (gᴴ * a) hga
        (fun v => (hDga v).1) (fun v => (hDga v).2)).1
      obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
        d hd g (gᴴ * a) hg hga hG _ hU
      refine Or.inr ⟨e, he, ?_⟩
      have hConj := congrArg (fun X : Gate => g * X * gᴴ) hE
      dsimp only at hConj
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hConj
      have hLHS : g * (gᴴ * a * Qproj (compSet H hH d) * (aᴴ * g)) * gᴴ =
          a * Qproj (compSet H hH d) * aᴴ := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul, Matrix.mul_one]
      rw [hLHS, hMove] at hConj
      exact hConj.symm
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, hMove⟩)
    · have h1mem : localLiftA (1 : Gate) ∈ ctx.G := by
        have hm := ctx.hG_mul _ hg _ hg'
        rw [HeadlineShadowGQFTExclusion.localLiftA_mul, hgR] at hm
        exact hm
      exact ⟨d, hd, 1, h1mem, by simp⟩
    · exact ⟨d, hd, g, hg, hMove⟩

include hDiag hNe hKern hSlice in
/-- **Unconditional Exact Matching-Edge `pauliZ` Law (Zero `hLarge`, Zero `hNoThree`, Zero `hLargeImg`):**
Via parallelogram-law saturation of `F.hSq00 e3Vec`, `F.hSq11 e3Vec`, and `F.hK e3Vec`, on EVERY
saturated edge `(x, y)` (`x ≠ y`) with `‖((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y‖ = 1`:
- `F.A e3Vec x y = F.E e3Vec x y = ((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y`,
- `∀ k ≠ y, F.A e3Vec x k = 0 ∧ F.E e3Vec x k = 0` (zero diagonal and zero leakage outside `{x, y}`),
- `∀ k, F.B e3Vec x k = 0 ∧ F.B e3Vec k x = 0`. -/
theorem r3_g16_matching_edge_Z_exact
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (x y : M) (hxy : x ≠ y)
    (hSatNorm :
      let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
      ‖(((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    F.A e3Vec x y = ((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y ∧
    F.E e3Vec x y = ((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y ∧
    (∀ k, k ≠ y → F.A e3Vec x k = 0 ∧ F.E e3Vec x k = 0) ∧
    (∀ k, F.B e3Vec x k = 0 ∧ F.B e3Vec k x = 0) := by
  let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
  dsimp only at hSatNorm ⊢
  have hDot3 : vec3Dot e3Vec e3Vec = 1 := by simp [vec3Dot, e3Vec]
  have hSq00_xx := congrArg Complex.re (congrFun (congrFun (F.hSq00 e3Vec) x) x)
  have hSq11_xx := congrArg Complex.re (congrFun (congrFun (F.hSq11 e3Vec) x) x)
  have hReSumA : (∑ k : M, Complex.normSq (F.A e3Vec x k)) +
      (∑ k : M, Complex.normSq (F.B e3Vec x k)) = 1 := by
    have hL : (∑ k : M, Complex.normSq (F.A e3Vec x k)) +
        (∑ k : M, Complex.normSq (F.B e3Vec x k)) =
        ((F.A e3Vec * F.A e3Vec + F.B e3Vec * (F.B e3Vec)ᴴ) x x).re := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · have hAh : F.A e3Vec k x = star (F.A e3Vec x k) :=
          (congrFun (congrFun (F.A_herm e3Vec).eq k) x).symm
        rw [hAh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      · rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hL, hSq00_xx]
    simp [hDot3]
  have hReSumE : (∑ k : M, Complex.normSq (F.B e3Vec k x)) +
      (∑ k : M, Complex.normSq (F.E e3Vec x k)) = 1 := by
    have hL : (∑ k : M, Complex.normSq (F.B e3Vec k x)) +
        (∑ k : M, Complex.normSq (F.E e3Vec x k)) =
        (((F.B e3Vec)ᴴ * F.B e3Vec + F.E e3Vec * F.E e3Vec) x x).re := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      · have hEh : F.E e3Vec k x = star (F.E e3Vec x k) :=
          (congrFun (congrFun (F.E_herm e3Vec).eq k) x).symm
        rw [hEh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hL, hSq11_xx]
    simp [hDot3]
  have hNormSqA_le : Complex.normSq (F.A e3Vec x y) ≤ 1 := by
    have h1 : Complex.normSq (F.A e3Vec x y) ≤ ∑ k : M, Complex.normSq (F.A e3Vec x k) :=
      Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ y)
    have h2 : 0 ≤ ∑ k : M, Complex.normSq (F.B e3Vec x k) :=
      Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
    linarith
  have hNormSqE_le : Complex.normSq (F.E e3Vec x y) ≤ 1 := by
    have h1 : Complex.normSq (F.E e3Vec x y) ≤ ∑ k : M, Complex.normSq (F.E e3Vec x k) :=
      Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ y)
    have h2 : 0 ≤ ∑ k : M, Complex.normSq (F.B e3Vec k x) :=
      Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
    linarith
  have hKxy : F.E e3Vec x y + F.A e3Vec x y = (F.cK e3Vec : ℂ) * H x y := by
    have hk := congrFun (congrFun (F.hK e3Vec) x) y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hxy, zero_add] at hk
    push_cast at hk
    linear_combination hk
  have hSumNormSq : Complex.normSq (F.E e3Vec x y + F.A e3Vec x y) = 4 := by
    rw [hKxy, ← Complex.sq_norm]
    have h2 : (F.cK e3Vec : ℂ) * H x y = 2 * (((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y) := by
      push_cast; ring
    rw [h2, norm_mul, hSatNorm]; norm_num
  have hParallelogram (z w : ℂ) :
      Complex.normSq (z - w) + Complex.normSq (z + w) = 2 * Complex.normSq z + 2 * Complex.normSq w := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  have hDiff0 : Complex.normSq (F.E e3Vec x y - F.A e3Vec x y) = 0 := by
    have hp := hParallelogram (F.E e3Vec x y) (F.A e3Vec x y)
    have hnn := Complex.normSq_nonneg (F.E e3Vec x y - F.A e3Vec x y)
    linarith
  have hAE_eq : F.A e3Vec x y = F.E e3Vec x y :=
    (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hDiff0)).symm
  have hValA : F.A e3Vec x y = ((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y := by
    have h1 : 2 * F.A e3Vec x y = (F.cK e3Vec : ℂ) * H x y := by
      rw [← hKxy, hAE_eq]; ring
    have h2 : (F.cK e3Vec : ℂ) * H x y = 2 * (((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y) := by
      push_cast; ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h1.trans h2)
  have hValE : F.E e3Vec x y = ((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y := hAE_eq.symm.trans hValA
  have hNormSqA1 : Complex.normSq (F.A e3Vec x y) = 1 := by
    rw [hValA, ← Complex.sq_norm, hSatNorm]; norm_num
  have hNormSqE1 : Complex.normSq (F.E e3Vec x y) = 1 := by
    rw [hValE, ← Complex.sq_norm, hSatNorm]; norm_num
  have hRestZero (f : M → ℂ) (g0 : M → ℂ)
      (hSum : (∑ k : M, Complex.normSq (f k)) + (∑ k : M, Complex.normSq (g0 k)) = 1)
      (hy1 : Complex.normSq (f y) = 1) :
      (∀ k, k ≠ y → f k = 0) ∧ (∀ k, g0 k = 0) := by
    have hErase : ∑ k ∈ Finset.univ.erase y, Complex.normSq (f k) +
        ∑ k : M, Complex.normSq (g0 k) = 0 := by
      have hs := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (f k)) (Finset.mem_univ y)
      linarith
    have hS1 : ∑ k ∈ Finset.univ.erase y, Complex.normSq (f k) = 0 := by
      have ha : 0 ≤ ∑ k ∈ Finset.univ.erase y, Complex.normSq (f k) :=
        Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
      have hb : 0 ≤ ∑ k : M, Complex.normSq (g0 k) :=
        Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
      linarith
    have hS2 : ∑ k : M, Complex.normSq (g0 k) = 0 := by linarith
    refine ⟨fun k hky => ?_, fun k => ?_⟩
    · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (f j))).mp hS1 k
        (Finset.mem_erase.mpr ⟨hky, Finset.mem_univ k⟩)
      exact Complex.normSq_eq_zero.mp hk0
    · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (g0 j))).mp hS2 k
        (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp hk0
  have hZeroA := hRestZero (fun k => F.A e3Vec x k) (fun k => F.B e3Vec x k) hReSumA hNormSqA1
  have hZeroE := hRestZero (fun k => F.E e3Vec x k) (fun k => F.B e3Vec k x)
    (by linarith) hNormSqE1
  exact ⟨hValA, hValE, fun k hky => ⟨hZeroA.1 k hky, hZeroE.1 k hky⟩,
    fun k => ⟨hZeroA.2 k, hZeroE.2 k⟩⟩

include hSlice in
/-- **Exact `sliceSubspaceA_r3` Hyperplane Orthogonality Lemma:**
If a Site-A matrix `M : QMat` is trace-orthogonal to `sliceSubspaceA_r3 ctx.ω.matrix`,
then `M = M 0 0 • pauliZ`, and hence `M * Mᴴ = (M 0 0 * star (M 0 0)) • 1` has equal
`(0, 0)` and `(1, 1)` entries. -/
theorem r3_sliceSubspaceA_orth_eq_smul_pauliZ
    (M0 : QMat) (hOrth : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix → (M0 * Y).trace = 0) :
    M0 = M0 0 0 • pauliZ ∧ (M0 * M0ᴴ) 0 0 = (M0 * M0ᴴ) 1 1 := by
  have hI : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix := (hSlice 1).mpr (by simp)
  have hE01 : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
    (hSlice _).mpr (by simp [Matrix.single])
  have hE10 : Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
    (hSlice _).mpr (by simp [Matrix.single])
  have hTrI := hOrth 1 hI
  have hTr01 := hOrth _ hE01
  have hTr10 := hOrth _ hE10
  have h10 : M0 1 0 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single] using hTr01
  have h01 : M0 0 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single] using hTr10
  have h11 : M0 1 1 = -(M0 0 0) := by
    simp only [Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTrI
    linear_combination hTrI
  have hEq : M0 = M0 0 0 • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.of_apply, h01, h10, h11]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply]

include hSlice in
/-- **Exact Subcase-I `sliceSubspaceA_r3` Obstruction:**
For ANY matching-image frame `G = physicalFrame Fi (Matrix.diagonal d_o) P Q V s`
(`P, Q, V, Fi` unitary, `d_o` unit phases, `(Q * Pᴴ) k k = 0`), let `PiE1` be the
projector onto edge `E₁` (`k = 0` in `S_m`). Then NO operator `N` whose Site-A blocks
`fun a b => N (a, u) (b, v)` are all orthogonal to `sliceSubspaceA_r3 ctx.ω.matrix` can
satisfy `N * Nᴴ = Gᴴ * PiE1 * G`. -/
theorem r3_g16_subcaseI_slice_obstruction
    (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) (hd_o : ∀ k, d_o k * star (d_o k) = 1)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1)
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0)
    (N : CMatrix FrameIndex FrameIndex)
    (hNOrth : ∀ u v : Qubit × Qubit, ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix →
      ((Matrix.of fun a b : Qubit => N (a, u) (b, v)) * Y).trace = 0) :
    let G := physicalFrame Fi (Matrix.diagonal d_o) P Q V s
    let PiE1 : CMatrix FrameIndex FrameIndex :=
      Matrix.diagonal (fun x : FrameIndex => if x.2.2 = 0 then (1 : ℂ) else 0)
    N * Nᴴ ≠ Gᴴ * PiE1 * G := by
  intro G PiE1 hEq
  -- Step 1: Every `(0, u), (0, v)` and `(1, u), (1, v)` block entry of `N * Nᴴ` are EQUAL!
  have hN_blk (u v : Qubit × Qubit) : (N * Nᴴ) (0, u) (0, v) = (N * Nᴴ) (1, u) (1, v) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hR : ∑ x : Qubit, ∑ a : Qubit, ∑ b : Qubit, N (1, u) (x, a, b) * Nᴴ (x, a, b) (1, v) =
        ∑ a : Qubit, ∑ b : Qubit, ∑ x : Qubit, N (1, u) (x, a, b) * Nᴴ (x, a, b) (1, v) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
    rw [hR]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    have hu := (r3_sliceSubspaceA_orth_eq_smul_pauliZ ctx hSlice
      (Matrix.of fun r c => N (r, u) (c, a, b)) (hNOrth u (a, b))).1
    have hv := (r3_sliceSubspaceA_orth_eq_smul_pauliZ ctx hSlice
      (Matrix.of fun r c => N (r, v) (c, a, b)) (hNOrth v (a, b))).1
    have hu01 : N (0, u) (1, a, b) = 0 := by
      have h := congrFun (congrFun hu 0) 1; simpa [pauliZ, Matrix.of_apply] using h
    have hu10 : N (1, u) (0, a, b) = 0 := by
      have h := congrFun (congrFun hu 1) 0; simpa [pauliZ, Matrix.of_apply] using h
    have hu11 : N (1, u) (1, a, b) = -(N (0, u) (0, a, b)) := by
      have h := congrFun (congrFun hu 1) 1; simpa [pauliZ, Matrix.of_apply] using h
    have hv01 : N (0, v) (1, a, b) = 0 := by
      have h := congrFun (congrFun hv 0) 1; simpa [pauliZ, Matrix.of_apply] using h
    have hv10 : N (1, v) (0, a, b) = 0 := by
      have h := congrFun (congrFun hv 1) 0; simpa [pauliZ, Matrix.of_apply] using h
    have hv11 : N (1, v) (1, a, b) = -(N (0, v) (0, a, b)) := by
      have h := congrFun (congrFun hv 1) 1; simpa [pauliZ, Matrix.of_apply] using h
    simp [Fin.sum_univ_two, Matrix.conjTranspose_apply, hu01, hu10, hu11, hv01, hv10, hv11]
  -- Step 2: Conjugate `N * Nᴴ = Gᴴ * PiE1 * G` by `I₁ = 1 ⊗ phaseBasis Fi s`!
  let Ei := phaseBasis Fi s
  let Eo := phaseBasis (Matrix.diagonal d_o) s
  let I₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Ei
  let O₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Eo
  have hFo : (Matrix.diagonal d_o)ᴴ * Matrix.diagonal d_o = 1 ∧
      Matrix.diagonal d_o * (Matrix.diagonal d_o)ᴴ = 1 := unit_diagonal d_o hd_o
  obtain ⟨hiL, hiR, _⟩ := phaseBasis_spec Fi hFi.1 hFi.2 s hs
  obtain ⟨hoL, hoR, _⟩ := phaseBasis_spec (Matrix.diagonal d_o) hFo.1 hFo.2 s hs
  have hiL' : Eiᴴ * Ei = 1 := hiL
  have hiR' : Ei * Eiᴴ = 1 := hiR
  have hoL' : Eoᴴ * Eo = 1 := hoL
  have hI₁ : I₁ᴴ * I₁ = 1 ∧ I₁ * I₁ᴴ = 1 := by
    simp [I₁, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hiL', hiR']
  -- `O₁ᴴ * PiE1 * O₁ = PiE1` because `Matrix.diagonal d_o` is diagonal!
  have hEoComm : O₁ᴴ * PiE1 * O₁ = PiE1 := by
    have hPiComm : PiE1 * O₁ = O₁ * PiE1 := by
      ext ⟨a, r, i⟩ ⟨b, t, j⟩
      simp only [PiE1, O₁, Eo, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
        phaseBasis_entry]
      by_cases hij : i = j
      · subst j; by_cases hi : i = 0 <;> simp [hi]
      · rcases qubit_cases r with rfl | rfl <;>
          simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hO₁ : O₁ᴴ * O₁ = 1 := by
      simp [O₁, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hoL']
    calc
      O₁ᴴ * PiE1 * O₁ = O₁ᴴ * (PiE1 * O₁) := Matrix.mul_assoc _ _ _
      _ = O₁ᴴ * (O₁ * PiE1) := by rw [hPiComm]
      _ = (O₁ᴴ * O₁) * PiE1 := (Matrix.mul_assoc _ _ _).symm
      _ = PiE1 := by rw [hO₁, Matrix.one_mul]
  -- Compute `I₁ᴴ * (Gᴴ * PiE1 * G) * I₁ = (sectorGate P Q V)ᴴ * PiE1 * (sectorGate P Q V)`!
  have hConjG : I₁ᴴ * (Gᴴ * PiE1 * G) * I₁ = (sectorGate P Q V)ᴴ * PiE1 * sectorGate P Q V := by
    have hGdef : G = O₁ * sectorGate P Q V * I₁ᴴ := rfl
    rw [hGdef]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc I₁ᴴ I₁, hI₁.1, Matrix.one_mul, Matrix.mul_one]
    have hMid : O₁ᴴ * (PiE1 * (O₁ * sectorGate P Q V)) = (O₁ᴴ * PiE1 * O₁) * sectorGate P Q V := by
      simp only [Matrix.mul_assoc]
    rw [hMid, hEoComm]
  -- On the other hand, `I₁ᴴ * (N * Nᴴ) * I₁` STILL has equal `(0, (0, k))` and `(1, (0, k))` blocks!
  have hConjN (k l : Qubit) :
      (I₁ᴴ * (N * Nᴴ) * I₁) (0, 0, k) (0, 0, l) = (I₁ᴴ * (N * Nᴴ) * I₁) (1, 0, k) (1, 0, l) := by
    have hEval (d : Qubit) :
        (I₁ᴴ * (N * Nᴴ) * I₁) (d, 0, k) (d, 0, l) =
          ∑ x : Qubit × Qubit, ∑ y : Qubit × Qubit,
            Eiᴴ (0, k) x * (N * Nᴴ) (d, x) (d, y) * Ei y (0, l) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single d]
      · have hInner (y : Qubit × Qubit) :
            (I₁ᴴ * (N * Nᴴ)) (d, 0, k) (d, y) * I₁ (d, y) (d, 0, l) =
            ∑ x : Qubit × Qubit, Eiᴴ (0, k) x * (N * Nᴴ) (d, x) (d, y) * Ei y (0, l) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
          · simp only [I₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Finset.sum_mul]
          · intro c _ hcd
            apply Finset.sum_eq_zero; intro x _
            simp [I₁, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hcd]
          · simp
        rw [Finset.sum_congr rfl (fun y _ => hInner y), Finset.sum_comm]
      · intro c _ hcd
        apply Finset.sum_eq_zero; intro y _
        simp [I₁, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hcd]
      · simp
    rw [hEval 0, hEval 1]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [hN_blk x y]
  -- Evaluate `((sectorGate P Q V)ᴴ * PiE1 * sectorGate P Q V)` at `(0, 0, k), (0, 0, l)` vs `(1, 0, k), (1, 0, l)`:
  -- They equal `(Pᴴ * |0⟩⟨0| * P) k l` and `(Qᴴ * |0⟩⟨0| * Q) k l`!
  have hSecEval (k l : Qubit) :
      ((sectorGate P Q V)ᴴ * PiE1 * sectorGate P Q V) (0, 0, k) (0, 0, l) = star (P 0 k) * P 0 l ∧
      ((sectorGate P Q V)ᴴ * PiE1 * sectorGate P Q V) (1, 0, k) (1, 0, l) = star (Q 0 k) * Q 0 l := by
    constructor <;>
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, PiE1, sectorGate,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Prod.mk.injEq, Fin.isValue,
        zero_ne_one, one_ne_zero, and_false, and_true, if_true, if_false,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, star_zero]
  have hPQeq : Pᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * P =
      Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q := by
    ext k l
    have h1 := hConjN k l
    rw [hEq, hConjG, (hSecEval k l).1, (hSecEval k l).2] at h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_two] using h1
  -- Multiply on left by `P` and on right by `Pᴴ`: `|0⟩⟨0| = (Q * Pᴴ)ᴴ * |0⟩⟨0| * (Q * Pᴴ) = |1⟩⟨1|` — contradiction!
  let R := Q * Pᴴ
  have hConjP := congrArg (fun X : QMat => P * X * Pᴴ) hPQeq
  dsimp only at hConjP
  have h00 : (P * (Pᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * P) * Pᴴ) 0 0 = 1 := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hP.2, Matrix.one_mul, Matrix.mul_one, Matrix.single]
    simp
  have hR00 : (P * (Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q) * Pᴴ) 0 0 = 0 := by
    have hEqR : P * (Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q) * Pᴴ =
        Rᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * R := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hEqR]
    have hR00' : R 0 0 = 0 := hR0 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_two, hR00']
  have hContra := congrFun (congrFun hConjP 0) 0
  rw [h00, hR00] at hContra
  exact one_ne_zero hContra

/-- **Universal Matching-Edge `Tr_A` Kernel Non-Membership Theorem:**
For EVERY matching-image frame `G = physicalFrame Fi (Matrix.diagonal d_o) P Q V s`
(`Fi` dense unitary, `d_o` unit phases, `P, Q, V` unitary, `(Q * Pᴴ) k k = 0`),
the partial trace over Site A of `Gᴴ * (1_A ⊗ colorPhase(Matrix.diagonal d_o)|_{E₁}) * G`
NEVER lies in `span(Diag, colorPhase Fi)` (i.e. it is NEVER orthogonal to the
mediator shadow kernel on `compSet c`)! -/
theorem r3_g16_matching_edge_traceA_not_in_perp_kernel
    (Fi : QMat) (d_o : Qubit → ℂ) (P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hFi : Fiᴴ * Fi = 1 ∧ Fi * Fiᴴ = 1) (hFiNe : ∀ a b, Fi a b ≠ 0)
    (hd_o : ∀ k, d_o k * star (d_o k) = 1)
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0) :
    let G := physicalFrame Fi (Matrix.diagonal d_o) P Q V s
    let HE1 : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
      fun u v => if u.2 = 0 ∧ v.2 = 0 then colorPhase (Matrix.diagonal d_o) u v else 0
    let K : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
      fun x y => ∑ a : Qubit, (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) (a, x) (a, y)
    ¬ ∃ (μ : Qubit × Qubit → ℂ) (lam : ℂ), K = Matrix.diagonal μ + lam • colorPhase Fi := by
  intro G HE1 K ⟨μ, lam, hKeq⟩
  let Ei := phaseBasis Fi s
  let Eo := phaseBasis (Matrix.diagonal d_o) s
  let I₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Ei
  let O₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Eo
  have hFo : (Matrix.diagonal d_o)ᴴ * Matrix.diagonal d_o = 1 ∧
      Matrix.diagonal d_o * (Matrix.diagonal d_o)ᴴ = 1 := unit_diagonal d_o hd_o
  obtain ⟨hiL, hiR, _⟩ := phaseBasis_spec Fi hFi.1 hFi.2 s hs
  obtain ⟨hoL, _, hoZ⟩ := phaseBasis_spec (Matrix.diagonal d_o) hFo.1 hFo.2 s hs
  have hiL' : Eiᴴ * Ei = 1 := hiL
  have hiR' : Ei * Eiᴴ = 1 := hiR
  have hoL' : Eoᴴ * Eo = 1 := hoL
  have hoZ' : colorPhase (Matrix.diagonal d_o) * Eo = Eo * (pauliZ ⊗ₖ (1 : QMat)) := hoZ
  have hI₁ : I₁ᴴ * I₁ = 1 ∧ I₁ * I₁ᴴ = 1 := by
    simp [I₁, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hiL', hiR']
  -- `Eoᴴ * HE1 * Eo = pauliZ ⊗ |0⟩⟨0|`!
  let Z0 : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
    pauliZ ⊗ₖ Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)
  have hEoHE1 : Eoᴴ * HE1 * Eo = Z0 := by
    let P0 : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
      (1 : QMat) ⊗ₖ Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)
    have hPi : HE1 = colorPhase (Matrix.diagonal d_o) * P0 := by
      ext ⟨r1, i1⟩ ⟨r2, i2⟩
      simp only [HE1, P0, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, colorPhase_entry, Matrix.diagonal_apply]
      fin_cases r1 <;> fin_cases r2 <;> fin_cases i1 <;> fin_cases i2 <;> simp
    have hCommE : P0 * Eo = Eo * P0 := by
      ext ⟨r1, i1⟩ ⟨r2, i2⟩
      simp only [Eo, P0, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, phaseBasis_entry, Matrix.diagonal_apply]
      fin_cases r1 <;> fin_cases r2 <;> fin_cases i1 <;> fin_cases i2 <;> simp
    have hMid : Eoᴴ * (colorPhase (Matrix.diagonal d_o) * Eo) = pauliZ ⊗ₖ (1 : QMat) := by
      rw [hoZ', ← Matrix.mul_assoc, hoL', Matrix.one_mul]
    calc
      Eoᴴ * HE1 * Eo = Eoᴴ * (colorPhase (Matrix.diagonal d_o) * (P0 * Eo)) := by
        rw [hPi]; simp only [Matrix.mul_assoc]
      _ = Eoᴴ * (colorPhase (Matrix.diagonal d_o) * (Eo * P0)) := by rw [hCommE]
      _ = (Eoᴴ * (colorPhase (Matrix.diagonal d_o) * Eo)) * P0 := by simp only [Matrix.mul_assoc]
      _ = (pauliZ ⊗ₖ (1 : QMat)) * P0 := by rw [hMid]
      _ = Z0 := by
        simp only [P0, Z0, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  -- Compute `B0 = Pᴴ * pauliZ * P` and `B1 = Vᴴ * B0 * V`!
  let B0 : QMat := Pᴴ * pauliZ * P
  let B1 : QMat := Vᴴ * B0 * V
  have hRunit : (Q * Pᴴ)ᴴ * (Q * Pᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q, hQ.1, Matrix.one_mul, hP.2]
  have hQ00 : Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q =
      Pᴴ * Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * P := by
    let R := Q * Pᴴ
    have hQeq : Q = R * P := by simp [R, Matrix.mul_assoc, hP.1]
    have hMid : Rᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * R =
        Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
      have h01u : R 0 1 * star (R 0 1) = 1 := anti_diagonal_pair R hRunit hR0 0
      have hR00 : R 0 0 = 0 := hR0 0
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_two, hR00]
      simpa [mul_comm] using h01u
    calc
      Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q
          = (R * P)ᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * (R * P) := by rw [hQeq]
      _ = Pᴴ * (Rᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * R) * P := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * P := by rw [hMid]
  have hB0eq : Pᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * P -
      Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q = B0 := by
    rw [hQ00, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, pauliZ, Matrix.of_apply]
  -- Compute `Eiᴴ * K * Ei`: its `(0, 0)` block is `B0`, its `(1, 1)` block is `B1`, and off-diag blocks are `0`!
  have hKdiag : Eiᴴ * K * Ei = fun x y : Qubit × Qubit =>
      if x.1 = 0 ∧ y.1 = 0 then B0 x.2 y.2
      else if x.1 = 1 ∧ y.1 = 1 then B1 x.2 y.2 else 0 := by
    have hPull : I₁ᴴ * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) * I₁ =
        (sectorGate P Q V)ᴴ * ((1 : QMat) ⊗ₖ Z0) * sectorGate P Q V := by
      have hGdef : G = O₁ * sectorGate P Q V * I₁ᴴ := rfl
      rw [hGdef]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc I₁ᴴ I₁, hI₁.1, Matrix.one_mul, Matrix.mul_one]
      have hMid : O₁ᴴ * (((1 : QMat) ⊗ₖ HE1) * (O₁ * sectorGate P Q V)) =
          (O₁ᴴ * ((1 : QMat) ⊗ₖ HE1) * O₁) * sectorGate P Q V := by simp only [Matrix.mul_assoc]
      rw [hMid]
      have hOZ : O₁ᴴ * ((1 : QMat) ⊗ₖ HE1) * O₁ = (1 : QMat) ⊗ₖ Z0 := by
        simp only [O₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEoHE1]
      rw [hOZ]
    have hTrComm (x y : Qubit × Qubit) :
        (Eiᴴ * K * Ei) x y = ∑ a : Qubit, (I₁ᴴ * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) * I₁) (a, x) (a, y) := by
      have hTerm (a : Qubit) :
          (I₁ᴴ * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) * I₁) (a, x) (a, y) =
            ∑ u : Qubit × Qubit, ∑ v : Qubit × Qubit,
              Eiᴴ x u * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) (a, u) (a, v) * Ei v y := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · have hInner (v : Qubit × Qubit) :
              (I₁ᴴ * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G)) (a, x) (a, v) * I₁ (a, v) (a, y) =
              ∑ u : Qubit × Qubit, Eiᴴ x u * (Gᴴ * ((1 : QMat) ⊗ₖ HE1) * G) (a, u) (a, v) * Ei v y := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp only [I₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Finset.sum_mul]
            · intro c _ hca
              apply Finset.sum_eq_zero; intro u _
              simp [I₁, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hca]
            · simp
          rw [Finset.sum_congr rfl (fun v _ => hInner v), Finset.sum_comm]
        · intro c _ hca
          apply Finset.sum_eq_zero; intro v _
          simp [I₁, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hca]
        · simp
      simp_rw [hTerm]
      rw [Finset.sum_comm]; simp only [Matrix.mul_apply, K, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    ext ⟨t1, k1⟩ ⟨t2, k2⟩
    rw [hTrComm, hPull]
    fin_cases t1 <;> fin_cases t2
    · have h0 := congrFun (congrFun hB0eq k1) k2
      rw [← h0]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Z0, sectorGate,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single, pauliZ, Matrix.of_apply]
      ring
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Z0, sectorGate,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single, pauliZ, Matrix.of_apply]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Z0, sectorGate,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single, pauliZ, Matrix.of_apply]
    · have h1 : B1 = Vᴴ * (Pᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * P -
          Qᴴ * Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Q) * V := by rw [hB0eq]
      have h2 := congrFun (congrFun h1 k1) k2
      rw [h2]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Z0, sectorGate,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single, pauliZ, Matrix.of_apply]
      ring
  -- Now recover `K = Ei * (Eiᴴ * K * Ei) * Eiᴴ` and compare with `Matrix.diagonal μ + lam • colorPhase Fi`!
  have hKrec : K = Ei * (Eiᴴ * K * Ei) * Eiᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Ei Eiᴴ, hiR', Matrix.one_mul, Matrix.mul_one]
  have hs2 : ((s : ℂ) * star (s : ℂ)) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs]; norm_num
  have hs2' : ((s : ℂ) * (s : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hs]; norm_num
  have hBlk0 (k1 k2 : Qubit) : K (0, k1) (0, k2) = (1 / 2 : ℂ) * (B0 + B1) k1 k2 := by
    rw [hKrec, hKdiag]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Ei, Matrix.conjTranspose_apply,
      phaseBasis_entry, Matrix.add_apply]
    rcases qubit_cases k1 with rfl | rfl <;> rcases qubit_cases k2 with rfl | rfl <;>
      simp <;> linear_combination (B0 _ _ + B1 _ _) * hs2'
  have hBlk1 (k1 k2 : Qubit) : K (1, k1) (1, k2) = (1 / 2 : ℂ) * (Fiᴴ * (B0 + B1) * Fi) k1 k2 := by
    rw [hKrec, hKdiag]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Ei, Matrix.conjTranspose_apply,
      phaseBasis_entry, Matrix.add_apply]
    simp only [star_mul, star_star, star_neg, one_mul, neg_mul, mul_neg,
      Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_true, if_true, if_false,
      mul_zero, add_zero, zero_add]
    linear_combination (star (Fi 0 k1) * (B0 0 0 + B1 0 0) * Fi 0 k2 +
      star (Fi 0 k1) * (B0 0 1 + B1 0 1) * Fi 1 k2 +
      star (Fi 1 k1) * (B0 1 0 + B1 1 0) * Fi 0 k2 +
      star (Fi 1 k1) * (B0 1 1 + B1 1 1) * Fi 1 k2) * hs2
  -- From `hKeq`, BOTH `B0 + B1` and `Fiᴴ * (B0 + B1) * Fi` have ZERO off-diagonal entries!
  have hOff0 : (B0 + B1) 0 1 = 0 ∧ (B0 + B1) 1 0 = 0 := by
    have h01 := congrFun (congrFun hKeq (0, 0)) (0, 1)
    have h10 := congrFun (congrFun hKeq (0, 1)) (0, 0)
    rw [hBlk0] at h01 h10
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ (by decide : ((0 : Qubit), (0 : Qubit)) ≠ (0, 1)),
      Matrix.diagonal_apply_ne _ (by decide : ((0 : Qubit), (1 : Qubit)) ≠ (0, 0)),
      colorPhase_entry, if_true, mul_zero, zero_add] at h01 h10
    exact ⟨(mul_eq_zero.mp h01).resolve_left (by norm_num), (mul_eq_zero.mp h10).resolve_left (by norm_num)⟩
  have hOff1 : (Fiᴴ * (B0 + B1) * Fi) 0 1 = 0 := by
    have h01 := congrFun (congrFun hKeq (1, 0)) (1, 1)
    rw [hBlk1] at h01
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ (by decide : ((1 : Qubit), (0 : Qubit)) ≠ (1, 1)),
      colorPhase_entry, if_true, mul_zero, zero_add] at h01
    exact (mul_eq_zero.mp h01).resolve_left (by norm_num)
  -- Since `B0 + B1` is diagonal with `Tr(B0 + B1) = 0`, `(B0 + B1) 1 1 = -(B0 + B1) 0 0`!
  have hTr0 : (B0 + B1).trace = 0 := by
    have hTb0 : B0.trace = 0 := by
      rw [show B0 = Pᴴ * pauliZ * P from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.2, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliZ, Matrix.of_apply, Fin.sum_univ_two]
    have hTb1 : B1.trace = 0 := by
      rw [show B1 = Vᴴ * B0 * V from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.2, Matrix.one_mul, hTb0]
    rw [Matrix.trace_add, hTb0, hTb1, add_zero]
  have hDiagNeg : (B0 + B1) 1 1 = -(B0 + B1) 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTr0
    linear_combination hTr0
  -- Evaluate `(Fiᴴ * (B0 + B1) * Fi) 0 1 = 0` using `Fiᴴ * Fi = 1` & `Fi` dense!
  have hFiOrth : star (Fi 0 0) * Fi 0 1 + star (Fi 1 0) * Fi 1 1 = 0 := by
    have h := congrFun (congrFun hFi.1 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hBsum00 : (B0 + B1) 0 0 = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hOff0.1, hOff0.2,
      hDiagNeg, mul_zero, add_zero, zero_add] at hOff1
    have h2 : (2 : ℂ) * (B0 + B1) 0 0 * (star (Fi 0 0) * Fi 0 1) = 0 := by
      linear_combination hOff1 + (B0 + B1) 0 0 * hFiOrth
    have hne : star (Fi 0 0) * Fi 0 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hFiNe 0 0)) (hFiNe 0 1)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)).resolve_left (by norm_num)
  have hBsum0 : B0 + B1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hBsum00, hDiagNeg, hOff0.1, hOff0.2]
  -- Hence `B1 = -B0`, so `K`'s `(0, 1)` block is `B0 * Fi`, which must equal `lam • Fi`!
  have hB1neg : B1 = -B0 := eq_neg_of_add_eq_zero_right hBsum0
  have hBlk01 (k1 k2 : Qubit) : K (0, k1) (1, k2) = (B0 * Fi) k1 k2 := by
    rw [hKrec, hKdiag]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Ei, Matrix.conjTranspose_apply,
      phaseBasis_entry, hB1neg, Matrix.neg_apply]
    rcases qubit_cases k1 with rfl | rfl <;> rcases qubit_cases k2 with rfl | rfl <;>
      simp <;> linear_combination (2 * (B0 _ 0 * Fi 0 _ + B0 _ 1 * Fi 1 _)) * hs2'
  have hB0Fi : B0 * Fi = lam • Fi := by
    ext k1 k2
    have h := congrFun (congrFun hKeq (0, k1)) (1, k2)
    rw [hBlk01] at h
    have hne01 : ((0 : Qubit), k1) ≠ (1, k2) := fun hh => zero_ne_one (congrArg Prod.fst hh)
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne01, colorPhase_entry] using h
  have hB0scalar : B0 = lam • (1 : QMat) := by
    have h := congrArg (· * Fiᴴ) hB0Fi
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hFi.2, Matrix.mul_one] at h
    simpa [Matrix.mul_one] using h
  -- Contradiction: `Tr(B0) = 0` forces `lam = 0`, so `B0 = 0`, contradicting `B0 * B0 = 1`!
  have hLam0 : lam = 0 := by
    have hTb0 : B0.trace = 0 := by
      rw [show B0 = Pᴴ * pauliZ * P from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.2, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, pauliZ, Matrix.of_apply, Fin.sum_univ_two]
    rw [hB0scalar, Matrix.trace_smul, Matrix.trace_one] at hTb0
    simpa [smul_eq_mul] using hTb0
  have hB0zero : B0 = 0 := by rw [hB0scalar, hLam0, zero_smul]
  have hB0sq : B0 * B0 = 1 := by
    have hZ2 : pauliZ * pauliZ = (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ, Matrix.of_apply, Fin.sum_univ_two]
    simp only [B0, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hP.2, Matrix.one_mul,
      ← Matrix.mul_assoc pauliZ pauliZ, hZ2, hP.1]
  rw [hB0zero, Matrix.zero_mul] at hB0sq
  exact zero_ne_one (congrFun (congrFun hB0sq 0) 0)

end MatchingOrbitAndEdgeLaws

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingResidual
