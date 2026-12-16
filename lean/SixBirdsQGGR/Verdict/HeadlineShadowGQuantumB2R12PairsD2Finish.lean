import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-- The spectator's two independent Type-II coefficients give separate
trace tests on the biased matter marginal and the correlation direction. -/
theorem caseC_case2cA_depth1_trace_tests
    (a b ux uz vx vz : ℝ) (hv : vx ≠ 0 ∨ vz ≠ 0)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hAnn : partialTraceRight
      (localLiftA g * (omegaTypeII a b ux uz vx vz ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    partialTraceM2 (g * (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ pauliY) *
      gᴴ) = 0 ∧
    partialTraceM2 (g * (((ux : ℂ) • pauliX + (uz : ℂ) • pauliZ) ⊗ₖ pauliY) * gᴴ) = 0 := by
  let U : CMatrix Qubit Qubit := 1 + (a : ℂ) • pauliZ
  let V : CMatrix Qubit Qubit := 1 + (b : ℂ) • pauliZ
  let X : CMatrix Qubit Qubit := (ux : ℂ) • pauliX + (uz : ℂ) • pauliZ
  let Y : CMatrix Qubit Qubit := (vx : ℂ) • pauliX + (vz : ℂ) • pauliZ
  have hState : omegaTypeII a b ux uz vx vz = (1 / 4 : ℂ) • (U ⊗ₖ V + X ⊗ₖ Y) := by
    simp only [omegaTypeII, U, V, X, Y, Matrix.add_kronecker, Matrix.kronecker_add,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_add,
      Complex.ofReal_mul, smul_smul, mul_comm (b : ℂ) (a : ℂ)]
    congr 1
    abel
  let P := partialTraceM2 (g * (U ⊗ₖ pauliY) * gᴴ)
  let Q := partialTraceM2 (g * (X ⊗ₖ pauliY) * gᴴ)
  have hExpand : partialTraceRight
      (localLiftA g * (omegaTypeII a b ux uz vx vz ⊗ₖ pauliY) * (localLiftA g)ᴴ) =
      (1 / 4 : ℂ) • (P ⊗ₖ V + Q ⊗ₖ Y) := by
    simp only [hState, Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, partialTraceRight_smul_qubit,
      partialTraceRight_add_qubit, ← embedAM_kronecker, localLiftA_conj_embedAM,
      partialTraceRight_embedAM, P, Q]
  rw [hExpand] at hAnn
  have hSum := (smul_eq_zero.mp hAnn).resolve_left (by norm_num)
  have hCoeff (i j : Qubit) : P i j = 0 ∧ Q i j = 0 := by
    have e00 := congrFun (congrFun hSum (i, 0)) (j, 0)
    have e11 := congrFun (congrFun hSum (i, 1)) (j, 1)
    have e01 := congrFun (congrFun hSum (i, 0)) (j, 1)
    simp [V, Y, Matrix.kroneckerMap_apply, pauliX, pauliZ] at e00 e11 e01
    have hp : P i j = 0 := by linear_combination (e00 + e11) / 2
    have hqz : Q i j * (vz : ℂ) = 0 := by linear_combination e00 - (1 + (b : ℂ)) * hp
    refine ⟨hp, ?_⟩
    rcases hv with hx | hz
    · exact e01.resolve_right hx
    · exact (mul_eq_zero.mp hqz).resolve_right (Complex.ofReal_ne_zero.mpr hz)
  exact ⟨by ext i j; exact (hCoeff i j).1, by ext i j; exact (hCoeff i j).2⟩

private theorem scaled_typeII_probe (a ux uz : ℝ)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hP : partialTraceM2 (g * (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ pauliY) *
      gᴴ) = 0)
    (hQ : partialTraceM2 (g * (((ux : ℂ) • pauliX + (uz : ℂ) • pauliZ) ⊗ₖ pauliY) * gᴴ) = 0)
    (t : ℝ) :
    partialTraceM2 (g * ((((2 : ℂ)⁻¹) •
      ((1 : CMatrix Qubit Qubit) + pauliVec ![t * ux, 0, a + t * uz])) ⊗ₖ
      pauliVec ![0, 1, 0]) * gᴴ) = 0 := by
  have hProbe : (1 : CMatrix Qubit Qubit) + pauliVec ![t * ux, 0, a + t * uz] =
      ((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) +
        (t : ℂ) • ((ux : ℂ) • pauliX + (uz : ℂ) • pauliZ) := by
    simp only [pauliVec, fin3_vec_0, fin3_vec_1, fin3_vec_2, Complex.ofReal_zero,
      Complex.ofReal_add, Complex.ofReal_mul, zero_smul, add_zero, smul_add, smul_smul, add_smul]
    abel
  have hY : pauliVec ![0, 1, 0] = pauliY := by simp [pauliVec]
  rw [hProbe, hY]
  let P : CMatrix Qubit Qubit := 1 + (a : ℂ) • pauliZ
  let Q : CMatrix Qubit Qubit := (ux : ℂ) • pauliX + (uz : ℂ) • pauliZ
  change partialTraceM2 (g * ((((2 : ℂ)⁻¹) • (P + (t : ℂ) • Q)) ⊗ₖ pauliY) * gᴴ) = 0
  change partialTraceM2 (g * (P ⊗ₖ pauliY) * gᴴ) = 0 at hP
  change partialTraceM2 (g * (Q ⊗ₖ pauliY) * gᴴ) = 0 at hQ
  simp only [Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, partialTraceM2_smul, partialTraceM2_add, hP, hQ, smul_zero, add_zero]

/-- On the Type-II arm the two independent matter directions constrain the
same Cartan frame. The third Cartan coordinate is zero and the matter
(X,Z) plane lies in the first two input Cartan directions. -/
theorem caseC_case2cA_matter_plane
    (a b ux uz vx vz : ℝ) (ha : 0 < a) (hux : 0 < ux) (hv : vx ≠ 0 ∨ vz ≠ 0)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hgC : ¬ IsCaseAB g)
    (hAnn : partialTraceRight
      (localLiftA g * (omegaTypeII a b ux uz vx vz ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    ∃ (θ cx cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < cy ∧ cy ≤ cx ∧ cx ≤ Real.pi / 4 ∧
      g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy 0 * (VA ⊗ₖ VM)) ∧
      (blochRot VA).mulVec ![1, 0, 0] 2 = 0 ∧ (blochRot VA).mulVec ![0, 0, 1] 2 = 0 := by
  obtain ⟨hP, hQ⟩ := caseC_case2cA_depth1_trace_tests a b ux uz vx vz hv g hAnn
  obtain ⟨θ, cx, cy, cz, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hzy, hy, hyx, hx, _, _, _, _, rfl⟩ :=
    caseC_of_not_isCaseAB g hgU hgC
  have hNorm : normSq3 ![0, 1, 0] = 1 := by simp [normSq3, dot3]
  have hProbe (t : ℝ) := scaled_typeII_probe a ux uz _ hP hQ t
  have hFrame (t : ℝ) :=
    caseC_depth1_cz_zero θ cx cy cz UA UM VA VM hUA hUM hVA hVM hzy hy hyx hx
      ![t * ux, 0, a + t * uz] ![0, 1, 0] hNorm (hProbe t)
  have hZScaled := (hFrame 0).2.1
  have hXZScaled := (hFrame 1).2.1
  have hZ : (blochRot VA).mulVec ![0, 0, 1] 2 = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hZScaled ⊢
    exact hZScaled.resolve_right ha.ne'
  have hX : (blochRot VA).mulVec ![1, 0, 0] 2 = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hXZScaled hZ ⊢
    exact (mul_eq_zero.mp (by simpa [hZ] using hXZScaled :
      blochRot VA 2 0 * ux = 0)).resolve_right hux.ne'
  rw [(hFrame 0).1]
  exact ⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, rfl, hX, hZ⟩

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy
  TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VA TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.gate TwoAngleKak.adj TwoAngleKak.adj_gate
  TwoAngleKak.diagonal_frames_for TwoAngleKak.diagonal_bias_data
  TwoAngleKak.output_axis_orth_shadow TwoAngleKak.biased_max_angle
  TwoAngleKak.weightedTraceAxis TwoAngleKak.weighted_axis_orth TwoAngleKak.weighted_axis_trace
  TwoAngleKak.sin_y_pos traceKernelLaw cartanGate
  axisY axisZ axisZ_norm swap_genByLocal_annihilation swapPathMatrix_omegaDiag
  parallel_shadow_of_two_axis_tests dot_axisZ_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private def inputAxis (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.VM F)ᴴ).mulVec axisZ

private def outputAxis (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UM F)).mulVec axisZ

private def correlationAxis (F : TwoAngleKak) : Fin 3 → ℝ :=
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  (blochRot (TwoAngleKak.UM F)).mulVec ![z 0 * Real.sin (2 * (TwoAngleKak.cy F)), z 1 * Real.sin (2 * (TwoAngleKak.cx F)), 0]

private theorem adj_inputAxis (F : TwoAngleKak) : inputAxis (TwoAngleKak.adj F) = outputAxis F := by
  simp only [inputAxis, outputAxis, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose]

private theorem adj_outputAxis (F : TwoAngleKak) : outputAxis (TwoAngleKak.adj F) = inputAxis F := rfl

private theorem outputAxis_norm (F : TwoAngleKak) : normSq3 (outputAxis F) = 1 :=
  (blochRot_dot (TwoAngleKak.UM F) (TwoAngleKak.uM F) _ _).trans axisZ_norm

private theorem inputAxis_norm (F : TwoAngleKak) : normSq3 (inputAxis F) = 1 :=
  outputAxis_norm (TwoAngleKak.adj F)

private theorem diagonal_word_trace_tests
    (a b c : ℝ) (hc : c ≠ a * b)
    (G H : TwoAngleKak)
    (hG : partialTraceRight
      (localLiftA (TwoAngleKak.gate G) * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate G))ᴴ) = 0)
    (hHG : partialTraceRight ((localLiftB (TwoAngleKak.gate H) * localLiftA (TwoAngleKak.gate G)) *
      (omegaDiag a b c ⊗ₖ pauliY) * (localLiftB (TwoAngleKak.gate H) * localLiftA (TwoAngleKak.gate G))ᴴ) = 0) :
    partialTraceM2 ((TwoAngleKak.gate H) * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ
      pauliVec (outputAxis G)) * (TwoAngleKak.gate H)ᴴ) = 0 ∧
    partialTraceM2 ((TwoAngleKak.gate H) * (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ
      pauliVec (correlationAxis G)) * (TwoAngleKak.gate H)ᴴ) = 0 ∧
    Real.sin (2 * (TwoAngleKak.cy G)) ^ 2 ≤ normSq3 (correlationAxis G) ∧
    dot3 (correlationAxis G) (outputAxis G) = 0 := by
  exact (caseC_diagonal_depth2_trace_tests a b c (TwoAngleKak.θ G) (TwoAngleKak.cx G) (TwoAngleKak.cy G) 0 hc
    (TwoAngleKak.UA G) (TwoAngleKak.UM G) (TwoAngleKak.VA G) (TwoAngleKak.VM G) (TwoAngleKak.uA G) (TwoAngleKak.uM G) (TwoAngleKak.vA G) (TwoAngleKak.vM G) (by simpa using (TwoAngleKak.cy_pos G).le) (TwoAngleKak.cy_pos G) (TwoAngleKak.cy_le G)
    (TwoAngleKak.cx_le G) (TwoAngleKak.gate H) hG hHG).2

private theorem weightedTraceAxis_of_iswap (F : TwoAngleKak) (a : ℝ)
    (hx : (TwoAngleKak.cx F) = Real.pi / 4) (hy : (TwoAngleKak.cy F) = Real.pi / 4) :
    (TwoAngleKak.weightedTraceAxis F) a = inputAxis F := by
  have hAngle : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  simp [TwoAngleKak.weightedTraceAxis, inputAxis, axisZ, hx, hy, hAngle]

private theorem biased_weighted_axis_along_input
    (F : TwoAngleKak) (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (hF : partialTraceRight (localLiftA (TwoAngleKak.gate F) *
      (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate F))ᴴ) = 0)
    (u : Fin 3 → ℝ) (hu : normSq3 u = 1) (huY : dot3 u axisY = 0)
    (huZ : dot3 u (inputAxis F) = 0)
    (hAnn : partialTraceM2 (TwoAngleKak.gate F *
      (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ pauliVec u) *
      (TwoAngleKak.gate F)ᴴ) = 0) :
    TwoAngleKak.cx F = Real.pi / 4 ∧
    (blochRot (TwoAngleKak.VA F)).mulVec axisZ 1 * Real.cos (2 * TwoAngleKak.cy F) = 0 ∧
    (∀ t : ℝ, TwoAngleKak.weightedTraceAxis F t =
      Real.sin (2 * TwoAngleKak.cy F) • inputAxis F) := by
  obtain ⟨hz, hm, hDual⟩ := TwoAngleKak.diagonal_bias_data F a b c hc hF
  have hx := TwoAngleKak.biased_max_angle F a ha hz hm hDual u hu huY huZ hAnn
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let R := blochRot (TwoAngleKak.VM F)
  let m := R.mulVec axisY
  let w := R.mulVec u
  let q := z 1 * Real.cos (2 * TwoAngleKak.cy F)
  have hAngle : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hw₂ : w 2 = 0 := (dot_axisZ_eq F u).symm.trans huZ
  have hm₂ : m 2 = 0 := hm
  have hEqM : q * m 0 = 0 := by
    simpa [hx, hAngle, q, z, m, R] using hDual.symm
  have hLaw := TwoAngleKak.weighted_axis_trace F a hz u hAnn
  change traceKernelLaw (TwoAngleKak.cx F) (TwoAngleKak.cy F) (a • z) w at hLaw
  simp only [traceKernelLaw, hx, hAngle, Real.sin_pi_div_two, Real.cos_pi_div_two,
    hw₂, Pi.smul_apply, smul_eq_mul] at hLaw
  have hEqW : q * w 0 = 0 := (mul_eq_zero.mp (show a * (q * w 0) = 0 by
    dsimp only [q]; linear_combination -hLaw)).resolve_left ha
  have hq : q = 0 := by
    by_contra hne
    have hm₀ := (mul_eq_zero.mp hEqM).resolve_left hne
    have hw₀ := (mul_eq_zero.mp hEqW).resolve_left hne
    have hwm : dot3 w m = 0 := (blochRot_dot (TwoAngleKak.VM F) (TwoAngleKak.vM F)
      u axisY).trans huY
    have hn : normSq3 m = 1 := (blochRot_dot (TwoAngleKak.VM F) (TwoAngleKak.vM F)
      axisY axisY).trans (by simp [dot3, axisY, fin3_vec_2])
    have hn' : normSq3 w = 1 := (blochRot_dot (TwoAngleKak.VM F) (TwoAngleKak.vM F)
      u u).trans hu
    simp only [normSq3, dot3, hm₀, hw₀, hm₂, hw₂, mul_zero, zero_add,
      add_zero] at hwm hn hn'
    exact mul_ne_zero (by intro h; simp [h] at hn') (by intro h; simp [h] at hn) hwm
  refine ⟨hx, hq, ?_⟩
  intro t
  have hVec : ![-t * z 1 * Real.sin (2 * TwoAngleKak.cx F) *
      Real.cos (2 * TwoAngleKak.cy F),
      t * z 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F),
      Real.sin (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F)] =
    Real.sin (2 * TwoAngleKak.cy F) • axisZ := by
    have hzQ : z 1 * Real.cos (2 * TwoAngleKak.cy F) = 0 := hq
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [hx, hAngle, Real.sin_pi_div_two, fin3_vec_0, axisZ, Pi.smul_apply,
        smul_eq_mul, mul_zero, mul_one]
      linear_combination -t * hzQ
    · simp [hx, hAngle, axisZ]
    · simp [hx, hAngle, axisZ, fin3_vec_2]
  simpa only [TwoAngleKak.weightedTraceAxis, inputAxis, Matrix.mulVec_smul] using
    congrArg ((blochRot (TwoAngleKak.VM F)ᴴ).mulVec) hVec

private theorem weighted_axis_orth_of_trace
    (F : TwoAngleKak) (x y : ℝ) (hx : x ≠ 0)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (v : Fin 3 → ℝ)
    (h : partialTraceM2 (TwoAngleKak.gate F *
      (((x : ℂ) • (1 : CMatrix Qubit Qubit) + (y : ℂ) • pauliZ) ⊗ₖ pauliVec v) *
      (TwoAngleKak.gate F)ᴴ) = 0) :
    dot3 (TwoAngleKak.weightedTraceAxis F (y / x)) v = 0 := by
  have he : (x : ℂ) • ((1 : CMatrix Qubit Qubit) + ((y / x : ℝ) : ℂ) • pauliZ) =
      (x : ℂ) • (1 : CMatrix Qubit Qubit) + (y : ℂ) • pauliZ := by
    rw [smul_add, smul_smul]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx]
  rw [← he] at h
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at h
  exact TwoAngleKak.weighted_axis_orth F (y / x) hz v
    ((smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hx))

private theorem weighted_correlation_axis_orth
    (F : TwoAngleKak) (x y : ℝ) (hx : x ≠ 0)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hAxis : ∀ t : ℝ, TwoAngleKak.weightedTraceAxis F t =
      Real.sin (2 * TwoAngleKak.cy F) • inputAxis F)
    (v : Fin 3 → ℝ)
    (h : partialTraceM2 (TwoAngleKak.gate F *
      (((x : ℂ) • (1 : CMatrix Qubit Qubit) + (y : ℂ) • pauliZ) ⊗ₖ pauliVec v) *
      (TwoAngleKak.gate F)ᴴ) = 0) :
    dot3 (inputAxis F) v = 0 := by
  have ht := weighted_axis_orth_of_trace F x y hx hz v h
  rw [hAxis] at ht
  simp only [dot3, Pi.smul_apply, smul_eq_mul] at ht ⊢
  exact (mul_eq_zero.mp (show Real.sin (2 * TwoAngleKak.cy F) *
    ((inputAxis F 0) * v 0 + (inputAxis F 1) * v 1 + (inputAxis F 2) * v 2) = 0 by
      linear_combination ht)).resolve_left (TwoAngleKak.sin_y_pos F).ne'

/-- An opposite iSWAP fixes a perpendicular mediator axis. On a biased
arm the first Cartan angle must then be maximal, including when the
opposite arm is also biased. -/
theorem caseC_case2b_first_angle_of_opposite_iswap
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhI : IsIswapU h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (θ cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < cy ∧ cy ≤ Real.pi / 4 ∧
      g = Complex.exp (Complex.I * (θ : ℂ)) •
        ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) cy 0 * (VA ⊗ₖ VM)) := by
  obtain ⟨G, rfl⟩ := TwoAngleKak.diagonal_frames_for g hgU hgC a b c hc
    (hAnn _ (genByLocal_siteA hg))
  obtain ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hEq⟩ := hhI
  let H : TwoAngleKak := TwoAngleKak.mk θ (Real.pi / 4) (Real.pi / 4) UA UM VA VM
    hUA hUM hVA hVM (by positivity) le_rfl le_rfl
  change h = (TwoAngleKak.gate H) at hEq
  subst h
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hg' : (TwoAngleKak.gate (TwoAngleKak.adj G)) ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hGAa _ hg
  have hh' : (TwoAngleKak.gate (TwoAngleKak.adj H)) ∈ GB := by rw [TwoAngleKak.adj_gate]; exact hGBa _ hh
  have hTest := diagonal_word_trace_tests a b c hc (TwoAngleKak.adj G) (TwoAngleKak.adj H)
    (hAnn _ (genByLocal_siteA hg')) (hAnn _ (GenByLocal.mul_siteB hh' (genByLocal_siteA hg')))
  have hHZ := (TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj H) b a c hc'
    (hSwap _ (genByLocal_siteA hh'))).1
  have hOrth := TwoAngleKak.weighted_axis_orth (TwoAngleKak.adj H) b hHZ _ hTest.1
  rw [weightedTraceAxis_of_iswap _ _ rfl rfl, adj_inputAxis, adj_outputAxis] at hOrth
  have hY := TwoAngleKak.output_axis_orth_shadow H b a c hc'
    (hSwap _ (genByLocal_siteA hh'))
  have hTest' := diagonal_word_trace_tests b a c hc' H G
    (hSwap _ (genByLocal_siteA hh)) (hSwap _ (GenByLocal.mul_siteB hg (genByLocal_siteA hh)))
  obtain ⟨hz, hm, hDual⟩ := TwoAngleKak.diagonal_bias_data G a b c hc
    (hAnn _ (genByLocal_siteA hg))
  have hMax := (biased_weighted_axis_along_input G a b c ha hc
    (hAnn _ (genByLocal_siteA hg)) (outputAxis H) (outputAxis_norm H)
    (by simpa only [outputAxis, dot3, mul_comm] using hY) hOrth hTest'.1).1
  refine ⟨(TwoAngleKak.θ G), (TwoAngleKak.cy G), (TwoAngleKak.UA G), (TwoAngleKak.UM G), (TwoAngleKak.VA G), (TwoAngleKak.VM G), (TwoAngleKak.uA G), (TwoAngleKak.uM G), (TwoAngleKak.vA G), (TwoAngleKak.vM G),
    (TwoAngleKak.cy_pos G), (TwoAngleKak.cy_le G).trans (TwoAngleKak.cx_le G), ?_⟩
  change _ = Complex.exp (Complex.I * ((TwoAngleKak.θ G) : ℂ)) •
    (((TwoAngleKak.UA G) ⊗ₖ (TwoAngleKak.UM G)) * kakCore (Real.pi / 4) (TwoAngleKak.cy G) 0 * ((TwoAngleKak.VA G) ⊗ₖ (TwoAngleKak.VM G)))
  simp only [TwoAngleKak.gate, cartanGate, hMax]

private def projectMatterB (D : CMatrix Qubit Qubit) :
    CMatrix Path Path →ₗ[ℂ] CMatrix Qubit Qubit where
  toFun R i j := ∑ k : Qubit, ∑ l : Qubit, D l k * R (i, k) (j, l)
  map_add' R S := by
    ext i j
    simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t R := by
    ext i j
    simp [Fin.sum_univ_two, Matrix.smul_apply]
    ring

private theorem projectMatterB_kronecker (D A B : CMatrix Qubit Qubit) :
    projectMatterB D (A ⊗ₖ B) = Matrix.trace (D * B) • A := by
  ext i j
  simp [projectMatterB, Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
  ring

private def localTrace (g : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (A M : CMatrix Qubit Qubit) :
    CMatrix Qubit Qubit :=
  partialTraceM2 (g * (A ⊗ₖ M) * gᴴ)

private theorem sandwich_projection
    (a b c : ℝ) (μ ν ξ κ η : ℂ) (hν : ν ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (D Q N U M₀ M₁ M₂ M₃ : CMatrix Qubit Qubit)
    (hD : Matrix.trace (D * D) ≠ 0) (hDZ : Matrix.trace (D * pauliZ) = 0)
    (hDI : Matrix.trace D = 0)
    (hgI : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * gᴴ =
      μ • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) + ν • (Q ⊗ₖ N))
    (hgZ : g * (pauliZ ⊗ₖ pauliY) * gᴴ = ξ • (pauliZ ⊗ₖ pauliY))
    (hhI : h * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * hᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ M₀ + κ • (D ⊗ₖ U))
    (hhZ : h * (pauliZ ⊗ₖ pauliY) * hᴴ = pauliZ ⊗ₖ M₁)
    (hhIN : h * ((1 : CMatrix Qubit Qubit) ⊗ₖ N) * hᴴ = pauliZ ⊗ₖ M₂)
    (hhZN : h * (pauliZ ⊗ₖ N) * hᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ M₃ + η • (D ⊗ₖ pauliY))
    (hgIU : localTrace g 1 U = 0) (hgZU : localTrace g pauliZ U = 0)
    (hAnn : let W := localLiftA g * (localLiftB h * localLiftA g)
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    localTrace g Q pauliY = 0 := by
  let W := localLiftA g * (localLiftB h * localLiftA g)
  let run (X : CMatrix (Whole Qubit) (Whole Qubit)) :=
    projectMatterB D (partialTraceRight (W * X * Wᴴ))
  have hRun (A B : CMatrix Qubit Qubit) :
      run ((A ⊗ₖ B) ⊗ₖ pauliY) =
      projectMatterB D (partialTraceRight (localLiftA g *
        (localLiftB h * embedAM B (g * (A ⊗ₖ pauliY) * gᴴ) * (localLiftB h)ᴴ) *
        (localLiftA g)ᴴ)) := by
    rw [← localLiftA_conj_embedAM, embedAM_kronecker]
    simp only [W, run, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hStep (A B M : CMatrix Qubit Qubit) :
      localLiftB h * embedAM B (A ⊗ₖ M) * (localLiftB h)ᴴ =
        embedBM A (h * (B ⊗ₖ M) * hᴴ) := by
    rw [embedAM_kronecker, ← embedBM_kronecker, localLiftB_conj_embedBM]
  have hReduce (A B M : CMatrix Qubit Qubit) :
      projectMatterB D (partialTraceRight (localLiftA g * embedBM A (B ⊗ₖ M) *
        (localLiftA g)ᴴ)) = Matrix.trace (D * B) • localTrace g A M := by
    rw [embedBM_kronecker, partialTraceRight_localLiftA_kron, projectMatterB_kronecker]
    rfl
  have hLin := congrArg (projectMatterB D) hAnn
  change run (omegaDiag a b c ⊗ₖ pauliY) = _ at hLin
  simp only [run, omegaDiag, Matrix.add_kronecker, Matrix.smul_kronecker,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_add_qubit, partialTraceRight_smul_qubit, map_add, map_smul, map_zero] at hLin
  change (4 : ℂ)⁻¹ • (run ((1 ⊗ₖ 1) ⊗ₖ pauliY) +
    (a : ℂ) • run ((pauliZ ⊗ₖ 1) ⊗ₖ pauliY) +
    (b : ℂ) • run ((1 ⊗ₖ pauliZ) ⊗ₖ pauliY) +
    (c : ℂ) • run ((pauliZ ⊗ₖ pauliZ) ⊗ₖ pauliY)) = 0 at hLin
  have hSum := (smul_eq_zero.mp hLin).resolve_left (by norm_num)
  simp only [hRun, hgI, hgZ, embedAM_add, embedAM_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hStep, hhI, hhZ, hhIN, hhZN, embedBM_add, embedBM_smul,
    partialTraceRight_add_qubit, partialTraceRight_smul_qubit, map_add, map_smul, hReduce,
    hDZ, Matrix.mul_one, hDI, hgIU, hgZU, smul_zero, zero_smul, add_zero, zero_add, smul_smul] at hSum
  refine (smul_eq_zero.mp hSum).resolve_left ?_
  simpa only [mul_assoc] using
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) (mul_ne_zero hν (mul_ne_zero hη hD))

private theorem flip_dot_zero {u v : Fin 3 → ℝ} (h : dot3 u v = 0) :
    dot3 v u = 0 := by
  simpa only [dot3, mul_comm] using h

private theorem output_axis_orth_of_opposite_iswap
    (a b c : ℝ) (hc : c ≠ a * b) (G H : TwoAngleKak)
    (hx : TwoAngleKak.cx H = Real.pi / 4) (hy : TwoAngleKak.cy H = Real.pi / 4)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 (inputAxis H) (outputAxis G) = 0 := by
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hz := (TwoAngleKak.diagonal_bias_data H b a c hc' (hSwap _ (genByLocal_siteA hh))).1
  have hTrace := (diagonal_word_trace_tests a b c hc G H (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))).1
  simpa only [weightedTraceAxis_of_iswap H b hx hy] using
    TwoAngleKak.weighted_axis_orth H b hz _ hTrace

private theorem correlation_axis_in_shadow
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (G H : TwoAngleKak)
    (hWeight : ∀ t, TwoAngleKak.weightedTraceAxis H t =
      Real.sin (2 * TwoAngleKak.cy H) • inputAxis H)
    (hPerp : dot3 (inputAxis H) (outputAxis G) = 0)
    (hGY : dot3 axisY (outputAxis G) = 0) (hHY : dot3 axisY (inputAxis H) = 0)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hz := (TwoAngleKak.diagonal_bias_data H b a c hc' (hSwap _ (genByLocal_siteA hh))).1
  have hTrace := (diagonal_word_trace_tests a b c hc G H (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))).2
  apply parallel_shadow_of_two_axis_tests _ _ _ (outputAxis_norm G)
    (by rw [inputAxis_norm]; exact one_ne_zero) hGY hHY hPerp hTrace.2.2
  exact weighted_correlation_axis_orth H a c ha hz hWeight _ hTrace.1

open private unit_eq_sign_e0 unit_eq_sign_e1 kIswap_conj_pauliVec_xy pauliZ_unitary_closure3
  kak_core_mulVec_eq_zero_of_ann partialTraceM2_sub_local
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private axisX axisX_norm TwoAngleKak.conj
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem rotated_adjoint_axis (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (u v : Fin 3 → ℝ)
    (s : ℝ) (hs : IsSign s) (he : (blochRot Uᴴ).mulVec u = s • v) :
    (blochRot U).mulVec v = s • u := by
  have ht := congrArg ((blochRot U).mulVec) he
  rw [blochRot_conjTranspose, Matrix.mulVec_mulVec,
    (blochRot_orthogonal U hU).2, Matrix.one_mulVec, Matrix.mulVec_smul] at ht
  have ht' := congrArg (fun q : Fin 3 → ℝ => s • q) ht
  simpa only [smul_smul, hs.sq, one_smul] using ht'.symm

private theorem input_axis_for_nonmaximal_second_angle
    (F : TwoAngleKak)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hq : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 1 *
      Real.cos (2 * TwoAngleKak.cy F) = 0)
    (hy : TwoAngleKak.cy F < Real.pi / 4)
    (hCorr : correlationAxis F = correlationAxis F 1 • axisY) :
    ∃ e s : ℝ, IsSign e ∧ IsSign s ∧
      (blochRot (TwoAngleKak.VA F)).mulVec axisZ = e • axisX ∧
      (blochRot (TwoAngleKak.UM F)).mulVec axisX = s • axisY := by
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let u := (blochRot (TwoAngleKak.UM F)).mulVec axisX
  have hCos : 0 < Real.cos (2 * TwoAngleKak.cy F) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [TwoAngleKak.cy_pos F, Real.pi_pos], by linarith⟩
  have hz1 : z 1 = 0 := (mul_eq_zero.mp hq).resolve_right hCos.ne'
  have hzN : normSq3 z = 1 := (blochRot_dot (TwoAngleKak.VA F) (TwoAngleKak.vA F)
    _ _).trans axisZ_norm
  obtain ⟨e, he, hze⟩ := unit_eq_sign_e0 z hzN hz1 hz
  have hzEq : z = e • axisX := by
    rw [hze]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisX, fin3_vec_2]
  have hVec : ![z 0 * Real.sin (2 * TwoAngleKak.cy F),
      z 1 * Real.sin (2 * TwoAngleKak.cx F), 0] =
      (e * Real.sin (2 * TwoAngleKak.cy F)) • axisX := by
    rw [hze]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisX, fin3_vec_2]
  have hCorrEq : correlationAxis F = (e * Real.sin (2 * TwoAngleKak.cy F)) • u := by
    change (blochRot (TwoAngleKak.UM F)).mulVec ![z 0 * Real.sin (2 * TwoAngleKak.cy F),
      z 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = _
    rw [hVec, Matrix.mulVec_smul]
  have hn : e * Real.sin (2 * TwoAngleKak.cy F) ≠ 0 :=
    mul_ne_zero he.ne_zero (TwoAngleKak.sin_y_pos F).ne'
  have hu0 : u 0 = 0 := by
    have ht := congrFun (hCorrEq.symm.trans hCorr) 0
    exact (mul_eq_zero.mp (by simpa [axisY] using ht :
      (e * Real.sin (2 * TwoAngleKak.cy F)) * u 0 = 0)).resolve_left hn
  have hu2 : u 2 = 0 := by
    have ht := congrFun (hCorrEq.symm.trans hCorr) 2
    exact (mul_eq_zero.mp (by simpa [axisY, fin3_vec_2] using ht :
      (e * Real.sin (2 * TwoAngleKak.cy F)) * u 2 = 0)).resolve_left hn
  have huN : normSq3 u = 1 := (blochRot_dot (TwoAngleKak.UM F) (TwoAngleKak.uM F)
    _ _).trans axisX_norm
  obtain ⟨s, hs, hsu⟩ := unit_eq_sign_e1 u huN hu0 hu2
  refine ⟨e, s, he, hs, hzEq, ?_⟩
  change u = _
  rw [hsu]
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisY, fin3_vec_2]

private theorem adj_matter_axis (F : TwoAngleKak)
    (hz : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ 2 = 0) :
    (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ =
      -((blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ) := by
  have hU := TwoAngleKak.uA F
  have hAdj : (TwoAngleKak.UA F)ᴴᴴ * (TwoAngleKak.UA F)ᴴ = 1 ∧
      (TwoAngleKak.UA F)ᴴ * (TwoAngleKak.UA F)ᴴᴴ = 1 := by
    simpa using ⟨hU.2, hU.1⟩
  simp only [TwoAngleKak.adj, blochRot_mul _ _ pauliZ_unitary_closure3 hAdj,
    ← Matrix.mulVec_mulVec, blochRot_pauliZ_mulVec, fin3_vec_2] at hz ⊢
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3_vec_2, hz]

private theorem pauli_axis_x : pauliVec axisX = pauliX := by simp [pauliVec, axisX, fin3_vec_2]
private theorem pauli_axis_y : pauliVec axisY = pauliY := by simp [pauliVec, axisY, fin3_vec_2]
private theorem pauli_axis_z : pauliVec axisZ = pauliZ := by simp [pauliVec, axisZ, fin3_vec_2]

private theorem frame_output_kronecker (F : TwoAngleKak) (A M : CMatrix Qubit Qubit) :
    (TwoAngleKak.UA F ⊗ₖ TwoAngleKak.UM F) * (A ⊗ₖ M) *
      ((TwoAngleKak.UA F)ᴴ ⊗ₖ (TwoAngleKak.UM F)ᴴ) =
    (TwoAngleKak.UA F * A * (TwoAngleKak.UA F)ᴴ) ⊗ₖ
      (TwoAngleKak.UM F * M * (TwoAngleKak.UM F)ᴴ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private def axialRow (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UA F)).mulVec axisY

private theorem axial_caseC_actions (F : TwoAngleKak)
    (hx : TwoAngleKak.cx F = Real.pi / 4)
    (e s r t : ℝ) (he : IsSign e) (hs : IsSign s) (hr : IsSign r)
    (hVA : (blochRot (TwoAngleKak.VA F)).mulVec axisZ = e • axisX)
    (hVM : (blochRot (TwoAngleKak.VM F)).mulVec axisY = r • axisX)
    (hUA : (blochRot (TwoAngleKak.UA F)).mulVec axisX = t • axisZ)
    (hUM : (blochRot (TwoAngleKak.UM F)).mulVec axisX = s • axisY)
    (u : Fin 3 → ℝ) (hu : normSq3 u = 1) (huY : dot3 u axisY = 0)
    (huZ : dot3 u (inputAxis F) = 0) :
    ∃ μ ν ξ : ℂ, ν ≠ 0 ∧
      TwoAngleKak.gate F * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * (TwoAngleKak.gate F)ᴴ =
        μ • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) +
          ν • (pauliVec (axialRow F) ⊗ₖ pauliVec (outputAxis F)) ∧
      TwoAngleKak.gate F * (pauliZ ⊗ₖ pauliY) * (TwoAngleKak.gate F)ᴴ =
        ξ • (pauliZ ⊗ₖ pauliY) ∧
      localTrace (TwoAngleKak.gate F) 1 (pauliVec u) = 0 ∧
      localTrace (TwoAngleKak.gate F) pauliZ (pauliVec u) = 0 ∧
      ∃ (M₂ M₃ : CMatrix Qubit Qubit) (η : ℂ), η ≠ 0 ∧
        TwoAngleKak.gate F * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec u) * (TwoAngleKak.gate F)ᴴ =
          pauliZ ⊗ₖ M₂ ∧
        TwoAngleKak.gate F * (pauliZ ⊗ₖ pauliVec u) * (TwoAngleKak.gate F)ᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ M₃ +
            η • (pauliVec (axialRow F) ⊗ₖ pauliY) := by
  let A := TwoAngleKak.UA F
  let M := TwoAngleKak.UM F
  let V := TwoAngleKak.VA F
  let N := TwoAngleKak.VM F
  let y := TwoAngleKak.cy F
  have hVX : V * pauliZ * Vᴴ = (e : ℂ) • pauliX := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot _ (TwoAngleKak.vA F), hVA,
      pauliVec_smul, pauli_axis_x]
  have hMX : N * pauliY * Nᴴ = (r : ℂ) • pauliX := by
    rw [← pauli_axis_y, conj_pauliVec_eq_blochRot _ (TwoAngleKak.vM F), hVM,
      pauliVec_smul, pauli_axis_x]
  have hAX : A * pauliX * Aᴴ = (t : ℂ) • pauliZ := by
    rw [← pauli_axis_x, conj_pauliVec_eq_blochRot _ (TwoAngleKak.uA F), hUA,
      pauliVec_smul, pauli_axis_z]
  have hAY : A * pauliY * Aᴴ = pauliVec (axialRow F) := by
    rw [← pauli_axis_y, conj_pauliVec_eq_blochRot _ (TwoAngleKak.uA F)]
    rfl
  have hUX : M * pauliX * Mᴴ = (s : ℂ) • pauliY := by
    rw [← pauli_axis_x, conj_pauliVec_eq_blochRot _ (TwoAngleKak.uM F), hUM,
      pauliVec_smul, pauli_axis_y]
  have hUZ : M * pauliZ * Mᴴ = pauliVec (outputAxis F) := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot _ (TwoAngleKak.uM F)]
    rfl
  have hUv : ∃ k : ℝ, IsSign k ∧ N * pauliVec u * Nᴴ = (k : ℂ) • pauliY := by
    let v := (blochRot N).mulVec u
    have hv2 : v 2 = 0 := (dot_axisZ_eq F u).symm.trans huZ
    have hv0 : v 0 = 0 := by
      have he := (blochRot_dot N (TwoAngleKak.vM F) u axisY).trans huY
      rw [hVM] at he
      simp [dot3, axisX, fin3_vec_2] at he
      exact he.resolve_right hr.ne_zero
    have hv1 : normSq3 v = 1 := (blochRot_dot N (TwoAngleKak.vM F) _ _).trans hu
    obtain ⟨k, hsk, hk⟩ := unit_eq_sign_e1 v hv1 hv0 hv2
    refine ⟨k, hsk, ?_⟩
    rw [conj_pauliVec_eq_blochRot N (TwoAngleKak.vM F) u]
    change pauliVec v = _
    simp [hk, pauliVec, fin3_vec_2]
  obtain ⟨k, hsk, hk⟩ := hUv
  have hOneV : V * 1 * Vᴴ = 1 := by rw [Matrix.mul_one, (TwoAngleKak.vA F).2]
  have hOneA : A * 1 * Aᴴ = 1 := by rw [Matrix.mul_one, (TwoAngleKak.uA F).2]
  have hHalf : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hTrX : Matrix.trace pauliX = 0 := pauli_axis_x ▸ trace_pauliVec axisX
  have hTrZ : Matrix.trace pauliZ = 0 := pauli_axis_z ▸ trace_pauliVec axisZ
  refine ⟨(r : ℂ) * (Real.cos (2 * y) : ℂ) * (s : ℂ),
    (r : ℂ) * (Real.sin (2 * y) : ℂ), (e : ℂ) * (r : ℂ) * (t : ℂ) * (s : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne_zero)
      (Complex.ofReal_ne_zero.mpr (TwoAngleKak.sin_y_pos F).ne'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [TwoAngleKak.conj, hOneV, hMX]
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, kakCore_0_conj_IX,
      Matrix.mul_add, Matrix.add_mul, frame_output_kronecker, smul_add, smul_smul]
    rw [hOneA, hUX, hAY, hUZ, Matrix.kronecker_smul, smul_smul]
  · rw [TwoAngleKak.conj, hVX, hMX]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      kakCore_0_conj_XX, frame_output_kronecker, smul_smul]
    rw [hAX, hUX]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    congr 1
    ring
  · unfold localTrace
    rw [TwoAngleKak.conj, hOneV, hk]
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul,
      partialTraceM2_conj_local _ _ (TwoAngleKak.uM F).1, kakCore_0_conj_IY, hx, hHalf,
      Real.sin_pi_div_two, Real.cos_pi_div_two, partialTraceM2_sub_local, partialTraceM2_smul,
      partialTraceM2_kronecker, hTrZ]
    simp
  · unfold localTrace
    rw [TwoAngleKak.conj, hVX, hk]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      partialTraceM2_smul, partialTraceM2_conj_local _ _ (TwoAngleKak.uM F).1,
      kakCore_0_conj_XY, hx, hHalf, Real.sin_pi_div_two, Real.cos_pi_div_two,
      partialTraceM2_sub_local, partialTraceM2_add, partialTraceM2_kronecker, hTrX, hTrZ,
      partialTraceM2_smul]
    simp
  · let U := pauliVec (outputAxis F)
    refine ⟨(-(k : ℂ) * (t : ℂ)) • U,
      (-(e : ℂ) * (k : ℂ) * (Real.cos (2 * y) : ℂ)) • U,
      (e : ℂ) * (k : ℂ) * (Real.sin (2 * y) : ℂ) * (s : ℂ), ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne_zero)
        (Complex.ofReal_ne_zero.mpr hsk.ne_zero))
        (Complex.ofReal_ne_zero.mpr (TwoAngleKak.sin_y_pos F).ne'))
        (Complex.ofReal_ne_zero.mpr hs.ne_zero)
    · rw [TwoAngleKak.conj, hOneV, hk]
      simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, kakCore_0_conj_IY,
        hx, hHalf, Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_zero,
        Complex.ofReal_one, one_smul, zero_smul, zero_sub, Matrix.mul_neg, Matrix.neg_mul,
        frame_output_kronecker]
      rw [hAX, hUZ]
      simp [U, Matrix.smul_kronecker, smul_smul]
      ext i j
      simp [Complex.real_smul]
    · rw [TwoAngleKak.conj, hVX, hk]
      simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
        kakCore_0_conj_XY, hx, hHalf, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp only [zero_mul, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
        sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, frame_output_kronecker, smul_add]
      rw [hAY, hUX, hOneA, hUZ]
      simp only [Matrix.kronecker_smul, smul_smul, ← neg_smul, y, U, Complex.ofReal_one]
      rw [add_comm]
      congr 1 <;> congr 1 <;> ring

private def quarterTurnXY (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-v 1, v 0, 0]

private theorem perpendicular_xy (m n : Fin 3 → ℝ)
    (hm : normSq3 m = 1) (hn : normSq3 n = 1)
    (hm2 : m 2 = 0) (hn2 : n 2 = 0) (hp : dot3 n m = 0) :
    ∃ r : ℝ, IsSign r ∧ n = r • quarterTurnXY m := by
  let r := m 0 * n 1 - m 1 * n 0
  simp only [normSq3, dot3, hm2, hn2, mul_zero, add_zero] at hm hn hp
  have hr : r * r = 1 := by
    dsimp only [r]
    linear_combination (n 0 * n 0 + n 1 * n 1) * hm + hn -
      (n 0 * m 0 + n 1 * m 1) * hp
  have hsgn : IsSign r := by
    change r = 1 ∨ r = -1
    have hf : (r - 1) * (r + 1) = 0 := by nlinarith only [hr]
    exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp (fun h => by linarith)
  refine ⟨r, hsgn, ?_⟩
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [quarterTurnXY, Pi.smul_apply, smul_eq_mul, fin3_vec_0, r]
    linear_combination m 0 * hp - n 0 * hm
  · simp only [quarterTurnXY, Pi.smul_apply, smul_eq_mul, fin3_vec_1, r]
    linear_combination m 1 * hp - n 1 * hm
  · simp [quarterTurnXY, hn2, fin3_vec_2]

private theorem iswap_actions_for_projection (F : TwoAngleKak)
    (hx : TwoAngleKak.cx F = Real.pi / 4) (hy : TwoAngleKak.cy F = Real.pi / 4)
    (s t : ℝ) (hs : IsSign s) (ht : IsSign t)
    (hOutM : (blochRot (TwoAngleKak.UM F)).mulVec
      ((blochRot (TwoAngleKak.VA F)).mulVec axisZ) = s • axisY)
    (hOutA : (blochRot (TwoAngleKak.UA F)).mulVec
      ((blochRot (TwoAngleKak.VM F)).mulVec axisY) = t • axisZ)
    (hp2 : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hm2 : (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0)
    (v : Fin 3 → ℝ) (hv : normSq3 v = 1) (hvY : dot3 v axisY = 0)
    (hvZ : dot3 v (inputAxis F) = 0) :
    ∃ (D M₁ M₂ : CMatrix Qubit Qubit) (η : ℂ), η ≠ 0 ∧
      Matrix.trace (D * D) ≠ 0 ∧ Matrix.trace (D * pauliZ) = 0 ∧ Matrix.trace D = 0 ∧
      TwoAngleKak.gate F * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * (TwoAngleKak.gate F)ᴴ =
        D ⊗ₖ pauliVec (outputAxis F) ∧
      TwoAngleKak.gate F * (pauliZ ⊗ₖ pauliY) * (TwoAngleKak.gate F)ᴴ = pauliZ ⊗ₖ M₁ ∧
      TwoAngleKak.gate F * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec v) * (TwoAngleKak.gate F)ᴴ =
        pauliZ ⊗ₖ M₂ ∧
      TwoAngleKak.gate F * (pauliZ ⊗ₖ pauliVec v) * (TwoAngleKak.gate F)ᴴ =
        η • (D ⊗ₖ pauliY) := by
  let A := TwoAngleKak.UA F
  let M := TwoAngleKak.UM F
  let V := TwoAngleKak.VA F
  let N := TwoAngleKak.VM F
  let p := (blochRot V).mulVec axisZ
  let m := (blochRot N).mulVec axisY
  let n := (blochRot N).mulVec v
  let d := (blochRot A).mulVec (quarterTurnXY m)
  let D := pauliVec d
  have hm : normSq3 m = 1 := (blochRot_dot N (TwoAngleKak.vM F) _ _).trans
    (by simp [dot3, axisY, fin3_vec_2])
  have hn : normSq3 n = 1 := (blochRot_dot N (TwoAngleKak.vM F) _ _).trans hv
  have hn2 : n 2 = 0 := (dot_axisZ_eq F v).symm.trans hvZ
  obtain ⟨r, hr, hnr⟩ := perpendicular_xy m n hm hn hm2 hn2
    ((blochRot_dot N (TwoAngleKak.vM F) _ _).trans hvY)
  have hJ : quarterTurnXY n = (-r) • m := by
    rw [hnr]
    ext i
    change m 2 = 0 at hm2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [quarterTurnXY, hm2, fin3_vec_2]
  have hdN : normSq3 d = 1 := by
    dsimp only [d, normSq3]
    rw [blochRot_dot A (TwoAngleKak.uA F)]
    change m 2 = 0 at hm2
    simp only [normSq3, dot3, hm2, quarterTurnXY, fin3_vec_0, fin3_vec_1, fin3_vec_2,
      mul_zero, add_zero] at hm ⊢
    linear_combination hm
  have hdZ : dot3 d axisZ = 0 := by
    have hdM : dot3 d ((blochRot A).mulVec m) = 0 := by
      rw [show d = (blochRot A).mulVec (quarterTurnXY m) by rfl,
        blochRot_dot A (TwoAngleKak.uA F)]
      simp [dot3, quarterTurnXY, fin3_vec_2]
      ring
    change (blochRot A).mulVec m = t • axisZ at hOutA
    rw [hOutA] at hdM
    simp only [dot3, Pi.smul_apply, smul_eq_mul] at hdM ⊢
    exact (mul_eq_zero.mp (show t * (d 0 * axisZ 0 + d 1 * axisZ 1 + d 2 * axisZ 2) = 0 by
      linear_combination hdM)).resolve_left ht.ne_zero
  have hD : Matrix.trace (D * D) ≠ 0 := by
    change Matrix.trace (pauliVec d * pauliVec d) ≠ 0
    rw [trace_pauliVec_mul_pauliVec, show dot3 d d = 1 from hdN]
    norm_num
  have hDZ : Matrix.trace (D * pauliZ) = 0 := by
    change Matrix.trace (pauliVec d * pauliZ) = 0
    rw [← pauli_axis_z, trace_pauliVec_mul_pauliVec, hdZ]
    norm_num
  have hOne : V * 1 * Vᴴ = 1 := by rw [Matrix.mul_one, (TwoAngleKak.vA F).2]
  have hP : V * pauliZ * Vᴴ = pauliVec p := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot V (TwoAngleKak.vA F)]
  have hY : N * pauliY * Nᴴ = pauliVec m := by
    rw [← pauli_axis_y, conj_pauliVec_eq_blochRot N (TwoAngleKak.vM F)]
  have hN : N * pauliVec v * Nᴴ = pauliVec n :=
    conj_pauliVec_eq_blochRot N (TwoAngleKak.vM F) v
  have hM : M * pauliVec p * Mᴴ = (s : ℂ) • pauliY := by
    rw [conj_pauliVec_eq_blochRot M (TwoAngleKak.uM F), hOutM, pauliVec_smul, pauli_axis_y]
  have hA : A * pauliVec m * Aᴴ = (t : ℂ) • pauliZ := by
    rw [conj_pauliVec_eq_blochRot A (TwoAngleKak.uA F), hOutA, pauliVec_smul, pauli_axis_z]
  have hAJ : A * pauliVec (quarterTurnXY m) * Aᴴ = D :=
    conj_pauliVec_eq_blochRot A (TwoAngleKak.uA F) _
  have hAn : A * pauliVec n * Aᴴ = (r : ℂ) • D := by
    rw [hnr, pauliVec_smul, Matrix.mul_smul, Matrix.smul_mul, hAJ]
  have hAJn : A * pauliVec (quarterTurnXY n) * Aᴴ = ((-r * t : ℝ) : ℂ) • pauliZ := by
    rw [hJ, pauliVec_smul, Matrix.mul_smul, Matrix.smul_mul, hA, smul_smul, Complex.ofReal_mul]
  have hUZ : M * pauliZ * Mᴴ = pauliVec (outputAxis F) := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot M (TwoAngleKak.uM F)]
    rfl
  refine ⟨D, ((t * s : ℝ) : ℂ) • pauliY, ((-r * t : ℝ) : ℂ) • pauliVec (outputAxis F),
    ((r * s : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (mul_ne_zero hr.ne_zero hs.ne_zero),
    hD, hDZ, trace_pauliVec d, ?_, ?_, ?_, ?_⟩
  · rw [TwoAngleKak.conj, hOne, hY, hx, hy, (kIswap_conj_pauliVec_xy p m hp2 hm2).1,
      frame_output_kronecker, hUZ]
    exact congrArg (· ⊗ₖ pauliVec (outputAxis F)) hAJ
  · rw [TwoAngleKak.conj, hP, hY, hx, hy, (kIswap_conj_pauliVec_xy p m hp2 hm2).2.1,
      frame_output_kronecker, hA, hM, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Complex.ofReal_mul, Matrix.kronecker_smul]
  · rw [TwoAngleKak.conj, hOne, hN, hx, hy, (kIswap_conj_pauliVec_xy p n hp2 hn2).1,
      frame_output_kronecker, hUZ]
    change (A * pauliVec (quarterTurnXY n) * Aᴴ) ⊗ₖ pauliVec (outputAxis F) = _
    rw [hAJn, Matrix.smul_kronecker, Matrix.kronecker_smul]
  · rw [TwoAngleKak.conj, hP, hN, hx, hy, (kIswap_conj_pauliVec_xy p n hp2 hn2).2.1,
      frame_output_kronecker, hAn, hM, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Complex.ofReal_mul]

private theorem iswap_correlation_transport (F : TwoAngleKak)
    (hx : TwoAngleKak.cx F = Real.pi / 4) (hy : TwoAngleKak.cy F = Real.pi / 4)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hCorr : correlationAxis F = correlationAxis F 1 • axisY) :
    ∃ s : ℝ, IsSign s ∧ (blochRot (TwoAngleKak.UM F)).mulVec
      ((blochRot (TwoAngleKak.VA F)).mulVec axisZ) = s • axisY := by
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let u := (blochRot (TwoAngleKak.UM F)).mulVec z
  have hHalf : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have he : correlationAxis F = u := by
    have hVec : ![z 0 * Real.sin (2 * TwoAngleKak.cy F),
        z 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = z := by
      change z 2 = 0 at hz
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hx, hy, hHalf, hz, fin3_vec_2]
    exact congrArg ((blochRot (TwoAngleKak.UM F)).mulVec) hVec
  rw [he] at hCorr
  have hn : normSq3 u = 1 := (blochRot_dot (TwoAngleKak.UM F) (TwoAngleKak.uM F) _ _).trans
    ((blochRot_dot (TwoAngleKak.VA F) (TwoAngleKak.vA F) _ _).trans axisZ_norm)
  have hu0 : u 0 = 0 := by simpa [axisY] using congrFun hCorr 0
  have hu2 : u 2 = 0 := by simpa [axisY, fin3_vec_2] using congrFun hCorr 2
  obtain ⟨s, hs, heq⟩ := unit_eq_sign_e1 u hn hu0 hu2
  refine ⟨s, hs, ?_⟩
  change u = _
  rw [heq]
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisY, fin3_vec_2]

private theorem axial_row_detected (F : TwoAngleKak)
    (hx : TwoAngleKak.cx F = Real.pi / 4) (hy : TwoAngleKak.cy F < Real.pi / 4)
    (e r t : ℝ) (he : IsSign e) (hr : IsSign r) (ht : IsSign t)
    (hVA : (blochRot (TwoAngleKak.VA F)).mulVec axisZ = e • axisX)
    (hVM : (blochRot (TwoAngleKak.VM F)).mulVec axisY = r • axisX)
    (hUA : (blochRot (TwoAngleKak.UA F)).mulVec axisX = t • axisZ)
    (hI : localTrace (TwoAngleKak.gate F) 1 pauliY = 0)
    (hQ : localTrace (TwoAngleKak.gate F) (pauliVec (axialRow F)) pauliY = 0) : False := by
  let q := (blochRot (TwoAngleKak.VA F)).mulVec (axialRow F)
  have hqZ : dot3 (axialRow F) axisZ = 0 := by
    have hp := (blochRot_dot (TwoAngleKak.UA F) (TwoAngleKak.uA F) axisY axisX).trans
      (show dot3 axisY axisX = 0 by simp [dot3, axisX, axisY, fin3_vec_2])
    change dot3 (axialRow F) ((blochRot (TwoAngleKak.UA F)).mulVec axisX) = 0 at hp
    rw [hUA] at hp
    apply (mul_eq_zero.mp (show t * dot3 (axialRow F) axisZ = 0 by
      simp only [dot3, Pi.smul_apply, smul_eq_mul] at hp ⊢
      linear_combination hp)).resolve_left ht.ne_zero
  have hq0 : q 0 = 0 := by
    have hp := (blochRot_dot (TwoAngleKak.VA F) (TwoAngleKak.vA F) _ _).trans hqZ
    rw [hVA] at hp
    change dot3 q (e • axisX) = 0 at hp
    simp [dot3, axisX, fin3_vec_2] at hp
    exact hp.resolve_right he.ne_zero
  have hAnn : partialTraceM2 (TwoAngleKak.gate F *
      ((((2 : ℂ)⁻¹) • (1 + pauliVec (axialRow F))) ⊗ₖ pauliVec axisY) *
      (TwoAngleKak.gate F)ᴴ) = 0 := by
    unfold localTrace at hI hQ
    simp only [pauli_axis_y, Matrix.smul_kronecker, Matrix.add_kronecker,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      partialTraceM2_smul, partialTraceM2_add, hI, hQ, add_zero, smul_zero]
  have hCore := kak_core_mulVec_eq_zero_of_ann (TwoAngleKak.θ F) (TwoAngleKak.cx F)
    (TwoAngleKak.cy F) 0 (TwoAngleKak.UA F) (TwoAngleKak.UM F)
    (TwoAngleKak.VA F) (TwoAngleKak.VM F) (TwoAngleKak.uA F) (TwoAngleKak.uM F)
    (TwoAngleKak.vA F) (TwoAngleKak.vM F) (axialRow F) axisY hAnn
  change (coreMatM (TwoAngleKak.cx F) (TwoAngleKak.cy F) 0 q).mulVec _ = 0 at hCore
  rw [hVM, hx] at hCore
  have hHalf : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have h1 := congrFun hCore 1
  have h2 := congrFun hCore 2
  simp [coreMatM, hHalf, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    axisX, fin3_vec_2] at h1 h2
  have hc : Real.cos (2 * TwoAngleKak.cy F) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [TwoAngleKak.cy_pos F, Real.pi_pos], by linarith⟩).ne'
  have hq2 : q 2 = 0 := h1.resolve_right hr.ne_zero
  have hq1 : q 1 = 0 := (h2.resolve_right hr.ne_zero).resolve_right hc
  have hN : normSq3 q = 1 := (blochRot_dot (TwoAngleKak.VA F) (TwoAngleKak.vA F) _ _).trans
    ((blochRot_dot (TwoAngleKak.UA F) (TwoAngleKak.uA F) _ _).trans
      (by simp [dot3, axisY, fin3_vec_2]))
  simp [normSq3, dot3, hq0, hq1, hq2] at hN

private theorem negate_sign {e : ℝ} (h : IsSign e) : IsSign (-e) := by
  rcases h with he | he
  · right
    rw [he]
  · left
    rw [he, neg_neg]

private theorem axial_caseC_frames (F : TwoAngleKak)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hz' : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ 2 = 0)
    (hq : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 1 *
      Real.cos (2 * TwoAngleKak.cy F) = 0)
    (hq' : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ 1 *
      Real.cos (2 * TwoAngleKak.cy F) = 0)
    (hy : TwoAngleKak.cy F < Real.pi / 4)
    (hCorr : correlationAxis F = correlationAxis F 1 • axisY)
    (hCorr' : correlationAxis (TwoAngleKak.adj F) = correlationAxis (TwoAngleKak.adj F) 1 • axisY) :
    ∃ e s r t : ℝ, IsSign e ∧ IsSign s ∧ IsSign r ∧ IsSign t ∧
      (blochRot (TwoAngleKak.VA F)).mulVec axisZ = e • axisX ∧
      (blochRot (TwoAngleKak.VM F)).mulVec axisY = r • axisX ∧
      (blochRot (TwoAngleKak.UA F)).mulVec axisX = t • axisZ ∧
      (blochRot (TwoAngleKak.UM F)).mulVec axisX = s • axisY := by
  obtain ⟨e, s, he, hs, hVAx, hUMy⟩ := input_axis_for_nonmaximal_second_angle F hz hq hy hCorr
  obtain ⟨e', r, he', hr, hVA'x, hUM'y⟩ :=
    input_axis_for_nonmaximal_second_angle (TwoAngleKak.adj F) hz' hq' hy hCorr'
  change (blochRot (TwoAngleKak.VM F)ᴴ).mulVec axisX = r • axisY at hUM'y
  have hVMx := rotated_adjoint_axis (TwoAngleKak.VM F) (TwoAngleKak.vM F)
    axisX axisY r hr hUM'y
  have hUA'x : (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ = (-e') • axisX := by
    have ht := (adj_matter_axis F hz').symm.trans hVA'x
    simpa only [neg_smul, neg_neg] using congrArg Neg.neg ht
  have heNeg := negate_sign he'
  have hUAz := rotated_adjoint_axis (TwoAngleKak.UA F) (TwoAngleKak.uA F)
    axisZ axisX (-e') heNeg hUA'x
  exact ⟨e, s, r, -e', he, hs, hr, heNeg, hVAx, hVMx, hUAz, hUMy⟩

private theorem axial_row_pairings (F : TwoAngleKak) (t : ℝ) (ht : IsSign t)
    (hUA : (blochRot (TwoAngleKak.UA F)).mulVec axisX = t • axisZ) :
    Matrix.trace (pauliVec (axialRow F) * pauliVec (axialRow F)) ≠ 0 ∧
      Matrix.trace (pauliVec (axialRow F) * pauliZ) = 0 := by
  have hn : normSq3 (axialRow F) = 1 :=
    (blochRot_dot (TwoAngleKak.UA F) (TwoAngleKak.uA F) axisY axisY).trans
      (by simp [dot3, axisY, fin3_vec_2])
  have hqZ : dot3 (axialRow F) axisZ = 0 := by
    have hp := (blochRot_dot (TwoAngleKak.UA F) (TwoAngleKak.uA F) axisY axisX).trans
      (show dot3 axisY axisX = 0 by simp [dot3, axisX, axisY, fin3_vec_2])
    change dot3 (axialRow F) ((blochRot (TwoAngleKak.UA F)).mulVec axisX) = 0 at hp
    rw [hUA] at hp
    apply (mul_eq_zero.mp (show t * dot3 (axialRow F) axisZ = 0 by
      simp only [dot3, Pi.smul_apply, smul_eq_mul] at hp ⊢
      linear_combination hp)).resolve_left ht.ne_zero
  constructor
  · rw [trace_pauliVec_mul_pauliVec, show dot3 (axialRow F) (axialRow F) = 1 from hn]
    norm_num
  · rw [← pauli_axis_z, trace_pauliVec_mul_pauliVec, hqZ]
    norm_num

set_option maxHeartbeats 1100000 in
private theorem two_angle_caseC_of_perpendicular_axes
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hOO : dot3 (outputAxis H) (outputAxis G) = 0)
    (hOI : dot3 (inputAxis H) (outputAxis G) = 0)
    (hIO : dot3 (outputAxis H) (inputAxis G) = 0)
    (hII : dot3 (inputAxis H) (inputAxis G) = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU (TwoAngleKak.gate G) := by
  let G' := TwoAngleKak.adj G
  let H' := TwoAngleKak.adj H
  have hg' : TwoAngleKak.gate G' ∈ GA := by
    dsimp only [G']
    rw [TwoAngleKak.adj_gate]
    exact hGAa _ hg
  have hh' : TwoAngleKak.gate H' ∈ GB := by
    dsimp only [H']
    rw [TwoAngleKak.adj_gate]
    exact hGBa _ hh
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hOutGG : dot3 axisY (outputAxis G) = 0 := TwoAngleKak.output_axis_orth_shadow G a b c hc
    (hAnn _ (genByLocal_siteA hg'))
  have hOutHH : dot3 axisY (outputAxis H) = 0 := TwoAngleKak.output_axis_orth_shadow H b a c hc'
    (hSwap _ (genByLocal_siteA hh'))
  have hInGG : dot3 axisY (inputAxis G) = 0 :=
    (dot_axisZ_eq G axisY).trans
      (TwoAngleKak.diagonal_bias_data G a b c hc (hAnn _ (genByLocal_siteA hg))).2.1
  have hInHH : dot3 axisY (inputAxis H) = 0 :=
    (dot_axisZ_eq H axisY).trans
      (TwoAngleKak.diagonal_bias_data H b a c hc' (hSwap _ (genByLocal_siteA hh))).2.1
  have hW (J : TwoAngleKak) (hJ : TwoAngleKak.gate J ∈ GA)
      (hP : dot3 (outputAxis H) (inputAxis J) = 0) :=
    biased_weighted_axis_along_input J a b c ha hc (hAnn _ (genByLocal_siteA hJ))
      (outputAxis H) (outputAxis_norm H) (flip_dot_zero hOutHH) hP
      (diagonal_word_trace_tests b a c hc' H J (hSwap _ (genByLocal_siteA hh))
        (hSwap _ (GenByLocal.mul_siteB hJ (genByLocal_siteA hh)))).1
  obtain ⟨hx, hq, hWG⟩ := hW G hg hIO
  obtain ⟨_, hq', _⟩ := hW G' hg' (by simpa only [G', adj_inputAxis] using hOO)
  by_cases hy : TwoAngleKak.cy G = Real.pi / 4
  · refine ⟨TwoAngleKak.θ G, TwoAngleKak.UA G, TwoAngleKak.UM G,
      TwoAngleKak.VA G, TwoAngleKak.VM G, TwoAngleKak.uA G, TwoAngleKak.uM G,
      TwoAngleKak.vA G, TwoAngleKak.vM G, ?_⟩
    simp only [TwoAngleKak.gate, cartanGate, hx, hy]
  exfalso
  have hy' := lt_of_le_of_ne ((TwoAngleKak.cy_le G).trans (TwoAngleKak.cx_le G)) hy
  have hW' (J : TwoAngleKak) (hJ : TwoAngleKak.gate J ∈ GB)
      (hP : dot3 (outputAxis G) (inputAxis J) = 0) :=
    biased_weighted_axis_along_input J b a c hb hc' (hSwap _ (genByLocal_siteA hJ))
      (outputAxis G) (outputAxis_norm G) (flip_dot_zero hOutGG) hP
      (diagonal_word_trace_tests a b c hc G J (hAnn _ (genByLocal_siteA hg))
        (hAnn _ (GenByLocal.mul_siteB hJ (genByLocal_siteA hg)))).1
  obtain ⟨hxH, hqH, hWeight⟩ := hW' H hh (flip_dot_zero hOI)
  obtain ⟨_, hqH', _⟩ := hW' H' hh' (by
    simpa only [H', adj_inputAxis] using flip_dot_zero hOO)
  have hCorrG := correlation_axis_in_shadow a b c ha hc G H hWeight hOI hOutGG hInHH
    GA GB hg hh hAnn
  have hCorrG' := correlation_axis_in_shadow a b c ha hc G' H hWeight
    (by simpa only [G', adj_outputAxis] using hII)
    (by simpa only [G', adj_outputAxis] using hInGG) hInHH GA GB hg' hh hAnn
  have hCorrH := correlation_axis_in_shadow b a c hb hc' H G hWG (flip_dot_zero hIO)
    hOutHH hInGG GB GA hh hg hSwap
  have hIC : dot3 (outputAxis H') (inputAxis G) = 0 := by
    simpa only [H', G', adj_outputAxis] using hII
  have hCorrH' := correlation_axis_in_shadow b a c hb hc' H' G hWG (flip_dot_zero hIC)
    (by simpa only [H', adj_outputAxis] using hInHH) hInGG GB GA hh' hg hSwap
  have hZG := (TwoAngleKak.diagonal_bias_data G a b c hc (hAnn _ (genByLocal_siteA hg))).1
  have hZG' := (TwoAngleKak.diagonal_bias_data G' a b c hc (hAnn _ (genByLocal_siteA hg'))).1
  obtain ⟨hZH, hYH, _⟩ := TwoAngleKak.diagonal_bias_data H b a c hc' (hSwap _ (genByLocal_siteA hh))
  have hZH' := (TwoAngleKak.diagonal_bias_data H' b a c hc' (hSwap _ (genByLocal_siteA hh'))).1
  obtain ⟨e, s, r, t, he, hs, hr, ht, hVAx, hVMx, hUAz, hUMy⟩ :=
    axial_caseC_frames G hZG hZG' hq hq' hy' hCorrG hCorrG'
  obtain ⟨μ, ν, ξ, hν, hgI, hgZ, hgIU, hgZU, _⟩ :=
    axial_caseC_actions G hx e s r t he hs hr hVAx hVMx hUAz hUMy (outputAxis H)
      (outputAxis_norm H) (flip_dot_zero hOutHH) hIO
  have hAnnWord := hAnn _ (GenByLocal.mul_siteA hg (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  have hQ : localTrace (TwoAngleKak.gate G) (pauliVec (axialRow G)) pauliY = 0 := by
    by_cases hyH : TwoAngleKak.cy H = Real.pi / 4
    · obtain ⟨sv, hsv, hOutM⟩ := iswap_correlation_transport H hxH hyH hZH hCorrH
      obtain ⟨tv, htv, hBack⟩ := iswap_correlation_transport H' hxH hyH hZH' hCorrH'
      have hVMback := rotated_adjoint_axis (TwoAngleKak.VM H) (TwoAngleKak.vM H)
        ((blochRot (TwoAngleKak.VA H')).mulVec axisZ) axisY tv htv hBack
      have hOutA : (blochRot (TwoAngleKak.UA H)).mulVec
          ((blochRot (TwoAngleKak.VM H)).mulVec axisY) = (-tv) • axisZ := by
        rw [hVMback, show (blochRot (TwoAngleKak.VA H')).mulVec axisZ = _ from adj_matter_axis H hZH',
          Matrix.mulVec_smul, Matrix.mulVec_neg, blochRot_conjTranspose, Matrix.mulVec_mulVec,
          (blochRot_orthogonal _ (TwoAngleKak.uA H)).2, Matrix.one_mulVec, smul_neg, neg_smul]
      obtain ⟨D, M₁, M₂, η, hη, hD, hDZ, hDI, hhI, hhZ, hhIN, hhZN⟩ :=
        iswap_actions_for_projection H hxH hyH sv (-tv) hsv (negate_sign htv) hOutM hOutA hZH hYH
          (outputAxis G) (outputAxis_norm G) (flip_dot_zero hOutGG) (flip_dot_zero hOI)
      exact sandwich_projection a b c μ ν ξ 1 η hν hb hη _ _ D (pauliVec (axialRow G))
        (pauliVec (outputAxis G)) (pauliVec (outputAxis H)) 0 M₁ M₂ 0
        hD hDZ hDI hgI hgZ (by simpa using hhI) hhZ hhIN (by simpa using hhZN) hgIU hgZU hAnnWord
    · have hyH' := lt_of_le_of_ne ((TwoAngleKak.cy_le H).trans (TwoAngleKak.cx_le H)) hyH
      obtain ⟨eH, sH, rH, tH, heH, hsH, hrH, htH, hVAH, hVMH, hUAH, hUMH⟩ :=
        axial_caseC_frames H hZH hZH' hqH hqH' hyH' hCorrH hCorrH'
      obtain ⟨μH, νH, ξH, _, hhI, hhZ, _, _, M₂, M₃, η, hη, hhIN, hhZN⟩ :=
        axial_caseC_actions H hxH eH sH rH tH heH hsH hrH hVAH hVMH hUAH hUMH (outputAxis G)
          (outputAxis_norm G) (flip_dot_zero hOutGG) (flip_dot_zero hOI)
      obtain ⟨hD, hDZ⟩ := axial_row_pairings H tH htH hUAH
      exact sandwich_projection a b c μ ν ξ νH η hν hb hη _ _
        (pauliVec (axialRow H)) (pauliVec (axialRow G)) (pauliVec (outputAxis G)) (pauliVec (outputAxis H))
        (μH • pauliY) (ξH • pauliY) M₂ M₃ hD hDZ (trace_pauliVec (axialRow H)) hgI hgZ
        (by simpa only [Matrix.kronecker_smul] using hhI)
        (by simpa only [Matrix.kronecker_smul] using hhZ) hhIN hhZN hgIU hgZU hAnnWord
  exact axial_row_detected G hx hy' e r t he hr ht hVAx hVMx hUAz
    (caseC_diagonal_depth1_trace_tests a b c hc _ (hAnn _ (genByLocal_siteA hg))).1 hQ


private theorem two_angle_caseC_of_opposite_iswap
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak)
    (hxH : TwoAngleKak.cx H = Real.pi / 4) (hyH : TwoAngleKak.cy H = Real.pi / 4)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU (TwoAngleKak.gate G) := by
  let G' := TwoAngleKak.adj G
  let H' := TwoAngleKak.adj H
  have hg' : TwoAngleKak.gate G' ∈ GA := by
    dsimp only [G']
    rw [TwoAngleKak.adj_gate]
    exact hGAa _ hg
  have hh' : TwoAngleKak.gate H' ∈ GB := by
    dsimp only [H']
    rw [TwoAngleKak.adj_gate]
    exact hGBa _ hh
  have hOO := output_axis_orth_of_opposite_iswap a b c hc G H' hxH hyH GA GB hg hh' hAnn
  have hOI := output_axis_orth_of_opposite_iswap a b c hc G H hxH hyH GA GB hg hh hAnn
  have hIO := output_axis_orth_of_opposite_iswap a b c hc G' H' hxH hyH GA GB hg' hh' hAnn
  have hII := output_axis_orth_of_opposite_iswap a b c hc G' H hxH hyH GA GB hg' hh hAnn
  exact two_angle_caseC_of_perpendicular_axes a b c ha hb hc GA GB hGAa hGBa G H hg hh
    (by simpa only [H', adj_inputAxis] using hOO) hOI
    (by simpa only [G', H', adj_inputAxis, adj_outputAxis] using hIO)
    (by simpa only [G', adj_outputAxis] using hII) hAnn

/-- In the positively biased rank-two diagonal case an opposite iSWAP
forces both Cartan angles of a Case C gate to be maximal. -/
theorem caseC_case2b_iswap_of_opposite_iswap
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhI : IsIswapU h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g := by
  obtain ⟨G, rfl⟩ := TwoAngleKak.diagonal_frames_for g hgU hgC a b c hc
    (hAnn _ (genByLocal_siteA hg))
  obtain ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, heq⟩ := hhI
  let H := TwoAngleKak.mk θ (Real.pi / 4) (Real.pi / 4) UA UM VA VM
    hUA hUM hVA hVM (by positivity) le_rfl le_rfl
  change h = TwoAngleKak.gate H at heq
  subst h
  exact two_angle_caseC_of_opposite_iswap a b c ha hb hc GA GB hGAa hGBa G H rfl rfl hg hh hAnn

/-- For two positive biases, one iSWAP witness suffices for the all-word
PPT return in the two-Case-C branch. The Case A/B branches use the
corresponding diagonal or biased opposite-arm theorem. -/
theorem caseC_case2b_two_bias_ppt_of_iswap_seed
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef) (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ g' ∈ GA, g * g' ∈ GA)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB)
    (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeed : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · apply caseAB_case2b_ppt GA GB hAu hAm hAa hA hBu hBm hBa hB
        a b c ha.le hb.le (Or.inl ha) hc _ hPSD hSep
      · simp only [omegaDiag, Matrix.one_kronecker_one, one_div]
      · exact hAnn
      · exact hW
      · exact hρ
    · push_neg at hB
      obtain ⟨h, hh, hC⟩ := hB
      apply ppt_of_swap_sites GA GB _ _ W hW ρ hρ
      rw [swapPathMatrix_omegaDiag]
      have hP : (omegaDiag b a c).PosSemidef := by
        rw [← swapPathMatrix_omegaDiag]
        exact hPSD.submatrix (Equiv.prodComm Qubit Qubit)
      have hS : IsPSDProductSum (omegaDiag b a c) := by
        rw [← swapPathMatrix_omegaDiag]
        exact isPSDProductSum_swap hSep
      exact caseC_case2b_caseAB_biased_ppt b a c ha hc' hP hS GB GA hBa hAu hAm hAa hA
        h hh (hBu h hh) hC hSwap
  · push_neg at hA
    obtain ⟨g, hg, hgC⟩ := hA
    by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · exact caseC_case2b_caseAB_biased_ppt a b c hb hc hPSD hSep GA GB hAa hBu hBm hBa hB
        g hg (hAu g hg) hgC hAnn W hW ρ hρ
    · push_neg at hB
      obtain ⟨h, hh, hhC⟩ := hB
      have stepA (k l) (hk : k ∈ GA) (hl : l ∈ GB) (hkC : ¬ IsCaseAB k)
          (hlI : IsIswapU l) := caseC_case2b_iswap_of_opposite_iswap a b c ha.ne' hb.ne' hc
        GA GB hAa hBa k l hk hl (hAu k hk) hkC hlI hAnn
      have stepB (k l) (hk : k ∈ GA) (hl : l ∈ GB) (hlC : ¬ IsCaseAB l)
          (hkI : IsIswapU k) := caseC_case2b_iswap_of_opposite_iswap b a c hb.ne' ha.ne' hc'
        GB GA hBa hAa l k hl hk (hBu l hl) hlC hkI hSwap
      have hAll : (∀ k ∈ GA, ¬ IsCaseAB k → IsIswapU k) ∧
          (∀ l ∈ GB, ¬ IsCaseAB l → IsIswapU l) := by
        rcases hSeed ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩ with ⟨g₀, hg₀, hg₀I⟩ | ⟨h₀, hh₀, hh₀I⟩
        · exact ⟨fun k hk hkC => stepA k h hk hh hkC (stepB g₀ h hg₀ hh hhC hg₀I),
            fun l hl hlC => stepB g₀ l hg₀ hl hlC hg₀I⟩
        · exact ⟨fun k hk hkC => stepA k h₀ hk hh₀ hkC hh₀I,
            fun l hl hlC => stepB g l hg hl hlC (stepA g h₀ hg hh₀ hgC hh₀I)⟩
      exact iswap_pair_forces_real_ppt a b c (Or.inl ha.ne') (Or.inl ha.ne') (Or.inl hb.ne')
        hPSD GA GB hAu hBu hAm hAa hBm hBa hAll.1 hAll.2 g h hg hh (hAll.1 g hg hgC)
        (hAll.2 h hh hhC) hAnn W hW ρ hρ

/-- Input and output mediator axes of a two-angle Cartan decomposition. -/
def HasTwoAngleCartanAxes (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (nIn nOut : Fin 3 → ℝ) : Prop :=
  ∃ (θ cx cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < cy ∧ cy ≤ cx ∧ cx ≤ Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy 0 * (VA ⊗ₖ VM)) ∧
    nIn = (blochRot VMᴴ).mulVec ![0, 0, 1] ∧ nOut = (blochRot UM).mulVec ![0, 0, 1]

/-- For two biased arms, perpendicular opposite Cartan axes suffice to
produce an iSWAP on each arm. The three-letter projection applies even
when neither gate is initially known to have a maximal second angle. -/
theorem caseC_case2b_iswap_of_perpendicular_cartan_axes
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (uIn uOut vIn vOut : Fin 3 → ℝ)
    (hgFrame : HasTwoAngleCartanAxes g uIn uOut)
    (hhFrame : HasTwoAngleCartanAxes h vIn vOut)
    (hOO : dot3 vOut uOut = 0) (hOI : dot3 vIn uOut = 0)
    (hIO : dot3 vOut uIn = 0) (hII : dot3 vIn uIn = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g ∧ IsIswapU h := by
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, eqG, eqIn, eqOut⟩ :=
    hgFrame
  let G := TwoAngleKak.mk θ cx cy UA UM VA VM hUA hUM hVA hVM hy hyx hx
  change g = TwoAngleKak.gate G at eqG
  change uIn = inputAxis G at eqIn
  change uOut = outputAxis G at eqOut
  obtain ⟨θ', cx', cy', UA', UM', VA', VM', hUA', hUM', hVA', hVM', hy', hyx', hx',
    eqH, eqIn', eqOut'⟩ := hhFrame
  let H := TwoAngleKak.mk θ' cx' cy' UA' UM' VA' VM' hUA' hUM' hVA' hVM' hy' hyx' hx'
  change h = TwoAngleKak.gate H at eqH
  change vIn = inputAxis H at eqIn'
  change vOut = outputAxis H at eqOut'
  subst g h uIn uOut vIn vOut
  refine ⟨two_angle_caseC_of_perpendicular_axes a b c ha hb hc GA GB hGAa hGBa G H hg hh
    hOO hOI hIO hII hAnn, ?_⟩
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  exact two_angle_caseC_of_perpendicular_axes b a c hb ha hc' GB GA hGBa hGAa H G hh hg
    (flip_dot_zero hOO) (flip_dot_zero hIO) (flip_dot_zero hOI) (flip_dot_zero hII) hSwap

private theorem dot3_swap (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3, mul_comm]

private theorem dot3_add_left (u v w : Fin 3 → ℝ) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply]
  ring

private theorem dot3_sub_left (u v w : Fin 3 → ℝ) :
    dot3 (u - v) w = dot3 u w - dot3 v w := by
  simp only [dot3, Pi.sub_apply]
  ring

private theorem dot3_smul_left (k : ℝ) (u v : Fin 3 → ℝ) :
    dot3 (k • u) v = k * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem parallel_shadow_of_nonorthogonal_tests (u f p w : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (huY : dot3 axisY u = 0) (hpY : dot3 axisY p = 0)
    (hfu : dot3 f u = 0) (hpf : dot3 p f ≠ 0)
    (hwu : dot3 w u = 0) (hpw : dot3 p w = 0) :
    w = w 1 • axisY := by
  let e := p - dot3 p u • u
  have hEu : dot3 e u = 0 := by
    change dot3 u u = 1 at hu
    simp only [e, dot3_sub_left, dot3_smul_left, hu, mul_one, sub_self]
  have hEY : dot3 axisY e = 0 := by
    rw [dot3_swap axisY e]
    simp only [e, dot3_sub_left, dot3_smul_left, dot3_swap p axisY, dot3_swap u axisY,
      hpY, huY, mul_zero, sub_zero]
  have hEw : dot3 e w = 0 := by
    rw [dot3_swap w u] at hwu
    simp only [e, dot3_sub_left, dot3_smul_left, hpw, hwu, mul_zero, sub_zero]
  have hne : normSq3 e ≠ 0 := by
    intro hz
    have he := normSq3_eq_zero_imp_eq_zero e hz
    have h := congrArg (fun q => dot3 q f) he
    rw [dot3_swap f u] at hfu
    simp only [e, dot3_sub_left, dot3_smul_left, hfu, mul_zero, sub_zero] at h
    apply hpf
    simpa [dot3] using h
  exact parallel_shadow_of_two_axis_tests u e w hu hne huY hEY hEu hwu hEw

private def cartanZCoefficient (F : TwoAngleKak) : ℝ :=
  Real.sin (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F)

private def cartanTransverseAxis (F : TwoAngleKak) : Fin 3 → ℝ :=
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  (blochRot (TwoAngleKak.VM F)ᴴ).mulVec
    ![-z 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F),
       z 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F), 0]

private theorem weightedTraceAxis_split (F : TwoAngleKak) (x : ℝ) :
    TwoAngleKak.weightedTraceAxis F x =
      cartanZCoefficient F • inputAxis F + x • cartanTransverseAxis F := by
  simp only [TwoAngleKak.weightedTraceAxis, cartanZCoefficient, inputAxis, cartanTransverseAxis,
    ← Matrix.mulVec_add, ← Matrix.mulVec_smul]
  congr 1
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [axisZ, fin3_vec_2] <;> ring

private theorem transverse_axis_orth_input (F : TwoAngleKak) :
    dot3 (cartanTransverseAxis F) (inputAxis F) = 0 := by
  have hU := TwoAngleKak.vM F
  have hAdjU : (TwoAngleKak.VM F)ᴴᴴ * (TwoAngleKak.VM F)ᴴ = 1 ∧
      (TwoAngleKak.VM F)ᴴ * (TwoAngleKak.VM F)ᴴᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using ⟨hU.2, hU.1⟩
  simp only [cartanTransverseAxis, inputAxis, blochRot_dot _ hAdjU]
  simp [dot3, axisZ, fin3_vec_2]

private theorem cartanZCoefficient_pos (F : TwoAngleKak) : 0 < cartanZCoefficient F := by
  apply mul_pos _ (TwoAngleKak.sin_y_pos F)
  exact Real.sin_pos_of_pos_of_lt_pi
    (by linarith [TwoAngleKak.cy_pos F, TwoAngleKak.cy_le F])
    (by linarith [TwoAngleKak.cx_le F, Real.pi_pos])

private theorem weightedTraceAxis_shadow_orth (F : TwoAngleKak)
    (a b c : ℝ) (hc : c ≠ a * b) (x : ℝ)
    (h : partialTraceRight (localLiftA (TwoAngleKak.gate F) *
      (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate F))ᴴ) = 0) :
    dot3 axisY (TwoAngleKak.weightedTraceAxis F x) = 0 := by
  obtain ⟨hI, hZ⟩ := caseC_diagonal_depth1_trace_tests a b c hc _ h
  have hz := (TwoAngleKak.diagonal_bias_data F a b c hc h).1
  have hAff : partialTraceM2 (TwoAngleKak.gate F *
      (((1 : CMatrix Qubit Qubit) + (x : ℂ) • pauliZ) ⊗ₖ pauliVec axisY) *
        (TwoAngleKak.gate F)ᴴ) = 0 := by
    simp only [pauli_axis_y, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_add, partialTraceM2_smul,
      hI, hZ, smul_zero, add_zero]
  exact flip_dot_zero (TwoAngleKak.weighted_axis_orth F x hz axisY hAff)

private theorem correlation_axis_of_bias_weight
    (a b c : ℝ) (ha : 0 < a) (hbc : 0 ≤ b * c) (hc : c ≠ a * b)
    (G H : TwoAngleKak)
    (hGY : dot3 axisY (outputAxis G) = 0)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hHAnn := hSwap _ (genByLocal_siteA hh)
  have hz := (TwoAngleKak.diagonal_bias_data H b a c hc' hHAnn).1
  obtain ⟨hWeighted, hCorrelation, _, hPerp⟩ := diagonal_word_trace_tests a b c hc G H
    (hAnn _ (genByLocal_siteA hg)) (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  let f := TwoAngleKak.weightedTraceAxis H b
  let p := TwoAngleKak.weightedTraceAxis H (c / a)
  have hfu : dot3 f (outputAxis G) = 0 :=
    TwoAngleKak.weighted_axis_orth H b hz _ hWeighted
  have hpw : dot3 p (correlationAxis G) = 0 :=
    weighted_axis_orth_of_trace H a c ha.ne' hz _ hCorrelation
  have hpf : dot3 p f ≠ 0 := by
    let k := cartanZCoefficient H
    let l := cartanTransverseAxis H
    let n := inputAxis H
    have hnl : dot3 n l = 0 := flip_dot_zero (transverse_axis_orth_input H)
    have hln : dot3 l n = 0 := transverse_axis_orth_input H
    have hnn : dot3 n n = 1 := inputAxis_norm H
    have hll : 0 ≤ dot3 l l := by
      simp only [dot3]
      nlinarith only [sq_nonneg (l 0), sq_nonneg (l 1), sq_nonneg (l 2)]
    have hp : p = k • n + (c / a) • l := weightedTraceAxis_split H _
    have hf : f = k • n + b • l := weightedTraceAxis_split H _
    rw [hp, hf, dot3_add_left, dot3_smul_left, dot3_smul_left,
      dot3_swap n, dot3_swap l, dot3_add_left, dot3_smul_left,
      dot3_smul_left, dot3_add_left, dot3_smul_left, dot3_smul_left,
      hln, hnl, hnn]
    simp only [mul_zero, mul_one, add_zero, zero_add]
    have hTerm : 0 ≤ (c / a) * (b * dot3 l l) := by
      calc
        _ = (b * c / a) * dot3 l l := by ring
        _ ≥ 0 := mul_nonneg (div_nonneg hbc ha.le) hll
    exact (add_pos_of_pos_of_nonneg (mul_pos (cartanZCoefficient_pos H)
      (cartanZCoefficient_pos H)) hTerm).ne'
  exact parallel_shadow_of_nonorthogonal_tests (outputAxis G) f p (correlationAxis G)
    (outputAxis_norm G) hGY (weightedTraceAxis_shadow_orth H b a c hc' (c / a) hHAnn)
    hfu hpf hPerp hpw

private theorem sign_of_unit_scaling (u v : Fin 3 → ℝ) (hu : normSq3 u = 1)
    (hv : normSq3 v = 1) (r : ℝ) (h : v = r • u) : IsSign r := by
  rw [h] at hv
  change dot3 u u = 1 at hu
  simp only [normSq3, dot3_smul_left, dot3_swap u (r • u), mul_one, hu] at hv
  have hz : (r - 1) * (r + 1) = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp (fun e => by linarith)

private theorem planar_sign_of_det_zero (p q : Fin 3 → ℝ) (hp : normSq3 p = 1)
    (hq : normSq3 q = 1) (hp₂ : p 2 = 0) (hq₂ : q 2 = 0)
    (hd : p 0 * q 1 - p 1 * q 0 = 0) : ∃ r : ℝ, IsSign r ∧ q = r • p := by
  have he : dot3 p q ^ 2 = 1 := by
    simp only [normSq3, dot3, hp₂, hq₂, mul_zero, add_zero] at hp hq ⊢
    linear_combination (q 0 * q 0 + q 1 * q 1) * hp + hq -
      (p 0 * q 1 - p 1 * q 0) * hd
  have e := unit_parallel_of_dot_sq_eq_one p q hp hq he
  exact ⟨dot3 p q, sign_of_unit_scaling p q hp hq _ e, e⟩

private theorem undo_bloch_rotation (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (v w : Fin 3 → ℝ) (r : ℝ)
    (h : (blochRot U).mulVec v = r • w) :
    v = r • (blochRot Uᴴ).mulVec w := by
  have he := congrArg ((blochRot Uᴴ).mulVec) h
  rwa [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal _ hU).1,
    Matrix.one_mulVec, Matrix.mulVec_smul, ← blochRot_conjTranspose] at he

private theorem scale_eq_of_scaled_eq {p m : Fin 3 → ℝ} {k l : ℝ}
    (hk : k ≠ 0) (h : k • m = l • p) :
    m = (k⁻¹ * l) • p := by
  have he := congrArg (fun v : Fin 3 → ℝ => k⁻¹ • v) h
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using he

private theorem nonmaximal_plane_alignment (cx cy : ℝ)
    (hy : 0 < cy) (hyx : cy ≤ cx) (hx : cx ≤ Real.pi / 4) (hy' : cy < Real.pi / 4)
    (p q m n : Fin 3 → ℝ)
    (hp : normSq3 p = 1) (hq : normSq3 q = 1)
    (hm : normSq3 m = 1) (hn : normSq3 n = 1)
    (hp₂ : p 2 = 0) (hq₂ : q 2 = 0)
    (r s : ℝ)
    (hpW : ![p 0 * Real.sin (2 * cy), p 1 * Real.sin (2 * cx), 0] = r • n)
    (hqW : ![q 0 * Real.sin (2 * cy), q 1 * Real.sin (2 * cx), 0] = s • m)
    (hpD : p 0 * Real.cos (2 * cx) * Real.sin (2 * cy) * m 1 =
      p 1 * Real.sin (2 * cx) * Real.cos (2 * cy) * m 0)
    (hqD : q 0 * Real.cos (2 * cx) * Real.sin (2 * cy) * n 1 =
      q 1 * Real.sin (2 * cx) * Real.cos (2 * cy) * n 0) :
    (cx = cy ∨ p 0 * p 1 = 0) ∧ ∃ e f t : ℝ, IsSign e ∧ IsSign f ∧ IsSign t ∧
      m = e • p ∧ n = f • p ∧ q = t • p := by
  let S := Real.sin (2 * cx)
  let T := Real.sin (2 * cy)
  let U := Real.cos (2 * cx)
  let V := Real.cos (2 * cy)
  have hS : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hT : 0 < T := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hU : 0 ≤ U := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hV : 0 < V := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hp₀ : p 0 * T = r * n 0 := congrFun hpW 0
  have hp₁ : p 1 * S = r * n 1 := congrFun hpW 1
  have hq₀ : q 0 * T = s * m 0 := congrFun hqW 0
  have hq₁ : q 1 * S = s * m 1 := congrFun hqW 1
  change p 0 * U * T * m 1 = p 1 * S * V * m 0 at hpD
  change q 0 * U * T * n 1 = q 1 * S * V * n 0 at hqD
  have h₁ : p 0 * q 1 * U = p 1 * q 0 * V := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 0 * q 1 * U - p 1 * q 0 * V) * (S * T) = 0 by
      linear_combination p 0 * U * T * hq₁ - p 1 * S * V * hq₀ + s * hpD)).resolve_right
      (mul_ne_zero hS.ne' hT.ne')
  have h₂ : p 1 * q 0 * U = p 0 * q 1 * V := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 1 * q 0 * U - p 0 * q 1 * V) * (S * T) = 0 by
      linear_combination q 0 * U * T * hp₁ - q 1 * S * V * hp₀ + r * hqD)).resolve_right
      (mul_ne_zero hS.ne' hT.ne')
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hp₀ hp₁
    have e₀ := (mul_eq_zero.mp hp₀).resolve_right hT.ne'
    have e₁ := (mul_eq_zero.mp hp₁).resolve_right hS.ne'
    simp [normSq3, dot3, e₀, e₁, hp₂] at hp
  have hs : s ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hq₀ hq₁
    have e₀ := (mul_eq_zero.mp hq₀).resolve_right hT.ne'
    have e₁ := (mul_eq_zero.mp hq₁).resolve_right hS.ne'
    simp [normSq3, dot3, e₀, e₁, hq₂] at hq
  have hAxis : cx = cy ∨ (p 0 = 0 ∧ q 0 = 0) ∨ (p 1 = 0 ∧ q 1 = 0) := by
    by_cases he : cx = cy
    · exact Or.inl he
    right
    have hlt : U < V := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith)
      (by linarith) (by linarith [lt_of_le_of_ne hyx (Ne.symm he)])
    have hDiff : U * U - V * V ≠ 0 :=
      (sub_neg.mpr (mul_self_lt_mul_self hU hlt)).ne
    have hP : p 0 * q 1 = 0 := (mul_eq_zero.mp (show p 0 * q 1 * (U * U - V * V) = 0 by
      linear_combination U * h₁ + V * h₂)).resolve_right hDiff
    have hQ : p 1 * q 0 = 0 := (mul_eq_zero.mp (show p 1 * q 0 * (U * U - V * V) = 0 by
      linear_combination U * h₂ + V * h₁)).resolve_right hDiff
    by_cases hp₀z : p 0 = 0
    · have hp₁n : p 1 ≠ 0 := by
        intro e
        simp [normSq3, dot3, hp₀z, e, hp₂] at hp
      exact Or.inl ⟨hp₀z, (mul_eq_zero.mp hQ).resolve_left hp₁n⟩
    · have hq₁z := (mul_eq_zero.mp hP).resolve_left hp₀z
      have hq₀n : q 0 ≠ 0 := by
        intro e
        simp [normSq3, dot3, e, hq₁z, hq₂] at hq
      exact Or.inr ⟨(mul_eq_zero.mp hQ).resolve_right hq₀n, hq₁z⟩
  have hd : p 0 * q 1 - p 1 * q 0 = 0 := by
    rcases hAxis with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · have hUV : U = V := by simp only [U, V, e]
      rw [hUV] at h₁
      exact (mul_eq_zero.mp (show (p 0 * q 1 - p 1 * q 0) * V = 0 by
        linear_combination h₁)).resolve_right hV.ne'
    · simp [e, e']
    · simp [e, e']
  obtain ⟨t, ht, htEq⟩ := planar_sign_of_det_zero p q hp hq hp₂ hq₂ hd
  have hW : ∃ k : ℝ,
      ![p 0 * T, p 1 * S, 0] = k • p ∧ ![q 0 * T, q 1 * S, 0] = k • q := by
    rcases hAxis with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · have hST : S = T := by simp only [S, T, e]
      refine ⟨T, ?_, ?_⟩ <;> ext i <;>
        rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [hST, hp₂, hq₂, fin3_vec_2, mul_comm]
    · refine ⟨S, ?_, ?_⟩ <;> ext i <;>
        rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [e, e', hp₂, hq₂, fin3_vec_2, mul_comm]
    · refine ⟨T, ?_, ?_⟩ <;> ext i <;>
        rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [e, e', hp₂, hq₂, fin3_vec_2, mul_comm]
  obtain ⟨k, hkP, hkQ⟩ := hW
  have he := scale_eq_of_scaled_eq hs (hqW.symm.trans hkQ)
  have he' : m = ((s⁻¹ * k) * t) • p := by rwa [htEq, smul_smul] at he
  have hf := scale_eq_of_scaled_eq hr (hpW.symm.trans hkP)
  refine ⟨hAxis.imp id ?_, (s⁻¹ * k) * t, r⁻¹ * k, t,
    sign_of_unit_scaling p m hp hm _ he', sign_of_unit_scaling p n hp hn _ hf, ht, he', hf, htEq⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]

private theorem cartan_fixes_planar_tensor (cx cy : ℝ) (p : Fin 3 → ℝ)
    (hp : p 2 = 0) (hAxis : cx = cy ∨ p 0 * p 1 = 0) :
    kakCore cx cy 0 * (pauliVec p ⊗ₖ pauliVec p) * (kakCore cx cy 0)ᴴ =
      pauliVec p ⊗ₖ pauliVec p := by
  let K := kakCore cx cy 0
  let A := pauliX ⊗ₖ pauliX
  let B := pauliY ⊗ₖ pauliY
  let C := pauliX ⊗ₖ pauliY + pauliY ⊗ₖ pauliX
  have hpEq : pauliVec p ⊗ₖ pauliVec p =
      ((p 0 : ℂ) ^ 2) • A + ((p 1 : ℂ) ^ 2) • B +
        ((p 0 : ℂ) * (p 1 : ℂ)) • C := by
    simp only [pauliVec, hp, Complex.ofReal_zero, zero_smul, add_zero, A, B, C,
      Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, smul_add, pow_two, mul_comm (p 1 : ℂ)]
    abel
  have hA : K * A * Kᴴ = A := kakCore_0_conj_XX cx cy
  have hB : K * B * Kᴴ = B := kakCore_0_conj_YY cx cy
  rw [hpEq]
  change K * _ * Kᴴ = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA, hB]
  rcases hAxis with hxy | hCross
  · have he : K * C * Kᴴ = C := by
      dsimp only [K, C]
      rw [Matrix.mul_add, Matrix.add_mul, kakCore_0_conj_XY, kakCore_0_conj_YX, hxy]
      have hTrig : (Real.cos (2 * cy) : ℂ) * (Real.cos (2 * cy) : ℂ) +
          (Real.sin (2 * cy) : ℂ) * (Real.sin (2 * cy) : ℂ) = 1 := by
        exact_mod_cast (by nlinarith only [Real.sin_sq_add_cos_sq (2 * cy)] :
          Real.cos (2 * cy) * Real.cos (2 * cy) + Real.sin (2 * cy) * Real.sin (2 * cy) = 1)
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (((pauliX ⊗ₖ pauliY) i j) + ((pauliY ⊗ₖ pauliX) i j)) * hTrig
    rw [he]
  · have hz : (p 0 : ℂ) * (p 1 : ℂ) = 0 := by exact_mod_cast hCross
    simp only [hz, zero_smul]

/-- A local gate takes the signed matter–mediator Pauli product into its own line. -/
def PreservesZY (g : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : Prop :=
  ∃ s : ℝ, IsSign s ∧ g * (pauliZ ⊗ₖ pauliY) * gᴴ = (s : ℂ) • (pauliZ ⊗ₖ pauliY)

private theorem signed_product_of_cartan_frame (F : TwoAngleKak)
    (p q m n : Fin 3 → ℝ)
    (hp : p = (blochRot (TwoAngleKak.VA F)).mulVec axisZ)
    (hq : q = (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ)
    (hm : m = (blochRot (TwoAngleKak.VM F)).mulVec axisY)
    (hn : n = (blochRot (TwoAngleKak.UM F)ᴴ).mulVec axisY)
    (hp₂ : p 2 = 0) (hq₂ : q 2 = 0)
    (r s : ℝ)
    (hpW : ![p 0 * Real.sin (2 * TwoAngleKak.cy F),
      p 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = r • n)
    (hqW : ![q 0 * Real.sin (2 * TwoAngleKak.cy F),
      q 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = s • m)
    (hpD : p 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * m 1 =
      p 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * m 0)
    (hqD : q 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * n 1 =
      q 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * n 0) :
    PreservesZY (TwoAngleKak.gate F) := by
  have hUA := TwoAngleKak.uA F
  have hUM := TwoAngleKak.uM F
  have hUA' : (TwoAngleKak.UA F)ᴴᴴ * (TwoAngleKak.UA F)ᴴ = 1 ∧
      (TwoAngleKak.UA F)ᴴ * (TwoAngleKak.UA F)ᴴᴴ = 1 := by simpa using ⟨hUA.2, hUA.1⟩
  have hUM' : (TwoAngleKak.UM F)ᴴᴴ * (TwoAngleKak.UM F)ᴴ = 1 ∧
      (TwoAngleKak.UM F)ᴴ * (TwoAngleKak.UM F)ᴴᴴ = 1 := by simpa using ⟨hUM.2, hUM.1⟩
  have hY : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  have hpN : normSq3 p = 1 := by
    rw [hp]; exact (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
  have hqN : normSq3 q = 1 := by rw [hq]; exact (blochRot_dot _ hUA' _ _).trans axisZ_norm
  have hmN : normSq3 m = 1 := by rw [hm]; exact (blochRot_dot _ (TwoAngleKak.vM F) _ _).trans hY
  have hnN : normSq3 n = 1 := by rw [hn]; exact (blochRot_dot _ hUM' _ _).trans hY
  have hVA : TwoAngleKak.VA F * pauliZ * (TwoAngleKak.VA F)ᴴ = pauliVec p := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot _ (TwoAngleKak.vA F), hp]
  have hVM : TwoAngleKak.VM F * pauliY * (TwoAngleKak.VM F)ᴴ = pauliVec m := by
    rw [← pauli_axis_y, conj_pauliVec_eq_blochRot _ (TwoAngleKak.vM F), hm]
  by_cases hy : TwoAngleKak.cy F = Real.pi / 4
  · have hx : TwoAngleKak.cx F = Real.pi / 4 := le_antisymm (TwoAngleKak.cx_le F)
      (hy ▸ TwoAngleKak.cy_le F)
    have hπ : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hpW' : p = r • n := by
      rw [← hpW]
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hx, hy, hπ, hp₂, fin3_vec_2]
    have hqW' : q = s • m := by
      rw [← hqW]
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hx, hy, hπ, hq₂, fin3_vec_2]
    have hr := sign_of_unit_scaling n p hnN hpN r hpW'
    have hs := sign_of_unit_scaling m q hmN hqN s hqW'
    have hm₂ : m 2 = 0 := by
      have h := congrFun hqW' 2
      simp [hq₂, hs.ne_zero] at h
      exact h
    have hvM : (blochRot (TwoAngleKak.UM F)).mulVec p = r • axisY := by
      rw [hpW', hn, Matrix.mulVec_smul, blochRot_conjTranspose, Matrix.mulVec_mulVec,
        (blochRot_orthogonal _ hUM).2, Matrix.one_mulVec]
    have hvA : (blochRot (TwoAngleKak.UA F)).mulVec m = s • axisZ :=
      rotated_adjoint_axis _ hUA axisZ m s hs (hq.symm.trans hqW')
    refine ⟨s * r, ?_, ?_⟩
    · rcases hr with e | e <;> rcases hs with f | f <;> norm_num [e, f, IsSign]
    · rw [TwoAngleKak.conj, hVA, hVM, hx, hy, (kIswap_conj_pauliVec_xy p m hp₂ hm₂).2.1,
        frame_output_kronecker, conj_pauliVec_eq_blochRot _ hUA, conj_pauliVec_eq_blochRot _ hUM,
        hvA, hvM, pauliVec_smul, pauliVec_smul, pauli_axis_y, pauli_axis_z,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul]
  · have hy' := lt_of_le_of_ne ((TwoAngleKak.cy_le F).trans (TwoAngleKak.cx_le F)) hy
    obtain ⟨hAxis, e, f, t, he, hf, ht, hmP, hnP, hqP⟩ :=
      nonmaximal_plane_alignment _ _ (TwoAngleKak.cy_pos F) (TwoAngleKak.cy_le F)
        (TwoAngleKak.cx_le F) hy' p q m n hpN hqN hmN hnN hp₂ hq₂ r s hpW hqW hpD hqD
    have hvA := rotated_adjoint_axis _ hUA axisZ p t ht (hq.symm.trans hqP)
    have hvM := rotated_adjoint_axis _ hUM axisY p f hf (hn.symm.trans hnP)
    refine ⟨e * (t * f), ?_, ?_⟩
    · rcases he with u | u <;> rcases hf with v | v <;> rcases ht with w | w <;>
        norm_num [u, v, w, IsSign]
    · rw [TwoAngleKak.conj, hVA, hVM, hmP, pauliVec_smul, Matrix.kronecker_smul,
        Matrix.mul_smul, Matrix.smul_mul, cartan_fixes_planar_tensor _ _ p hp₂ hAxis,
        Matrix.mul_smul, Matrix.smul_mul,
        frame_output_kronecker, conj_pauliVec_eq_blochRot _ hUA, conj_pauliVec_eq_blochRot _ hUM,
        hvA, hvM, pauliVec_smul, pauliVec_smul, pauli_axis_z, pauli_axis_y,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul,
        Complex.ofReal_mul, Complex.ofReal_mul]
      rw [mul_assoc]

private def CartanDualData (F : TwoAngleKak) : Prop :=
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM F)).mulVec axisY
  z 2 = 0 ∧
    z 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * m 1 =
      z 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * m 0

private theorem preserves_zy_of_correlations (F : TwoAngleKak)
    (hF : CartanDualData F) (hF' : CartanDualData (TwoAngleKak.adj F))
    (hCorr : correlationAxis F = correlationAxis F 1 • axisY)
    (hCorr' : correlationAxis (TwoAngleKak.adj F) =
      correlationAxis (TwoAngleKak.adj F) 1 • axisY) :
    PreservesZY (TwoAngleKak.gate F) := by
  let p := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let q := (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM F)).mulVec axisY
  let n := (blochRot (TwoAngleKak.UM F)ᴴ).mulVec axisY
  let F' := TwoAngleKak.adj F
  let r := correlationAxis F 1
  let s := -(correlationAxis F' 1)
  obtain ⟨hp₂, hpD⟩ := hF
  obtain ⟨hq₂', hqD'⟩ := hF'
  have hqEq : (blochRot (TwoAngleKak.VA F')).mulVec axisZ = -q := adj_matter_axis F hq₂'
  have hq₂ : q 2 = 0 := by
    rw [hqEq, Pi.neg_apply, neg_eq_zero] at hq₂'
    exact hq₂'
  have hpW : ![p 0 * Real.sin (2 * TwoAngleKak.cy F),
      p 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = r • n :=
    undo_bloch_rotation _ (TwoAngleKak.uM F) _ axisY r hCorr
  have hqW' := undo_bloch_rotation _ (TwoAngleKak.uM F') _ axisY (correlationAxis F' 1) hCorr'
  change ![(blochRot (TwoAngleKak.VA F')).mulVec axisZ 0 * Real.sin (2 * TwoAngleKak.cy F),
    (blochRot (TwoAngleKak.VA F')).mulVec axisZ 1 * Real.sin (2 * TwoAngleKak.cx F), 0] =
    correlationAxis F' 1 • (blochRot (TwoAngleKak.VM F)ᴴᴴ).mulVec axisY at hqW'
  rw [hqEq, Matrix.conjTranspose_conjTranspose] at hqW'
  have hqW : ![q 0 * Real.sin (2 * TwoAngleKak.cy F),
      q 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = s • m := by
    ext i
    have h := congrFun hqW' i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simpa [s, m, fin3_vec_2, neg_mul] using congrArg Neg.neg h
  change (blochRot (TwoAngleKak.VA F')).mulVec axisZ 0 *
      Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * n 1 =
      (blochRot (TwoAngleKak.VA F')).mulVec axisZ 1 *
        Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * n 0 at hqD'
  have hqD : q 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * n 1 =
      q 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * n 0 := by
    simpa only [hqEq, Pi.neg_apply, neg_mul, neg_inj] using hqD'
  exact signed_product_of_cartan_frame F p q m n rfl rfl rfl rfl hp₂ hq₂ r s hpW hqW hpD hqD

/-- A positive bias on the active arm and a nonnegative product of the
opposite bias with the correlation force preservation of the signed
(Zotimes Y) Pauli product in an opposite Case C pair. -/
theorem caseC_case2b_preservesZY_of_bias_weight
    (a b c : ℝ) (ha : 0 < a) (hbc : 0 ≤ b * c) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨G, rfl⟩ := TwoAngleKak.diagonal_frames_for g hgU hgC a b c hc
    (hAnn _ (genByLocal_siteA hg))
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h hhU hhC b a c hc'
    (hSwap _ (genByLocal_siteA hh))
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hGAa _ hg
  have hG := hAnn _ (genByLocal_siteA hg)
  have hG' := hAnn _ (genByLocal_siteA hg')
  have hOut : dot3 axisY (outputAxis G) = 0 :=
    TwoAngleKak.output_axis_orth_shadow G a b c hc hG'
  have hIn : dot3 axisY (outputAxis (TwoAngleKak.adj G)) = 0 :=
    (dot_axisZ_eq G axisY).trans (TwoAngleKak.diagonal_bias_data G a b c hc hG).2.1
  obtain ⟨hz, _, hd⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, hd'⟩ := TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj G) a b c hc hG'
  exact preserves_zy_of_correlations G ⟨hz, hd⟩ ⟨hz', hd'⟩
    (correlation_axis_of_bias_weight a b c ha hbc hc G H hOut GA GB hg hh hAnn)
    (correlation_axis_of_bias_weight a b c ha hbc hc (TwoAngleKak.adj G) H hIn
      GA GB hg' hh hAnn)

private theorem sign_mul {r s : ℝ} (hr : IsSign r) (hs : IsSign s) : IsSign (r * s) := by
  rcases hr with h | h <;> rcases hs with e | e <;> norm_num [h, e, IsSign]

private theorem preservesZY_mul {g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)}
    (hg : PreservesZY g) (hh : PreservesZY h) : PreservesZY (g * h) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨s, hs, hh⟩ := hh
  refine ⟨s * r, sign_mul hs hr, ?_⟩
  calc
    (g * h) * (pauliZ ⊗ₖ pauliY) * (g * h)ᴴ =
        g * (h * (pauliZ ⊗ₖ pauliY) * hᴴ) * gᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (s : ℂ) • (g * (pauliZ ⊗ₖ pauliY) * gᴴ) := by
      rw [hh, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [hg, smul_smul, Complex.ofReal_mul]

private theorem preservesZY_adj {g : CMatrix (Qubit × Qubit) (Qubit × Qubit)}
    (hU : gᴴ * g = 1) (hg : PreservesZY g) : PreservesZY gᴴ := by
  obtain ⟨r, hr, hg⟩ := hg
  let Q := pauliZ ⊗ₖ pauliY
  change g * Q * gᴴ = (r : ℂ) • Q at hg
  have hBack : Q = (r : ℂ) • (gᴴ * Q * g) := by
    calc
      Q = (gᴴ * g) * Q * (gᴴ * g) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = gᴴ * (g * Q * gᴴ) * g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨r, hr, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  have hSq : (r : ℂ) * (r : ℂ) = 1 := by exact_mod_cast hr.sq
  simpa only [smul_smul, hSq, one_smul] using (congrArg ((r : ℂ) • ·) hBack).symm

private theorem genByLocal_subset
    {GA GB AA BB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit))}
    (hA : AA ⊆ GA) (hB : BB ⊆ GB)
    {W : CMatrix (Whole Qubit) (Whole Qubit)} (hW : GenByLocal AA BB W) :
    GenByLocal GA GB W := by
  induction hW with
  | one => exact GenByLocal.one
  | mul_siteA hg _ ih => exact GenByLocal.mul_siteA (hA hg) ih
  | mul_siteB hh _ ih => exact GenByLocal.mul_siteB (hB hh) ih

private theorem genByLocal_preservesZZY
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hA : ∀ g ∈ GA, PreservesZY g) (hB : ∀ h ∈ GB, PreservesZY h)
    {W : CMatrix (Whole Qubit) (Whole Qubit)} (hW : GenByLocal GA GB W) :
    ∃ s : ℝ, IsSign s ∧
      W * ((pauliZ ⊗ₖ pauliZ) ⊗ₖ pauliY) * Wᴴ =
        (s : ℂ) • ((pauliZ ⊗ₖ pauliZ) ⊗ₖ pauliY) := by
  let Q := (pauliZ ⊗ₖ pauliZ) ⊗ₖ pauliY
  change ∃ s : ℝ, IsSign s ∧ W * Q * Wᴴ = (s : ℂ) • Q
  have hA' (g) (hg : g ∈ GA) :
      ∃ s : ℝ, IsSign s ∧ localLiftA g * Q * (localLiftA g)ᴴ = (s : ℂ) • Q := by
    obtain ⟨s, hs, he⟩ := hA g hg
    refine ⟨s, hs, ?_⟩
    rw [show Q = embedAM pauliZ (pauliZ ⊗ₖ pauliY) by rw [embedAM_kronecker],
      localLiftA_conj_embedAM, he, embedAM_smul]
  have hB' (h) (hh : h ∈ GB) :
      ∃ s : ℝ, IsSign s ∧ localLiftB h * Q * (localLiftB h)ᴴ = (s : ℂ) • Q := by
    obtain ⟨s, hs, he⟩ := hB h hh
    refine ⟨s, hs, ?_⟩
    rw [show Q = embedBM pauliZ (pauliZ ⊗ₖ pauliY) by rw [embedBM_kronecker],
      localLiftB_conj_embedBM, he, embedBM_smul]
  have hCombine (V U : CMatrix (Whole Qubit) (Whole Qubit)) (r s : ℝ)
      (hr : U * Q * Uᴴ = (r : ℂ) • Q) (hs : V * Q * Vᴴ = (s : ℂ) • Q) :
      (V * U) * Q * (V * U)ᴴ = ((r * s : ℝ) : ℂ) • Q := by
    calc
      _ = V * (U * Q * Uᴴ) * Vᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hr, Matrix.mul_smul, Matrix.smul_mul, hs, smul_smul, Complex.ofReal_mul]
  induction hW with
  | one => exact ⟨1, Or.inl rfl, by simp⟩
  | mul_siteA hg _ ih =>
    obtain ⟨r, hr, er⟩ := ih
    obtain ⟨s, hs, es⟩ := hA' _ hg
    exact ⟨r * s, sign_mul hr hs, hCombine _ _ r s er es⟩
  | mul_siteB hh _ ih =>
    obtain ⟨r, hr, er⟩ := ih
    obtain ⟨s, hs, es⟩ := hB' _ hh
    exact ⟨r * s, sign_mul hr hs, hCombine _ _ r s er es⟩

/-- On alphabets preserving the signed (Zotimes Y) products, the full
word annihilation test is independent of the (Zotimes Z) correlation. -/
theorem genByLocal_diagonal_annihilation_change_correlation
    (a b c c' : ℝ) (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hA : ∀ g ∈ GA, PreservesZY g) (hB : ∀ h ∈ GB, PreservesZY h)
    {W : CMatrix (Whole Qubit) (Whole Qubit)} (hW : GenByLocal GA GB W)
    (hAnn : partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    partialTraceRight (W * (omegaDiag a b c' ⊗ₖ pauliY) * Wᴴ) = 0 := by
  obtain ⟨s, _, hs⟩ := genByLocal_preservesZZY GA GB hA hB hW
  have hZero : partialTraceRight (((pauliZ ⊗ₖ pauliZ) ⊗ₖ pauliY) :
      CMatrix (Whole Qubit) (Whole Qubit)) = 0 := by
    ext i j
    simp [partialTraceRight, Matrix.kroneckerMap_apply, Fin.sum_univ_two, pauliY]
  have hEq : omegaDiag a b c' = omegaDiag a b c +
      (((c' - c) / 4 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    simp only [omegaDiag, smul_add, smul_smul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    module
  rw [hEq]
  simp only [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_add_qubit, partialTraceRight_smul_qubit,
    hAnn, hs, hZero, smul_zero, add_zero]

/-- Restrict a tested opposite Case C pair to the signed-product part of
each alphabet. The resulting adjoint- and multiplication-closed alphabets
contain the original gates and also pass the exact product-state test. -/
theorem caseC_case2b_nonnegative_pair_to_case1b
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 ≤ c) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let AA : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GA | PreservesZY k}
    let BB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GB | PreservesZY k}
    g ∈ AA ∧ h ∈ BB ∧
      (∀ k ∈ AA, kᴴ ∈ AA) ∧ (∀ k ∈ BB, kᴴ ∈ BB) ∧
      (∀ k ∈ AA, ∀ l ∈ AA, k * l ∈ AA) ∧ (∀ k ∈ BB, ∀ l ∈ BB, k * l ∈ BB) ∧
      (∀ W, GenByLocal AA BB W →
        partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) := by
  intro AA BB
  have hG := caseC_case2b_preservesZY_of_bias_weight a b c ha (mul_nonneg hb.le hc₀) hc
    GA GB hAa g h hg hh (hAu g hg) (hBu h hh) hgC hhC hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hH := caseC_case2b_preservesZY_of_bias_weight b a c hb (mul_nonneg ha.le hc₀) hc'
    GB GA hBa h g hh hg (hBu h hh) (hAu g hg) hhC hgC hSwap
  refine ⟨⟨hg, hG⟩, ⟨hh, hH⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k ⟨hk, hZ⟩
    exact ⟨hAa k hk, preservesZY_adj (hAu k hk).1 hZ⟩
  · rintro k ⟨hk, hZ⟩
    exact ⟨hBa k hk, preservesZY_adj (hBu k hk).1 hZ⟩
  · rintro k ⟨hk, hZ⟩ l ⟨hl, hL⟩
    exact ⟨hAm k hk l hl, preservesZY_mul hZ hL⟩
  · rintro k ⟨hk, hZ⟩ l ⟨hl, hL⟩
    exact ⟨hBm k hk l hl, preservesZY_mul hZ hL⟩
  · intro W hW
    apply genByLocal_diagonal_annihilation_change_correlation a b c _ AA BB
      (fun _ hk => hk.2) (fun _ hl => hl.2) hW
    exact hAnn W (genByLocal_subset (fun _ hk => hk.1) (fun _ hl => hl.1) hW)

open private case1b_probe_at_siteA TwoAngleKak.case1b_data
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem cartan_dual_of_product_trace (F : TwoAngleKak)
    (a : ℝ) (ha : a ≠ 0)
    (hm : (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0)
    (h : partialTraceM2 (TwoAngleKak.gate F *
      ((1 + pauliVec (a • axisZ)) ⊗ₖ pauliVec axisY) * (TwoAngleKak.gate F)ᴴ) = 0) :
    CartanDualData F := by
  obtain ⟨hZ, hLaw⟩ := TwoAngleKak.case1b_data F a h
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM F)).mulVec axisY
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hZ
  change traceKernelLaw (TwoAngleKak.cx F) (TwoAngleKak.cy F)
    ((blochRot (TwoAngleKak.VA F)).mulVec (a • axisZ)) m at hLaw
  simp only [traceKernelLaw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, show m 2 = 0 from hm,
    zero_mul, zero_add] at hLaw
  refine ⟨(mul_eq_zero.mp hZ).resolve_left ha, sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (show a * (z 0 * Real.cos (2 * TwoAngleKak.cx F) *
      Real.sin (2 * TwoAngleKak.cy F) * m 1 -
      z 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * m 0) = 0 by
    dsimp only [z]
    linear_combination hLaw)).resolve_left ha

/-- The mixed arm in the product-state case preserves the signed
(Zotimes Y) product. The opposite bias may reach purity. -/
theorem caseC_case1b_mixed_preservesZY
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hy, hyx, hx, hU, he, hData⟩ :=
    caseC_case1b_mixed_correlation_axis a b ha ha' hb GA GB hAa g h hg hh hgU hhU hgC hhC hAnn
  let F := TwoAngleKak.mk θ cx cy UA UM VA VM (hU _ (by simp)) (hU _ (by simp))
    (hU _ (by simp)) (hU _ (by simp)) hy hyx hx
  change g = TwoAngleKak.gate F at he
  subst g
  let F' := TwoAngleKak.adj F
  have hg' : TwoAngleKak.gate F' ∈ GA := by
    dsimp only [F']
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  obtain ⟨hm, hn, hw, hv, _⟩ := hData
  have hOne := case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg))
  have hTwo := case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg'))
  have hD := cartan_dual_of_product_trace F a ha.ne' hm hOne
  have hD' := cartan_dual_of_product_trace F' a ha.ne' hn hTwo
  have hqe := adj_matter_axis F hD'.1
  let q := (blochRot UAᴴ).mulVec axisZ
  let v := (blochRot VMᴴ).mulVec ![q 0 * Real.sin (2 * cy), q 1 * Real.sin (2 * cx), 0]
  change v = v 1 • axisY at hv
  have heq : correlationAxis F' = -v := by
    change (blochRot VMᴴ).mulVec
      ![(blochRot (TwoAngleKak.VA F')).mulVec axisZ 0 * Real.sin (2 * cy),
        (blochRot (TwoAngleKak.VA F')).mulVec axisZ 1 * Real.sin (2 * cx), 0] = _
    have hVec : ![(-q) 0 * Real.sin (2 * cy), (-q) 1 * Real.sin (2 * cx), 0] =
        -![q 0 * Real.sin (2 * cy), q 1 * Real.sin (2 * cx), 0] := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3_vec_2]
    change (blochRot (TwoAngleKak.VA F')).mulVec axisZ = -q at hqe
    rw [hqe, hVec, Matrix.mulVec_neg]
  have hCorr' : correlationAxis F' = correlationAxis F' 1 • axisY := by
    rw [heq, Pi.neg_apply, neg_smul]
    exact congrArg Neg.neg hv
  exact preserves_zy_of_correlations F hD hD' hw hCorr'

open private kIswap_conj_Z_axes from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem iswap_not_caseAB {g : CMatrix (Qubit × Qubit) (Qubit × Qubit)}
    (hg : IsIswapU g) : ¬ IsCaseAB g := by
  obtain ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, he⟩ := hg
  let F := TwoAngleKak.mk θ (Real.pi / 4) (Real.pi / 4) UA UM VA VM hUA hUM hVA hVM
    (by positivity) le_rfl le_rfl
  change g = TwoAngleKak.gate F at he
  subst g
  intro h
  have ht := h (inputAxis F)
  have hpauli : VM * pauliVec (inputAxis F) * VMᴴ = pauliZ := by
    rw [conj_pauliVec_eq_blochRot VM hVM]
    change pauliVec ((blochRot VM).mulVec ((blochRot VMᴴ).mulVec axisZ)) = pauliZ
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal VM hVM).2,
      Matrix.one_mulVec, pauli_axis_z]
  rw [TwoAngleKak.conj] at ht
  change partialTraceM2 ((UA ⊗ₖ UM) *
    (kakCore (Real.pi / 4) (Real.pi / 4) 0 *
      ((VA * 1 * VAᴴ) ⊗ₖ (VM * pauliVec (inputAxis F) * VMᴴ)) *
      (kakCore (Real.pi / 4) (Real.pi / 4) 0)ᴴ) * (UAᴴ ⊗ₖ UMᴴ)) = 0 at ht
  rw [hpauli, Matrix.mul_one, hVA.2, kIswap_conj_Z_axes.1,
    partialTraceM2_conj_local _ _ hUM.1, partialTraceM2_kronecker,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at ht
  have hp := congrArg (fun X => UAᴴ * X * UA) ht
  have hReturn : UAᴴ * (UA * ((2 : ℂ) • pauliZ) * UAᴴ) * UA = (2 : ℂ) • pauliZ := by
    calc
      _ = (UAᴴ * UA) * ((2 : ℂ) • pauliZ) * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUA.1, Matrix.one_mul, Matrix.mul_one]
  change UAᴴ * (UA * ((2 : ℂ) • pauliZ) * UAᴴ) * UA = UAᴴ * 0 * UA at hp
  rw [hReturn, Matrix.mul_zero, Matrix.zero_mul] at hp
  have h00 := congrFun (congrFun hp 0) 0
  norm_num [Matrix.smul_apply, smul_eq_mul, pauliZ] at h00

private theorem product_caseC_iswap_of_opposite_iswap
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhI : IsIswapU h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g := by
  have hhC := iswap_not_caseAB hhI
  have hG := caseC_case1b_mixed_preservesZY a b ha.1 ha.2 hb.1 GA GB hAa
    g h hg hh (hAu g hg) (hBu h hh) hgC hhC hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hH := caseC_case1b_mixed_preservesZY b a hb.1 hb.2 ha.1 GB GA hBa
    h g hh hg (hBu h hh) (hAu g hg) hhC hgC hSwap
  let AA : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GA | PreservesZY k}
  let BB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GB | PreservesZY k}
  have hAa' : ∀ k ∈ AA, kᴴ ∈ AA :=
    fun k hk => ⟨hAa k hk.1, preservesZY_adj (hAu k hk.1).1 hk.2⟩
  have hBa' : ∀ k ∈ BB, kᴴ ∈ BB :=
    fun k hk => ⟨hBa k hk.1, preservesZY_adj (hBu k hk.1).1 hk.2⟩
  refine caseC_case2b_iswap_of_opposite_iswap a b 0 ha.1.ne' hb.1.ne'
    (mul_ne_zero ha.1.ne' hb.1.ne').symm AA BB hAa' hBa' g h ⟨hg, hG⟩ ⟨hh, hH⟩
    (hAu g hg) hgC hhI ?_
  intro W hW
  apply genByLocal_diagonal_annihilation_change_correlation a b (a * b) 0 AA BB
    (fun _ hk => hk.2) (fun _ hl => hl.2) hW
  exact hAnn W (genByLocal_subset (fun _ hk => hk.1) (fun _ hl => hl.1) hW)

/-- In the mixed–mixed product-state case, one iSWAP witness suffices for
the Case C pair classification and the all-word PPT return. -/
theorem caseC_case1b_mixed_ppt_of_iswap_seed
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b)))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ g' ∈ GA, g * g' ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeed : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b (a * b) ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case1b_ppt_of_pair_iswap a b ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hPSD hSep
    GA GB hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro g hg h hh hgC hhC
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have toA (k) (hk : k ∈ GB) (hkI : IsIswapU k) :=
    product_caseC_iswap_of_opposite_iswap a b ha hb GA GB hAu hBu hAa hBa
      g k hg hk hgC hkI hAnn
  have toB (k) (hk : k ∈ GA) (hkI : IsIswapU k) :=
    product_caseC_iswap_of_opposite_iswap b a hb ha GB GA hBu hAu hBa hAa
      h k hh hk hhC hkI hSwap
  rcases hSeed ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩ with ⟨k, hk, hkI⟩ | ⟨k, hk, hkI⟩
  · exact ⟨toA h hh (toB k hk hkI), toB k hk hkI⟩
  · exact ⟨toA k hk hkI, toB g hg (toA k hk hkI)⟩

/-- A perpendicular opposite Case C pair gives an iSWAP seed in the
mixed–mixed product case via the exact correlation transfer. -/
theorem caseC_case1b_mixed_iswap_of_perpendicular_cartan_axes
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (uIn uOut vIn vOut : Fin 3 → ℝ)
    (hgFrame : HasTwoAngleCartanAxes g uIn uOut)
    (hhFrame : HasTwoAngleCartanAxes h vIn vOut)
    (hOO : dot3 vOut uOut = 0) (hOI : dot3 vIn uOut = 0)
    (hIO : dot3 vOut uIn = 0) (hII : dot3 vIn uIn = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g ∧ IsIswapU h := by
  have hG := caseC_case1b_mixed_preservesZY a b ha.1 ha.2 hb.1 GA GB hAa
    g h hg hh (hAu g hg) (hBu h hh) hgC hhC hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hH := caseC_case1b_mixed_preservesZY b a hb.1 hb.2 ha.1 GB GA hBa
    h g hh hg (hBu h hh) (hAu g hg) hhC hgC hSwap
  let AA : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GA | PreservesZY k}
  let BB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)) := {k ∈ GB | PreservesZY k}
  have hAa' : ∀ k ∈ AA, kᴴ ∈ AA :=
    fun k hk => ⟨hAa k hk.1, preservesZY_adj (hAu k hk.1).1 hk.2⟩
  have hBa' : ∀ k ∈ BB, kᴴ ∈ BB :=
    fun k hk => ⟨hBa k hk.1, preservesZY_adj (hBu k hk.1).1 hk.2⟩
  refine caseC_case2b_iswap_of_perpendicular_cartan_axes a b 0 ha.1.ne' hb.1.ne'
    (mul_ne_zero ha.1.ne' hb.1.ne').symm AA BB hAa' hBa' g h ⟨hg, hG⟩ ⟨hh, hH⟩
    uIn uOut vIn vOut hgFrame hhFrame hOO hOI hIO hII ?_
  intro W hW
  apply genByLocal_diagonal_annihilation_change_correlation a b (a * b) 0 AA BB
    (fun _ hk => hk.2) (fun _ hl => hl.2) hW
  exact hAnn W (genByLocal_subset (fun _ hk => hk.1) (fun _ hl => hl.1) hW)

/-!
The alternating-word test below uses Pauli coefficients of the original
three-qubit operator. The coefficient calculation is returned to the
matrix partial trace through trace orthogonality.
-/

private abbrev PauliString := Fin 4 × Fin 4 × Fin 4
private abbrev PauliTerms := List (PauliString × ℂ)

private def pauliString (p : PauliString) : CMatrix (Whole Qubit) (Whole Qubit) :=
  (pauli4 p.1 ⊗ₖ pauli4 p.2.1) ⊗ₖ pauli4 p.2.2

private def pauliLabelMul (i j : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i j

private def pauliPhase (i j : Fin 4) : ℂ :=
  match i.val, j.val with
  | 1, 2 | 2, 3 | 3, 1 => Complex.I
  | 2, 1 | 3, 2 | 1, 3 => -Complex.I
  | _, _ => 1

private def pauliAnti (i j : Fin 4) : Bool :=
  i != 0 && j != 0 && i != j

private def stringLabelMul (p q : PauliString) : PauliString :=
  (pauliLabelMul p.1 q.1, pauliLabelMul p.2.1 q.2.1, pauliLabelMul p.2.2 q.2.2)

private def stringPhase (p q : PauliString) : ℂ :=
  pauliPhase p.1 q.1 * pauliPhase p.2.1 q.2.1 * pauliPhase p.2.2 q.2.2

private def stringAnti (p q : PauliString) : Bool :=
  (pauliAnti p.1 q.1 ^^ pauliAnti p.2.1 q.2.1) ^^ pauliAnti p.2.2 q.2.2

open private pauli_mul_table from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem pauli4_mul_with_phase (i j : Fin 4) :
    pauli4 i * pauli4 j = pauliPhase i j • pauli4 (pauliLabelMul i j) := by
  obtain ⟨hXX, hYY, hZZ, hXY, hYX, hYZ, hZY, hZX, hXZ⟩ := pauli_mul_table
  fin_cases i <;> fin_cases j <;>
    simp [pauli4, pauliI, pauliPhase, pauliLabelMul, hXX, hYY, hZZ, hXY, hYX, hYZ, hZY, hZX, hXZ]

private theorem pauliLabelMul_comm (i j : Fin 4) : pauliLabelMul i j = pauliLabelMul j i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem pauliPhase_comm (i j : Fin 4) :
    pauliPhase j i = if pauliAnti i j then -pauliPhase i j else pauliPhase i j := by
  fin_cases i <;> fin_cases j <;> simp [pauliPhase, pauliAnti]

private theorem pauliString_mul (p q : PauliString) :
    pauliString p * pauliString q = stringPhase p q • pauliString (stringLabelMul p q) := by
  change ((pauli4 p.1 ⊗ₖ pauli4 p.2.1) ⊗ₖ pauli4 p.2.2) *
      ((pauli4 q.1 ⊗ₖ pauli4 q.2.1) ⊗ₖ pauli4 q.2.2) = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [pauli4_mul_with_phase, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, pauliString, stringLabelMul, stringPhase, mul_assoc]
  congr 1
  ring

private theorem pauliString_sq (p : PauliString) : pauliString p * pauliString p = 1 := by
  have hsq (i : Fin 4) : pauli4 i * pauli4 i = 1 := by
    obtain ⟨hXX, hYY, hZZ, _⟩ := pauli_mul_table
    fin_cases i <;> simp [pauli4, pauliI, hXX, hYY, hZZ]
  simp only [pauliString, ← Matrix.mul_kronecker_mul, hsq, Matrix.one_kronecker_one]

private theorem pauliString_switch (p q : PauliString) :
    pauliString q * pauliString p =
      if stringAnti p q then -(pauliString p * pauliString q) else pauliString p * pauliString q := by
  rw [pauliString_mul q p, pauliString_mul p q]
  simp only [stringPhase, stringAnti, stringLabelMul, pauliPhase_comm p.1 q.1,
    pauliPhase_comm p.2.1 q.2.1, pauliPhase_comm p.2.2 q.2.2, pauliLabelMul_comm q.1 p.1,
    pauliLabelMul_comm q.2.1 p.2.1, pauliLabelMul_comm q.2.2 p.2.2]
  cases pauliAnti p.1 q.1 <;> cases pauliAnti p.2.1 q.2.1 <;> cases pauliAnti p.2.2 q.2.2 <;>
    simp

private def evalPauliTerms (L : PauliTerms) : CMatrix (Whole Qubit) (Whole Qubit) :=
  (L.map fun p => p.2 • pauliString p.1).sum

private def pauliCoefficient (p : PauliString) : PauliTerms → ℂ
  | [] => 0
  | q :: L => if q.1 = p then q.2 + pauliCoefficient p L else pauliCoefficient p L

private theorem evalPauliTerms_append (L R : PauliTerms) :
    evalPauliTerms (L ++ R) = evalPauliTerms L + evalPauliTerms R := by
  simp only [evalPauliTerms, List.map_append, List.sum_append]

private def rotatePauli (p : PauliString) (c s : ℂ) :
    CMatrix (Whole Qubit) (Whole Qubit) →ₗ[ℂ] CMatrix (Whole Qubit) (Whole Qubit) where
  toFun M := ((1 + c) / 2) • M + ((1 - c) / 2) • (pauliString p * M * pauliString p) +
    (Complex.I * s / 2) • (pauliString p * M - M * pauliString p)
  map_add' M N := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    module
  map_smul' t M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_add, smul_smul, RingHom.id_apply]
    module

private def rotatePauliTerm (p : PauliString) (c s : ℂ) (q : PauliString × ℂ) : PauliTerms :=
  if stringAnti p q.1 then
    [(q.1, c * q.2), (stringLabelMul p q.1, (Complex.I * stringPhase p q.1) * s * q.2)]
  else [q]

private def rotatePauliTerms (p : PauliString) (c s : ℂ) (L : PauliTerms) : PauliTerms :=
  L.flatMap (rotatePauliTerm p c s)

private theorem eval_rotatePauliTerm (p q : PauliString) (c s z : ℂ) :
    evalPauliTerms (rotatePauliTerm p c s (q, z)) =
      rotatePauli p c s (z • pauliString q) := by
  rw [map_smul]
  have hSwitch := pauliString_switch p q
  have hPP := pauliString_sq p
  by_cases hAnti : stringAnti p q = true
  · have hSwap : pauliString q * pauliString p = -(pauliString p * pauliString q) := by
      simpa only [hAnti, if_true] using hSwitch
    have hConj : pauliString p * pauliString q * pauliString p = -pauliString q := by
      rw [Matrix.mul_assoc, hSwap, Matrix.mul_neg, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hDef : rotatePauli p c s (pauliString q) =
        ((1 + c) / 2) • pauliString q + ((1 - c) / 2) • (-pauliString q) +
          (Complex.I * s / 2) • (pauliString p * pauliString q + pauliString p * pauliString q) := by
      change _ = _
      dsimp only [rotatePauli, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hConj, hSwap, sub_neg_eq_add]
    rw [hDef, pauliString_mul p q]
    simp only [rotatePauliTerm, hAnti, if_true, evalPauliTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    module
  · have hSwap : pauliString q * pauliString p = pauliString p * pauliString q := by
      simpa only [hAnti, if_false] using hSwitch
    have hConj : pauliString p * pauliString q * pauliString p = pauliString q := by
      rw [Matrix.mul_assoc, hSwap, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    rw [rotatePauliTerm, if_neg hAnti]
    simp only [evalPauliTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [rotatePauli, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hConj, hSwap, sub_self, smul_zero, add_zero]
    module

private theorem eval_rotatePauliTerms (p : PauliString) (c s : ℂ) (L : PauliTerms) :
    evalPauliTerms (rotatePauliTerms p c s L) = rotatePauli p c s (evalPauliTerms L) := by
  induction L with
  | nil => simp [rotatePauliTerms, evalPauliTerms]
  | cons q L ih =>
    obtain ⟨q, z⟩ := q
    rw [show rotatePauliTerms p c s ((q, z) :: L) =
      rotatePauliTerm p c s (q, z) ++ rotatePauliTerms p c s L from rfl,
      evalPauliTerms_append, eval_rotatePauliTerm, ih]
    change _ = rotatePauli p c s (z • pauliString q + evalPauliTerms L)
    rw [map_add]

private theorem trace_pauliStrings (p q : PauliString) :
    Matrix.trace (pauliString q * pauliString p) = if q = p then 8 else 0 := by
  obtain ⟨i, j, k⟩ := p
  obtain ⟨i', j', k'⟩ := q
  simp only [pauliString, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, pauli4_trace_mul, Prod.mk.injEq]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> by_cases hk : k' = k <;>
    norm_num [hi, hj, hk]

private theorem trace_evalPauliTerms (p : PauliString) (L : PauliTerms) :
    Matrix.trace (evalPauliTerms L * pauliString p) = 8 * pauliCoefficient p L := by
  induction L with
  | nil => simp [evalPauliTerms, pauliCoefficient]
  | cons q L ih =>
    change Matrix.trace ((q.2 • pauliString q.1 + evalPauliTerms L) * pauliString p) =
      8 * pauliCoefficient p (q :: L)
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      trace_pauliStrings, ih, pauliCoefficient]
    split
    · simp
      ring
    · simp

private theorem pauliCoefficient_eq_zero_of_partialTrace (i j : Fin 4) (L : PauliTerms)
    (h : partialTraceRight (evalPauliTerms L) = 0) :
    pauliCoefficient (i, j, 0) L = 0 := by
  rw [← mul_eq_zero_iff_left (by norm_num : (8 : ℂ) ≠ 0), ← trace_evalPauliTerms]
  change Matrix.trace (evalPauliTerms L * ((pauli4 i ⊗ₖ pauli4 j) ⊗ₖ (1 : CMatrix Qubit Qubit))) = 0
  rw [← trace_partialTraceRight_mul_qubit, h, Matrix.zero_mul, Matrix.trace_zero]

private def signPauliTerms (p : PauliString) (c : ℂ) (L : PauliTerms) : PauliTerms :=
  L.map fun q => if stringAnti p q.1 then (q.1, c * q.2) else q

private theorem eval_signPauliTerms (p : PauliString) (c : ℂ) (L : PauliTerms) :
    evalPauliTerms (signPauliTerms p c L) = rotatePauli p c 0 (evalPauliTerms L) := by
  induction L with
  | nil => simp [signPauliTerms, evalPauliTerms]
  | cons q L ih =>
    have hR := eval_rotatePauliTerm p q.1 c 0 q.2
    rw [show signPauliTerms p c (q :: L) =
      [if stringAnti p q.1 then (q.1, c * q.2) else q] ++ signPauliTerms p c L from rfl,
      evalPauliTerms_append, ih]
    rw [show evalPauliTerms (q :: L) = q.2 • pauliString q.1 + evalPauliTerms L from rfl,
      map_add, ← hR]
    congr 1
    cases q
    split <;> simp_all [rotatePauliTerm, evalPauliTerms]

/-- A step records the two real rotation coefficients, with diagonal signs
distinguished so their zero sine does not produce additional Pauli terms. -/
private inductive PauliStep where
  | rotate (p : PauliString) (c s : ℂ)
  | sign (p : PauliString) (c : ℂ)

private def PauliStep.act : PauliStep →
    CMatrix (Whole Qubit) (Whole Qubit) →ₗ[ℂ] CMatrix (Whole Qubit) (Whole Qubit)
  | .rotate p c s => rotatePauli p c s
  | .sign p c => rotatePauli p c 0

private def PauliStep.onTerms : PauliStep → PauliTerms → PauliTerms
  | .rotate p c s => rotatePauliTerms p c s
  | .sign p c => signPauliTerms p c

private theorem PauliStep.eval_onTerms (R : PauliStep) (L : PauliTerms) :
    evalPauliTerms (R.onTerms L) = R.act (evalPauliTerms L) := by
  cases R with
  | rotate p c s => exact eval_rotatePauliTerms p c s L
  | sign p c => exact eval_signPauliTerms p c L

private def pauliWord (word : List PauliStep) (M : CMatrix (Whole Qubit) (Whole Qubit)) :
    CMatrix (Whole Qubit) (Whole Qubit) :=
  word.foldl (fun N step => step.act N) M

private def pauliWordTerms (word : List PauliStep) (L : PauliTerms) : PauliTerms :=
  word.foldl (fun N step => step.onTerms N) L

private theorem eval_pauliWordTerms (word : List PauliStep) (L : PauliTerms) :
    evalPauliTerms (pauliWordTerms word L) = pauliWord word (evalPauliTerms L) := by
  induction word generalizing L with
  | nil => rfl
  | cons step word ih =>
    rw [show pauliWordTerms (step :: word) L = pauliWordTerms word (step.onTerms L) from rfl,
      ih, PauliStep.eval_onTerms]
    rfl

private def axialMatterTerms (a b : ℂ) : PauliTerms :=
  [((0, 0, 2), 1), ((3, 0, 2), a), ((0, 3, 2), b), ((3, 3, 2), a * b)]

private def axialStepsG (Cx Sx Cy Sy A B C D : ℂ) : List PauliStep :=
  [.rotate (2, 0, 1) Cy Sy, .rotate (3, 0, 2) Cx Sx,
    .sign (0, 0, 2) C, .sign (0, 0, 1) D, .sign (2, 0, 0) A, .sign (1, 0, 0) B]

private def axialStepsH (Dx Tx Dy Ty E F G H c s : ℂ) : List PauliStep :=
  [.rotate (0, 0, 2) c (-s), .rotate (0, 2, 3) Dy (-Ty), .rotate (0, 3, 2) Dx Tx,
    .sign (0, 0, 2) G, .sign (0, 0, 1) H, .sign (0, 2, 0) E, .sign (0, 1, 0) F,
    .rotate (0, 0, 2) c s]

private theorem pauliLabelMul_involutive (i j : Fin 4) :
    pauliLabelMul i (pauliLabelMul i j) = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem pauliAnti_labelMul (i j : Fin 4) :
    pauliAnti i (pauliLabelMul i j) = pauliAnti i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem stringLabelMul_involutive (p q : PauliString) :
    stringLabelMul p (stringLabelMul p q) = q := by
  simp only [stringLabelMul, pauliLabelMul_involutive]

private theorem stringAnti_labelMul (p q : PauliString) :
    stringAnti p (stringLabelMul p q) = stringAnti p q := by
  simp only [stringAnti, stringLabelMul, pauliAnti_labelMul]

private theorem pauliCoefficient_append (p : PauliString) (L R : PauliTerms) :
    pauliCoefficient p (L ++ R) = pauliCoefficient p L + pauliCoefficient p R := by
  induction L with
  | nil => simp [pauliCoefficient]
  | cons q L ih =>
    simp only [List.cons_append, pauliCoefficient, ih]
    split <;> simp only [add_assoc]

private def PauliStep.onCoefficients : PauliStep → (PauliString → ℂ) → PauliString → ℂ
  | .rotate p c s, f, q =>
    if stringAnti p q then
      c * f q + (Complex.I * stringPhase p (stringLabelMul p q)) * s * f (stringLabelMul p q)
    else f q
  | .sign p c, f, q => if stringAnti p q then c * f q else f q

private theorem stringAnti_ne_labelMul (p q : PauliString) (h : stringAnti p q = true) :
    q ≠ stringLabelMul p q := by
  have hZero (i j : Fin 4) : j = pauliLabelMul i j → pauliAnti i j = false := by
    fin_cases i <;> fin_cases j <;> decide
  intro hq
  have hx := hZero p.1 q.1 (congrArg Prod.fst hq)
  have hy := hZero p.2.1 q.2.1 (congrArg (fun u : PauliString => u.2.1) hq)
  have hz := hZero p.2.2 q.2.2 (congrArg (fun u : PauliString => u.2.2) hq)
  simp [stringAnti, hx, hy, hz] at h

private theorem rotatePauliTerm_coefficient (p q e : PauliString) (c s z : ℂ) :
    pauliCoefficient q (rotatePauliTerm p c s (e, z)) =
      (PauliStep.rotate p c s).onCoefficients (fun j => pauliCoefficient j [(e, z)]) q := by
  have heq : stringLabelMul p e = q ↔ e = stringLabelMul p q := by
    constructor
    · intro h
      rw [← h, stringLabelMul_involutive]
    · intro h
      rw [h, stringLabelMul_involutive]
  unfold rotatePauliTerm PauliStep.onCoefficients
  by_cases he : stringAnti p e = true <;> by_cases hq : stringAnti p q = true
  · have hne := stringAnti_ne_labelMul p q hq
    simp only [he, hq, if_true, pauliCoefficient, heq, add_zero]
    by_cases h₁ : e = q
    · subst e
      simp [hne]
    · by_cases h₂ : e = stringLabelMul p q
      · subst e
        simp [Ne.symm hne]
      · simp [h₁, h₂]
  · have h₁ : e ≠ q := by
      intro h
      exact hq (h ▸ he)
    have h₂ : e ≠ stringLabelMul p q := by
      intro h
      rw [h, stringAnti_labelMul] at he
      exact hq he
    simp [he, hq, h₁, h₂, pauliCoefficient, heq]
  · have h₁ : e ≠ q := by
      intro h
      exact he (h.symm ▸ hq)
    have h₂ : e ≠ stringLabelMul p q := by
      intro h
      apply he
      rw [h, stringAnti_labelMul, hq]
    simp [he, hq, h₁, h₂, pauliCoefficient]
  · simp [he, hq]

private theorem PauliStep.coefficient_onTerms (R : PauliStep) (L : PauliTerms) (q : PauliString) :
    pauliCoefficient q (R.onTerms L) =
      R.onCoefficients (fun p => pauliCoefficient p L) q := by
  cases R with
  | rotate p c s =>
    induction L with
    | nil => simp [PauliStep.onTerms, rotatePauliTerms, PauliStep.onCoefficients, pauliCoefficient]
    | cons e L ih =>
      obtain ⟨e, z⟩ := e
      have hCons (q : PauliString) :
          pauliCoefficient q ((e, z) :: L) =
            pauliCoefficient q [(e, z)] + pauliCoefficient q L :=
        pauliCoefficient_append q [(e, z)] L
      rw [show (PauliStep.rotate p c s).onTerms ((e, z) :: L) =
          rotatePauliTerm p c s (e, z) ++ (PauliStep.rotate p c s).onTerms L from rfl,
        pauliCoefficient_append, rotatePauliTerm_coefficient, ih]
      simp only [PauliStep.onCoefficients, hCons]
      split <;> ring
  | sign p c =>
    induction L with
    | nil => simp [PauliStep.onTerms, signPauliTerms, PauliStep.onCoefficients, pauliCoefficient]
    | cons e L ih =>
      by_cases hq : stringAnti p q = true
      · by_cases he : e.1 = q
        · simp [PauliStep.onTerms, signPauliTerms, PauliStep.onCoefficients, hq, he,
            pauliCoefficient] at ih ⊢
          rw [ih, mul_add]
        · simp [PauliStep.onTerms, signPauliTerms, PauliStep.onCoefficients, hq, he, pauliCoefficient] at ih ⊢
          split <;> simpa [he, pauliCoefficient] using ih
      · by_cases he : e.1 = q
        · simp [PauliStep.onTerms, signPauliTerms, PauliStep.onCoefficients, hq, he,
            pauliCoefficient] at ih ⊢
          rw [ih]
        · simp [PauliStep.onTerms, signPauliTerms, PauliStep.onCoefficients, hq, he, pauliCoefficient] at ih ⊢
          split <;> simpa [he, pauliCoefficient] using ih

private def pauliWordCoefficients (word : List PauliStep) (f : PauliString → ℂ) :
    PauliString → ℂ :=
  word.foldl (fun g step => step.onCoefficients g) f

private theorem pauliWordTerms_coefficient (word : List PauliStep) (L : PauliTerms) (q : PauliString) :
    pauliCoefficient q (pauliWordTerms word L) =
      pauliWordCoefficients word (fun p => pauliCoefficient p L) q := by
  induction word generalizing L with
  | nil => rfl
  | cons step word ih =>
    rw [show pauliWordTerms (step :: word) L = pauliWordTerms word (step.onTerms L) from rfl, ih]
    change _ = pauliWordCoefficients word (step.onCoefficients fun p => pauliCoefficient p L) q
    congr 1
    funext p
    exact step.coefficient_onTerms L p

private def backwardPauliCoefficient (f : PauliString → ℂ) :
    List PauliStep → PauliString → ℂ
  | [], p => f p
  | step :: word, p => step.onCoefficients (backwardPauliCoefficient f word) p

private theorem backwardPauliCoefficient_eq (f : PauliString → ℂ) (word : List PauliStep) :
    backwardPauliCoefficient f word = word.foldr PauliStep.onCoefficients f := by
  induction word with
  | nil => rfl
  | cons step word ih =>
    funext p
    change step.onCoefficients (backwardPauliCoefficient f word) p = _
    rw [ih]
    rfl

private theorem pauliWordCoefficients_eq_backward (f : PauliString → ℂ) (word : List PauliStep) :
    pauliWordCoefficients word f = backwardPauliCoefficient f word.reverse := by
  rw [backwardPauliCoefficient_eq, List.foldr_reverse]
  rfl

/-- A choice at a backwards Pauli step either leaves the coefficient alone,
selects the cosine, or selects the sine with its incoming Pauli label. -/
private inductive PauliChoice where
  | unchanged
  | cosine
  | sine (incoming : PauliString)
  deriving DecidableEq

private def PauliStep.shape : PauliStep → PauliString × Bool
  | .rotate p _ _ => (p, true)
  | .sign p _ => (p, false)

private def PauliStep.weight : PauliStep → PauliChoice → ℂ
  | _, .unchanged => 1
  | .rotate _ c _, .cosine => c
  | .sign _ c, .cosine => c
  | .rotate p _ s, .sine q => (Complex.I * stringPhase p q) * s
  | .sign _ _, .sine _ => 0

private abbrev PauliPath := PauliString × List PauliChoice

private def pauliPaths (support : List PauliString) :
    List (PauliString × Bool) → PauliString → List PauliPath
  | [], q => if q ∈ support then [(q, [])] else []
  | (p, rotate) :: w, q =>
    if stringAnti p q then
      let left := (pauliPaths support w q).map fun (r, l) => (r, .cosine :: l)
      if rotate then
        let v := stringLabelMul p q
        left ++ (pauliPaths support w v).map (fun (r, l) => (r, .sine v :: l))
      else left
    else (pauliPaths support w q).map fun (r, l) => (r, .unchanged :: l)

private def pauliPathValue (f : PauliString → ℂ) (word : List PauliStep) (path : PauliPath) : ℂ :=
  ((word.zipWith PauliStep.weight path.2).prod) * f path.1

private theorem pauliPathValue_cons (f : PauliString → ℂ) (w : List PauliStep) (R : PauliStep)
    (ch : PauliChoice) (path : PauliPath) :
    pauliPathValue f (R :: w) (path.1, ch :: path.2) =
      R.weight ch * pauliPathValue f w path := by
  simp only [pauliPathValue, List.zipWith_cons_cons, List.prod_cons, mul_assoc]

private theorem pauliPathValue_map (f : PauliString → ℂ) (w : List PauliStep) (R : PauliStep)
    (ch : PauliChoice) (paths : List PauliPath) :
    ((paths.map fun (r, l) => (r, ch :: l)).map (pauliPathValue f (R :: w))).sum =
      R.weight ch * (paths.map (pauliPathValue f w)).sum := by
  induction paths with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨p, xs⟩ := p
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [pauliPathValue_cons f w R ch (p, xs)]

private theorem backwardPauliCoefficient_eq_paths (f : PauliString → ℂ)
    (support : List PauliString) (hf : ∀ q, q ∉ support → f q = 0)
    (word : List PauliStep) (q : PauliString) :
    backwardPauliCoefficient f word q =
      ((pauliPaths support (word.map PauliStep.shape) q).map (pauliPathValue f word)).sum := by
  induction word generalizing q with
  | nil =>
    by_cases h : q ∈ support
    · simp [backwardPauliCoefficient, pauliPaths, pauliPathValue, h]
    · simp [backwardPauliCoefficient, pauliPaths, h, hf q h]
  | cons s word ih =>
    cases s with
    | sign p c =>
      by_cases h : stringAnti p q = true <;>
        simp [backwardPauliCoefficient, PauliStep.onCoefficients, pauliPaths, PauliStep.shape,
          PauliStep.weight, pauliPathValue_map, ih, h, -List.map_map]
    | rotate p c s =>
      by_cases h : stringAnti p q = true <;>
        simp [backwardPauliCoefficient, PauliStep.onCoefficients, pauliPaths, PauliStep.shape,
          PauliStep.weight, pauliPathValue_map, List.map_append, List.sum_append, ih, h, -List.map_map]

private def axialMatterSupport : List PauliString := [(0, 0, 2), (3, 0, 2), (0, 3, 2), (3, 3, 2)]

private theorem axialMatterTerms_support (a b : ℂ) (q : PauliString) (hq : q ∉ axialMatterSupport) :
    pauliCoefficient q (axialMatterTerms a b) = 0 := by
  simp only [axialMatterSupport, List.mem_cons, not_or] at hq
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hq
  simp [pauliCoefficient, axialMatterTerms, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]

private theorem axialMatterCoefficient_IIY (a b : ℂ) :
    pauliCoefficient (0, 0, 2) (axialMatterTerms a b) = 1 := by
  simp [pauliCoefficient, axialMatterTerms]

private theorem axialMatterCoefficient_ZIY (a b : ℂ) :
    pauliCoefficient (3, 0, 2) (axialMatterTerms a b) = a := by
  simp [pauliCoefficient, axialMatterTerms]

private theorem axialMatterCoefficient_IZY (a b : ℂ) :
    pauliCoefficient (0, 3, 2) (axialMatterTerms a b) = b := by
  simp [pauliCoefficient, axialMatterTerms]

private def axialHghgPolynomial {R : Type*} [CommRing R]
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : R) : R :=
      -Sy * Ty * (C * Cx * Cy * D * Dy * Tx * s
      - C * Cx * Cy * Dx * Dy * Tx * s
      + C * Cx * Cy * Dy * Tx^2 * b * c
      + C * Cx * D * Dx^2 * Dy * b * c
      + C * Cx * D * Dx * Dy * Tx * s
      + C * Cy * D * Dx * b * c
      - C * Cy * Dx^2 * b * c * s^2
      + 2 * C * Cy * Dx * Tx * c^2 * s
      + C * Cy * Tx^2 * b * c * s^2
      + C * D * Dx^2 * b * c * s^2
      - 2 * C * D * Dx * Tx * c^2 * s
      - C * D * Tx^2 * b * c * s^2
      - C * Dy * Sx * Tx * a * c
      - Cy * D * Dy * Tx * s
      - Cy * Dx^2 * Dy * b * c^3
      - Cy * Dx * Dy * Tx * c^2 * s
      + Cy * Dx * Dy * Tx * s^3
      - Cy * Dy * Tx^2 * b * c * s^2
      - D * Dx^2 * Dy * b * c * s^2
      + D * Dx * Dy * Tx * c^2 * s
      - D * Dx * Dy * Tx * s^3
      - D * Dy * Tx^2 * b * c^3)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem axial_hghg_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : ℂ)
    (hC : C = 1 ∨ C = -1) (hD : D = 1 ∨ D = -1) :
    let g := axialStepsG Cx Sx Cy Sy (C * D) (-C) C D
    let h := axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s
    pauliCoefficient (2, 1, 0) (pauliWordTerms (g ++ h ++ g ++ h) (axialMatterTerms a b)) =
      axialHghgPolynomial a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D := by
  dsimp only
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
      [((0, 3, 2), [u, u, v, u, u, v, v, u, v, u, u, u, v, u, u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, v, v, u, v, u, u, u, v, u, u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, v, v, v, v, v, v, v, v, v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, v, v, v, v, v, v, w (2, 0, 1), v, w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, v, w (2, 3, 1), v, v, u, v, v, u, w (2, 3, 3), v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, v, w (2, 3, 1), v, v, u, v, w (2, 0, 3), u, v, v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2), u, v, v, v, u, u, u, u, u, u, v, u, u, v]),
      ((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), w (2, 3, 1), v, u, u, v, u, u, v, v, v, u, v, v, u, w (2, 3, 3), v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, v, w (2, 3, 3), w (2, 3, 1), v, u, u, v, u, u, v, v, v, u, v, w (2, 0, 3), u, v, v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), w (2, 3, 1), v, u, u, v, u, u, w (2, 3, 3), v, v, v, v, v, v, v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, v, w (2, 3, 3), w (2, 3, 1), v, u, u, v, u, u, w (2, 3, 3), v, v, v, v, w (2, 0, 1), v, w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, v, u, v, u, v, u, v, w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, v, u, v, u, v, u, w (2, 1, 0), w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u, u, u, v, u, u, v]),
      ((3, 0, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, w (1, 2, 0), w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u, v, v, v, u, u, u]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), v, v, u, u, v, u, u, v, u, u, u, v, v, v, w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), v, v, u, u, v, u, u, v, u, u, u, v, w (2, 3, 3), v, v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), v, v, u, u, v, u, u, w (2, 0, 3), u, u, v, v, v, u, v, v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), v, v, u, u, v, u, u, w (2, 0, 3), u, u, v, v, w (2, 3, 1), u, w (2, 3, 3), v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, v, v, u, u, v, v, v, u, v, v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, v, v, u, u, v, v, w (2, 3, 1), u, w (2, 3, 3), v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, v, w (2, 0, 1), u, u, u, v, v, v, w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, v, w (2, 0, 1), u, u, u, v, w (2, 3, 3), v, v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2), u, u, u, v, u, u, v, u, u, u, v, u, u, v])]
  have cert : pauliPaths axialMatterSupport
      ((axialStepsG Cx Sx Cy Sy (C * D) (-C) C D ++
        axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s ++
        axialStepsG Cx Sx Cy Sy (C * D) (-C) C D ++
        axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s).reverse.map PauliStep.shape)
      (2, 1, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [cert]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pauliPathValue,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY,
    axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  clear cert paths u v w
  rcases hC with hc | hc <;> rcases hD with hd | hd <;>
    simp [hc, hd, axialHghgPolynomial] <;> ring

private def axialGhghPolynomial {R : Type*} [CommRing R]
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : R) : R :=
      Sy * Ty * (C * Cx^2 * Cy * D * Dx * a * c
      - C * Cx^2 * Cy * a * c * s^2
      + C * Cx^2 * D * a * c * s^2
      - C * Cx * Cy * D * Dx * Sx * s
      - C * Cx * Cy * Sx * c^2 * s
      + C * Cx * Cy * Sx * s^3
      + C * Cx * D * Dy * a * c
      + 2 * C * Cx * D * Sx * c^2 * s
      - C * Cy * D * Dx * Dy * Sx * s
      + C * Cy * Dy * Sx * s
      - C * Cy * Sx^2 * a * c^3
      - C * D * Sx^2 * a * c * s^2
      - Cx^2 * Cy * Dy * a * c^3
      - Cx^2 * D * Dy * a * c * s^2
      + Cx * Cy * D * Dx * Dy * Sx * s
      + Cx * Cy * Dy * Sx * c^2 * s
      - Cx * Cy * Dy * Sx * s^3
      - 2 * Cx * D * Dy * Sx * c^2 * s
      + Cy * D * Dx * Dy * Sx^2 * a * c
      - Cy * D * Sx * Tx * b * c
      - Cy * Dy * Sx^2 * a * c * s^2
      + D * Dy * Sx^2 * a * c * s^2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem axial_ghgh_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : ℂ)
    (hC : C = 1 ∨ C = -1) (hD : D = 1 ∨ D = -1) :
    let g := axialStepsG Cx Sx Cy Sy (C * D) (-C) C D
    let h := axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s
    pauliCoefficient (1, 2, 0) (pauliWordTerms (h ++ g ++ h ++ g) (axialMatterTerms a b)) =
      axialGhghPolynomial a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D := by
  dsimp only
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
      [((3, 0, 2), [u, v, u, u, v, v, u, v, u, u, u, v, u, u, u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, v, v, u, v, u, u, u, v, u, u, u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, v, v, v, v, u, v, v, v, v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, v, v, v, v, u, v, w (0, 2, 3), v, w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, v, w (3, 2, 3), v, v, v, v, v, u, w (3, 2, 1), v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, v, w (3, 2, 3), v, v, v, v, w (0, 2, 1), u, v, v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u, v, v, v, u, u, u, u, u, u, v, u, u, v, u]),
      ((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), w (3, 2, 3), v, u, v, v, u, u, v, v, v, v, v, v, u, w (3, 2, 1), v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, v, w (3, 2, 1), w (3, 2, 3), v, u, v, v, u, u, v, v, v, v, v, w (0, 2, 1), u, v, v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), w (3, 2, 3), v, u, v, v, u, u, w (3, 2, 1), v, v, u, v, v, v, v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, v, w (3, 2, 1), w (3, 2, 3), v, u, v, v, u, u, w (3, 2, 1), v, v, u, v, w (0, 2, 3), v, w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, v, u, v, u, v, u, v, w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, v, u, v, u, v, u, w (1, 2, 0), w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2), u, u, u, v, u, u, v, u]),
      ((0, 3, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, w (2, 1, 0), w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2), u, v, v, v, u, u, u, u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), v, v, u, v, v, u, u, v, u, u, v, v, v, v, w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), v, v, u, v, v, u, u, v, u, u, v, v, w (3, 2, 1), v, v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), v, v, u, v, v, u, u, w (0, 2, 1), u, u, u, v, v, u, v, v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), v, v, u, v, v, u, u, w (0, 2, 1), u, u, u, v, w (3, 2, 3), u, w (3, 2, 1), v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, v, v, u, u, u, v, v, u, v, v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, v, v, u, u, u, v, w (3, 2, 3), u, w (3, 2, 1), v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, v, w (0, 2, 3), u, u, v, v, v, v, w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, v, w (0, 2, 3), u, u, v, v, w (3, 2, 1), v, v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u, u, u, v, u, u, v, u, u, u, v, u, u, v, u])]
  have cert : pauliPaths axialMatterSupport
      ((axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s ++
        axialStepsG Cx Sx Cy Sy (C * D) (-C) C D ++
        axialStepsH Dx Tx Dy Ty (C * D) (-D) (C * D) C c s ++
        axialStepsG Cx Sx Cy Sy (C * D) (-C) C D).reverse.map PauliStep.shape)
      (1, 2, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [cert]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pauliPathValue,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY,
    axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  clear cert paths u v w
  rcases hC with hc | hc <;> rcases hD with hd | hd <;>
    simp [hc, hd, axialGhghPolynomial] <;> ring

private def axialHghgReduced (Cx Cy Dx Dy C D r : ℝ) : ℝ :=
    C * Cx^2 * Cy * D * Dx * Dy
      - C * Cx^2 * Cy * Dy
      + C * Cx^2 * Dx * Dy
      - C * Cx * Cy * D * Dx
      + 2 * C * Cx * Cy * Dx^2
      - C * Cx * Cy * r
      - 2 * C * Cx * D * Dx^2
      + C * Cx * D * r
      - C * Dx * Dy
      - Cx * Cy * D * Dx * Dy
      + Cx * Cy * Dy * r
      - Cx * D * Dy * r
      + Cx * D * Dy

private theorem axial_hghg_reduce (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : ℝ)
    (hTiltG : Sx * s = a * Cx * c) (hTiltH : Tx * s = -(b * Dx * c))
    (hSquareG : Sx ^ 2 + Cx ^ 2 = 1)
    (hSquareH : Tx ^ 2 + Dx ^ 2 = 1)
    (hCircle : c ^ 2 + s ^ 2 = 1) :
    Cx * axialHghgPolynomial a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D =
      Sy * Ty * b * c * axialHghgReduced Cx Cy Dx Dy C D (s ^ 2) := by
  unfold axialHghgPolynomial axialHghgReduced
  linear_combination (C * Dy * Sx * Sy * Tx * Ty) * (-hTiltG) + (-Cx * Sy * Ty * b * c * (C * Cx * Cy * Dy
        + C * Cy * s^2
        - C * D * s^2
        - Cy * Dy * s^2
        - D * Dy * c^2)) * (hSquareH) + (C * Dy * Sy * Tx * Ty * s) * (hSquareG) + (-Sy * Ty * (C * Cx^2 * Cy * D * Dy
        - C * Cx^2 * Cy * Dx * Dy
        + C * Cx^2 * D * Dx * Dy
        + C * Cx^2 * Dy
        + 2 * C * Cx * Cy * Dx * c^2
        - 2 * C * Cx * D * Dx * c^2
        - C * Dy
        - Cx * Cy * D * Dy
        - Cx * Cy * Dx * Dy * c^2
        + Cx * Cy * Dx * Dy * s^2
        + Cx * D * Dx * Dy * c^2
        - Cx * D * Dx * Dy * s^2)) * (hTiltH) + (Cx * Sy * Ty * b * c * (2 * C * Cy * Dx^2
        - 2 * C * D * Dx^2
        + D * Dy)) * (hCircle)

private theorem axial_hghg_normalize (Cx Cy Dx Dy C D r t : ℝ)
    (hC : IsSign C) (hD : IsSign D)
    (hCx : 1 - C * Cx ≠ 0) (hDx : 1 - D * Dx ≠ 0) (ht : 1 + t ≠ 0)
    (hCy : Cy * (1 - D * Dx) = Dx) (hDy : Dy * (1 - C * Cx) = Cx)
    (hr : r * (1 + t) = t) :
    (1 - C * Cx) * (1 - D * Dx) * (1 + t) *
        axialHghgReduced Cx Cy Dx Dy C D r =
      -(C * D * Cx * case1bSignedDepthFour (C * Cx) (D * Dx) t) := by
  rw [(eq_div_iff hDx).mpr hCy, (eq_div_iff hCx).mpr hDy, (eq_div_iff ht).mpr hr]
  unfold axialHghgReduced case1bSignedDepthFour
  field_simp [hCx, hDx, ht]
  rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;> ring

private def axialGhghReduced (Cx Cy Dx Dy C D r : ℝ) : ℝ :=
    2 * C * Cx^2 * D * Dx
      - C * Cx * Cy * D * Dx^2 * Dy
      + C * Cx * Cy * Dx * Dy
      + C * Cx * D * Dx * Dy
      + C * Cy * Dx * r
      - C * Cy * Dx
      - C * D * Dx * r
      - 2 * Cx^2 * D * Dx * Dy
      - Cx * Cy * D * Dx^2
      + Cx * Cy * D
      + Cy * D * Dx^2 * Dy
      - Cy * Dx * Dy * r
      + D * Dx * Dy * r

private theorem axial_ghgh_reduce (a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D : ℝ)
    (hTiltG : Sx * s = a * Cx * c) (hTiltH : Tx * s = -(b * Dx * c))
    (hSquareH : Tx ^ 2 + Dx ^ 2 = 1)
    (hSquareG : Sx ^ 2 + Cx ^ 2 = 1)
    (hCircle : c ^ 2 + s ^ 2 = 1) :
    Dx * axialGhghPolynomial a b Cx Sx Cy Sy Dx Tx Dy Ty c s C D =
      Sy * Ty * a * c * axialGhghReduced Cx Cy Dx Dy C D (s ^ 2) := by
  unfold axialGhghPolynomial axialGhghReduced
  linear_combination (-Cy * D * Sx * Sy * Tx * Ty) * (hTiltH) + (-Dx * Sy * Ty * a * c * (C * Cy * c^2
        + C * D * s^2
        - Cy * D * Dx * Dy
        + Cy * Dy * s^2
        - D * Dy * s^2)) * (hSquareG) + (Cy * D * Sx * Sy * Ty * s) * (hSquareH) + (Sy * Ty * (-C * Cx * Cy * D * Dx^2
        - C * Cx * Cy * Dx * c^2
        + C * Cx * Cy * Dx * s^2
        + 2 * C * Cx * D * Dx * c^2
        - C * Cy * D * Dx^2 * Dy
        + C * Cy * Dx * Dy
        + Cx * Cy * D * Dx^2 * Dy
        + Cx * Cy * Dx * Dy * c^2
        - Cx * Cy * Dx * Dy * s^2
        - 2 * Cx * D * Dx * Dy * c^2
        - Cy * D * Dx^2
        + Cy * D)) * (hTiltG) + (Dx * Sy * Ty * a * c * (2 * C * Cx^2 * D
        - C * Cy
        - 2 * Cx^2 * D * Dy)) * (hCircle)

private theorem axial_ghgh_normalize (Cx Cy Dx Dy C D r t : ℝ)
    (hC : IsSign C) (hD : IsSign D)
    (hCx : 1 - C * Cx ≠ 0) (hDx : 1 - D * Dx ≠ 0) (ht : 1 + t ≠ 0)
    (hCy : Cy * (1 - D * Dx) = Dx) (hDy : Dy * (1 - C * Cx) = Cx)
    (hr : r * (1 + t) = t) :
    (1 - C * Cx) * (1 - D * Dx) * (1 + t) *
        axialGhghReduced Cx Cy Dx Dy C D r =
      C * D * Dx * case1bSignedDepthFour (D * Dx) (C * Cx) t := by
  rw [(eq_div_iff hDx).mpr hCy, (eq_div_iff hCx).mpr hDy, (eq_div_iff ht).mpr hr]
  unfold axialGhghReduced case1bSignedDepthFour
  field_simp [hCx, hDx, ht]
  rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;> ring

/-- Parameters of a nonperpendicular signed axial pair after the shorter-word
tests. The first-angle sines and the second-angle cosines lie in the ranges
used for the two-angle Cartan form. -/
structure Case1bSignedAxialParameters (a b : ℝ) where
  Cx : ℝ
  Sx : ℝ
  Cy : ℝ
  Sy : ℝ
  Dx : ℝ
  Tx : ℝ
  Dy : ℝ
  Ty : ℝ
  c : ℝ
  s : ℝ
  C : ℝ
  D : ℝ
  hC : IsSign C
  hD : IsSign D
  hCx : 0 < Cx ∧ Cx < 1
  hDx : 0 < Dx ∧ Dx < 1
  hCy : Cy < 1
  hDy : Dy < 1
  hSy : Sy ≠ 0
  hTy : Ty ≠ 0
  hCircle : c ^ 2 + s ^ 2 = 1
  hSquareG : Sx ^ 2 + Cx ^ 2 = 1
  hSquareH : Tx ^ 2 + Dx ^ 2 = 1
  hc : c ≠ 0
  hTiltG : Sx * s = a * Cx * c
  hTiltH : Tx * s = -(b * Dx * c)
  hSecondaryG : Cy * (1 - D * Dx) = Dx
  hSecondaryH : Dy * (1 - C * Cx) = Cx

private def Case1bSignedAxialParameters.stepsA {a b : ℝ}
    (P : Case1bSignedAxialParameters a b) : List PauliStep :=
  axialStepsG P.Cx P.Sx P.Cy P.Sy (P.C * P.D) (-P.C) P.C P.D

private def Case1bSignedAxialParameters.stepsB {a b : ℝ}
    (P : Case1bSignedAxialParameters a b) : List PauliStep :=
  axialStepsH P.Dx P.Tx P.Dy P.Ty (P.C * P.D) (-P.D) (P.C * P.D) P.C P.c P.s

/-- The actual lifted conjugations agree with the two signed axial actions
in a common Pauli frame. The B action uses the indicated mediator tilt. -/
def Case1bSignedAxialParameters.Realizes {a b : ℝ}
    (P : Case1bSignedAxialParameters a b)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : Prop :=
  (∀ M, localLiftA g * M * (localLiftA g)ᴴ = pauliWord P.stepsA M) ∧
    (∀ M, localLiftB h * M * (localLiftB h)ᴴ = pauliWord P.stepsB M)

private theorem pauliWord_append (xs ys : List PauliStep)
    (M : CMatrix (Whole Qubit) (Whole Qubit)) :
    pauliWord (xs ++ ys) M = pauliWord ys (pauliWord xs M) :=
  List.foldl_append

private theorem eval_axialMatterTerms (a b : ℝ) :
    evalPauliTerms (axialMatterTerms a b) = (4 : ℂ) • (omegaDiag a b (a * b) ⊗ₖ pauliY) := by
  simp only [evalPauliTerms, axialMatterTerms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_smul, pauliString, pauli4, pauliI,
    omegaDiag, Matrix.smul_kronecker, smul_smul, Matrix.add_kronecker,
    Complex.ofReal_mul]
  norm_num
  abel

private theorem signed_axial_cosine_range (x y k : ℝ) (hk : IsSign k)
    (hx : 0 < x ∧ x < 1) (hy : y < 1) (he : y * (1 - k * x) = x) :
    -1 < k * x ∧ k * x < 1 / 2 ∧ k * x ≠ 0 := by
  rcases hk with rfl | rfl
  · simp only [one_mul] at he ⊢
    have hlt := mul_lt_mul_of_pos_right hy (sub_pos.mpr hx.2)
    exact ⟨by linarith [hx.1], by linarith, hx.1.ne'⟩
  · simp only [neg_mul, one_mul, neg_ne_zero] at he ⊢
    exact ⟨by linarith [hx.2], by linarith [hx.1], hx.1.ne'⟩

private theorem signed_axial_tilt_bound (t x y k d c s : ℝ) (hk : IsSign k)
    (hd : 0 < d ∧ d ≤ 1) (hc : c ≠ 0) (hs : t * c ^ 2 = s ^ 2)
    (hSq : y ^ 2 + x ^ 2 = 1) (hTilt : (y * s) ^ 2 = (d * x * c) ^ 2) :
    t * (1 - (k * x) ^ 2) ≤ (k * x) ^ 2 := by
  have he : t * (1 - x ^ 2) = d ^ 2 * x ^ 2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hc)).mp
    linear_combination -t * c ^ 2 * hSq + y ^ 2 * hs + hTilt
  have hdd : d ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd.1.le (sub_nonneg.mpr hd.2)]
  have hle : t * (1 - x ^ 2) ≤ x ^ 2 := by
    rw [he]
    simpa using mul_le_mul_of_nonneg_right hdd (sq_nonneg x)
  rcases hk with rfl | rfl <;> simpa using hle

/-- For a realized signed axial normal form, the two alternating words of
length four cannot both have zero mediator partial trace. -/
theorem caseC_case1b_signed_axial_depth_four
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (P : Case1bSignedAxialParameters a b)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hFrame : P.Realizes g h) :
    let G := localLiftA g
    let H := localLiftB h
    let ρ := omegaDiag a b (a * b) ⊗ₖ pauliY
    ¬ (partialTraceRight ((H * G * H * G) * ρ * (H * G * H * G)ᴴ) = 0 ∧
       partialTraceRight ((G * H * G * H) * ρ * (G * H * G * H)ᴴ) = 0) := by
  dsimp only
  rintro ⟨hH, hG⟩
  have hToWord (M : CMatrix (Whole Qubit) (Whole Qubit)) :
      pauliWord (P.stepsA ++ P.stepsB ++ P.stepsA ++ P.stepsB) M =
        (localLiftB h * localLiftA g * localLiftB h * localLiftA g) * M *
          (localLiftB h * localLiftA g * localLiftB h * localLiftA g)ᴴ := by
    simp only [pauliWord_append, ← hFrame.1, ← hFrame.2, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hToWord' (M : CMatrix (Whole Qubit) (Whole Qubit)) :
      pauliWord (P.stepsB ++ P.stepsA ++ P.stepsB ++ P.stepsA) M =
        (localLiftA g * localLiftB h * localLiftA g * localLiftB h) * M *
          (localLiftA g * localLiftB h * localLiftA g * localLiftB h)ᴴ := by
    simp only [pauliWord_append, ← hFrame.1, ← hFrame.2, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hReadH := pauliCoefficient_eq_zero_of_partialTrace 2 1
    (pauliWordTerms (P.stepsA ++ P.stepsB ++ P.stepsA ++ P.stepsB) (axialMatterTerms a b))
    (by rw [eval_pauliWordTerms, hToWord, eval_axialMatterTerms, Matrix.mul_smul,
      Matrix.smul_mul, partialTraceRight_smul_qubit, hH, smul_zero])
  have hReadG := pauliCoefficient_eq_zero_of_partialTrace 1 2
    (pauliWordTerms (P.stepsB ++ P.stepsA ++ P.stepsB ++ P.stepsA) (axialMatterTerms a b))
    (by rw [eval_pauliWordTerms, hToWord', eval_axialMatterTerms, Matrix.mul_smul,
      Matrix.smul_mul, partialTraceRight_smul_qubit, hG, smul_zero])
  have hC : (P.C : ℂ) = 1 ∨ (P.C : ℂ) = -1 := by
    rcases P.hC with hC | hC <;> simp [hC]
  have hD : (P.D : ℂ) = 1 ∨ (P.D : ℂ) = -1 := by
    rcases P.hD with hD | hD <;> simp [hD]
  have hPolyH : axialHghgPolynomial a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
      P.c P.s P.C P.D = 0 := by
    have hEq := axial_hghg_coefficient a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
      P.c P.s P.C P.D hC hD
    change _ = _ at hEq
    simp only [Case1bSignedAxialParameters.stepsA, Case1bSignedAxialParameters.stepsB] at hReadH
    rw [hEq] at hReadH
    unfold axialHghgPolynomial at hReadH ⊢
    exact_mod_cast hReadH
  have hPolyG : axialGhghPolynomial a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
      P.c P.s P.C P.D = 0 := by
    have hEq := axial_ghgh_coefficient a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
      P.c P.s P.C P.D hC hD
    change _ = _ at hEq
    simp only [Case1bSignedAxialParameters.stepsA, Case1bSignedAxialParameters.stepsB] at hReadG
    rw [hEq] at hReadG
    unfold axialGhghPolynomial at hReadG ⊢
    exact_mod_cast hReadG
  have hReduceH := axial_hghg_reduce a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
    P.c P.s P.C P.D P.hTiltG P.hTiltH P.hSquareG P.hSquareH P.hCircle
  have hReduceG := axial_ghgh_reduce a b P.Cx P.Sx P.Cy P.Sy P.Dx P.Tx P.Dy P.Ty
    P.c P.s P.C P.D P.hTiltG P.hTiltH P.hSquareH P.hSquareG P.hCircle
  rw [hPolyH, mul_zero, eq_comm, mul_eq_zero] at hReduceH
  rw [hPolyG, mul_zero, eq_comm, mul_eq_zero] at hReduceG
  have hAux (x : ℝ) (hx : 0 < x) : P.Sy * P.Ty * x * P.c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero P.hSy P.hTy) hx.ne') P.hc
  have hx := signed_axial_cosine_range P.Cx P.Dy P.C P.hC P.hCx P.hDy P.hSecondaryH
  have hy := signed_axial_cosine_range P.Dx P.Cy P.D P.hD P.hDx P.hCy P.hSecondaryG
  let t := (P.s / P.c) ^ 2
  have hs : P.s ≠ 0 := by
    intro h
    have htG := P.hTiltG
    rw [h, mul_zero] at htG
    exact (mul_ne_zero (mul_ne_zero ha.1.ne' P.hCx.1.ne') P.hc) htG.symm
  have ht : 0 < t := sq_pos_of_ne_zero (div_ne_zero hs P.hc)
  have hts : t * P.c ^ 2 = P.s ^ 2 := by dsimp only [t]; field_simp [P.hc]
  have hrt : P.s ^ 2 * (1 + t) = t := by
    linear_combination t * P.hCircle - hts
  have hxTilt := signed_axial_tilt_bound t P.Cx P.Sx P.C a P.c P.s P.hC ha P.hc hts
    P.hSquareG (congrArg (fun z : ℝ => z ^ 2) P.hTiltG)
  have hyTilt := signed_axial_tilt_bound t P.Dx P.Tx P.D b P.c P.s P.hD hb P.hc hts
    P.hSquareH (by rw [P.hTiltH, neg_sq])
  have hNormH := axial_hghg_normalize P.Cx P.Cy P.Dx P.Dy P.C P.D (P.s ^ 2) t P.hC P.hD
    (by linarith [hx.2.1]) (by linarith [hy.2.1]) (by linarith) P.hSecondaryG P.hSecondaryH hrt
  have hNormG := axial_ghgh_normalize P.Cx P.Cy P.Dx P.Dy P.C P.D (P.s ^ 2) t P.hC P.hD
    (by linarith [hx.2.1]) (by linarith [hy.2.1]) (by linarith) P.hSecondaryG P.hSecondaryH hrt
  rw [hReduceH.resolve_left (hAux b hb.1), mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at hNormH
  rw [hReduceG.resolve_left (hAux a ha.1), mul_zero, eq_comm, mul_eq_zero] at hNormG
  have hCD := mul_ne_zero P.hC.ne_zero P.hD.ne_zero
  exact case1b_signed_axial_depth_four_no_survivor _ _ _ hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1
    hy.2.2 ht hxTilt hyTilt (hNormH.resolve_left (mul_ne_zero hCD P.hCx.1.ne'))
    (hNormG.resolve_left (mul_ne_zero hCD P.hDx.1.ne'))

/-- An alphabet passing the Case 1b word tests contains no opposite pair
realizing the nonperpendicular signed axial actions. -/
theorem caseC_case1b_no_signed_axial_pair
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (P : Case1bSignedAxialParameters a b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hg : g ∈ GA) (hh : h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ¬ P.Realizes g h := by
  intro hFrame
  apply caseC_case1b_signed_axial_depth_four a b ha hb P g h hFrame
  exact ⟨hAnn _ (genByLocal_mul
      (genByLocal_mul (genByLocal_mul (genByLocal_siteB hh) (genByLocal_siteA hg))
        (genByLocal_siteB hh)) (genByLocal_siteA hg)),
    hAnn _ (genByLocal_mul
      (genByLocal_mul (genByLocal_mul (genByLocal_siteA hg) (genByLocal_siteB hh))
        (genByLocal_siteA hg)) (genByLocal_siteB hh))⟩

/-- The exact product-correlation reduction carries the signed axial
exclusion to nonnegative-correlation Case 2b pairs. -/
theorem caseC_case2b_nonnegative_no_signed_axial_pair
    (a b c : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hc₀ : 0 ≤ c) (hc : c ≠ a * b)
    (P : Case1bSignedAxialParameters a b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ¬ P.Realizes g h := by
  obtain ⟨hg', hh', _, _, _, _, hAnn'⟩ :=
    caseC_case2b_nonnegative_pair_to_case1b a b c ha.1 hb.1 hc₀ hc
      GA GB hAu hAm hAa hBu hBm hBa g h hg hh hgC hhC hAnn
  exact caseC_case1b_no_signed_axial_pair a b ha hb P _ _ g h hg' hh' hAnn'

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
