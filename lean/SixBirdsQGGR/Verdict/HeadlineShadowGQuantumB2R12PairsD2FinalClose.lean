import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Unconditional

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2FinalClose

open HeadlineShadowGQuantumB2R12PairsD2 HeadlineShadowGQuantumB2R12PairsD2Close
open HeadlineShadowGQuantumB2R12PairsD2Finish HeadlineShadowGQuantumB2R12PairsD2Complete
open HeadlineShadowGQuantumB2R12PairsD2Final HeadlineShadowGQuantumB2R12PairsD2CloseAll
open HeadlineShadowGQuantumB2R12PairsD2Master HeadlineShadowGQuantumB2R12PairsD2Unconditional
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Gate := CMatrix (Qubit × Qubit) (Qubit × Qubit)

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy
  TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VA TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM TwoAngleKak.gate
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.diagonal_frames_for
  TwoAngleKak.diagonal_bias_data TwoAngleKak.adj TwoAngleKak.adj_gate
  TwoAngleKak.output_axis_orth_shadow axisY axisZ axisZ_norm
  swap_genByLocal_annihilation swapPathMatrix_omegaDiag unit_axes_of_common_perp
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private correlationAxis outputAxis outputAxis_norm
  pauli_axis_y pauli_axis_z dot3_swap dot3_smul_left
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private def scalarCoefficient (G : TwoAngleKak) : ℝ :=
  let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  z 1 * m 0 * Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) -
    z 0 * m 1 * Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G)

private theorem singleBias_scalar_trace
    (a c : ℝ) (hc : c ≠ 0) (G : TwoAngleKak) (h : Gate)
    (hAB : IsCaseAB h)
    (hG : partialTraceRight (localLiftA (TwoAngleKak.gate G) *
      (omegaDiag a 0 c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate G))ᴴ) = 0)
    (hHG : let W := localLiftB h * localLiftA (TwoAngleKak.gate G)
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    partialTraceM2 (h * (pauliZ ⊗ₖ pauliVec (correlationAxis G)) * hᴴ) = 0 ∧
      (scalarCoefficient G ≠ 0 →
        partialTraceM2 (h * (pauliZ ⊗ₖ pauliVec (outputAxis G)) * hᴴ) = 0) := by
  let I : CMatrix Qubit Qubit := 1
  let BZ : CMatrix Qubit Qubit := (a : ℂ) • I + (c : ℂ) • pauliZ
  have hω : omegaDiag a 0 c = (4 : ℂ)⁻¹ • (I ⊗ₖ I + pauliZ ⊗ₖ BZ) := by
    simp only [omegaDiag, I, BZ, Complex.ofReal_zero, zero_smul, add_zero,
      Matrix.kronecker_add, Matrix.kronecker_smul]
    congr 1
    abel
  dsimp only at hHG
  rw [hω, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_smul_qubit] at hHG
  have hc' : c ≠ a * 0 := by simpa only [mul_zero] using hc
  obtain ⟨hz, hm, hd⟩ := TwoAngleKak.diagonal_bias_data G a 0 c hc' hG
  have hNorm : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  have hTests := caseC_extract_u3_and_wB (TwoAngleKak.θ G) (TwoAngleKak.cx G) (TwoAngleKak.cy G)
    (TwoAngleKak.UA G) (TwoAngleKak.UM G) (TwoAngleKak.VA G) (TwoAngleKak.VM G)
    (TwoAngleKak.uA G) (TwoAngleKak.uM G) (TwoAngleKak.vA G) (TwoAngleKak.vM G)
    (TwoAngleKak.cy_pos G) (TwoAngleKak.cy_le G) (TwoAngleKak.cx_le G)
    axisZ axisY axisZ_norm hNorm hz hm hd I BZ h
    (by rw [pauli_axis_z, pauli_axis_y]
        exact (smul_eq_zero.mp hHG).resolve_left (by norm_num))
  let v := (blochRot (TwoAngleKak.UM G)).mulVec
    ![(blochRot (TwoAngleKak.VM G)).mulVec axisY 0 * Real.cos (2 * TwoAngleKak.cy G),
      (blochRot (TwoAngleKak.VM G)).mulVec axisY 1 * Real.cos (2 * TwoAngleKak.cx G), 0]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hB (w : Fin 3 → ℝ) : partialTraceM2 (h * (BZ ⊗ₖ pauliVec w) * hᴴ) =
      (c : ℂ) • partialTraceM2 (h * (pauliZ ⊗ₖ pauliVec w) * hᴴ) := by
    simp only [BZ, I, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_add,
      partialTraceM2_smul, hAB w, smul_zero, zero_add]
  have hW := hTests.2.1
  change partialTraceM2 (h * (BZ ⊗ₖ pauliVec (correlationAxis G)) * hᴴ) = 0 at hW
  rw [hB] at hW
  refine ⟨(smul_eq_zero.mp hW).resolve_left hcC, fun hq => ?_⟩
  have hQ := hTests.2.2.1
  change partialTraceM2 (h * (I ⊗ₖ pauliVec v +
    (scalarCoefficient G : ℂ) • (BZ ⊗ₖ pauliVec (outputAxis G))) * hᴴ) = 0 at hQ
  simp only [I, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceM2_add, partialTraceM2_smul, hAB v, zero_add, hB] at hQ
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hQ).resolve_left
    (Complex.ofReal_ne_zero.mpr hq))).resolve_left hcC

private theorem polar_trace_orthogonal
    (θ β : ℝ) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 4)
    (p n : Fin 3 → ℝ) (hp : normSq3 p = 1) (hn : normSq3 n = 1)
    (hpPos : p ≠ axisZ) (hpNeg : p ≠ -axisZ) (LA LM : CMatrix Qubit Qubit)
    (hLA : LAᴴ * LA = 1 ∧ LA * LAᴴ = 1) (hLM : LMᴴ * LM = 1 ∧ LM * LMᴴ = 1)
    (w : Fin 3 → ℝ)
    (hTrace : let h := Complex.exp (Complex.I * (θ : ℂ)) • ((LA ⊗ₖ LM) * expCaseB β p n)
      partialTraceM2 (h * (pauliZ ⊗ₖ pauliVec w) * hᴴ) = 0) :
    dot3 w n = 0 := by
  dsimp only at hTrace
  rw [← pauli_axis_z, partialTraceM2_caseB_pauliVec θ β p n axisZ w LA LM hLM hn] at hTrace
  have hCross : LA * pauliVec (cross3 p axisZ) * LAᴴ ≠ 0 := by
    rw [conj_pauliVec_eq_blochRot LA hLA]
    intro he
    have hV : (blochRot LA).mulVec (cross3 p axisZ) = 0 :=
      pauliVec_injective (he.trans (by simp [pauliVec]))
    have hLA' : LAᴴᴴ * LAᴴ = 1 ∧ LAᴴ * LAᴴᴴ = 1 := by simpa using ⟨hLA.2, hLA.1⟩
    have hZero := congrArg ((blochRot LAᴴ).mulVec) hV
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← blochRot_mul LAᴴ LA hLA' hLA,
      hLA.1, blochRot_one, Matrix.one_mulVec] at hZero
    exact ((cross3_eq_zero_iff_eq_or_neg p axisZ hp axisZ_norm).mp hZero).elim hpPos hpNeg
  have hSin : 0 < Real.sin (2 * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hTrace).resolve_right hCross)
  rw [dot3_swap]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hSin.ne')
 

private theorem polar_square_axes
    (θ β : ℝ) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 4)
    (p n : Fin 3 → ℝ) (hp : normSq3 p = 1) (hn : normSq3 n = 1)
    (LA LM : CMatrix Qubit Qubit)
    (hLA : LAᴴ * LA = 1 ∧ LA * LAᴴ = 1) (hLM : LMᴴ * LM = 1 ∧ LM * LMᴴ = 1)
    (hSq : let H := Complex.exp (Complex.I * (θ : ℂ)) • ((LA ⊗ₖ LM) * expCaseB β p n)
      IsCaseAB (H * H)) :
    let q := (blochRot LA).mulVec p
    let m := (blochRot LM).mulVec n
    (p = q ∨ p = -q) ∨ (n = m ∨ n = -m) := by
  intro q m
  let E := expCaseB β p n
  let E' := expCaseB β q m
  let L := LA ⊗ₖ LM
  have hMove : L * E = E' * L := by
    dsimp only [E', L, m, q]
    rw [← expCaseB_conj_local β p n LA LM hLA hLM, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, hLA.1, hLM.1, Matrix.one_kronecker_one, Matrix.mul_one]
  have hPlain : IsCaseAB ((L * E) * (L * E)) := by
    apply isCaseAB_smul (θ := θ + θ)
    have hPhase : Complex.I * ((θ + θ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) := by push_cast; ring
    dsimp only at hSq
    simpa only [hPhase, Complex.exp_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, E, L] using hSq
  conv at hPlain => arg 1; arg 2; rw [hMove]
  have hFactored : IsCaseAB ((L * (E * E')) * L) := by
    simpa only [Matrix.mul_assoc] using hPlain
  have hProduct := isCaseAB_conj_local_right LA LM hLA hLM hFactored
  have hProduct' := isCaseAB_conj_local_left LA LM hLA hLM hProduct
  exact caseB_product_axes_aligned β β p n q m ⟨hβ, hβ'⟩ ⟨hβ, hβ'⟩
    hp hn ((blochRot_dot LA hLA p p).trans hp) ((blochRot_dot LM hLM n n).trans hn) hProduct'

private theorem singleBias_caseB_input_tests
    (a c : ℝ) (hc : c ≠ 0) (GA GB : Set Gate)
    (G : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA)
    (θ β : ℝ) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 4)
    (p n : Fin 3 → ℝ) (hp : normSq3 p = 1) (hn : normSq3 n = 1)
    (hpPos : p ≠ axisZ) (hpNeg : p ≠ -axisZ) (LA LM : CMatrix Qubit Qubit)
    (hLA : LAᴴ * LA = 1 ∧ LA * LAᴴ = 1) (hLM : LMᴴ * LM = 1 ∧ LM * LMᴴ = 1)
    (hh : Complex.exp (Complex.I * (θ : ℂ)) • ((LA ⊗ₖ LM) * expCaseB β p n) ∈ GB)
    (hAB : ∀ h ∈ GB, IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 axisY n = 0 ∧ dot3 (correlationAxis G) n = 0 ∧
      (scalarCoefficient G ≠ 0 → dot3 (outputAxis G) n = 0) := by
  let H := Complex.exp (Complex.I * (θ : ℂ)) • ((LA ⊗ₖ LM) * expCaseB β p n)
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hc' : c ≠ 0 * a := by simpa only [zero_mul] using hc
  have hY := (caseC_diagonal_depth1_trace_tests 0 a c hc' H (hSwap _ (genByLocal_siteA hh))).2
  rw [← pauli_axis_y] at hY
  have hTests := singleBias_scalar_trace a c hc G H (hAB _ hh) (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  exact ⟨polar_trace_orthogonal θ β hβ hβ' p n hp hn hpPos hpNeg LA LM hLA hLM _ hY,
    polar_trace_orthogonal θ β hβ hβ' p n hp hn hpPos hpNeg LA LM hLA hLM _ hTests.1,
    fun hq => polar_trace_orthogonal θ β hβ hβ' p n hp hn hpPos hpNeg LA LM hLA hLM _ (hTests.2 hq)⟩

set_option maxHeartbeats 650000 in
/-- A nonzero scalar coefficient or a correlation row with a component
orthogonal to the shadow forces one mediator axis throughout the unbiased
Case A/B alphabet in the mixed single-bias branch. -/
theorem caseC_case2b_singleBias_unbiased_axis_of_cartan_row
    (a c : ℝ) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAB : ∀ h ∈ GB, IsCaseAB h)
    (hNotLocal : ¬ ∀ h ∈ GB, IsLocalProduct h)
    (hNotZ : ¬ ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h)
    (g : Gate) (hg : g ∈ GA)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (hRow : ∃ (θ x y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < y ∧ y ≤ x ∧ x ≤ Real.pi / 4 ∧
      g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x y 0 * (VA ⊗ₖ VM)) ∧
      let z := (blochRot VA).mulVec ![0, 0, 1]
      let m := (blochRot VM).mulVec ![0, 1, 0]
      let w := (blochRot UM).mulVec ![z 0 * Real.sin (2 * y), z 1 * Real.sin (2 * x), 0]
      (z 1 * m 0 * Real.cos (2 * x) * Real.sin (2 * y) ≠
        z 0 * m 1 * Real.sin (2 * x) * Real.cos (2 * y)) ∨ w 0 ≠ 0 ∨ w 2 ≠ 0) :
    ∃ n : Fin 3 → ℝ, normSq3 n = 1 ∧ dot3 ![0, 1, 0] n = 0 ∧
      ∀ h ∈ GB, PreservesAxisM n h := by
  have hc' : c ≠ a * 0 := by simpa only [mul_zero] using hc
  obtain ⟨θg, x, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hgEq, hq⟩ := hRow
  let G := TwoAngleKak.mk θg x y UA UM VA VM hUA hUM hVA hVM hy hyx hx
  change g = TwoAngleKak.gate G at hgEq
  subst g
  have hGA : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have huY := TwoAngleKak.output_axis_orth_shadow G a 0 c hc' (hAnn _ (genByLocal_siteA hGA))
  have hDirection : ∃ d : Fin 3 → ℝ, normSq3 d ≠ 0 ∧ dot3 axisY d = 0 ∧
      ∀ v, dot3 axisY v = 0 → dot3 (correlationAxis G) v = 0 →
        (scalarCoefficient G ≠ 0 → dot3 (outputAxis G) v = 0) → dot3 d v = 0 := by
    rcases hq with hq | hw
    · exact ⟨outputAxis G, by rw [outputAxis_norm]; norm_num, huY,
        fun _ _ _ h => h (sub_ne_zero.mpr hq)⟩
    · let w := correlationAxis G
      let d : Fin 3 → ℝ := ![w 0, 0, w 2]
      have hd : normSq3 d ≠ 0 := by
        intro he
        simp only [d, normSq3, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero, add_zero] at he
        change w 0 ≠ 0 ∨ w 2 ≠ 0 at hw
        rcases hw with h | h
        · nlinarith only [he, sq_pos_of_ne_zero h, sq_nonneg (w 2)]
        · nlinarith only [he, sq_pos_of_ne_zero h, sq_nonneg (w 0)]
      refine ⟨d, hd, by simp [d, dot3, axisY, fin3_vec_2], ?_⟩
      intro v hvY hvw _
      have hv₁ : v 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hvY
      simpa [d, dot3, hv₁, fin3_vec_2] using hvw
  obtain ⟨d, hd, hdY, hdTest⟩ := hDirection
  obtain ⟨θ, β, p, n, LA, LM, hβ, hβ', hp, hn, hLA, hLM, hh, hpPos, hpNeg⟩ :=
    exists_entangling_nonAxis_of_not_preservesAxis GB hBu hBm hBa hAB hNotLocal axisZ axisZ_norm hNotZ
  obtain ⟨hnY, hnc, hnu⟩ := singleBias_caseB_input_tests a c hc GA GB G hg θ β hβ hβ' p n hp hn
    hpPos hpNeg LA LM hLA hLM hh hAB hAnn
  have hdn := hdTest n hnY hnc hnu
  refine ⟨n, hn, hnY, lock_medAxis_of_entangling_out GB hBu hBm hBa hAB hNotLocal
    axisZ n axisZ_norm hn hNotZ ?_⟩
  intro φ γ p' n' PA PM hγ hγ' hp' hn' hPA hPM hh' hpPos' hpNeg'
  let H := Complex.exp (Complex.I * (φ : ℂ)) • ((PA ⊗ₖ PM) * expCaseB γ p' n')
  let pOut := (blochRot PA).mulVec p'
  let nOut := (blochRot PM).mulVec n'
  have hInput := singleBias_caseB_input_tests a c hc GA GB G hg φ γ hγ hγ' p' n' hp' hn'
    hpPos' hpNeg' PA PM hPA hPM hh' hAB hAnn
  have hAlign (v : Fin 3 → ℝ) (hv : normSq3 v = 1)
      (hvY : dot3 axisY v = 0) (hdv : dot3 d v = 0) : v = n ∨ v = -n :=
    unit_axes_of_common_perp n v d hn hv hd hnY hvY hdY hdn hdv
  have hnAlign := hAlign n' hn' hInput.1 (hdTest n' hInput.1 hInput.2.1 hInput.2.2)
  have hSquare := polar_square_axes φ γ hγ hγ' p' n' hp' hn' PA PM hPA hPM (hAB _ (hBm _ hh' _ hh'))
  rcases hSquare with hpAlign | hnOut
  · change p' = pOut ∨ p' = -pOut at hpAlign
    have hpOut : normSq3 pOut = 1 := (blochRot_dot PA hPA _ _).trans hp'
    have hnOut : normSq3 nOut = 1 := (blochRot_dot PM hPM _ _).trans hn'
    have hOutPos : pOut ≠ axisZ := by
      intro he
      rcases hpAlign with e | e
      · exact hpPos' (e.trans he)
      · exact hpNeg' (e.trans (congrArg Neg.neg he))
    have hOutNeg : pOut ≠ -axisZ := by
      intro he
      rcases hpAlign with e | e
      · exact hpNeg' (e.trans he)
      · exact hpPos' (by rw [e, he, neg_neg])
    have hPA' : PAᴴᴴ * PAᴴ = 1 ∧ PAᴴ * PAᴴᴴ = 1 := by simpa using ⟨hPA.2, hPA.1⟩
    have hPM' : PMᴴᴴ * PMᴴ = 1 ∧ PMᴴ * PMᴴᴴ = 1 := by simpa using ⟨hPM.2, hPM.1⟩
    have hAdj := hBa H hh'
    rw [show Hᴴ = _ from polar_adjoint hp' hn' hPA hPM] at hAdj
    have hOut := singleBias_caseB_input_tests a c hc GA GB G hg (-φ) γ hγ hγ' pOut
      (-nOut) hpOut (by simpa only [normSq3, dot3, Pi.neg_apply, neg_mul_neg] using hnOut) hOutPos hOutNeg
      PAᴴ PMᴴ hPA' hPM' hAdj hAB hAnn
    have hNeg (v : Fin 3 → ℝ) (he : dot3 v (-nOut) = 0) : dot3 v nOut = 0 := by
      rw [dot3_swap v, ← neg_one_smul ℝ nOut, dot3_smul_left, dot3_swap nOut] at he
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    have hnY' := hNeg _ hOut.1
    exact hAlign nOut hnOut hnY'
      (hdTest nOut hnY' (hNeg _ hOut.2.1) (fun h => hNeg _ (hOut.2.2 h)))
  · change n' = nOut ∨ n' = -nOut at hnOut
    change nOut = n ∨ nOut = -n
    rcases hnOut with e | e <;> rcases hnAlign with f | f
    · exact Or.inl (e.symm.trans f)
    · exact Or.inr (e.symm.trans f)
    · exact Or.inr (by rw [← f, e, neg_neg])
    · exact Or.inl (by rw [← neg_neg nOut, ← e, f, neg_neg])


open private TwoAngleKak.sin_x_pos TwoAngleKak.sin_y_pos parallel_shadow_of_two_axis_tests
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private scalar_row_with_dual cartan_cos_pos
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll
open private undo_bloch_rotation nonmaximal_plane_alignment
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem scalarCoefficient_ne_of_oblique
    (G : TwoAngleKak) (hyx : TwoAngleKak.cy G < TwoAngleKak.cx G)
    (hx : TwoAngleKak.cx G < Real.pi / 4)
    (a c : ℝ) (hc : c ≠ a * 0)
    (hG : partialTraceRight (localLiftA (TwoAngleKak.gate G) *
      (omegaDiag a 0 c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate G))ᴴ) = 0)
    (hOblique : let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
      z 0 ≠ 0 ∧ z 1 ≠ 0) :
    scalarCoefficient G ≠ 0 := by
  let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let C := Real.cos (2 * TwoAngleKak.cx G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  have hC : 0 < C := cartan_cos_pos _ ((TwoAngleKak.cy_pos G).trans hyx) hx
  have hCD : C < D := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
    (by linarith [TwoAngleKak.cy_pos G]) (by linarith) (by linarith)
  have hNorm : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans
    (by norm_num [normSq3, dot3, axisY, fin3_vec_2])
  obtain ⟨_, hm, hd⟩ := TwoAngleKak.diagonal_bias_data G a 0 c hc hG
  obtain ⟨t, ht, _, hCoeff⟩ := scalar_row_with_dual z m S T C D
    (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
    (mul_ne_zero (mul_ne_zero hOblique.1 hC.ne') (TwoAngleKak.sin_y_pos G).ne') hNorm hm hd
  change scalarCoefficient G = t * (z 0 * z 1 * (C ^ 2 - D ^ 2)) at hCoeff
  rw [hCoeff]
  exact mul_ne_zero ht (mul_ne_zero (mul_ne_zero hOblique.1 hOblique.2)
    (by have h := mul_lt_mul_of_pos_right hCD (show 0 < C + D by linarith)
        intro he
        nlinarith [sub_eq_zero.mp he]))

private theorem singleBias_strict_axial
    (a c : ℝ) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA)
    (hyx : TwoAngleKak.cy G < TwoAngleKak.cx G) (hx : TwoAngleKak.cx G < Real.pi / 4)
    (θ β : ℝ) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 4)
    (p n : Fin 3 → ℝ) (hp : normSq3 p = 1) (hn : normSq3 n = 1)
    (hpPos : p ≠ axisZ) (hpNeg : p ≠ -axisZ) (LA LM : CMatrix Qubit Qubit)
    (hLA : LAᴴ * LA = 1 ∧ LA * LAᴴ = 1) (hLM : LMᴴ * LM = 1 ∧ LM * LMᴴ = 1)
    (hh : Complex.exp (Complex.I * (θ : ℂ)) • ((LA ⊗ₖ LM) * expCaseB β p n) ∈ GB)
    (hAB : ∀ h ∈ GB, IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    z 0 = 0 ∨ z 1 = 0 := by
  intro z
  by_contra hOblique
  have hOblique : z 0 ≠ 0 ∧ z 1 ≠ 0 := not_or.mp hOblique
  let F := TwoAngleKak.adj G
  have hf : TwoAngleKak.gate F ∈ GA := by
    rw [show TwoAngleKak.gate F = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
    exact hAa _ hg
  have hFadj : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hf
  have hc' : c ≠ a * 0 := by simpa only [mul_zero] using hc
  have hAnnG := hAnn _ (genByLocal_siteA hg)
  have hAnnF := hAnn _ (genByLocal_siteA hf)
  have hCorr (E : TwoAngleKak) (he : TwoAngleKak.gate E ∈ GA)
      (he' : TwoAngleKak.gate (TwoAngleKak.adj E) ∈ GA) (hq : scalarCoefficient E ≠ 0) :
      correlationAxis E = correlationAxis E 1 • axisY := by
    obtain ⟨hnY, hwn, hAxis⟩ := singleBias_caseB_input_tests a c hc GA GB E he θ β hβ hβ'
      p n hp hn hpPos hpNeg LA LM hLA hLM hh hAB hAnn
    have hwu : dot3 (correlationAxis E) (outputAxis E) = 0 := by
      unfold correlationAxis outputAxis
      rw [blochRot_dot _ (TwoAngleKak.uM E)]
      simp [dot3, axisZ, fin3_vec_2]
    exact parallel_shadow_of_two_axis_tests (outputAxis E) n (correlationAxis E)
      (outputAxis_norm E) (by rw [hn]; norm_num)
      (TwoAngleKak.output_axis_orth_shadow E a 0 c hc' (hAnn _ (genByLocal_siteA he')))
      hnY ((dot3_swap n (outputAxis E)).trans (hAxis hq)) hwu ((dot3_swap n _).trans hwn)
  have hq := scalarCoefficient_ne_of_oblique G hyx hx a c hc' hAnnG hOblique
  let z' := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let m' := (blochRot (TwoAngleKak.VM F)).mulVec axisY
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let C := Real.cos (2 * TwoAngleKak.cx G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  have hS : 0 < S := TwoAngleKak.sin_x_pos G
  have hT : 0 < T := TwoAngleKak.sin_y_pos G
  have hC : 0 < C := cartan_cos_pos _ ((TwoAngleKak.cy_pos G).trans hyx) hx
  have hD : 0 < D := cartan_cos_pos _ (TwoAngleKak.cy_pos G) (hyx.trans hx)
  obtain ⟨hz, _, hDual⟩ := TwoAngleKak.diagonal_bias_data G a 0 c hc' hAnnG
  obtain ⟨hz', _, hDual'⟩ := TwoAngleKak.diagonal_bias_data F a 0 c hc' hAnnF
  have hCosG := hCorr G hg hf hq
  have hW : ![z 0 * T, z 1 * S, 0] = correlationAxis G 1 • m' :=
    undo_bloch_rotation _ (TwoAngleKak.uM G) _ axisY _ hCosG
  have hm'₀ : m' 0 ≠ 0 := by
    intro he
    have h := congrFun hW 0
    change z 0 * T = _ * m' 0 at h
    rw [he, mul_zero] at h
    exact mul_ne_zero hOblique.1 hT.ne' h
  have hm'₁ : m' 1 ≠ 0 := by
    intro he
    have h := congrFun hW 1
    change z 1 * S = _ * m' 1 at h
    rw [he, mul_zero] at h
    exact mul_ne_zero hOblique.2 hS.ne' h
  have hz'N : normSq3 z' = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
  change z' 2 = 0 at hz'
  change z' 0 * C * T * m' 1 = z' 1 * S * D * m' 0 at hDual'
  have hOblique' : z' 0 ≠ 0 ∧ z' 1 ≠ 0 := by
    constructor
    · intro he
      rw [he, zero_mul, zero_mul, zero_mul, eq_comm] at hDual'
      have h := (mul_eq_zero.mp hDual').resolve_right hm'₀
      have h := ((mul_eq_zero.mp h).resolve_right hD.ne')
      have h := (mul_eq_zero.mp h).resolve_right hS.ne'
      simp [normSq3, dot3, he, h, hz'] at hz'N
    · intro he
      rw [he, zero_mul, zero_mul, zero_mul] at hDual'
      have h := (mul_eq_zero.mp hDual').resolve_right hm'₁
      have h := ((mul_eq_zero.mp h).resolve_right hT.ne')
      have h := (mul_eq_zero.mp h).resolve_right hC.ne'
      simp [normSq3, dot3, he, h, hz'] at hz'N
  have hq' := scalarCoefficient_ne_of_oblique F hyx hx a c hc' hAnnF hOblique'
  have hCosF := hCorr F hf hFadj hq'
  have hW' : ![z' 0 * T, z' 1 * S, 0] = correlationAxis F 1 • m := by
    have h := undo_bloch_rotation _ (TwoAngleKak.uM F) _ axisY _ hCosF
    change ![z' 0 * T, z' 1 * S, 0] =
      correlationAxis F 1 • (blochRot (TwoAngleKak.VM G)ᴴᴴ).mulVec axisY at h
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h
  have hzN : normSq3 z = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
  have hY : normSq3 axisY = 1 := by norm_num [normSq3, dot3, axisY, fin3_vec_2]
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans hY
  have hm'N : normSq3 m' = 1 := (blochRot_dot _ (TwoAngleKak.vM F) _ _).trans hY
  have hFrame := nonmaximal_plane_alignment (TwoAngleKak.cx G) (TwoAngleKak.cy G)
    (TwoAngleKak.cy_pos G) hyx.le hx.le (hyx.trans hx) z z' m m' hzN hz'N hmN hm'N hz hz'
    _ _ hW hW' hDual hDual'
  exact hFrame.1.elim (fun he => hyx.ne he.symm) (mul_ne_zero hOblique.1 hOblique.2)

set_option maxHeartbeats 650000 in
/-- In single-bias Case 2b, a strictly unequal, nonmaximal Cartan frame
on the biased arm has an axial input matter direction if the opposite
Case A/B alphabet is neither local nor preserves its matter Z line. -/
theorem caseC_case2b_singleBias_strict_input_axial
    (a c : ℝ) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAB : ∀ h ∈ GB, IsCaseAB h)
    (hNotLocal : ¬ ∀ h ∈ GB, IsLocalProduct h)
    (hNotZ : ¬ ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (g : Gate) (hg : g ∈ GA)
    (θ x y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (hy : 0 < y) (hyx : y < x) (hx : x < Real.pi / 4)
    (he : g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x y 0 * (VA ⊗ₖ VM))) :
    let z := (blochRot VA).mulVec ![0, 0, 1]
    z 0 = 0 ∨ z 1 = 0 := by
  let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx.le hx.le
  change g = TwoAngleKak.gate G at he
  have hG : TwoAngleKak.gate G ∈ GA := he ▸ hg
  obtain ⟨φ, β, p, n, LA, LM, hβ, hβ', hp, hn, hLA, hLM, hh, hpPos, hpNeg⟩ :=
    exists_entangling_nonAxis_of_not_preservesAxis GB hBu hBm hBa hAB hNotLocal axisZ axisZ_norm hNotZ
  exact singleBias_strict_axial a c hc GA GB hAa G hG hyx hx φ β hβ hβ' p n hp hn hpPos hpNeg
    LA LM hLA hLM hh hAB hAnn


open private omegaDiag_reduced_b_zero omegaDiag_off_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final
open private unit_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private conjugate_kron conjugate_smul unit_kron unitaryConjugate
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

/-- The algebra spanned by the four scalar-block Pauli products in the
aligned matter and mediator coordinates. -/
def InScalarBlockAlgebra (P : Gate) : Prop :=
  ∃ c₀ c₁ c₂ c₃ : ℂ, P = c₀ • 1 + c₁ • (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) +
    c₂ • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) + c₃ • (pauliX ⊗ₖ pauliZ)

/-- A common frame that preserves the single-bias input and puts the two
alphabets in the coordinates of the scalar diagonal-block theorem. -/
def SingleBiasScalarFrame (GA GB : Set Gate) : Prop :=
  ∃ A M : CMatrix Qubit Qubit,
    (Aᴴ * A = 1 ∧ A * Aᴴ = 1) ∧ (Mᴴ * M = 1 ∧ M * Mᴴ = 1) ∧
    A * pauliZ * Aᴴ = pauliZ ∧ M * pauliY * Mᴴ = pauliY ∧
    (∀ g ∈ GA,
      let g' := (A ⊗ₖ M) * g * (A ⊗ₖ M)ᴴ
      ∀ P, InScalarBlockAlgebra P →
        InScalarBlockAlgebra (g'ᴴ * P * g') ∧ InScalarBlockAlgebra (g' * P * g'ᴴ)) ∧
    (∀ h ∈ GB, PreservesAxisM ![0, 0, 1]
      (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * h * ((1 : CMatrix Qubit Qubit) ⊗ₖ M)ᴴ))

/-- The scalar-block condition in a common frame returns PPT in the
original coordinates. -/
theorem caseC_case2b_singleBias_ppt_of_scalar_frame
    (a c : ℝ) (hPSD : (omegaDiag a 0 c).PosSemidef)
    (GA GB : Set Gate) (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hFrame : SingleBiasScalarFrame GA GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨A, M, hA, hM, hAZ, hMY, hAAlg, hBZ⟩ := hFrame
  apply ppt_of_local_frame_change A 1 M hA ⟨by simp, by simp⟩ hM hMY GA GB _ hAnn _ W hW ρ hρ
  intro AA BB Ω _ W' hW' ρ' hρ'
  have hΩ : Ω = omegaDiag a 0 c := by
    let T : CMatrix Path Path := A ⊗ₖ (1 : CMatrix Qubit Qubit)
    change unitaryConjugate T (omegaDiag a 0 c) = _
    have hAdd (X Y : CMatrix Path Path) :
        unitaryConjugate T (X + Y) = unitaryConjugate T X + unitaryConjugate T Y := by
      simp only [unitaryConjugate, Matrix.mul_add, Matrix.add_mul]
    simp only [omegaDiag_reduced_b_zero, conjugate_smul, hAdd]
    have h₁ : unitaryConjugate T (1 : CMatrix Path Path) = 1 := by
      simpa only [unitaryConjugate, Matrix.mul_one] using (unit_kron hA
        (show (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1 ∧ (1 : CMatrix Qubit Qubit) * 1ᴴ = 1 by simp)).2
    rw [h₁]
    dsimp only [T]
    rw [conjugate_kron, conjugate_kron]
    simp only [unitaryConjugate, hAZ, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hΩ]
  apply caseC_case2b_singleBias_ppt_of_scalar_blocks a c hPSD AA BB _ _ _ _ hW' ρ' hρ'
  · rintro _ ⟨g, hg, rfl⟩ P hP
    exact hAAlg g hg P hP
  · rintro _ ⟨h, hh, rfl⟩
    have hT : ((1 : CMatrix Qubit Qubit) ⊗ₖ M)ᴴ * (1 ⊗ₖ M) = 1 ∧
        ((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (1 ⊗ₖ M)ᴴ = 1 :=
      unit_kron ⟨by simp, by simp⟩ hM
    exact unit_mul (unit_mul hT (hBu h hh))
      (by simpa only [Matrix.conjTranspose_conjTranspose] using ⟨hT.2, hT.1⟩)
  · rintro _ ⟨h, hh, rfl⟩
    exact hBZ h hh

/-- Discharge every single-bias branch with the frozen PPT results once
the mixed residual supplies a common scalar-block frame. -/
theorem caseC_case2b_singleBias_ppt_of_residual_frame
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0)
    (hPSD : (omegaDiag a 0 c).PosSemidef) (hSep : IsPSDProductSum (omegaDiag a 0 c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (hFrame : (∃ g ∈ GA, ¬ IsCaseAB g) → (∀ h ∈ GB, IsCaseAB h) →
      (¬ ∀ h ∈ GB, IsLocalProduct h) → (¬ ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h) →
      SingleBiasScalarFrame GA GB)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · exact caseC_case2b_ppt_of_biased_caseAB_arm a 0 c ha.le le_rfl
      (by simpa only [mul_zero] using hc) hPSD hSep GA GB hAu hAm hAa hBu hBm hBa
      (Or.inl ⟨ha, hA⟩) hAnn W hW ρ hρ
  by_cases hB : ∃ h ∈ GB, ¬ IsCaseAB h
  · exact caseC_case2b_singleBias_ppt_of_unbiased_caseC a c ha hc hPSD hSep GA GB hAu hAm hAa
      hBu hBm hBa hB hAnn W hW ρ hρ
  by_cases hLocal : ∀ h ∈ GB, IsLocalProduct h
  · exact purelyLocal_B_genByLocal_ppt GA GB hLocal _ hSep W hW ρ hρ
  by_cases hZ : ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h
  · exact oneSite_z_genByLocal_ppt_B GA GB hBu hZ _ hPSD
      (fun i k j l hjl => omegaDiag_off_diagonal a 0 c (i, j) (k, l)
        (fun he => hjl (congrArg Prod.snd he))) W hW ρ hρ
  push_neg at hA hB
  exact caseC_case2b_singleBias_ppt_of_scalar_frame a c hPSD GA GB hBu
    (hFrame hA hB hLocal hZ) hAnn W hW ρ hρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2FinalClose
