import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll

open HeadlineShadowGQuantumB2R12PairsD2 HeadlineShadowGQuantumB2R12PairsD2Close
open HeadlineShadowGQuantumB2R12PairsD2Finish HeadlineShadowGQuantumB2R12PairsD2Complete
open HeadlineShadowGQuantumB2R12PairsD2Final
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Gate := CMatrix (Qubit × Qubit) (Qubit × Qubit)

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy
  TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VA TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.gate
  TwoAngleKak.sin_x_pos TwoAngleKak.sin_y_pos TwoAngleKak.adj TwoAngleKak.adj_gate
  TwoAngleKak.output_axis_orth_shadow TwoAngleKak.diagonal_frames_for
  TwoAngleKak.diagonal_bias_data TwoAngleKak.weightedTraceAxis
  TwoAngleKak.weighted_axis_orth TwoAngleKak.weighted_axis_nonzero
  axisY axisZ axisZ_norm dot_axisZ_eq swap_genByLocal_annihilation swapPathMatrix_omegaDiag
  parallel_shadow_of_two_axis_tests from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private correlationAxis inputAxis outputAxis outputAxis_norm diagonal_word_trace_tests
  weightedTraceAxis_shadow_orth preserves_zy_of_correlations undo_bloch_rotation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private diagonal_word_scalar_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final

private theorem cartan_cos_pos (x : ℝ) (hx : 0 < x) (hmax : x < Real.pi / 4) :
    0 < Real.cos (2 * x) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

private theorem axial_scalar_row
    (z m : Fin 3 → ℝ) (S T C D : ℝ)
    (hS : 0 < S) (hT : 0 < T) (hC : 0 < C) (hD : 0 < D)
    (hz : normSq3 z = 1) (hm : normSq3 m = 1)
    (hz₂ : z 2 = 0) (hm₂ : m 2 = 0)
    (hAxial : z 0 = 0 ∨ z 1 = 0)
    (hDual : z 0 * C * T * m 1 = z 1 * S * D * m 0) :
    z 1 * m 0 * C * T - z 0 * m 1 * S * D = 0 ∧
    ∃ t : ℝ, t ≠ 0 ∧ ![m 0 * D, m 1 * C, 0] = t • ![z 0 * T, z 1 * S, 0] := by
  rcases hAxial with h₀ | h₁
  · have hz₁ : z 1 ≠ 0 := by
      intro e
      simp [normSq3, dot3, h₀, hz₂, e] at hz
    have hm₀ : m 0 = 0 := by
      rw [h₀, zero_mul, zero_mul, zero_mul, eq_comm] at hDual
      exact (mul_eq_zero.mp hDual).resolve_left (mul_ne_zero (mul_ne_zero hz₁ hS.ne') hD.ne')
    have hm₁ : m 1 ≠ 0 := by
      intro e
      simp [normSq3, dot3, hm₀, hm₂, e] at hm
    refine ⟨by simp [h₀, hm₀], m 1 * C / (z 1 * S),
      div_ne_zero (mul_ne_zero hm₁ hC.ne') (mul_ne_zero hz₁ hS.ne'), ?_⟩
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [h₀, hm₀, fin3_vec_2, div_mul_cancel₀ _ (mul_ne_zero hz₁ hS.ne')]
  · have hz₀ : z 0 ≠ 0 := by
      intro e
      simp [normSq3, dot3, h₁, hz₂, e] at hz
    have hm₁ : m 1 = 0 := by
      rw [h₁, zero_mul, zero_mul, zero_mul] at hDual
      exact (mul_eq_zero.mp hDual).resolve_left (mul_ne_zero (mul_ne_zero hz₀ hC.ne') hT.ne')
    have hm₀ : m 0 ≠ 0 := by
      intro e
      simp [normSq3, dot3, hm₁, hm₂, e] at hm
    refine ⟨by simp [h₁, hm₁], m 0 * D / (z 0 * T),
      div_ne_zero (mul_ne_zero hm₀ hD.ne') (mul_ne_zero hz₀ hT.ne'), ?_⟩
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [h₁, hm₁, fin3_vec_2, div_mul_cancel₀ _ (mul_ne_zero hz₀ hT.ne')]

private theorem axial_correlation_along_shadow
    (a b c : ℝ) (hc : c ≠ a * b) (G H : TwoAngleKak)
    (hMax : TwoAngleKak.cx G < Real.pi / 4)
    (hAxial : let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
      z 0 = 0 ∨ z 1 = 0)
    (hGY : dot3 axisY (outputAxis G) = 0)
    (GA GB : Set Gate) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hH := hSwap _ (genByLocal_siteA hh)
  have hHz := (TwoAngleKak.diagonal_bias_data H b a c hc' hH).1
  have hG := hAnn _ (genByLocal_siteA hg)
  have hHG := hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg))
  obtain ⟨hHead, _, _, hPerp⟩ := diagonal_word_trace_tests a b c hc G H hG hHG
  have hScalar := diagonal_word_scalar_trace a b c hc G H hG hHG
  obtain ⟨hz, hm, hDual⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  have hYnorm : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  obtain ⟨hZero, t, ht, hv⟩ := axial_scalar_row _ _ _ _ _ _
    (TwoAngleKak.sin_x_pos G) (TwoAngleKak.sin_y_pos G)
    (cartan_cos_pos _ ((TwoAngleKak.cy_pos G).trans_le (TwoAngleKak.cy_le G)) hMax)
    (cartan_cos_pos _ (TwoAngleKak.cy_pos G) ((TwoAngleKak.cy_le G).trans_lt hMax))
    ((blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm)
    ((blochRot_dot _ (TwoAngleKak.vM G) _ _).trans hYnorm)
    hz hm hAxial hDual
  dsimp only at hScalar
  rw [hZero, hv, Matrix.mulVec_smul] at hScalar
  change partialTraceM2 (TwoAngleKak.gate H *
    (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec (t • correlationAxis G) +
      ((0 : ℝ) : ℂ) • _) * (TwoAngleKak.gate H)ᴴ) = 0 at hScalar
  have hCorr : partialTraceM2 (TwoAngleKak.gate H *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec (correlationAxis G)) *
      (TwoAngleKak.gate H)ᴴ) = 0 := by
    simp only [Complex.ofReal_zero, zero_smul, add_zero, pauliVec_smul, Matrix.kronecker_smul,
      Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at hScalar
    exact (smul_eq_zero.mp hScalar).resolve_left (Complex.ofReal_ne_zero.mpr ht)
  exact parallel_shadow_of_two_axis_tests (outputAxis G) (TwoAngleKak.weightedTraceAxis H b)
    (correlationAxis G) (outputAxis_norm G) (TwoAngleKak.weighted_axis_nonzero H b)
    hGY (weightedTraceAxis_shadow_orth H b a c hc' b hH)
    (TwoAngleKak.weighted_axis_orth H b hHz _ hHead) hPerp
    (TwoAngleKak.weighted_axis_orth H b hHz _ hCorr)

private theorem axial_dual_of_correlation
    (G : TwoAngleKak) (hMax : TwoAngleKak.cx G < Real.pi / 4)
    (hAxial : let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
      z 0 = 0 ∨ z 1 = 0)
    (hp₂ : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 2 = 0)
    (hCorr : correlationAxis G = correlationAxis G 1 • axisY)
    (hDual : let z := (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ
      let m := (blochRot (TwoAngleKak.VM (TwoAngleKak.adj G))).mulVec axisY
      z 0 * Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) * m 1 =
        z 1 * Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) * m 0) :
    let z := (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ
    z 0 = 0 ∨ z 1 = 0 := by
  let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let q := (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ
  let n := (blochRot (TwoAngleKak.VM (TwoAngleKak.adj G))).mulVec axisY
  let r := correlationAxis G 1
  have hVec : ![p 0 * Real.sin (2 * TwoAngleKak.cy G), p 1 * Real.sin (2 * TwoAngleKak.cx G), 0] =
      r • n := undo_bloch_rotation _ (TwoAngleKak.uM G) _ _ _ hCorr
  have hn : normSq3 n = 1 :=
    (blochRot_dot _ (TwoAngleKak.vM (TwoAngleKak.adj G)) _ _).trans
      (by simp [dot3, axisY, fin3_vec_2])
  have hp : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
  change p 0 = 0 ∨ p 1 = 0 at hAxial
  change q 0 * _ * _ * n 1 = q 1 * _ * _ * n 0 at hDual
  have h₀ : p 0 * Real.sin (2 * TwoAngleKak.cy G) = r * n 0 := congrFun hVec 0
  have h₁ : p 1 * Real.sin (2 * TwoAngleKak.cx G) = r * n 1 := congrFun hVec 1
  change p 2 = 0 at hp₂
  have hr : r ≠ 0 := by
    intro e
    rw [e, zero_mul] at h₀ h₁
    simp [normSq3, dot3, hp₂,
      (mul_eq_zero.mp h₀).resolve_right (TwoAngleKak.sin_y_pos G).ne',
      (mul_eq_zero.mp h₁).resolve_right (TwoAngleKak.sin_x_pos G).ne'] at hp
  have hn₂ : n 2 = 0 := by
    have h₂ : 0 = r * n 2 := congrFun hVec 2
    exact (mul_eq_zero.mp h₂.symm).resolve_left hr
  rcases hAxial with ha | ha
  · rw [ha, zero_mul, eq_comm] at h₀
    have hn₀ := (mul_eq_zero.mp h₀).resolve_left hr
    have hn₁ : n 1 ≠ 0 := by
      intro e
      simp [normSq3, dot3, hn₀, hn₂, e] at hn
    rw [hn₀, mul_zero] at hDual
    exact Or.inl ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hDual).resolve_right
      hn₁)).resolve_right (TwoAngleKak.sin_y_pos G).ne')).resolve_right
      (cartan_cos_pos _ ((TwoAngleKak.cy_pos G).trans_le (TwoAngleKak.cy_le G)) hMax).ne')
  · rw [ha, zero_mul, eq_comm] at h₁
    have hn₁ := (mul_eq_zero.mp h₁).resolve_left hr
    have hn₀ : n 0 ≠ 0 := by
      intro e
      simp [normSq3, dot3, hn₁, hn₂, e] at hn
    rw [hn₁, mul_zero, eq_comm] at hDual
    exact Or.inr ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hDual).resolve_right
      hn₀)).resolve_right
      (cartan_cos_pos _ (TwoAngleKak.cy_pos G) ((TwoAngleKak.cy_le G).trans_lt hMax)).ne')).resolve_right
      (TwoAngleKak.sin_x_pos G).ne')

/-- A two-angle Cartan frame with a strict first angle and at most one
nonzero transverse component of the input matter Z direction. -/
def HasAxialInputCartanFrame (g : Gate) : Prop :=
  ∃ (θ x y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < y ∧ y ≤ x ∧ x < Real.pi / 4 ∧
      g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x y 0 * (VA ⊗ₖ VM)) ∧
      let z := (blochRot VA).mulVec ![0, 0, 1]
      z 0 = 0 ∨ z 1 = 0

/-- A strict first angle and one axial matter input suffice for signed
product preservation against an opposite Case C gate. The correlation
is allowed to have either sign, including the exceptional overlap. -/
theorem caseC_case2b_axial_input_preservesZY
    (a b c : ℝ) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ k ∈ GA, kᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hFrame : HasAxialInputCartanFrame g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨θ, x, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, he, hAxial⟩ := hFrame
  let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx hx.le
  change g = TwoAngleKak.gate G at he
  subst g
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h hhU hhC b a c hc'
    (hSwap _ (genByLocal_siteA hh))
  let F := TwoAngleKak.adj G
  have hf : TwoAngleKak.gate F ∈ GA := by
    change TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hG := hAnn _ (genByLocal_siteA hg)
  have hF := hAnn _ (genByLocal_siteA hf)
  obtain ⟨hz, hm, hD⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, hD'⟩ := TwoAngleKak.diagonal_bias_data F a b c hc hF
  have hY := TwoAngleKak.output_axis_orth_shadow G a b c hc hF
  have hY' : dot3 axisY (outputAxis F) = 0 := (dot_axisZ_eq G axisY).trans hm
  have hw := axial_correlation_along_shadow a b c hc G H hx hAxial hY GA GB hg hh hAnn
  have ha' := axial_dual_of_correlation G hx hAxial hz hw hD'
  exact preserves_zy_of_correlations G ⟨hz, hD⟩ ⟨hz', hD'⟩ hw
    (axial_correlation_along_shadow a b c hc F H hx ha' hY' GA GB hf hh hAnn)

private theorem preservesZY_or_iswap_of_cartan_seed {c : ℝ} (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : c ≠ x * y)
    (A B : Set Gate) (hadjA : ∀ g ∈ A, gᴴ ∈ A) (hadjB : ∀ h ∈ B, hᴴ ∈ B)
    (g h : Gate) (hg : g ∈ A) (hh : h ∈ B) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hhC : ¬ IsCaseAB h)
    (hFrame : HasEqualAngleCartanFrame g ∨ HasMaxFirstAngleCartanFrame g ∨ HasAxialInputCartanFrame g)
    (hAnn : ∀ W, GenByLocal A B W →
      partialTraceRight (W * (omegaDiag x y c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g ∨ IsIswapU g := by
  rcases hFrame with he | hm | ha
  · exact caseC_case2b_equal_angle_preservesZY_or_iswap x y c hc A B hadjA
      g h hg hh he hhU hhC hAnn
  · exact caseC_case2b_max_first_preservesZY_or_iswap x y c hx.ne' hy.ne' hc A B hadjA hadjB
      g h hg hh hm hhU hhC hAnn
  · exact Or.inl (caseC_case2b_axial_input_preservesZY x y c hc A B hadjA g h hg hh hhU hhC ha hAnn)

/-- In the two-positive-bias case, each alphabet may independently
supply an equal-angle, maximal-first-angle, or axial-input witness.
The conclusion includes negative correlations at the exceptional angle. -/
theorem caseC_case2b_two_bias_ppt_of_cartan_seeds
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, ¬ IsCaseAB g ∧
        (HasEqualAngleCartanFrame g ∨ HasMaxFirstAngleCartanFrame g ∨ HasAxialInputCartanFrame g)) ∧
      (∃ h ∈ GB, ¬ IsCaseAB h ∧
        (HasEqualAngleCartanFrame h ∨ HasMaxFirstAngleCartanFrame h ∨ HasAxialInputCartanFrame h)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hI : (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h)
  · exact caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa (fun _ _ => hI) hAnn W hW ρ hρ
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨⟨g, hg, hgC, hgF⟩, ⟨h, hh, hhC, hhF⟩⟩ := hSeeds hasA hasB
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  exact ⟨⟨g, hg, hgC,
    (preservesZY_or_iswap_of_cartan_seed a b ha hb hc GA GB hAa hBa g h hg hh (hBu h hh) hhC hgF hAnn).resolve_right
      (fun h => hI (Or.inl ⟨g, hg, h⟩))⟩,
    ⟨h, hh, hhC,
      (preservesZY_or_iswap_of_cartan_seed b a hb ha hc' GB GA hBa hAa h g hh hg (hAu g hg) hgC hhF hSwap).resolve_right
        (fun h => hI (Or.inr ⟨_, hh, h⟩))⟩⟩

open private case1b_probe_at_siteA
  TwoAngleKak.case1b_data traceKernelLaw from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private cartan_axes from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private adj_inputAxis from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

/-- A pure-arm iSWAP has planar input and output mediator axes at the
pure endpoint. The same product trace law applies to its adjoint. -/
theorem caseC_case1b_pure_iswap_planar
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g : Gate) (hg : g ∈ GA) (hgI : IsIswapU g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ u v : Fin 3 → ℝ, HasTwoAngleCartanAxes g u v ∧
      dot3 ![0, 1, 0] u = 0 ∧ dot3 ![0, 1, 0] v = 0 := by
  obtain ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, he⟩ := hgI
  let G := TwoAngleKak.mk θ (Real.pi / 4) (Real.pi / 4) UA UM VA VM hUA hUM hVA hVM
    (by positivity) le_rfl le_rfl
  change g = TwoAngleKak.gate G at he
  subst g
  have hAdj : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hProbe : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b (1 * b) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    simpa only [one_mul] using hAnn
  have test (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA)
      (hx : TwoAngleKak.cx F = Real.pi / 4) (hy : TwoAngleKak.cy F = Real.pi / 4) :
      dot3 axisY (inputAxis F) = 0 := by
    have ht := (TwoAngleKak.case1b_data F 1
      (case1b_probe_at_siteA 1 b hb _ (hProbe _ (genByLocal_siteA hf)))).2
    have hPi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [show inputAxis F = (blochRot (TwoAngleKak.VM F)ᴴ).mulVec axisZ from rfl, dot_axisZ_eq]
    simpa only [traceKernelLaw, hx, hy, hPi, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one,
      mul_zero, zero_mul, zero_add, add_zero, sub_zero] using ht
  exact ⟨inputAxis G, outputAxis G, cartan_axes G, test G hg rfl rfl,
    by simpa only [adj_inputAxis] using test (TwoAngleKak.adj G) hAdj rfl rfl⟩

/-- All generated words are PPT at a pure–mixed input if every Case C
gate on the pure arm is an iSWAP. The mixed alphabet is arbitrary. -/
theorem caseC_case1b_pureMixed_ppt_of_iswap_pure_arm
    (b : ℝ) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag 1 b b).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag 1 b b))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hIswap : ∀ g ∈ GA, ¬ IsCaseAB g → IsIswapU g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 1 b b ⊗ₖ ρ) * Wᴴ))).PosSemidef :=
  caseC_case1b_pureMixed_ppt_of_planar_axes b hb hPSD hSep GA GB hAu hAm hAa hBu hBm hBa
    (fun _ g hg hgC => caseC_case1b_pure_iswap_planar b hb.1 GA GB hAa g hg (hIswap g hg hgC) hAnn)
    hAnn W hW ρ hρ

open private PauliStep PauliStep.rotate PauliStep.sign PauliStep.shape PauliStep.weight
  PauliString PauliTerms pauliString evalPauliTerms pauliCoefficient
  pauliWordTerms pauliWordTerms_coefficient pauliWordCoefficients_eq_backward
  backwardPauliCoefficient_eq_paths pauliPaths PauliPath PauliChoice PauliChoice.unchanged
  PauliChoice.cosine PauliChoice.sine pauliPathValue pauliCoefficient_eq_zero_of_partialTrace
  eval_pauliWordTerms pauliWord_append pauliWord
  stringPhase pauliPhase from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private pauliRotor RealizedPauliStep RealizedPauliStep.matrix RealizedPauliStep.step
  RealizedPauliStep.spin RealizedPauliStep.flip PauliFlip stepProduct stepProduct_cons
  stepProduct_forward liftA_rotor liftB_rotor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

private def singleBiasPauliTerms (a c : ℂ) : PauliTerms :=
  [((0, 0, 2), 1), ((3, 0, 2), a), ((3, 3, 2), c)]

private def singleBiasPauliSupport : List PauliString :=
  [(0, 0, 2), (3, 0, 2), (3, 3, 2)]

private theorem singleBiasPauliTerms_support (a c : ℂ)
    (p : PauliString) (hp : p ∉ singleBiasPauliSupport) :
    pauliCoefficient p (singleBiasPauliTerms a c) = 0 := by
  simp only [singleBiasPauliSupport, List.mem_cons, not_or] at hp
  simp [singleBiasPauliTerms, pauliCoefficient, Ne.symm hp.1, Ne.symm hp.2.1, Ne.symm hp.2.2.1]

private theorem singleBiasPauliTerms_eval (a c : ℝ) :
    evalPauliTerms (singleBiasPauliTerms a c) = (4 : ℂ) • (omegaDiag a 0 c ⊗ₖ pauliY) := by
  simp only [evalPauliTerms, singleBiasPauliTerms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_smul, pauliString, pauli4, pauliI, omegaDiag,
    Complex.ofReal_zero, zero_smul, Matrix.smul_kronecker, smul_smul, Matrix.add_kronecker]
  norm_num
  abel

private def singleBiasGSteps (C S : ℂ) : List PauliStep :=
  [PauliStep.rotate (1, 0, 1) C S, PauliStep.rotate (3, 0, 2) 0 1, PauliStep.sign (2, 0, 0) (-1)]

private def singleBiasHSteps : List PauliStep :=
  [PauliStep.rotate (0, 1, 3) 0 1, PauliStep.rotate (0, 3, 2) 0 1, PauliStep.sign (0, 2, 0) (-1)]

private theorem singleBias_ghgh_coefficient (a c C S : ℂ) :
    pauliCoefficient (2, 1, 0)
      (pauliWordTerms (singleBiasHSteps ++ singleBiasGSteps C S ++
        singleBiasHSteps ++ singleBiasGSteps C S) (singleBiasPauliTerms a c)) = -a * C * S := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ singleBiasPauliSupport (singleBiasPauliTerms_support a c)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [u, v, v, v, v, u, u, v, w (3, 1, 1), v, u, w (3, 0, 2)]),
     ((3, 0, 2), [u, v, w (3, 1, 1), v, u, v, v, v, v, v, u, w (3, 0, 2)]),
     ((3, 0, 2), [u, v, w (3, 1, 1), v, u, w (3, 0, 2), v, u, u, u, u, v]),
     ((3, 0, 2), [u, w (1, 1, 2), v, v, v, v, v, w (2, 1, 0), w (3, 1, 1), v, u, w (3, 0, 2)]),
     ((3, 0, 2), [u, w (1, 1, 2), w (0, 1, 3), v, u, u, u, w (3, 1, 1), v, v, u, w (3, 0, 2)])]
  have hPaths : pauliPaths singleBiasPauliSupport
      ((singleBiasHSteps ++ singleBiasGSteps C S ++
        singleBiasHSteps ++ singleBiasGSteps C S).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [singleBiasGSteps, singleBiasHSteps, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  have ha : pauliCoefficient (3, 0, 2) (singleBiasPauliTerms a c) = a := by
    simp [singleBiasPauliTerms, pauliCoefficient]
  simp only [singleBiasGSteps, singleBiasHSteps, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, pauliPathValue,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.prod_cons, List.prod_nil, PauliStep.weight, ha, stringPhase, pauliPhase, Complex.I_mul_I, one_mul, mul_one,
    mul_neg, neg_mul, neg_neg, add_zero, zero_add, zero_mul, mul_zero]
  ring

private def singleBiasGRealized (x : ℝ) : List RealizedPauliStep :=
  [RealizedPauliStep.spin (1, 0, 1) x, RealizedPauliStep.spin (3, 0, 2) (Real.pi / 4), RealizedPauliStep.flip (2, 0, 0) (-1) (Or.inr rfl)]

private def singleBiasHRealized : List RealizedPauliStep :=
  [RealizedPauliStep.spin (0, 1, 3) (Real.pi / 4), RealizedPauliStep.spin (0, 3, 2) (Real.pi / 4),
    RealizedPauliStep.flip (0, 2, 0) (-1) (Or.inr rfl)]

private theorem liftA_pauliY_singleBias :
    localLiftA (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) = pauliString (2, 0, 0) := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨l, m⟩, n⟩
  by_cases h : j = m <;> simp [h, pauliString, pauli4, pauliI, Matrix.kroneckerMap_apply]

private theorem liftB_pauliY_singleBias :
    localLiftB (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) = pauliString (0, 2, 0) := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨l, m⟩, n⟩
  by_cases h : i = l <;> simp [h, pauliString, pauli4, pauliI, Matrix.kroneckerMap_apply]

/-- On the explicit axial single-bias family, the word starting on the
unbiased arm and ending on the biased arm detects every strict second
angle. The obstruction is proportional to the positive bias and is
independent of the matter correlation. -/
theorem caseC_case2b_singleBias_axial_family_depth4
    (a c x : ℝ) (ha : 0 < a) (hx : 0 < x ∧ x < Real.pi / 4)
    (GA GB : Set Gate)
    (hg : (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      pauliRotor (Real.pi / 4) (pauliZ ⊗ₖ pauliY) * pauliRotor x (pauliX ⊗ₖ pauliX) ∈ GA)
    (hh : (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      pauliRotor (Real.pi / 4) (pauliZ ⊗ₖ pauliY) *
      pauliRotor (Real.pi / 4) (pauliX ⊗ₖ pauliZ) ∈ GB) :
    ¬ (∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) := by
  intro hAnn
  let g : Gate := (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) *
    pauliRotor (Real.pi / 4) (pauliZ ⊗ₖ pauliY) * pauliRotor x (pauliX ⊗ₖ pauliX)
  let h : Gate := (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) *
    pauliRotor (Real.pi / 4) (pauliZ ⊗ₖ pauliY) *
    pauliRotor (Real.pi / 4) (pauliX ⊗ₖ pauliZ)
  change g ∈ GA at hg
  change h ∈ GB at hh
  have hgStep : stepProduct (singleBiasGRealized x) = localLiftA g := by
    simp only [singleBiasGRealized, stepProduct_cons, RealizedPauliStep.spin, RealizedPauliStep.flip,
      show stepProduct [] = 1 from rfl, Matrix.one_mul, g, ← localLiftA_mul, liftA_rotor,
      liftA_pauliY_singleBias, PauliFlip]
    norm_num [pauliString, pauli4, pauliI]
  have hhStep : stepProduct singleBiasHRealized = localLiftB h := by
    simp only [singleBiasHRealized, stepProduct_cons, RealizedPauliStep.spin, RealizedPauliStep.flip,
      show stepProduct [] = 1 from rfl, Matrix.one_mul, h, ← localLiftB_mul, liftB_rotor,
      liftB_pauliY_singleBias, PauliFlip]
    norm_num [pauliString, pauli4, pauliI]
  have hPi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hgMap : (singleBiasGRealized x).map RealizedPauliStep.step =
      singleBiasGSteps (Real.cos (2 * x)) (Real.sin (2 * x)) := by
    simp [singleBiasGRealized, RealizedPauliStep.spin, RealizedPauliStep.flip, singleBiasGSteps, hPi]
  have hhMap : singleBiasHRealized.map RealizedPauliStep.step = singleBiasHSteps := by
    simp [singleBiasHRealized, RealizedPauliStep.spin, RealizedPauliStep.flip, singleBiasHSteps, hPi]
  have hgAct (M : CMatrix (Whole Qubit) (Whole Qubit)) :
      pauliWord (singleBiasGSteps (Real.cos (2 * x)) (Real.sin (2 * x))) M =
        localLiftA g * M * (localLiftA g)ᴴ := by
    rw [← hgMap, ← stepProduct_forward, hgStep]
    rfl
  have hhAct (M : CMatrix (Whole Qubit) (Whole Qubit)) :
      pauliWord singleBiasHSteps M = localLiftB h * M * (localLiftB h)ᴴ := by
    rw [← hhMap, ← stepProduct_forward, hhStep]
    rfl
  have hW := hAnn _ (GenByLocal.mul_siteA hg
    (GenByLocal.mul_siteB hh (GenByLocal.mul_siteA hg (genByLocal_siteB hh))))
  have hRead := pauliCoefficient_eq_zero_of_partialTrace 2 1
    (pauliWordTerms (singleBiasHSteps ++ singleBiasGSteps (Real.cos (2 * x)) (Real.sin (2 * x)) ++
      singleBiasHSteps ++ singleBiasGSteps (Real.cos (2 * x)) (Real.sin (2 * x)))
      (singleBiasPauliTerms a c)) (by
    rw [eval_pauliWordTerms, singleBiasPauliTerms_eval]
    simp only [pauliWord_append, hgAct, hhAct, Matrix.mul_smul, Matrix.smul_mul,
      partialTraceRight_smul_qubit, Matrix.conjTranspose_mul, Matrix.mul_assoc] at hW ⊢
    rw [hW, smul_zero])
  rw [singleBias_ghgh_coefficient] at hRead
  have hCos := (cartan_cos_pos x hx.1 hx.2).ne'
  have hSin : Real.sin (2 * x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])).ne'
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha.ne'))
    (Complex.ofReal_ne_zero.mpr hCos)) (Complex.ofReal_ne_zero.mpr hSin) hRead

open private normSq3_smul unit_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

open private unitaryConjugate conjugate_kron conjugate_factor conjugate_smul unit_kron
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

private theorem aligned_matter_gate (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (v : Fin 3 → ℝ) (s : ℝ) (hs : s ≠ 0)
    (ht : unitaryConjugate U (pauliVec v) = (s : ℂ) • pauliZ)
    (g : Gate) (hg : PreservesAxisA v g) :
    PreservesAxisA ![0, 0, 1] (unitaryConjugate (U ⊗ₖ (1 : CMatrix Qubit Qubit)) g) := by
  let T : Gate := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hT : Tᴴ * T = 1 ∧ T * Tᴴ = 1 := unit_kron hU ⟨by simp, by simp⟩
  have hQ : unitaryConjugate T (pauliVec v ⊗ₖ (1 : CMatrix Qubit Qubit)) =
      (s : ℂ) • (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    dsimp only [T]
    rw [conjugate_kron, ht, Matrix.smul_kronecker]
    simp [unitaryConjugate]
  have hadj : unitaryConjugate T gᴴ = (unitaryConjugate T g)ᴴ := by
    simp only [unitaryConjugate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hpZ : pauliVec ![0, 0, 1] = pauliZ := by simp [pauliVec]
  unfold PreservesAxisA
  rw [hpZ]
  change PreservesAxisA v g at hg
  rcases hg with he | he
  · left
    have hr := congrArg (unitaryConjugate T) he
    rw [conjugate_factor _ _ _ hT.1, conjugate_factor _ _ _ hT.1, hadj, hQ] at hr
    exact (smul_right_inj (Complex.ofReal_ne_zero.mpr hs)).mp
      (by simpa only [Matrix.mul_smul, Matrix.smul_mul] using hr)
  · right
    have hr := congrArg (unitaryConjugate T) he
    rw [conjugate_factor _ _ _ hT.1, conjugate_factor _ _ _ hT.1, hadj, hQ,
      ← neg_one_smul ℂ, conjugate_smul, hQ] at hr
    exact (smul_right_inj (Complex.ofReal_ne_zero.mpr hs)).mp
      (by simpa only [Matrix.mul_smul, Matrix.smul_mul, neg_one_smul, smul_neg] using hr)

/-- At a scalar second marginal, the Type-II correlation direction is
itself a classical matter axis whenever the second alphabet preserves
its line. This includes directions tilted relative to the Pauli Z axis. -/
theorem caseC_case2cA_ppt_of_unbiased_classical_arm
    (a ux uz vx vz : ℝ) (hv : vx ≠ 0 ∨ vz ≠ 0)
    (hPSD : (omegaTypeII a 0 ux uz vx vz).PosSemidef)
    (GA GB : Set Gate)
    (hBu : ∀ g ∈ GB, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hB : ∀ g ∈ GB, PreservesAxisA ![vx, 0, vz] g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaTypeII a 0 ux uz vx vz ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaTypeII a 0 ux uz vx vz ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let v : Fin 3 → ℝ := ![vx, 0, vz]
  have hvN : 0 < normSq3 v := by
    rcases hv with h | h <;>
      simp only [normSq3, dot3, v, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero, add_zero] <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg vx, sq_nonneg vz]
  let s := Real.sqrt (normSq3 v)
  have hs : 0 < s := Real.sqrt_pos.mpr hvN
  let t := (1 / s) • v
  have ht : normSq3 t = 1 := by
    simp only [t, normSq3_smul, div_pow, one_pow, s, Real.sq_sqrt hvN.le]
    exact div_mul_cancel₀ _ hvN.ne'
  obtain ⟨U, hU, hu⟩ := exists_unitary_blochRot_to_z t ht
  have hvEq : v = s • t := by
    dsimp only [t]
    rw [smul_smul, mul_one_div_cancel hs.ne', one_smul]
  have huZ : unitaryConjugate U (pauliVec v) = (s : ℂ) • pauliZ := by
    rw [hvEq, pauliVec_smul, conjugate_smul]
    change (s : ℂ) • (U * pauliVec t * Uᴴ) = _
    rw [conj_pauliVec_eq_blochRot U hU, hu]
    simp [pauliVec]
  let P : CMatrix Qubit Qubit := 1 + (a : ℂ) • pauliZ
  let Q : CMatrix Qubit Qubit := (ux : ℂ) • pauliX + (uz : ℂ) • pauliZ
  have hOmega : omegaTypeII a 0 ux uz vx vz =
      (1 / 4 : ℂ) • (P ⊗ₖ (1 : CMatrix Qubit Qubit) + Q ⊗ₖ pauliVec v) := by
    simp only [omegaTypeII, P, Q, v, pauliVec, fin3_vec_0, fin3_vec_1, fin3_vec_2,
      Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_kronecker,
      Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_add, smul_smul, mul_zero]
  apply ppt_of_local_frame_change 1 U 1 ⟨by simp, by simp⟩ hU ⟨by simp, by simp⟩
    (by simp) GA GB _ hAnn _ W hW ρ hρ
  intro AA BB Ω _ W' hW' ρ' hρ'
  have hBu' : ∀ h ∈ BB, hᴴ * h = 1 ∧ h * hᴴ = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    let T : Gate := U ⊗ₖ (1 : CMatrix Qubit Qubit)
    have hT : Tᴴ * T = 1 ∧ T * Tᴴ = 1 := unit_kron hU ⟨by simp, by simp⟩
    have hAdj : Tᴴᴴ * Tᴴ = 1 ∧ Tᴴ * Tᴴᴴ = 1 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hT.2 hT.1
    exact unit_mul (unit_mul hT (hBu g hg)) hAdj
  have hB' : ∀ h ∈ BB, PreservesAxisA ![0, 0, 1] h := by
    rintro _ ⟨g, hg, rfl⟩
    exact aligned_matter_gate U hU v s hs.ne' huZ g (hB g hg)
  have hΩ : Ω = (1 / 4 : ℂ) • (P ⊗ₖ (1 : CMatrix Qubit Qubit) +
      Q ⊗ₖ ((s : ℂ) • pauliZ)) := by
    let T : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ U
    change unitaryConjugate T (omegaTypeII a 0 ux uz vx vz) = _
    rw [hOmega, conjugate_smul]
    have hAdd (X Y : CMatrix Path Path) :
        unitaryConjugate T (X + Y) = unitaryConjugate T X + unitaryConjugate T Y := by
      simp only [unitaryConjugate, Matrix.mul_add, Matrix.add_mul]
    rw [hAdd]
    dsimp only [T]
    rw [conjugate_kron, conjugate_kron, huZ]
    simp [unitaryConjugate, hU.2]
  apply oneSite_z_genByLocal_ppt_B AA BB hBu' hB' Ω
    (hPSD.mul_mul_conjTranspose_same (1 ⊗ₖ U)) _ W' hW' ρ' hρ'
  intro i k j l hjl
  rw [hΩ]
  rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    first
    | exact (hjl rfl).elim
    | simp [Matrix.kroneckerMap_apply, pauliZ]


open private TwoAngleKak.trace_conj cartanTrace_affine from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private pauli_axis_z adj_outputAxis inputAxis_norm dot3_swap dot3_add_left dot3_smul_left
  cartanTransverseAxis cartanZCoefficient cartanZCoefficient_pos
  weightedTraceAxis_split transverse_axis_orth_input parallel_shadow_of_nonorthogonal_tests
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private weightedTraceAxis_dot_input weighted_orth_excludes_parallel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private case2b_head_axis_test planar_dot_identity
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final

private theorem weighted_trace_formula (F : TwoAngleKak) (b : ℝ) (v : Fin 3 → ℝ)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0) :
    partialTraceM2 (TwoAngleKak.gate F *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec v) *
      (TwoAngleKak.gate F)ᴴ) =
    ((2 * dot3 (TwoAngleKak.weightedTraceAxis F b) v : ℝ) : ℂ) •
      (TwoAngleKak.UA F * pauliZ * (TwoAngleKak.UA F)ᴴ) := by
  let A := TwoAngleKak.VA F
  let M := TwoAngleKak.VM F
  let z := (blochRot A).mulVec axisZ
  let w := (blochRot M).mulVec v
  have hRot : A * ((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) * Aᴴ =
      1 + pauliVec (b • z) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (TwoAngleKak.vA F).2,
      Matrix.mul_smul, Matrix.smul_mul, ← pauli_axis_z,
      conj_pauliVec_eq_blochRot _ (TwoAngleKak.vA F), pauliVec_smul, z, A]
  have hVec : (4 : ℝ) • (coreMatM (TwoAngleKak.cx F) (TwoAngleKak.cy F) 0 (b • z)).mulVec w =
      (2 * dot3 (TwoAngleKak.weightedTraceAxis F b) v) • axisZ := by
    have hDot : dot3 (TwoAngleKak.weightedTraceAxis F b) v =
        -b * z 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * w 0 +
        b * z 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * w 1 +
        Real.sin (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * w 2 := by
      rw [← blochRot_dot M (TwoAngleKak.vM F)]
      simp only [TwoAngleKak.weightedTraceAxis, M, blochRot_conjTranspose,
        Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.vM F)).2, Matrix.one_mulVec,
        z, w, A, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
    change z 2 = 0 at hz
    rw [hDot]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [coreMatM, dotProduct, Fin.sum_univ_three, axisZ, hz, fin3_vec_2]
    ring
  rw [TwoAngleKak.trace_conj, hRot, cartanTrace_affine, hVec, pauliVec_smul, pauli_axis_z,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem weighted_trace_scalar_equation (F : TwoAngleKak) (a b c q : ℝ) (ha : a ≠ 0)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0) (v u : Fin 3 → ℝ)
    (h : partialTraceM2 (TwoAngleKak.gate F *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec v +
        (q : ℂ) • (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ pauliVec u)) *
          (TwoAngleKak.gate F)ᴴ) = 0) :
    dot3 (TwoAngleKak.weightedTraceAxis F b) v +
      q * a * dot3 (TwoAngleKak.weightedTraceAxis F (c / a)) u = 0 := by
  have hA : (a : ℂ) • ((1 : CMatrix Qubit Qubit) + ((c / a : ℝ) : ℂ) • pauliZ) =
      (a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ := by
    simp only [smul_add, smul_smul, Complex.ofReal_div]
    rw [show (a : ℂ) * ((c : ℂ) / (a : ℂ)) = c by field_simp [Complex.ofReal_ne_zero.mpr ha]]
  rw [← hA] at h
  simp only [Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, partialTraceM2_add, partialTraceM2_smul, weighted_trace_formula F _ _ hz,
    smul_smul, ← add_smul] at h
  have hNe : TwoAngleKak.UA F * pauliZ * (TwoAngleKak.UA F)ᴴ ≠ 0 := by
    intro hZero
    have hZ := congrArg (fun X : CMatrix Qubit Qubit =>
      (TwoAngleKak.UA F)ᴴ * X * TwoAngleKak.UA F) hZero
    simp only [← Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, (TwoAngleKak.uA F).1,
      Matrix.one_mul, Matrix.mul_assoc pauliZ, Matrix.mul_one] at hZ
    have h00 := congrFun (congrFun hZ 0) 0
    norm_num [pauliZ] at h00
  have hr := (smul_eq_zero.mp h).resolve_right hNe
  have hRe := congrArg Complex.re hr
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hRe
  linarith

private theorem dot3_smul_right (r : ℝ) (x y : Fin 3 → ℝ) :
    dot3 x (r • y) = r * dot3 x y := by
  rw [dot3_swap, dot3_smul_left, dot3_swap y x]

private theorem dot3_add_right (x y z : Fin 3 → ℝ) :
    dot3 x (y + z) = dot3 x y + dot3 x z := by
  rw [dot3_swap, dot3_add_left, dot3_swap y x, dot3_swap z x]

private theorem dot3_sub_right (x y z : Fin 3 → ℝ) :
    dot3 x (y - z) = dot3 x y - dot3 x z := by
  simp only [dot3, Pi.sub_apply]
  ring

private theorem dot3_sub_left (x y z : Fin 3 → ℝ) :
    dot3 (x - y) z = dot3 x z - dot3 y z := by
  rw [dot3_swap, dot3_sub_right, dot3_swap z x, dot3_swap z y]

private theorem exceptional_scalar_elimination
    (u f p v w L : Fin 3 → ℝ) (a q k C D K : ℝ) (hK : K ≠ 0)
    (rv rf : ℝ)
    (hp : p = rv • u) (hL : L = rf • f)
    (hu : dot3 u u = 1) (hvf : dot3 v f = K) (hvp : dot3 v p = K)
    (hHead : k * dot3 v u + a * dot3 v L = 0)
    (hTrace : C * D * dot3 w f + q * a * dot3 u p = 0) :
    C * D * dot3 w L = k * q := by
  rw [hp, dot3_smul_right, hu, mul_one] at hTrace
  rw [hp, dot3_smul_right] at hvp
  rw [hL, dot3_smul_right, hvf] at hHead
  have h := (mul_eq_zero.mp (show K * (k + a * rf * rv) = 0 by
    linear_combination rv * hHead - k * hvp)).resolve_left hK
  rw [hL, dot3_smul_right]
  linear_combination rf * hTrace - q * h

private theorem scalar_row_with_dual
    (p m : Fin 3 → ℝ) (S T C D : ℝ)
    (hS : S ^ 2 + C ^ 2 = 1) (hT : T ^ 2 + D ^ 2 = 1)
    (hp : p 0 * C * T ≠ 0) (hm : normSq3 m = 1) (hm₂ : m 2 = 0)
    (hDual : p 0 * C * T * m 1 = p 1 * S * D * m 0) :
    ∃ t : ℝ, t ≠ 0 ∧
      ![m 0 * D, m 1 * C, 0] = (t * C * D) • ![p 0 * T, p 1 * S, 0] ∧
      p 1 * m 0 * C * T - p 0 * m 1 * S * D = t * (p 0 * p 1 * (C ^ 2 - D ^ 2)) := by
  have hm₀ : m 0 ≠ 0 := by
    intro he
    have hm₁ : m 1 = 0 := (mul_eq_zero.mp (by simpa only [he, mul_zero] using hDual)).resolve_left hp
    simp [normSq3, dot3, he, hm₁, hm₂] at hm
  let t := m 0 / (p 0 * C * T)
  have hm0 : m 0 = t * (p 0 * C * T) := (div_mul_cancel₀ _ hp).symm
  have hm1 : m 1 = t * (p 1 * S * D) := by
    apply mul_left_cancel₀ hp
    linear_combination hDual + p 1 * S * D * hm0
  refine ⟨t, div_ne_zero hm₀ hp, ?_, ?_⟩
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [fin3_vec_0, fin3_vec_1, fin3_vec_2, Pi.smul_apply, smul_eq_mul,
        hm0, hm1, mul_zero] <;> ring
  · rw [hm0, hm1]
    linear_combination t * p 0 * p 1 * (C ^ 2 * hT - D ^ 2 * hS)

private theorem scalar_multiple_in_shadow_plane
    (u f w : Fin 3 → ℝ) (hu : normSq3 u = 1) (hf : normSq3 f ≠ 0)
    (huY : dot3 axisY u = 0) (hfY : dot3 axisY f = 0) (hwY : dot3 axisY w = 0)
    (hfu : dot3 f u = 0) (hwu : dot3 w u = 0) :
    ∃ r : ℝ, w = r • f := by
  let r := dot3 f w / normSq3 f
  let v := w - r • f
  have hY : dot3 axisY v = 0 := by
    simp only [v, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwY hfY ⊢
    linear_combination hwY - r * hfY
  have hu' : dot3 v u = 0 := by
    simp only [v, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwu hfu ⊢
    linear_combination hwu - r * hfu
  have hf' : dot3 f v = 0 := by
    have hR : r * normSq3 f = dot3 f w := div_mul_cancel₀ _ hf
    simp only [v, normSq3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hR ⊢
    linear_combination -hR
  have he := parallel_shadow_of_two_axis_tests u f v hu hf huY hfY hfu hu' hf'
  rw [he, dot3_smul_right, show dot3 axisY axisY = 1 by simp [axisY, dot3], mul_one] at hY
  have hv : v = 0 := by rw [he, hY, zero_smul]
  exact ⟨r, sub_eq_zero.mp hv⟩

private theorem weighted_square (F : TwoAngleKak) (a : ℝ) :
    normSq3 (TwoAngleKak.weightedTraceAxis F a) =
      cartanZCoefficient F ^ 2 + a ^ 2 * normSq3 (cartanTransverseAxis F) := by
  simp only [weightedTraceAxis_split, normSq3, dot3_add_left, dot3_add_right,
    dot3_smul_left, dot3_smul_right, transverse_axis_orth_input F,
    show dot3 (inputAxis F) (cartanTransverseAxis F) = 0 by
      rw [dot3_swap]; exact transverse_axis_orth_input F,
    show dot3 (inputAxis F) (inputAxis F) = 1 from inputAxis_norm F]
  ring

private theorem cartanTransverseAxis_norm (F : TwoAngleKak) :
    let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
    normSq3 (cartanTransverseAxis F) =
      z 0 ^ 2 * (Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F)) ^ 2 +
      z 1 ^ 2 * (Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F)) ^ 2 := by
  dsimp only [cartanTransverseAxis, normSq3]
  have hu : (TwoAngleKak.VM F)ᴴᴴ * (TwoAngleKak.VM F)ᴴ = 1 ∧
      (TwoAngleKak.VM F)ᴴ * (TwoAngleKak.VM F)ᴴᴴ = 1 := by
    simpa using (And.intro (TwoAngleKak.vM F).2 (TwoAngleKak.vM F).1)
  rw [blochRot_dot _ hu]
  simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
  ring

private theorem unequal_angle_reflection
    (p q p' q' C D : ℝ) (hC : 0 < C) (hD : C < D) (hD₁ : D < 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hP : p' ^ 2 = p ^ 2) (hQ : q' ^ 2 = q ^ 2)
    (h : C * D * (p * q' * D - q * p' * C) + p * q * (C ^ 2 - D ^ 2) = 0) :
    p' = -p ∧ q' = q ∧ D - C = C * D := by
  have hp' : p' = p ∨ p' = -p := (sq_eq_sq_iff_eq_or_eq_neg.mp hP)
  have hq' : q' = q ∨ q' = -q := (sq_eq_sq_iff_eq_or_eq_neg.mp hQ)
  have hne : p * q ≠ 0 := mul_ne_zero hp hq
  have hCD : 0 < C * D := mul_pos hC (hC.trans hD)
  have hsmall : C * D < C + D := by
    have he := mul_lt_mul_of_pos_left hD₁ hC
    nlinarith [hC.trans hD]
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> rw [hp', hq'] at h
  · exfalso
    have hFactor : (p * q) * ((D - C) * (C * D - (C + D))) = 0 := by
      linear_combination h
    exact (mul_ne_zero hne (mul_ne_zero (sub_ne_zero.mpr hD.ne') (sub_ne_zero.mpr hsmall.ne))) hFactor
  · exfalso
    have hFactor : (p * q) * ((C + D) * (C - D - C * D)) = 0 := by
      linear_combination h
    exact (mul_ne_zero hne (mul_ne_zero (by linarith) (by linarith))) hFactor
  · refine ⟨hp', hq', ?_⟩
    have hFactor : (p * q) * ((C + D) * (C * D - (D - C))) = 0 := by
      linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_left hne)).resolve_left
      (by linarith))).symm
  · exfalso
    have hFactor : (p * q) * ((C - D) * (C * D + (C + D))) = 0 := by
      linear_combination h
    exact (mul_ne_zero hne (mul_ne_zero (sub_ne_zero.mpr hD.ne) (by linarith))) hFactor


open private unit_axes_of_common_perp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

set_option maxHeartbeats 1300000 in
private theorem strict_oblique_scalar_lock
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hyx : TwoAngleKak.cy G < TwoAngleKak.cx G) (hx : TwoAngleKak.cx G < Real.pi / 4)
    (hOblique : let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
      z 0 ≠ 0 ∧ z 1 ≠ 0)
    (hDegenerate : dot3 (TwoAngleKak.weightedTraceAxis H (c / a))
      (TwoAngleKak.weightedTraceAxis H b) = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let z' := (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ
    z' 0 = -z 0 ∧ z' 1 = z 1 ∧
      Real.cos (2 * TwoAngleKak.cy G) - Real.cos (2 * TwoAngleKak.cx G) =
        Real.cos (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) := by
  intro z z'
  let F := TwoAngleKak.adj G
  let J := TwoAngleKak.adj H
  let u := outputAxis G
  let v := inputAxis H
  let f := TwoAngleKak.weightedTraceAxis H b
  let p := TwoAngleKak.weightedTraceAxis H (c / a)
  let L := cartanTransverseAxis F
  let w := correlationAxis G
  let C := Real.cos (2 * TwoAngleKak.cx G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let k := cartanZCoefficient G
  let K := cartanZCoefficient H
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let q := z 0 * z 1 * (C ^ 2 - D ^ 2)
  have hg' : TwoAngleKak.gate F ∈ GA := by
    rw [show TwoAngleKak.gate F = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
    exact hAa _ hg
  have hh' : TwoAngleKak.gate J ∈ GB := by
    rw [show TwoAngleKak.gate J = (TwoAngleKak.gate H)ᴴ from TwoAngleKak.adj_gate H]
    exact hBa _ hh
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hs
  have hG := hAnn _ (genByLocal_siteA hg)
  have hF := hAnn _ (genByLocal_siteA hg')
  have hH := hs _ (genByLocal_siteA hh)
  obtain ⟨hz, hm, hDual⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, _⟩ := TwoAngleKak.diagonal_bias_data F a b c hc hF
  obtain ⟨hzH, hmH, _⟩ := TwoAngleKak.diagonal_bias_data H b a c hc' hH
  have huY : dot3 axisY u = 0 := TwoAngleKak.output_axis_orth_shadow G _ _ _ hc hF
  have hvY : dot3 axisY v = 0 := (dot_axisZ_eq H axisY).trans hmH
  have hGY : dot3 axisY (inputAxis G) = 0 := (dot_axisZ_eq G axisY).trans hm
  have hfY : dot3 axisY f = 0 := weightedTraceAxis_shadow_orth H _ _ _ hc' b hH
  have hpY : dot3 axisY p = 0 := weightedTraceAxis_shadow_orth H _ _ _ hc' (c / a) hH
  have hfu : dot3 f u = 0 := case2b_head_axis_test a b c hc GA GB G H hg hh hAnn
  have hfG : dot3 f (inputAxis G) = 0 :=
    case2b_head_axis_test a b c hc GA GB F H hg' hh hAnn
  have hAlign : inputAxis G = u ∨ inputAxis G = -u :=
    unit_axes_of_common_perp u (inputAxis G) f (outputAxis_norm G) (inputAxis_norm G)
      (TwoAngleKak.weighted_axis_nonzero H b) huY hGY hfY hfu hfG
  have hfHv : dot3 v f = K := (dot3_swap _ _).trans (weightedTraceAxis_dot_input H b)
  have hpHv : dot3 v p = K := (dot3_swap _ _).trans (weightedTraceAxis_dot_input H (c / a))
  have hHead (E : TwoAngleKak) (he : TwoAngleKak.gate E ∈ GA) :
      dot3 (TwoAngleKak.weightedTraceAxis E a) v = 0 := by
    simpa only [J, adj_outputAxis] using case2b_head_axis_test b a c hc' GB GA J E hh' he hs
  have hFL : k * dot3 v u + a * dot3 v L = 0 := by
    rw [dot3_swap v u, dot3_swap v L]
    simpa only [weightedTraceAxis_split, dot3_add_left, dot3_smul_left, F, adj_inputAxis] using hHead F hg'
  have hLY : dot3 axisY L = 0 := by
    have ht := weightedTraceAxis_shadow_orth F a b c hc 1 hF
    simp only [weightedTraceAxis_split, dot3_add_right, dot3_smul_right, F, adj_inputAxis] at ht
    change _ * dot3 axisY u + 1 * dot3 axisY L = 0 at ht
    simpa only [huY, mul_zero, zero_add, one_mul] using ht
  have hIF : inputAxis F = u := adj_inputAxis G
  have hLu : dot3 L u = 0 := by
    rw [← hIF]
    exact transverse_axis_orth_input F
  have hProj : ∃ r : ℝ, p = r • u := by
    let r := dot3 p u
    let w := p - r • u
    have htY : dot3 axisY w = 0 := by
      rw [show w = p - r • u from rfl, dot3_sub_right, dot3_smul_right, hpY, huY]
      ring
    have htu : dot3 w u = 0 := by
      have hu : dot3 u u = 1 := outputAxis_norm G
      rw [show w = p - r • u from rfl, dot3_sub_left, dot3_smul_left, hu, mul_one]
      exact sub_self r
    have htf : dot3 f w = 0 := by
      have hpf : dot3 f p = 0 := (dot3_swap f p).trans hDegenerate
      rw [show w = p - r • u from rfl, dot3_sub_right, dot3_smul_right, hpf, hfu]
      ring
    have h := parallel_shadow_of_two_axis_tests u f w (outputAxis_norm G)
      (TwoAngleKak.weighted_axis_nonzero H b) huY hfY hfu htu htf
    rw [h, dot3_smul_right, show dot3 axisY axisY = 1 by simp [axisY, dot3], mul_one] at htY
    have hw : w = 0 := by rw [h, htY, zero_smul]
    exact ⟨r, sub_eq_zero.mp hw⟩
  obtain ⟨rv, hp⟩ := hProj
  obtain ⟨rf, hL⟩ := scalar_multiple_in_shadow_plane u f L (outputAxis_norm G)
    (TwoAngleKak.weighted_axis_nonzero H b) huY hfY hLY hfu hLu
  have hC : 0 < C := cartan_cos_pos _ ((TwoAngleKak.cy_pos G).trans_le (TwoAngleKak.cy_le G)) hx
  have hCD : C < D := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
    (by linarith [TwoAngleKak.cy_pos G]) (by linarith [TwoAngleKak.cx_le G]) (by linarith)
  have hD₁ : D < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl
      (by linarith [TwoAngleKak.cx_le G, TwoAngleKak.cy_le G]) (by linarith [TwoAngleKak.cy_pos G])
  have hS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hT : T ^ 2 + D ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans
    (by simp [axisY, dot3])
  obtain ⟨r, hr, hRow, hq⟩ := scalar_row_with_dual z m S T C D hS hT
    (mul_ne_zero (mul_ne_zero hOblique.1 hC.ne') (TwoAngleKak.sin_y_pos G).ne')
    hmN hm hDual
  have hLocal := diagonal_word_scalar_trace a b c hc G H hG
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  dsimp only at hLocal
  change partialTraceM2 (TwoAngleKak.gate H *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ
        pauliVec ((blochRot (TwoAngleKak.UM G)).mulVec ![m 0 * D, m 1 * C, 0]) +
        ((z 1 * m 0 * C * T - z 0 * m 1 * S * D : ℝ) : ℂ) •
          (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ pauliVec u)) *
      (TwoAngleKak.gate H)ᴴ) = 0 at hLocal
  rw [hRow, hq, Matrix.mulVec_smul] at hLocal
  have hTrace := weighted_trace_scalar_equation H a b c (r * q) ha hzH ((r * C * D) • w) u hLocal
  change dot3 f ((r * C * D) • w) + r * q * a * dot3 p u = 0 at hTrace
  rw [dot3_smul_right, dot3_swap f w, dot3_swap p u] at hTrace
  have hTrace' : C * D * dot3 w f + q * a * dot3 u p = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hr
    linear_combination hTrace
  have hElim := exceptional_scalar_elimination u f p v w L a q k C D K
    (cartanZCoefficient_pos H).ne' rv rf hp hL (outputAxis_norm G) hfHv hpHv hFL hTrace'
  have hLW : dot3 w L = -k * (z 0 * z' 1 * D - z 1 * z' 0 * C) := by
    have hLVec : L = (blochRot (TwoAngleKak.UM G)).mulVec ![-z' 1 * S * D, z' 0 * C * T, 0] := by
      change (blochRot (TwoAngleKak.UM G)ᴴᴴ).mulVec ![-z' 1 * S * D, z' 0 * C * T, 0] = _
      rw [Matrix.conjTranspose_conjTranspose]
    have hWVec : w = (blochRot (TwoAngleKak.UM G)).mulVec ![z 0 * T, z 1 * S, 0] := rfl
    rw [hLVec, hWVec, blochRot_dot _ (TwoAngleKak.uM G)]
    change z 0 * T * (-z' 1 * S * D) + z 1 * S * (z' 0 * C * T) + 0 * 0 =
      -(S * T) * (z 0 * z' 1 * D - z 1 * z' 0 * C)
    ring
  rw [hLW] at hElim
  have hEq : C * D * (z 0 * z' 1 * D - z 1 * z' 0 * C) + q = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (cartanZCoefficient_pos G).ne'
    linear_combination -hElim
  have hSquare : dot3 (inputAxis G) v ^ 2 = dot3 u v ^ 2 := by
    rcases hAlign with he | he
    · rw [he]
    · rw [he, ← neg_one_smul ℝ u, dot3_smul_left]
      ring
  have hDenom : 1 - dot3 u v ^ 2 ≠ 0 := by
    have ht := weighted_orth_excludes_parallel H b u (outputAxis_norm G) hfu
    rw [dot3_swap v u] at ht
    exact sub_ne_zero.mpr ht.ne'
  have hSq (E : TwoAngleKak) (he : TwoAngleKak.gate E ∈ GA)
      (hY : dot3 axisY (inputAxis E) = 0)
      (hfY : dot3 axisY (TwoAngleKak.weightedTraceAxis E a) = 0) :
      (1 - dot3 (inputAxis E) v ^ 2) * normSq3 (TwoAngleKak.weightedTraceAxis E a) =
        cartanZCoefficient E ^ 2 := by
    have q := planar_dot_identity v (inputAxis E) (TwoAngleKak.weightedTraceAxis E a)
      (inputAxis_norm H) (inputAxis_norm E)
      hvY hY hfY (hHead E he)
    rw [dot3_swap (inputAxis E) (TwoAngleKak.weightedTraceAxis E a),
      weightedTraceAxis_dot_input] at q
    exact q
  have hQ := hSq G hg hGY (weightedTraceAxis_shadow_orth G _ _ _ hc a hG)
  have hFY : dot3 axisY (inputAxis F) = 0 := by
    rw [hIF]
    exact huY
  have hQ' := hSq F hg' hFY (weightedTraceAxis_shadow_orth F _ _ _ hc a hF)
  rw [hIF] at hQ'
  change (1 - dot3 u v ^ 2) * normSq3 (TwoAngleKak.weightedTraceAxis F a) = k ^ 2 at hQ'
  rw [hSquare] at hQ
  have hEqual := mul_left_cancel₀ hDenom (hQ'.trans hQ.symm)
  rw [weighted_square, weighted_square] at hEqual
  change k ^ 2 + a ^ 2 * normSq3 (cartanTransverseAxis F) =
    k ^ 2 + a ^ 2 * normSq3 (cartanTransverseAxis G) at hEqual
  have hEqual' := mul_left_cancel₀ (pow_ne_zero 2 ha) (add_left_cancel hEqual)
  rw [cartanTransverseAxis_norm, cartanTransverseAxis_norm] at hEqual'
  change z' 0 ^ 2 * (C * T) ^ 2 + z' 1 ^ 2 * (S * D) ^ 2 =
    z 0 ^ 2 * (C * T) ^ 2 + z 1 ^ 2 * (S * D) ^ 2 at hEqual'
  have hN : normSq3 z = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
  have hN' : normSq3 z' = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
  change z 2 = 0 at hz
  change z' 2 = 0 at hz'
  simp only [normSq3, dot3, hz, hz', mul_zero, add_zero] at hN hN'
  have hDiff : (C * T) ^ 2 - (S * D) ^ 2 ≠ 0 := by
    have he : (C * T) ^ 2 - (S * D) ^ 2 = (C - D) * (C + D) := by
      linear_combination C ^ 2 * hT - D ^ 2 * hS
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr hCD.ne) (by linarith)
  have h0 : z' 0 ^ 2 = z 0 ^ 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hDiff
    linear_combination hEqual' - (S * D) ^ 2 * (hN' - hN)
  have h1 : z' 1 ^ 2 = z 1 ^ 2 := by nlinarith only [hN, hN', h0]
  exact unequal_angle_reflection _ _ _ _ C D hC hCD hD₁ hOblique.1 hOblique.2 h0 h1 hEq


open private weighted_axis_orth_of_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private cartanGate from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem correlation_off_cosine_curve
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hyx : TwoAngleKak.cy G < TwoAngleKak.cx G) (hx : TwoAngleKak.cx G < Real.pi / 4)
    (hCos : Real.cos (2 * TwoAngleKak.cy G) - Real.cos (2 * TwoAngleKak.cx G) ≠
      Real.cos (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G))
    (hGY : dot3 axisY (outputAxis G) = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  by_cases hAxial : z 0 = 0 ∨ z 1 = 0
  · exact axial_correlation_along_shadow a b c hc G H hx hAxial hGY GA GB hg hh hAnn
  have hOblique : z 0 ≠ 0 ∧ z 1 ≠ 0 := not_or.mp hAxial
  have hn : dot3 (TwoAngleKak.weightedTraceAxis H (c / a))
      (TwoAngleKak.weightedTraceAxis H b) ≠ 0 := fun he => hCos
    (strict_oblique_scalar_lock a b c ha hc GA GB hAa hBa G H hg hh hyx hx hOblique he hAnn).2.2
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hH := hSwap _ (genByLocal_siteA hh)
  have hz := (TwoAngleKak.diagonal_bias_data H b a c hc' hH).1
  obtain ⟨ht, hw, _, hwu⟩ := diagonal_word_trace_tests a b c hc G H
    (hAnn _ (genByLocal_siteA hg)) (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  exact parallel_shadow_of_nonorthogonal_tests _ _ _ _ (outputAxis_norm G) hGY
    (weightedTraceAxis_shadow_orth H _ _ _ hc' (c / a) hH)
    (TwoAngleKak.weighted_axis_orth H b hz _ ht) hn hwu
    (weighted_axis_orth_of_trace H a c ha hz _ hw)

/-- An unequal, nonmaximal two-angle Cartan frame with
`cos (2*y) - cos (2*x) ≠ cos (2*x) * cos (2*y)`. -/
def HasStrictCartanFrameOffCosineCurve (g : Gate) : Prop :=
  ∃ (θ x y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < y ∧ y < x ∧ x < Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x y 0 * (VA ⊗ₖ VM)) ∧
    Real.cos (2 * y) - Real.cos (2 * x) ≠ Real.cos (2 * x) * Real.cos (2 * y)

/-- A strict unequal Cartan frame off the forced cosine curve preserves
the signed Z⊗Y product against any opposite Case C witness.
The hypothesis concerns only the Cartan angles of the active gate. -/
theorem caseC_case2b_off_cosine_curve_preservesZY
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hgFrame : HasStrictCartanFrameOffCosineCurve g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨θ, x, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hEq, hCos⟩ := hgFrame
  let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx.le hx.le
  change g = TwoAngleKak.gate G at hEq
  subst g
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h hhU hhC b a c hc'
    (hSwap _ (genByLocal_siteA hh))
  let F := TwoAngleKak.adj G
  have hf : TwoAngleKak.gate F ∈ GA := by
    rw [show TwoAngleKak.gate F = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
    exact hAa _ hg
  have hG := hAnn _ (genByLocal_siteA hg)
  have hF := hAnn _ (genByLocal_siteA hf)
  obtain ⟨hz, hm, hD⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, hD'⟩ := TwoAngleKak.diagonal_bias_data F a b c hc hF
  have hYG : dot3 axisY (outputAxis G) = 0 := TwoAngleKak.output_axis_orth_shadow G a b c hc hF
  have hYF : dot3 axisY (outputAxis F) = 0 := (dot_axisZ_eq G axisY).trans hm
  exact preserves_zy_of_correlations G ⟨hz, hD⟩ ⟨hz', hD'⟩
    (correlation_off_cosine_curve a b c ha hc GA GB hAa hBa G H hg hh hyx hx hCos hYG hAnn)
    (correlation_off_cosine_curve a b c ha hc GA GB hAa hBa F H hf hh hyx hx hCos hYF hAnn)

/-- In the two-positive-bias case, each alphabet can supply its own
equal-angle, maximal-first-angle, axial-input, or off-curve Cartan witness. -/
theorem caseC_case2b_two_bias_ppt_of_cartan_seeds_including_off_curve
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, ¬ IsCaseAB g ∧ (HasStrictCartanFrameOffCosineCurve g ∨
        HasEqualAngleCartanFrame g ∨ HasMaxFirstAngleCartanFrame g ∨ HasAxialInputCartanFrame g)) ∧
      (∃ h ∈ GB, ¬ IsCaseAB h ∧ (HasStrictCartanFrameOffCosineCurve h ∨
        HasEqualAngleCartanFrame h ∨ HasMaxFirstAngleCartanFrame h ∨ HasAxialInputCartanFrame h)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  have getSeed (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : c ≠ x * y)
      (A B : Set Gate) (hAdjA : ∀ g ∈ A, gᴴ ∈ A) (hAdjB : ∀ h ∈ B, hᴴ ∈ B)
      (g h : Gate) (hg : g ∈ A) (hh : h ∈ B) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
      (hhC : ¬ IsCaseAB h)
      (hFrame : HasStrictCartanFrameOffCosineCurve g ∨
        HasEqualAngleCartanFrame g ∨ HasMaxFirstAngleCartanFrame g ∨ HasAxialInputCartanFrame g)
      (hAnn : ∀ W, GenByLocal A B W →
        partialTraceRight (W * (omegaDiag x y c ⊗ₖ pauliY) * Wᴴ) = 0) :
      PreservesZY g ∨ IsIswapU g := by
    rcases hFrame with hOff | hOld
    · exact Or.inl (caseC_case2b_off_cosine_curve_preservesZY x y c hx.ne' hc A B hAdjA hAdjB
        g h hg hh hhU hhC hOff hAnn)
    · exact preservesZY_or_iswap_of_cartan_seed x y hx hy hc A B hAdjA hAdjB
        g h hg hh hhU hhC hOld hAnn
  by_cases hI : (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h)
  · exact caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa (fun _ _ => hI) hAnn W hW ρ hρ
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hA hB
  obtain ⟨⟨g, hg, hgC, hgFrame⟩, ⟨h, hh, hhC, hhFrame⟩⟩ := hSeeds hA hB
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  exact ⟨⟨g, hg, hgC, (getSeed a b ha hb hc GA GB hAa hBa
    g h hg hh (hBu h hh) hhC hgFrame hAnn).resolve_right (fun hi => hI (Or.inl ⟨g, hg, hi⟩))⟩,
    ⟨h, hh, hhC, (getSeed b a hb ha hc' GB GA hBa hAa
      h g hh hg (hAu g hg) hgC hhFrame hSwap).resolve_right (fun hi => hI (Or.inr ⟨h, hh, hi⟩))⟩⟩


private theorem transverse_sine_bound_of_order
    (p q C D S T : ℝ) (h : (C * T) ^ 2 ≤ (S * D) ^ 2)
    (hn : p ^ 2 + q ^ 2 = 1) :
    T ^ 2 * (p ^ 2 * (C * T) ^ 2 + q ^ 2 * (S * D) ^ 2) ≤ D ^ 2 * (S * T) ^ 2 := by
  have hp := mul_le_mul_of_nonneg_left h (sq_nonneg p)
  have hw := mul_le_mul_of_nonneg_left hp (sq_nonneg T)
  nlinarith only [hw, congrArg (fun r : ℝ => T ^ 2 * (S * D) ^ 2 * r) hn]

set_option maxHeartbeats 600000 in
private theorem cartanTransverseAxis_sin_bound (F : TwoAngleKak)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0) :
    Real.sin (2 * TwoAngleKak.cy F) ^ 2 * normSq3 (cartanTransverseAxis F) ≤
      Real.cos (2 * TwoAngleKak.cy F) ^ 2 * cartanZCoefficient F ^ 2 := by
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let x := 2 * TwoAngleKak.cx F
  let y := 2 * TwoAngleKak.cy F
  let C := Real.cos x
  let D := Real.cos y
  let S := Real.sin x
  let T := Real.sin y
  have hy : 0 ≤ y := by dsimp [y]; linarith [TwoAngleKak.cy_pos F]
  have hyx : y ≤ x := by dsimp [x, y]; linarith [TwoAngleKak.cy_le F]
  have hx : x ≤ Real.pi / 2 := by dsimp [x]; linarith [TwoAngleKak.cx_le F]
  have hC : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx⟩
  have hT : 0 ≤ T := Real.sin_nonneg_of_nonneg_of_le_pi hy
    (by linarith [hyx.trans hx, Real.pi_pos])
  have hD : 0 ≤ D := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hyx.trans hx⟩
  have hCos : C ≤ D := Real.cos_le_cos_of_nonneg_of_le_pi hy (by linarith [Real.pi_pos]) hyx
  have hSin : T ≤ S := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) hx hyx
  have hProd : C * T ≤ S * D := by
    calc
      C * T ≤ D * T := mul_le_mul_of_nonneg_right hCos hT
      _ ≤ D * S := mul_le_mul_of_nonneg_left hSin hD
      _ = S * D := mul_comm _ _
  have hSq := pow_le_pow_left₀ (mul_nonneg hC hT) hProd 2
  have hzN : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have hn : normSq3 z = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
    change z 2 = 0 at hz
    simpa only [normSq3, dot3, hz, pow_two, mul_zero, add_zero] using hn
  rw [cartanTransverseAxis_norm]
  change T ^ 2 * (z 0 ^ 2 * (C * T) ^ 2 + z 1 ^ 2 * (S * D) ^ 2) ≤
    D ^ 2 * (S * T) ^ 2
  exact transverse_sine_bound_of_order (z 0) (z 1) C D S T hSq hzN


private theorem exceptional_angle_bias_bound
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (F : TwoAngleKak) (u : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (huY : dot3 axisY u = 0) (hvY : dot3 axisY (inputAxis F) = 0)
    (hfY : dot3 axisY (TwoAngleKak.weightedTraceAxis F b) = 0)
    (hfu : dot3 (TwoAngleKak.weightedTraceAxis F b) u = 0)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hRatio : dot3 (inputAxis F) u ^ 2 = a * b / (a * b - c)) :
    a * Real.sin (2 * TwoAngleKak.cy F) ^ 2 ≤
      (-c) * b * Real.cos (2 * TwoAngleKak.cy F) ^ 2 := by
  let K := cartanZCoefficient F
  let N := normSq3 (cartanTransverseAxis F)
  let T := Real.sin (2 * TwoAngleKak.cy F)
  let D := Real.cos (2 * TwoAngleKak.cy F)
  have hPlanar := planar_dot_identity u (inputAxis F) (TwoAngleKak.weightedTraceAxis F b)
    hu (inputAxis_norm F) huY hvY hfY hfu
  rw [dot3_swap (inputAxis F) (TwoAngleKak.weightedTraceAxis F b),
    weightedTraceAxis_dot_input, hRatio] at hPlanar
  change (1 - a * b / (a * b - c)) * normSq3 (TwoAngleKak.weightedTraceAxis F b) = K ^ 2 at hPlanar
  rw [weighted_square] at hPlanar
  change (1 - a * b / (a * b - c)) * (K ^ 2 + b ^ 2 * N) = K ^ 2 at hPlanar
  have hDen : 0 < a * b - c := sub_pos.mpr (hc.trans (mul_pos ha hb))
  have hProduct : (-c) * b * N = a * K ^ 2 := by
    have hFrac : 1 - a * b / (a * b - c) = (-c) / (a * b - c) := by
      field_simp [hDen.ne']
      ring
    rw [hFrac, div_mul_eq_mul_div, div_eq_iff hDen.ne'] at hPlanar
    apply mul_left_cancel₀ hb.ne'
    linear_combination hPlanar
  have hBound : T ^ 2 * N ≤ D ^ 2 * K ^ 2 := cartanTransverseAxis_sin_bound F hz
  have hK : 0 < K ^ 2 := sq_pos_of_pos (cartanZCoefficient_pos F)
  apply le_of_mul_le_mul_right _ hK
  calc
    _ = (-c * b) * (T ^ 2 * N) := by linear_combination -(T ^ 2) * hProduct
    _ ≤ (-c * b) * (D ^ 2 * K ^ 2) :=
      mul_le_mul_of_nonneg_left hBound (mul_nonneg (neg_nonneg.mpr hc.le) hb.le)
    _ = _ := by ring

/-- A Cartan frame with vanishing third angle and specified second angle. -/
def HasTwoAngleCartanFrameWithSecondAngle (g : Gate) (y : ℝ) : Prop :=
  ∃ (θ x : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < y ∧ y ≤ x ∧ x ≤ Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x y 0 * (VA ⊗ₖ VM))

set_option maxHeartbeats 600000 in
private theorem case2b_axes_of_sine_cosine_bound
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hBound : (-c) * Real.cos (2 * TwoAngleKak.cy G) * Real.cos (2 * TwoAngleKak.cy H) <
      Real.sin (2 * TwoAngleKak.cy G) * Real.sin (2 * TwoAngleKak.cy H))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∀ (E F : TwoAngleKak),
      (E = G ∨ E = TwoAngleKak.adj G) → (F = H ∨ F = TwoAngleKak.adj H) →
      dot3 (inputAxis F) (outputAxis E) ^ 2 ≠ a * b / (a * b - c) := by
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hh
  have hab : c ≠ a * b := (hc.trans (mul_pos ha hb)).ne
  have hba : c ≠ b * a := (hc.trans (mul_pos hb ha)).ne
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  intro E F hE hF hRatio
  have he : TwoAngleKak.gate E ∈ GA := hE.elim (· ▸ hg) (· ▸ hg')
  have hf : TwoAngleKak.gate F ∈ GB := hF.elim (· ▸ hh) (· ▸ hh')
  have he' : TwoAngleKak.gate (TwoAngleKak.adj E) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ he
  have hf' : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hf
  have hProbeE := hAnn _ (genByLocal_siteA he')
  have hProbeF := hSwap _ (genByLocal_siteA hf)
  obtain ⟨hzE, hmE, _⟩ := TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj E) a b c hab hProbeE
  obtain ⟨hzF, hmF, _⟩ := TwoAngleKak.diagonal_bias_data F b a c hba hProbeF
  have hu : dot3 axisY (outputAxis E) = 0 := TwoAngleKak.output_axis_orth_shadow E a b c hab hProbeE
  have hv : dot3 axisY (inputAxis F) = 0 := (dot_axisZ_eq F axisY).trans hmF
  have hForward := exceptional_angle_bias_bound a b c ha hb hc F (outputAxis E) (outputAxis_norm E)
    hu hv (weightedTraceAxis_shadow_orth F b a c hba b hProbeF)
    (case2b_head_axis_test a b c hab GA GB E F he hf hAnn) hzF hRatio
  have hBack : dot3 (inputAxis (TwoAngleKak.adj E)) (outputAxis (TwoAngleKak.adj F)) ^ 2 =
      b * a / (b * a - c) := by
    rw [adj_inputAxis, adj_outputAxis, dot3_swap (outputAxis E), mul_comm b a]
    exact hRatio
  have hReverse := exceptional_angle_bias_bound b a c hb ha hc (TwoAngleKak.adj E)
    (outputAxis (TwoAngleKak.adj F)) (outputAxis_norm _) (by rw [adj_outputAxis]; exact hv)
    (by rw [adj_inputAxis]; exact hu) (weightedTraceAxis_shadow_orth _ a b c hab a hProbeE)
    (case2b_head_axis_test b a c hba GB GA _ _ hf' he' hSwap) hzE hBack
  let s := Real.sin (2 * TwoAngleKak.cy G)
  let t := Real.sin (2 * TwoAngleKak.cy H)
  let x := Real.cos (2 * TwoAngleKak.cy G)
  let y := Real.cos (2 * TwoAngleKak.cy H)
  have hA : a * t ^ 2 ≤ (-c) * b * y ^ 2 := by
    rcases hF with rfl | rfl <;> exact hForward
  have hB : b * s ^ 2 ≤ (-c) * a * x ^ 2 := by
    rcases hE with rfl | rfl <;> exact hReverse
  have hProd := mul_le_mul hA hB (mul_nonneg hb.le (sq_nonneg _))
    (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc.le) hb.le) (sq_nonneg _))
  have hSq : (s * t) ^ 2 ≤ ((-c) * x * y) ^ 2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    nlinarith only [hProd]
  have cos_nonneg (K : TwoAngleKak) : 0 ≤ Real.cos (2 * TwoAngleKak.cy K) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [TwoAngleKak.cy_pos K, Real.pi_pos],
      by linarith [TwoAngleKak.cy_le K, TwoAngleKak.cx_le K]⟩
  have hLt := pow_lt_pow_left₀ hBound (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc.le)
    (cos_nonneg G)) (cos_nonneg H)) (by decide : 2 ≠ 0)
  exact (not_lt_of_ge hSq) hLt

/-- A strict bound on the product of the opposite second-angle cotangents
rules out the exceptional negative-correlation overlap, even on the
cosine curve. The nonnegative-correlation theorem applies without
the angle bound. -/
theorem caseC_case2b_two_bias_ppt_of_second_angle_bound
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : c < 0 → (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      ∃ (g h : Gate) (y z : ℝ), g ∈ GA ∧ h ∈ GB ∧ ¬ IsCaseAB g ∧ ¬ IsCaseAB h ∧
        HasTwoAngleCartanFrameWithSecondAngle g y ∧ HasTwoAngleCartanFrameWithSecondAngle h z ∧
        (-c) * Real.cos (2 * y) * Real.cos (2 * z) < Real.sin (2 * y) * Real.sin (2 * z))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hc₀ : 0 ≤ c
  · exact caseC_case2b_nonnegative_ppt a b c ha hb hc₀ hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa hAnn W hW ρ hρ
  have hcNeg : c < 0 := lt_of_not_ge hc₀
  refine caseC_case2b_two_bias_ppt_of_nonexceptional_axes a b c ha hb
    hc hPSD hSep GA GB hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hA hB
  obtain ⟨g, h, y, z, hg, hh, hgC, hhC, hgFrame, hhFrame, hBound⟩ := hSeeds hcNeg hA hB
  obtain ⟨θ, x, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hgEq⟩ := hgFrame
  obtain ⟨φ, w, UB, UN, VB, VN, hUB, hUN, hVB, hVN, hz, hzw, hw, hhEq⟩ := hhFrame
  let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx hx
  let H := TwoAngleKak.mk φ w z UB UN VB VN hUB hUN hVB hVN hz hzw hw
  change g = TwoAngleKak.gate G at hgEq
  change h = TwoAngleKak.gate H at hhEq
  subst g h
  let u := fun i : Bool => if i then outputAxis G else inputAxis G
  let v := fun i : Bool => if i then outputAxis H else inputAxis H
  refine ⟨_, _, u, v, hg, hh, hgC, hhC,
    ⟨θ, x, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, rfl, rfl, rfl⟩,
    ⟨φ, w, z, UB, UN, VB, VN, hUB, hUN, hVB, hVN, hz, hzw, hw, rfl, rfl, rfl⟩, ?_⟩
  have h := case2b_axes_of_sine_cosine_bound a b c ha hb hcNeg GA GB hAa hBa G H hg hh hBound hAnn
  intro i j
  cases i <;> cases j
  · simpa only [u, v, Bool.false_eq_true, if_false, adj_outputAxis] using h _ _ (Or.inr rfl) (Or.inl rfl)
  · exact h _ _ (Or.inl rfl) (Or.inl rfl)
  · simpa only [u, v, Bool.false_eq_true, if_false, if_true, adj_outputAxis, adj_inputAxis] using
      h _ _ (Or.inr rfl) (Or.inr rfl)
  · simpa only [u, v, if_true, adj_inputAxis] using h _ _ (Or.inl rfl) (Or.inr rfl)

private theorem pure_curve_polynomial (C D Q : ℝ) (hCurve : D - C = C * D) :
    let M := D ^ 2 * (1 - Q) + C ^ 2 * Q
    let L := (1 - Q) * (1 - D ^ 2) + Q * (1 - C ^ 2)
    C ^ 2 * D ^ 2 * L + (1 - Q) * Q * (C ^ 2 - D ^ 2) ^ 2 +
      2 * C * D * M * ((1 - Q) * (1 - D ^ 2) * C - Q * (1 - C ^ 2) * D) =
    (1 - C ^ 2) * (1 - D ^ 2) * M ^ 2 := by
  intro M L
  have h : C * D + C - D = 0 := by linarith only [hCurve]
  dsimp only [M, L]
  linear_combination -(D ^ 2 * (1 - Q) + C ^ 2 * Q) *
    (C ^ 3 * D * Q - C ^ 3 * Q - C ^ 2 * D * Q - C * D ^ 3 * Q + C * D ^ 3 -
      C * D ^ 2 * Q + C * D ^ 2 - C * D + 2 * C * Q - C - D ^ 3 * Q + D ^ 3 +
      2 * D * Q - D) * h

/-- On the cosine curve the normalized pure-end sandwich norm equation
and the opposite weighted-axis equation force a pure opposite bias.
Here `M` is the squared cosine-weighted matter norm and `L` is its
squared sine-weighted complement. -/
theorem caseC_case1b_pure_sandwich_bias_sq_eq_one
    (b C D S T p q μ ν : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hS : S ≠ 0) (hT : T ≠ 0)
    (hSinX : S ^ 2 + C ^ 2 = 1) (hSinY : T ^ 2 + D ^ 2 = 1)
    (hUnit : p ^ 2 + q ^ 2 = 1) (hCurve : D - C = C * D)
    (hNorm : let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
      let L := p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2
      (S * T) ^ 2 * M ^ 2 * μ ^ 2 =
        C ^ 2 * D ^ 2 * L + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2)
    (hWeighted : let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
      (S * T) ^ 2 * M * (μ * ν) = -C * D * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D))
    (hBias : b ^ 2 = μ ^ 2 - 2 * μ * ν) :
    b ^ 2 = 1 := by
  let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
  let L := p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2
  have hP : p ^ 2 = 1 - q ^ 2 := by linarith only [hUnit]
  have hX : S ^ 2 = 1 - C ^ 2 := by linarith only [hSinX]
  have hY : T ^ 2 = 1 - D ^ 2 := by linarith only [hSinY]
  have hId : C ^ 2 * D ^ 2 * L + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2 +
      2 * C * D * M * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D) =
      (S * T) ^ 2 * M ^ 2 := by
    dsimp only [M, L]
    rw [mul_pow, hP, hX, hY]
    exact pure_curve_polynomial C D (q ^ 2) hCurve
  have hM : 0 < M := by
    change 0 < D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        intro he
        simp [hp, he] at hUnit
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_pos hC) (sq_pos_of_ne_zero hq))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hD) (sq_pos_of_ne_zero hp)) (by positivity)
  change (S * T) ^ 2 * M ^ 2 * μ ^ 2 =
    C ^ 2 * D ^ 2 * L + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2 at hNorm
  change (S * T) ^ 2 * M * (μ * ν) =
    -C * D * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D) at hWeighted
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hS hT)) (pow_ne_zero 2 hM.ne'))
  linear_combination hNorm + hId - 2 * M * hWeighted + (S * T) ^ 2 * M ^ 2 * hBias

private theorem pure_sandwich_weighted_norm
    (C D S T p q μ : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hSinX : S ^ 2 + C ^ 2 = 1) (hSinY : T ^ 2 + D ^ 2 = 1)
    (hUnit : p ^ 2 + q ^ 2 = 1) :
    let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
    (S * T) ^ 2 * M ^ 2 * μ ^ 2 =
        C ^ 2 * D ^ 2 * (p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2) + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2 →
      M * (1 + (S * T) ^ 2 * μ ^ 2) = C ^ 2 + D ^ 2 - C ^ 2 * D ^ 2 := by
  intro M h
  have hM : M ≠ 0 := by
    change D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2 ≠ 0
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        intro h
        simp [hp, h] at hUnit
      exact (add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (sq_pos_of_pos hC) (sq_pos_of_ne_zero hq))).ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hD) (sq_pos_of_ne_zero hp))
        (by positivity)).ne'
  have hFactor : C ^ 2 * D ^ 2 * (p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2) +
      p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2 = M * (C ^ 2 + D ^ 2 - C ^ 2 * D ^ 2 - M) := by
    have hP : p ^ 2 = 1 - q ^ 2 := by linarith only [hUnit]
    have hX : S ^ 2 = 1 - C ^ 2 := by linarith only [hSinX]
    have hY : T ^ 2 = 1 - D ^ 2 := by linarith only [hSinY]
    dsimp only [M]
    rw [hP, hX, hY]
    ring
  rw [hFactor] at h
  apply mul_left_cancel₀ hM
  linear_combination h

/-- In the pure-end sandwich coordinates, paired norm, plane and
weighted-axis equations imply mediator planarity at strictly
nonmaximal first angles. The two systems share the opposite-arm
coefficients `μ` and `ν`. -/
theorem caseC_case1b_pure_sandwich_coordinate_planarity
    (b C D S T p q p' q' μ ν l l' γ η γ' η' : ℝ)
    (hb : 0 < b ∧ b < 1) (hC : 0 < C) (hCD : C ≤ D) (hD₁ : D < 1)
    (hS : S ≠ 0) (hT : T ≠ 0)
    (hSinX : S ^ 2 + C ^ 2 = 1) (hSinY : T ^ 2 + D ^ 2 = 1)
    (hUnit : p ^ 2 + q ^ 2 = 1) (hUnit' : p' ^ 2 + q' ^ 2 = 1)
    (hl : 0 < l) (hl' : 0 < l')
    (hL : l ^ 2 = p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2)
    (hL' : l' ^ 2 = p' ^ 2 * T ^ 2 + q' ^ 2 * S ^ 2)
    (hNorm : let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
      (S * T) ^ 2 * M ^ 2 * μ ^ 2 =
        C ^ 2 * D ^ 2 * l ^ 2 + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2)
    (hNorm' : let M' := D ^ 2 * p' ^ 2 + C ^ 2 * q' ^ 2
      (S * T) ^ 2 * M' ^ 2 * μ ^ 2 =
        C ^ 2 * D ^ 2 * l' ^ 2 + p' ^ 2 * q' ^ 2 * (C ^ 2 - D ^ 2) ^ 2)
    (hMu : μ * S * T * (D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2) * γ = C * D * l)
    (hMu' : μ * S * T * (D ^ 2 * p' ^ 2 + C ^ 2 * q' ^ 2) * γ' = C * D * l')
    (hTrace : l * η = γ * (D * p * q' - C * q * p'))
    (hPlane : p * q * (C ^ 2 - D ^ 2) * γ = C * D * l * η)
    (hPlane' : p' * q' * (C ^ 2 - D ^ 2) * γ' = C * D * l' * η')
    (hWeighted : S * T * l' * ν = -γ' * (p * p' * T ^ 2 * C + q * q' * S ^ 2 * D))
    (hBias : b ^ 2 = μ ^ 2 - 2 * μ * ν) :
    η = 0 ∧ η' = 0 := by
  let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
  let M' := D ^ 2 * p' ^ 2 + C ^ 2 * q' ^ 2
  have hD : 0 < D := hC.trans_le hCD
  have hCoeff : C * D * l ≠ 0 := (mul_pos (mul_pos hC hD) hl).ne'
  have hCoeff' : C * D * l' ≠ 0 := (mul_pos (mul_pos hC hD) hl').ne'
  have hZero (he : p * q * (C ^ 2 - D ^ 2) = 0)
      (he' : p' * q' * (C ^ 2 - D ^ 2) = 0) : η = 0 ∧ η' = 0 := by
    have hη := hPlane.symm
    have hη' := hPlane'.symm
    rw [he, zero_mul] at hη
    rw [he', zero_mul] at hη'
    exact ⟨(mul_eq_zero.mp hη).resolve_left hCoeff, (mul_eq_zero.mp hη').resolve_left hCoeff'⟩
  rcases lt_or_eq_of_le hCD with hStrict | he
  swap
  · exact hZero (by simp [he]) (by simp [he])
  change (S * T) ^ 2 * M ^ 2 * μ ^ 2 = _ at hNorm
  change (S * T) ^ 2 * M' ^ 2 * μ ^ 2 = _ at hNorm'
  rw [hL] at hNorm
  rw [hL'] at hNorm'
  have hN := pure_sandwich_weighted_norm C D S T p q μ hC hD hSinX hSinY hUnit hNorm
  have hN' := pure_sandwich_weighted_norm C D S T p' q' μ hC hD hSinX hSinY hUnit' hNorm'
  change M * _ = _ at hN
  change M' * _ = _ at hN'
  have hMM := mul_right_cancel₀ (by positivity : 1 + (S * T) ^ 2 * μ ^ 2 ≠ 0) (hN.trans hN'.symm)
  have hSquare : D ^ 2 - C ^ 2 ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_left₀ hStrict hC.le (by decide : 2 ≠ 0)).ne'
  have hpSq : p' ^ 2 = p ^ 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (D ^ 2 - C ^ 2) * (p' ^ 2 - p ^ 2) = 0 by
      dsimp only [M, M'] at hMM
      linear_combination -hMM - C ^ 2 * (hUnit' - hUnit))).resolve_left hSquare
  have hqSq : q' ^ 2 = q ^ 2 := by linarith only [hUnit, hUnit', hpSq]
  by_cases hp : p = 0
  · have hp' : p' = 0 := by rw [hp, zero_pow (by decide : 2 ≠ 0)] at hpSq; exact eq_zero_of_pow_eq_zero hpSq
    exact hZero (by simp [hp]) (by simp [hp'])
  by_cases hq : q = 0
  · have hq' : q' = 0 := by rw [hq, zero_pow (by decide : 2 ≠ 0)] at hqSq; exact eq_zero_of_pow_eq_zero hqSq
    exact hZero (by simp [hq]) (by simp [hq'])
  exfalso
  have hγ : γ ≠ 0 := by intro h; rw [h, mul_zero] at hMu; exact hCoeff hMu.symm
  have hRelation : C * D * (p * (-q') * D - q * (-p') * C) + p * q * (C ^ 2 - D ^ 2) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hγ
    linear_combination hPlane + C * D * hTrace
  obtain ⟨hp', hq', hCurve⟩ := unequal_angle_reflection p q (-p') (-q') C D hC hStrict hD₁ hp hq
    (by simpa only [neg_sq] using hpSq) (by simpa only [neg_sq] using hqSq) hRelation
  have hlEq : l' = l := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp _).resolve_right (by linarith)
    rw [hL, hL', hpSq, hqSq]
  change μ * S * T * M * γ = _ at hMu
  change μ * S * T * M' * γ' = _ at hMu'
  rw [← hMM, hlEq] at hMu'
  have hMuNe : μ * S * T * M ≠ 0 := fun h => hCoeff (by rw [h, zero_mul] at hMu; exact hMu.symm)
  have hγeq := mul_left_cancel₀ hMuNe (hMu'.trans hMu.symm)
  have hWeight :
      (S * T) ^ 2 * M * (μ * ν) = -C * D * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D) := by
    rw [hlEq, hγeq, show p' = p by linarith only [hp'], show q' = -q by linarith only [hq']] at hWeighted
    have he : l * ((S * T) ^ 2 * M * (μ * ν) +
        C * D * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D)) = 0 := by
      linear_combination μ * S * T * M * hWeighted -
        (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D) * hMu
    linarith only [(mul_eq_zero.mp he).resolve_left hl.ne']
  have hOne := caseC_case1b_pure_sandwich_bias_sq_eq_one b C D S T p q μ ν hC hD hS hT
    hSinX hSinY hUnit hCurve hNorm hWeight hBias
  nlinarith only [hOne, mul_pos (sub_pos.mpr hb.2) (show 0 < 1 + b by linarith [hb.1])]

open private scalarRow outputRow from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

/-- The three rows of the pure product probe in a two-angle Cartan
frame lie in the span of the third axis and the sine-weighted matter
axis. The coefficients retain the component of the input shadow along
the third axis. -/
theorem caseC_case1b_pure_cartan_rows
    (x y p q : ℝ) (m : Fin 3 → ℝ) (hpq : p ^ 2 + q ^ 2 = 1)
    (hTrace : let S := Real.sin (2 * x)
      let T := Real.sin (2 * y)
      let C := Real.cos (2 * x)
      let D := Real.cos (2 * y)
      m 2 * S * T + p * m 1 * C * T - q * m 0 * S * D = 0) :
    let S := Real.sin (2 * x)
    let T := Real.sin (2 * y)
    let C := Real.cos (2 * x)
    let D := Real.cos (2 * y)
    let w : Fin 3 → ℝ := ![p * T, q * S, 0]
    let u : Fin 3 → ℝ := ![0, 0, 1]
    (S * T) • scalarRow x y ![p, q, 0] m =
      (S * D * p * m 0 + T * C * q * m 1) • w + (S * C * q * m 0 - T * D * p * m 1) • u ∧
    (S * T) • outputRow x y ![p, q, 0] m 0 =
      (S * m 0) • w + (S * T * (C * p * m 2 - S * m 1)) • u ∧
    (S * T) • outputRow x y ![p, q, 0] m 1 =
      (T * m 1) • w + (S * T * (D * q * m 2 + T * m 0)) • u := by
  intro S T C D w u
  have hS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hT : T ^ 2 + D ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  change m 2 * S * T + p * m 1 * C * T - q * m 0 * S * D = 0 at hTrace
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [scalarRow, w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fin3_vec_0,
        fin3_vec_1, fin3_vec_2, mul_zero, mul_one, add_zero, zero_add]
    · change S * T * (m 0 * D - q * m 2 * T) = _
      linear_combination -q * T * hTrace - S * D * T * m 0 * hpq
    · change S * T * (m 1 * C + p * m 2 * S) = _
      linear_combination p * S * hTrace - S * T * C * m 1 * hpq
    · change S * T * (m 2 * C * D - p * m 1 * S * D + q * m 0 * C * T) = _
      linear_combination C * D * hTrace + C * S * q * m 0 * hT - T * D * p * m 1 * hS
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [outputRow, caseC_transverseRows, Matrix.cons_val_zero, Matrix.cons_val_one,
        w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fin3_vec_2,
        mul_zero, mul_one, add_zero, zero_add]
    · ring
    · change S * T * (m 2 * S * D + p * m 1 * C * D + q * m 0 * S * T) = _
      linear_combination S * D * hTrace + S ^ 2 * m 0 * q * hT
    · change S * T * (-m 1 * S + p * m 2 * C) = _
      ring
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [outputRow, caseC_transverseRows, Matrix.cons_val_zero, Matrix.cons_val_one,
        w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fin3_vec_2,
        mul_zero, mul_one, add_zero, zero_add]
    · change S * T * (-m 2 * C * T + p * m 1 * S * T + q * m 0 * C * D) = _
      linear_combination -C * T * hTrace + T ^ 2 * m 1 * p * hS
    · ring
    · change S * T * (m 0 * T + q * m 2 * D) = _
      ring

open private cartanTrace cartanTrace_identity cartanTrace_traceless case1b_unscaled_ann
  TwoAngleKak.first_seed traceKernelLaw_transported traceCoeffs_rotated_right
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem cartan_third_coordinate_of_trace_sum
    (x y : ℝ) (r s t : Fin 3 → ℝ)
    (h : cartanTrace x y ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec r) +
      cartanTrace x y (pauliVec ![-1, 0, 0] ⊗ₖ pauliVec s) +
      cartanTrace x y (pauliVec ![0, -1, 0] ⊗ₖ pauliVec t) = 0) :
    Real.sin (2 * x) * Real.sin (2 * y) * r 2 -
      Real.cos (2 * x) * Real.sin (2 * y) * s 1 +
      Real.sin (2 * x) * Real.cos (2 * y) * t 0 = 0 := by
  rw [cartanTrace_identity, cartanTrace_traceless, cartanTrace_traceless,
    ← pauliVec_add, ← pauliVec_add] at h
  rw [← show pauliVec (0 : Fin 3 → ℝ) = 0 by simp [pauliVec]] at h
  have h₂ := congrFun (pauliVec_injective h) 2
  simp only [coreMatM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_zero,
    Real.sin_zero, fin3_vec_0, fin3_vec_1, fin3_vec_2, zero_mul, mul_zero, mul_one,
    Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] at h₂
  linear_combination h₂ / 2

private theorem adjoint_third_coordinate_of_trace_sum (G : TwoAngleKak) (r s t : Fin 3 → ℝ)
    (h : partialTraceM2 (TwoAngleKak.gate (TwoAngleKak.adj G) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec r) * (TwoAngleKak.gate (TwoAngleKak.adj G))ᴴ) +
      partialTraceM2 (TwoAngleKak.gate (TwoAngleKak.adj G) *
        ((TwoAngleKak.UA G * pauliX * (TwoAngleKak.UA G)ᴴ) ⊗ₖ pauliVec s) *
          (TwoAngleKak.gate (TwoAngleKak.adj G))ᴴ) +
      partialTraceM2 (TwoAngleKak.gate (TwoAngleKak.adj G) *
        ((TwoAngleKak.UA G * pauliY * (TwoAngleKak.UA G)ᴴ) ⊗ₖ pauliVec t) *
          (TwoAngleKak.gate (TwoAngleKak.adj G))ᴴ) = 0) :
    let R := blochRot (TwoAngleKak.UM G)ᴴ
    Real.sin (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) * (R.mulVec r) 2 -
      Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) * (R.mulVec s) 1 +
      Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) * (R.mulVec t) 0 = 0 := by
  intro R
  let F := TwoAngleKak.adj G
  let A := TwoAngleKak.UA G
  have hA : Aᴴ * A = 1 := (TwoAngleKak.uA G).1
  have hConj (P : CMatrix Qubit Qubit) :
      TwoAngleKak.VA F * (A * P * Aᴴ) * (TwoAngleKak.VA F)ᴴ = pauliZ * P * pauliZ := by
    change (pauliZ * Aᴴ) * (A * P * Aᴴ) * (pauliZ * Aᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_herm.eq]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul]
  have hx : pauliZ * pauliX * pauliZ = pauliVec ![-1, 0, 0] := by
    rw [pauliZ_mul_pauliX, Matrix.smul_mul, pauliY_mul_pauliZ, smul_smul, Complex.I_mul_I]
    simp [pauliVec]
  have hy : pauliZ * pauliY * pauliZ = pauliVec ![0, -1, 0] := by
    rw [pauliZ_mul_pauliY, Matrix.smul_mul, pauliX_mul_pauliZ, smul_smul]
    simp [pauliVec, Complex.I_mul_I]
  change partialTraceM2 (TwoAngleKak.gate F * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec r) *
      (TwoAngleKak.gate F)ᴴ) +
    partialTraceM2 (TwoAngleKak.gate F * ((A * pauliX * Aᴴ) ⊗ₖ pauliVec s) *
      (TwoAngleKak.gate F)ᴴ) +
    partialTraceM2 (TwoAngleKak.gate F * ((A * pauliY * Aᴴ) ⊗ₖ pauliVec t) *
      (TwoAngleKak.gate F)ᴴ) = 0 at h
  simp only [TwoAngleKak.trace_conj, hConj, hx, hy, Matrix.mul_one,
    (TwoAngleKak.vA F).2, ← Matrix.add_mul, ← Matrix.mul_add] at h
  let U := TwoAngleKak.UA F
  have hU : Uᴴ * U = 1 := (TwoAngleKak.uA F).1
  let X := cartanTrace (TwoAngleKak.cx G) (TwoAngleKak.cy G) ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec (R.mulVec r)) +
    cartanTrace (TwoAngleKak.cx G) (TwoAngleKak.cy G) (pauliVec ![-1, 0, 0] ⊗ₖ pauliVec (R.mulVec s)) +
    cartanTrace (TwoAngleKak.cx G) (TwoAngleKak.cy G) (pauliVec ![0, -1, 0] ⊗ₖ pauliVec (R.mulVec t))
  change U * X * Uᴴ = 0 at h
  have h' := congrArg (fun K : CMatrix Qubit Qubit => Uᴴ * K * U) h
  simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, hU, Matrix.one_mul] at h'
  rw [Matrix.mul_assoc X Uᴴ U, hU, Matrix.mul_one] at h'
  exact cartan_third_coordinate_of_trace_sum _ _ _ _ _ h'

private def cartanProbeRows (x y : ℝ) (z v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![scalarRow x y z v, outputRow x y z v 0, outputRow x y z v 1]

set_option maxHeartbeats 650000 in
/-- Three explicit real-coordinate tests obtained from the generated
word with a pure gate first, an opposite gate in the middle and the
adjoint of the pure gate last. The tests retain the full intermediate
mediator rows, including their third coordinates. -/
theorem caseC_case1b_pure_end_sandwich_trace
    (b : ℝ) (hb : 0 < b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    let v i := (blochRot (TwoAngleKak.UM G)).mulVec
      (cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) z m i)
    let b' := (blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ)
    let r i j := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec ((blochRot (TwoAngleKak.UM H)).mulVec
      (cartanProbeRows (TwoAngleKak.cx H) (TwoAngleKak.cy H) b'
        ((blochRot (TwoAngleKak.VM H)).mulVec (v i)) j))
    ∀ j : Fin 3, Real.sin (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) * r 0 j 2 -
      Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) * r 1 j 1 +
      Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) * r 2 j 0 = 0 := by
  intro z m v b' r
  let F := TwoAngleKak.adj G
  have hf : TwoAngleKak.gate F ∈ GA := by
    rw [show TwoAngleKak.gate F = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
    exact hAa _ hg
  have hLocalG := case1b_probe_at_siteA 1 b hb _ (by
    simpa only [one_mul] using hAnn _ (genByLocal_siteA hg))
  obtain ⟨hz, hm⟩ := TwoAngleKak.case1b_data G 1 hLocalG
  rw [one_smul] at hz hm
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hLocalH := case1b_probe_at_siteA b 1 zero_lt_one _ (by
    simpa only [mul_one] using hSwap _ (genByLocal_siteA hh))
  obtain ⟨hb₂, _⟩ := TwoAngleKak.case1b_data H b hLocalH
  let A : CMatrix Qubit Qubit := 1 + pauliVec axisZ
  let B : CMatrix Qubit Qubit := 1 + pauliVec (b • axisZ)
  let X := TwoAngleKak.UA G * pauliX * (TwoAngleKak.UA G)ᴴ
  let Y := TwoAngleKak.UA G * pauliY * (TwoAngleKak.UA G)ᴴ
  let T := (A ⊗ₖ B) ⊗ₖ pauliVec axisY
  let M := ((1 : CMatrix Qubit Qubit) ⊗ₖ B) ⊗ₖ pauliVec (v 0) +
    (X ⊗ₖ B) ⊗ₖ pauliVec (v 1) + (Y ⊗ₖ B) ⊗ₖ pauliVec (v 2)
  have hFirst : localLiftA (TwoAngleKak.gate G) * T * (localLiftA (TwoAngleKak.gate G))ᴴ = M := by
    dsimp only [T]
    rw [← embedAM_kronecker, localLiftA_conj_embedAM,
      TwoAngleKak.product_row_expansion G axisZ axisY hz hm]
    simp only [M, v, cartanProbeRows, Matrix.cons_val_zero, fin3_vec_1, fin3_vec_2,
      embedAM_add, embedAM_kronecker, z, m, X, Y]
  have unscaled (W) (hW : GenByLocal GA GB W) : partialTraceRight (W * T * Wᴴ) = 0 := by
    have h := case1b_unscaled_ann 1 b W (by simpa only [one_mul] using hAnn W hW)
    simpa only [one_smul, T, A, B] using h
  have hNest (W : CMatrix (Whole Qubit) (Whole Qubit)) :
      (W * localLiftA (TwoAngleKak.gate G)) * T * (W * localLiftA (TwoAngleKak.gate G))ᴴ = W * M * Wᴴ := by
    rw [← hFirst]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hFirstSwap := TwoAngleKak.first_seed G (b • axisZ) axisZ axisY hz hm
  dsimp only at hFirstSwap
  have h₂ := case1b_unscaled_ann b 1 _ (by
    simpa only [mul_one] using hSwap _ (GenByLocal.mul_siteA hh (genByLocal_siteB hg)))
  simp only [one_smul] at h₂
  have h₂' : partialTraceRight (localLiftA (TwoAngleKak.gate H) *
      (localLiftB (TwoAngleKak.gate G) * ((B ⊗ₖ A) ⊗ₖ pauliVec axisY) *
        (localLiftB (TwoAngleKak.gate G))ᴴ) * (localLiftA (TwoAngleKak.gate H))ᴴ) = 0 := by
    simpa only [A, B, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h₂
  dsimp only [A, B] at h₂'
  rw [hFirstSwap] at h₂'
  have hLaws := traceKernelLaw_transported H G (b • axisZ) (v 0) (v 1) (v 2) hb₂ h₂'
  let w i j := (blochRot (TwoAngleKak.UM H)).mulVec
    (cartanProbeRows (TwoAngleKak.cx H) (TwoAngleKak.cy H) b'
      ((blochRot (TwoAngleKak.VM H)).mulVec (v i)) j)
  have hMid (P : CMatrix Qubit Qubit) (i : Fin 3)
      (hLaw : traceKernelLaw (TwoAngleKak.cx H) (TwoAngleKak.cy H) b'
        ((blochRot (TwoAngleKak.VM H)).mulVec (v i))) :
      localLiftB (TwoAngleKak.gate H) * ((P ⊗ₖ B) ⊗ₖ pauliVec (v i)) *
        (localLiftB (TwoAngleKak.gate H))ᴴ =
      (P ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliVec (w i 0) +
      (P ⊗ₖ (TwoAngleKak.UA H * pauliX * (TwoAngleKak.UA H)ᴴ)) ⊗ₖ pauliVec (w i 1) +
      (P ⊗ₖ (TwoAngleKak.UA H * pauliY * (TwoAngleKak.UA H)ᴴ)) ⊗ₖ pauliVec (w i 2) := by
    dsimp only [B]
    rw [← embedBM_kronecker, localLiftB_conj_embedBM,
      TwoAngleKak.product_row_expansion H (b • axisZ) (v i) hb₂ hLaw]
    simp only [w, cartanProbeRows, b', Matrix.cons_val_zero, fin3_vec_1, fin3_vec_2,
      embedBM_add, embedBM_kronecker]
  let S (P : CMatrix Qubit Qubit) w := partialTraceM2
    (TwoAngleKak.gate F * (P ⊗ₖ pauliVec w) * (TwoAngleKak.gate F)ᴴ)
  let Q j := S 1 (w 0 j) + S X (w 1 j) + S Y (w 2 j)
  have h₃ := unscaled _ (GenByLocal.mul_siteA hf (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  rw [← Matrix.mul_assoc (localLiftA (TwoAngleKak.gate F)) (localLiftB (TwoAngleKak.gate H)),
    hNest] at h₃
  have hAfter : partialTraceRight (localLiftA (TwoAngleKak.gate F) *
      (localLiftB (TwoAngleKak.gate H) * M * (localLiftB (TwoAngleKak.gate H))ᴴ) *
        (localLiftA (TwoAngleKak.gate F))ᴴ) = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h₃
  have hSplit : Q 0 ⊗ₖ (1 : CMatrix Qubit Qubit) +
      Q 1 ⊗ₖ (TwoAngleKak.UA H * pauliX * (TwoAngleKak.UA H)ᴴ) +
      Q 2 ⊗ₖ (TwoAngleKak.UA H * pauliY * (TwoAngleKak.UA H)ᴴ) = 0 := by
    simp only [M, Matrix.mul_add, Matrix.add_mul,
      hMid 1 0 hLaws.1, hMid X 1 hLaws.2.1, hMid Y 2 hLaws.2.2,
      partialTraceRight_add_qubit, partialTraceRight_localLiftA_kron] at hAfter
    dsimp only [Q, S]
    simp only [Matrix.add_kronecker]
    convert hAfter using 1
    abel
  obtain ⟨e₀, e₁, e₂⟩ := traceCoeffs_rotated_right H _ _ _ hSplit
  intro j
  rcases fin3_cases j with rfl | rfl | rfl
  · exact adjoint_third_coordinate_of_trace_sum G _ _ _ e₀
  · exact adjoint_third_coordinate_of_trace_sum G _ _ _ e₁
  · exact adjoint_third_coordinate_of_trace_sum G _ _ _ e₂

open private cartan_dual_of_product_trace adj_matter_axis
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem mixed_matter_axes_align
    (p q : Fin 3 → ℝ) (hp : normSq3 p = 1) (hq : normSq3 q = 1)
    (hp₂ : p 2 = 0) (hq₂ : q 2 = 0) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 < D)
    (h₁ : C * p 0 * q 1 = D * p 1 * q 0)
    (h₂ : C * p 1 * q 0 = D * p 0 * q 1) :
    (q = p ∨ q = -p) ∧ (C = D ∨ p 0 = 0 ∨ p 1 = 0) := by
  have he : (C + D) * (p 0 * q 1 - p 1 * q 0) = 0 := by
    linear_combination h₁ - h₂
  have hDet := (mul_eq_zero.mp he).resolve_left (add_pos_of_nonneg_of_pos hC hD).ne'
  have hCross : cross3 p q = 0 := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [cross3, hp₂, hq₂]
    · simp [cross3, hp₂, hq₂]
    · exact hDet
  have hAlign := (cross3_eq_zero_iff_eq_or_neg p q hp hq).mp hCross
  refine ⟨hAlign.elim (Or.inl ∘ Eq.symm) (fun hn => Or.inr (by rw [hn, neg_neg])), ?_⟩
  by_cases hCD : C = D
  · exact Or.inl hCD
  have hk : (C - D) * (p 0 * q 1) = 0 := by
    linear_combination h₁ - D * hDet
  have hZero := mul_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr hCD))
  refine Or.inr (hZero.imp id ?_)
  intro hq1
  rcases hAlign with h | h
  · rw [h]
    exact hq1
  · have he := congrFun h 1
    rw [Pi.neg_apply, hq1, neg_zero] at he
    exact he

/-- The matter Z directions of a mixed Case 1b arm in the input and
output Cartan coordinates agree up to sign below the iSWAP endpoint.
With unequal Cartan angles both directions lie on a coordinate axis. -/
theorem caseC_case1b_mixed_cartan_matter_axes
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (GA GB : Set Gate) (hAa : ∀ k ∈ GA, kᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ F : TwoAngleKak, g = TwoAngleKak.gate F ∧
      let p := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
      let q := (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ
      p 2 = 0 ∧ q 2 = 0 ∧
        (TwoAngleKak.cy F = Real.pi / 4 ∨
          (q = p ∨ q = -p) ∧ (TwoAngleKak.cx F = TwoAngleKak.cy F ∨ p 0 = 0 ∨ p 1 = 0)) := by
  obtain ⟨θ, x, y, UA, UM, VA, VM, hy, hyx, hx, hU, he, hm, hn, hw, hv, _⟩ :=
    caseC_case1b_mixed_correlation_axis a b ha ha' hb GA GB hAa g h hg hh hgU hhU hgC hhC hAnn
  let F := TwoAngleKak.mk θ x y UA UM VA VM
    (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) hy hyx hx
  change g = TwoAngleKak.gate F at he
  subst g
  have hf : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  let p := (blochRot VA).mulVec axisZ
  let q := (blochRot UAᴴ).mulVec axisZ
  let m := (blochRot VM).mulVec axisY
  let n := (blochRot UMᴴ).mulVec axisY
  let C := Real.cos (2 * x)
  let D := Real.cos (2 * y)
  let S := Real.sin (2 * x)
  let T := Real.sin (2 * y)
  have hIn := cartan_dual_of_product_trace F a ha.ne' hm
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg)))
  have hOut := cartan_dual_of_product_trace (TwoAngleKak.adj F) a ha.ne' hn
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hf)))
  have hAdj := adj_matter_axis F hOut.1
  change (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ = -q at hAdj
  have hp₂ : p 2 = 0 := hIn.1
  have hq₂ : q 2 = 0 := by
    have e := hOut.1
    rw [hAdj, Pi.neg_apply, neg_eq_zero] at e
    exact e
  refine ⟨F, rfl, hp₂, hq₂, ?_⟩
  by_cases hMax : y = Real.pi / 4
  · exact Or.inl hMax
  right
  have hStrict := lt_of_le_of_ne (hyx.trans hx) hMax
  let w := (blochRot UM).mulVec ![p 0 * T, p 1 * S, 0]
  let v := (blochRot VMᴴ).mulVec ![q 0 * T, q 1 * S, 0]
  change w = w 1 • axisY at hw
  change v = v 1 • axisY at hv
  have hVM : VMᴴᴴ * VMᴴ = 1 ∧ VMᴴ * VMᴴᴴ = 1 := (TwoAngleKak.uM (TwoAngleKak.adj F))
  have hw' : ![p 0 * T, p 1 * S, 0] = w 1 • n :=
    undo_bloch_rotation UM (TwoAngleKak.uM F) _ _ _ hw
  have hv' : ![q 0 * T, q 1 * S, 0] = v 1 • m := by
    have h := undo_bloch_rotation VMᴴ hVM _ _ _ hv
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h
  have hw₀ : p 0 * T = w 1 * n 0 := congrFun hw' 0
  have hw₁ : p 1 * S = w 1 * n 1 := congrFun hw' 1
  have hv₀ : q 0 * T = v 1 * m 0 := congrFun hv' 0
  have hv₁ : q 1 * S = v 1 * m 1 := congrFun hv' 1
  have hP : p 0 * C * T * m 1 = p 1 * S * D * m 0 := hIn.2
  have hQ : q 0 * C * T * n 1 = q 1 * S * D * n 0 := by
    have h := hOut.2
    change (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ 0 * C * T * n 1 =
      (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ 1 * S * D * n 0 at h
    rw [hAdj, Pi.neg_apply, Pi.neg_apply] at h
    linear_combination -h
  have hK : T * S ≠ 0 := mul_ne_zero (TwoAngleKak.sin_y_pos F).ne' (TwoAngleKak.sin_x_pos F).ne'
  have hFirst : C * p 0 * q 1 = D * p 1 * q 0 := by
    apply mul_left_cancel₀ hK
    linear_combination (v 1) * hP + p 0 * C * T * hv₁ - p 1 * S * D * hv₀
  have hSecond : C * p 1 * q 0 = D * p 0 * q 1 := by
    apply mul_left_cancel₀ hK
    linear_combination (w 1) * hQ + q 0 * C * T * hw₁ - q 1 * S * D * hw₀
  have hC : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hD := cartan_cos_pos y hy hStrict
  have hpN : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
  have hqN : normSq3 q = 1 := by
    have hu : UAᴴᴴ * UAᴴ = 1 ∧ UAᴴ * UAᴴᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact ⟨(TwoAngleKak.uA F).2, (TwoAngleKak.uA F).1⟩
    exact (blochRot_dot _ hu _ _).trans axisZ_norm
  obtain ⟨hLine, hCases⟩ := mixed_matter_axes_align p q hpN hqN hp₂ hq₂ C D hC hD hFirst hSecond
  refine ⟨hLine, hCases.imp_left ?_⟩
  intro hEq
  rcases lt_or_eq_of_le hyx with hLt | hEq'
  · have hCos : C < D := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
      (by linarith) (by linarith) (by linarith)
    exact (hCos.ne hEq).elim
  · exact hEq'.symm

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll
