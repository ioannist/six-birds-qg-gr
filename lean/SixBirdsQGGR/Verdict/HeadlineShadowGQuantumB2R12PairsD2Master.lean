import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Master

open HeadlineShadowGQuantumB2R12PairsD2 HeadlineShadowGQuantumB2R12PairsD2Close
open HeadlineShadowGQuantumB2R12PairsD2Finish HeadlineShadowGQuantumB2R12PairsD2Complete
open HeadlineShadowGQuantumB2R12PairsD2Final HeadlineShadowGQuantumB2R12PairsD2CloseAll
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Gate := CMatrix (Qubit × Qubit) (Qubit × Qubit)

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy
  TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VA TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.gate
  TwoAngleKak.sin_x_pos TwoAngleKak.sin_y_pos TwoAngleKak.adj TwoAngleKak.adj_gate
  TwoAngleKak.weightedTraceAxis TwoAngleKak.weighted_axis_nonzero TwoAngleKak.case1b_data
  TwoAngleKak.first_seed TwoAngleKak.exists_of_annihilation traceKernelLaw traceKernelLaw_transported
  axisY axisZ axisZ_norm dot_axisZ_eq swap_genByLocal_annihilation swapPathMatrix_omegaDiag
  case1b_probe_at_siteA case1b_unscaled_ann scalarRow outputRow from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private inputAxis outputAxis dot3_swap dot3_smul_left dot3_add_left from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private weightedTraceAxis_dot_input from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

open private cartanProbeRows dot3_smul_right dot3_add_right from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll

private theorem traceKernelLaw_eq_dot (F : TwoAngleKak) (b : ℝ) (v : Fin 3 → ℝ) :
    traceKernelLaw (TwoAngleKak.cx F) (TwoAngleKak.cy F)
      ((blochRot (TwoAngleKak.VA F)).mulVec (b • axisZ))
      ((blochRot (TwoAngleKak.VM F)).mulVec v) ↔
      dot3 (TwoAngleKak.weightedTraceAxis F b) v = 0 := by
  rw [← blochRot_dot (TwoAngleKak.VM F) (TwoAngleKak.vM F)]
  simp only [TwoAngleKak.weightedTraceAxis, traceKernelLaw, blochRot_conjTranspose,
    Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.vM F)).2, Matrix.one_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
  constructor <;> intro h <;> linear_combination h

private theorem case1b_middle_trace_laws
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate) (G H : TwoAngleKak)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    let v i := (blochRot (TwoAngleKak.UM G)).mulVec
      (cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m i)
    ∀ i : Fin 3, traceKernelLaw (TwoAngleKak.cx H) (TwoAngleKak.cy H)
      ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
      ((blochRot (TwoAngleKak.VM H)).mulVec (v i)) := by
  intro p m v
  have hProd : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b (1 * b) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    simpa only [one_mul] using hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hProd
  rw [swapPathMatrix_omegaDiag, one_mul] at hSwap
  have hG := case1b_probe_at_siteA 1 b hb _ (hProd _ (genByLocal_siteA hg))
  have hH := case1b_probe_at_siteA b 1 zero_lt_one _ (by
    simpa only [mul_one] using hSwap _ (genByLocal_siteA hh))
  obtain ⟨hp, hm⟩ := TwoAngleKak.case1b_data G 1 hG
  obtain ⟨hpH, _⟩ := TwoAngleKak.case1b_data H b hH
  have hFirst := TwoAngleKak.first_seed G (b • axisZ) (1 • axisZ) axisY hp hm
  simp only [one_smul] at hFirst
  have hDepth := case1b_unscaled_ann b 1 _ (by
    simpa only [mul_one] using hSwap _ (GenByLocal.mul_siteA hh (genByLocal_siteB hg)))
  have hDepth' : partialTraceRight
      (localLiftA (TwoAngleKak.gate H) *
        (localLiftB (TwoAngleKak.gate G) *
          (((1 + pauliVec (b • axisZ)) ⊗ₖ (1 + pauliVec axisZ)) ⊗ₖ pauliVec axisY) *
          (localLiftB (TwoAngleKak.gate G))ᴴ) * (localLiftA (TwoAngleKak.gate H))ᴴ) = 0 := by
    simpa only [one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hDepth
  rw [hFirst] at hDepth'
  obtain ⟨h₀, h₁, h₂⟩ := traceKernelLaw_transported H G (b • axisZ) (v 0) (v 1) (v 2) hpH hDepth'
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂

private theorem dot3_span_of_transverse_rows (F : TwoAngleKak) (a m v : Fin 3 → ℝ)
    (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) (hm : normSq3 m = 1)
    (hTrace : traceKernelLaw (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m)
    (h₀ : dot3 v (outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m 0) = 0)
    (h₁ : dot3 v (outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m 1) = 0) :
    dot3 v ![a 0 * Real.sin (2 * TwoAngleKak.cy F), a 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = 0 ∧
    dot3 v axisZ = 0 := by
  have hN : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    rcases ha with ha | ha <;> nlinarith [sq_pos_of_ne_zero ha]
  have hSpan := (caseC_r1r2_span_plane (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m
    (TwoAngleKak.cy_pos F) (TwoAngleKak.cy_le F) (TwoAngleKak.cx_le F) hN
    (by simpa only [normSq3, dot3, pow_two] using hm) hTrace).1
  let n : Fin 3 → ℝ :=
    ![-a 1 * Real.sin (2 * TwoAngleKak.cx F), a 0 * Real.sin (2 * TwoAngleKak.cy F), 0]
  change ∀ w, dot3 w n = 0 → ∃ r s : ℝ, w =
    r • outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m 0 +
    s • outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m 1 at hSpan
  have kills (w : Fin 3 → ℝ) (hw : dot3 w n = 0) : dot3 v w = 0 := by
    obtain ⟨r, s, he⟩ := hSpan w hw
    rw [he, dot3_add_right, dot3_smul_right, dot3_smul_right, h₀, h₁]
    ring
  exact ⟨kills _ (by simp [n, dot3]; ring), kills _ (by simp [n, dot3, axisZ])⟩

private theorem transverse_row_dot_axis (F : TwoAngleKak) (a m v : Fin 3 → ℝ)
    (hTrace : traceKernelLaw (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m)
    (hOrtho : dot3 v
      ![a 0 * Real.sin (2 * TwoAngleKak.cy F), a 1 * Real.sin (2 * TwoAngleKak.cx F), 0] = 0)
    (i : Fin 2) :
    dot3 v (outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m i) =
      dot3 ![0, 0, v 2] (outputRow (TwoAngleKak.cx F) (TwoAngleKak.cy F) a m i) := by
  have hs := TwoAngleKak.sin_x_pos F
  have ht := TwoAngleKak.sin_y_pos F
  have hs' := Real.sin_sq_add_cos_sq (2 * TwoAngleKak.cx F)
  have ht' := Real.sin_sq_add_cos_sq (2 * TwoAngleKak.cy F)
  rcases fin2_cases i with rfl | rfl
  · apply mul_left_cancel₀ ht.ne'
    simp only [outputRow, caseC_transverseRows, traceKernelLaw, dot3, fin2_vec_0, fin3_vec_0,
      fin3_vec_1, fin3_vec_2, zero_mul, mul_zero, zero_add, add_zero] at hTrace hOrtho ⊢
    linear_combination m 0 * hOrtho + v 1 * Real.cos (2 * TwoAngleKak.cy F) * hTrace +
      v 1 * a 1 * m 0 * Real.sin (2 * TwoAngleKak.cx F) * ht'
  · apply mul_left_cancel₀ hs.ne'
    simp only [outputRow, caseC_transverseRows, traceKernelLaw, dot3, fin2_vec_1, fin3_vec_0,
      fin3_vec_1, fin3_vec_2, zero_mul, mul_zero, zero_add, add_zero] at hTrace hOrtho ⊢
    linear_combination m 1 * hOrtho - v 0 * Real.cos (2 * TwoAngleKak.cx F) * hTrace +
      v 0 * a 0 * m 1 * Real.sin (2 * TwoAngleKak.cy F) * hs'

open private cartanZCoefficient cartanZCoefficient_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem case1b_maximal_axial_pure_frame_false
    (b : ℝ) (hb : 0 < b) (hb' : b < 1)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA)
    (hgU : (TwoAngleKak.gate G)ᴴ * TwoAngleKak.gate G = 1 ∧
      TwoAngleKak.gate G * (TwoAngleKak.gate G)ᴴ = 1)
    (hgC : ¬ IsCaseAB (TwoAngleKak.gate G))
    (h : Gate) (hh : h ∈ GB) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hx : TwoAngleKak.cx G = Real.pi / 4) (hy : TwoAngleKak.cy G < Real.pi / 4)
    (hp₀ : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 0 = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) : False := by
  have hProd : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b (1 * b) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    simpa only [one_mul] using hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hProd
  rw [swapPathMatrix_omegaDiag, one_mul] at hSwap
  have hSwap' : ∀ W, GenByLocal GB GA W →
      partialTraceRight (W * (omegaDiag b 1 (b * 1) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    simpa only [mul_one] using hSwap
  obtain ⟨θ, x, y, UA, UM, VA, VM, hy₀, hyx, hx₀, hU, he, _, _, hw, _, halign⟩ :=
    caseC_case1b_mixed_correlation_axis b 1 hb hb' zero_lt_one GB GA hBa h _
      hh hg hhU hgU hhC hgC hSwap'
  let H := TwoAngleKak.mk θ x y UA UM VA VM (hU _ (by simp)) (hU _ (by simp))
    (hU _ (by simp)) (hU _ (by simp)) hy₀ hyx hx₀
  change h = TwoAngleKak.gate H at he
  subst h
  let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let R := blochRot (TwoAngleKak.UM G)
  let v (i : Fin 3) := R.mulVec (cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m i)
  let f := TwoAngleKak.weightedTraceAxis H b
  let n : Fin 3 → ℝ := ![1, 0, 0]
  let z := (blochRot VA).mulVec (b • axisZ)
  let fG := R.transpose.mulVec f
  let nG := R.mulVec n
  have hYR : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans hYR
  have hpN : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
  obtain ⟨hp₂, hm⟩ := TwoAngleKak.case1b_data G 1
    (case1b_probe_at_siteA 1 b hb _ (hProd _ (genByLocal_siteA hg)))
  simp only [one_smul] at hp₂ hm
  change p 0 = 0 at hp₀
  change p 2 = 0 at hp₂
  have hp₁ : p 1 ^ 2 = 1 := by simpa [normSq3, dot3, hp₀, hp₂, pow_two] using hpN
  have hp₁ne : p 1 ≠ 0 := by intro h; simp [h] at hp₁
  have hDepth := case1b_middle_trace_laws b hb GA GB G H hg hh hAnn
  have hfDot (i : Fin 3) : dot3 f (v i) = 0 := (traceKernelLaw_eq_dot H b _).mp (hDepth i)
  have hBack : R.mulVec fG = f := by
    dsimp only [fG]
    rw [Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM G)).2, Matrix.one_mulVec]
  have hDot (i : Fin 3) : dot3 fG (cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m i) = 0 := by
    rw [← blochRot_dot _ (TwoAngleKak.uM G), show (blochRot (TwoAngleKak.UM G)).mulVec fG = f from hBack]
    exact hfDot i
  obtain ⟨hE, hZ⟩ := dot3_span_of_transverse_rows G p m fG (Or.inr hp₁ne) hmN hm
    (hDot 1) (hDot 2)
  have hfG₂ : fG 2 = 0 := by simpa [axisZ, dot3, fin3_vec_2] using hZ
  have hfG₁ : fG 1 = 0 := by
    simp only [dot3, hp₀, zero_mul, mul_zero, zero_add, add_zero, fin3_vec_0, fin3_vec_1, fin3_vec_2] at hE
    exact (mul_eq_zero.mp hE).resolve_right (mul_ne_zero hp₁ne (TwoAngleKak.sin_x_pos G).ne')
  have hfGline : fG = fG 0 • n := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [n, hfG₁, hfG₂, fin3_vec_2]
  have hfline : f = fG 0 • nG := by
    calc
      f = R.mulVec fG := hBack.symm
      _ = R.mulVec (fG 0 • n) := congrArg R.mulVec hfGline
      _ = fG 0 • nG := Matrix.mulVec_smul _ _ _
  have hfG₀ : fG 0 ≠ 0 := by
    intro h
    have hf := TwoAngleKak.weighted_axis_nonzero H b
    apply hf
    simp [← show f = TwoAngleKak.weightedTraceAxis H b from rfl, hfline, h, normSq3, dot3]
  obtain ⟨hz₂, hShadow⟩ := TwoAngleKak.case1b_data H b
    (case1b_probe_at_siteA b 1 zero_lt_one _ (hSwap' _ (genByLocal_siteA hh)))
  have hNY : dot3 nG axisY = 0 := by
    have ht := (traceKernelLaw_eq_dot H b axisY).mp hShadow
    change dot3 f axisY = 0 at ht
    rw [hfline, dot3_smul_left] at ht
    exact (mul_eq_zero.mp ht).resolve_left hfG₀
  have hOut : dot3 f (outputAxis H) ≠ 0 := by
    change inputAxis H = outputAxis H ∨ inputAxis H = -outputAxis H at halign
    have ht := weightedTraceAxis_dot_input H b
    change dot3 f (inputAxis H) = cartanZCoefficient H at ht
    rcases halign with h | h
    · rw [h] at ht
      exact ht.trans_ne (cartanZCoefficient_pos H).ne'
    · rw [h, ← neg_one_smul ℝ (outputAxis H), dot3_smul_right] at ht
      intro he
      rw [he, mul_zero] at ht
      exact (cartanZCoefficient_pos H).ne' ht.symm
  let u := (blochRot UMᴴ).mulVec nG
  have huBack : (blochRot UM).mulVec u = nG := by
    dsimp only [u]
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM H)).2,
      Matrix.one_mulVec]
  have hUZ : u 2 ≠ 0 := by
    intro h
    apply hOut
    rw [hfline, dot3_smul_left]
    have ht : dot3 nG (outputAxis H) = 0 := by
      rw [← huBack, show outputAxis H = (blochRot UM).mulVec axisZ from rfl,
        blochRot_dot _ (TwoAngleKak.uM H)]
      simp [dot3, axisZ, h, fin3_vec_2]
    rw [ht, mul_zero]
  have hUW : dot3 u ![z 0 * Real.sin (2 * y), z 1 * Real.sin (2 * x), 0] = 0 := by
    let w : Fin 3 → ℝ := ![(blochRot VA).mulVec axisZ 0 * Real.sin (2 * y),
      (blochRot VA).mulVec axisZ 1 * Real.sin (2 * x), 0]
    have hz : ![z 0 * Real.sin (2 * y), z 1 * Real.sin (2 * x), 0] = b • w := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [w, z, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, fin3_vec_2]
    rw [hz, dot3_smul_right, ← blochRot_dot _ (TwoAngleKak.uM H), huBack]
    change (blochRot UM).mulVec w = ((blochRot UM).mulVec w) 1 • axisY at hw
    rw [hw, dot3_smul_right, hNY, mul_zero, mul_zero]
  have hPi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  have hT := TwoAngleKak.sin_y_pos G
  have hD : 0 < D := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [TwoAngleKak.cy_pos G, Real.pi_pos], by linarith⟩
  have hTrig : T ^ 2 + D ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hmEq : m 2 * T = p 1 * m 0 * D := by
    apply sub_eq_zero.mp
    simpa only [traceKernelLaw, hx, hPi, Real.sin_pi_div_two, Real.cos_pi_div_two,
      hp₀, mul_zero, zero_mul, mul_one, zero_add, add_zero] using hm
  have hv₀ : v 0 = 0 := by
    change R.mulVec (scalarRow (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m) = 0
    suffices scalarRow (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m = 0 by
      rw [this, Matrix.mulVec_zero]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [scalarRow, hx, hPi, Real.sin_pi_div_two, Real.cos_pi_div_two, hp₀,
        fin3_vec_0, fin3_vec_1, fin3_vec_2, Pi.zero_apply, zero_mul, mul_zero, mul_one,
        add_zero, zero_sub, neg_zero]
    change m 0 * D - p 1 * m 2 * T = 0
    linear_combination -p 1 * hmEq - (m 0 * D) * hp₁
  let w := (blochRot VM).mulVec (v 2)
  have hwLaw : traceKernelLaw x y z w := hDepth 2
  have hSandwich := caseC_case1b_pure_end_sandwich_trace b hb GA GB hAa G H hg hh hAnn
  have hRows (i : Fin 2) :
      dot3 ![0, 0, u 2] (outputRow x y z w i) = 0 := by
    rw [← transverse_row_dot_axis H z w u hwLaw hUW i]
    let row := outputRow x y z w i
    change dot3 u row = 0
    rw [← blochRot_dot _ (TwoAngleKak.uM H), huBack]
    have hOutdot (r : Fin 3 → ℝ) : dot3 nG r = (R.transpose.mulVec r) 0 := by
      calc
        dot3 nG r = dot3 nG (R.mulVec (R.transpose.mulVec r)) := by
          rw [Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM G)).2, Matrix.one_mulVec]
        _ = dot3 n (R.transpose.mulVec r) := blochRot_dot _ (TwoAngleKak.uM G) _ _
        _ = (R.transpose.mulVec r) 0 := by simp [dot3, n, fin3_vec_2]
    rw [hOutdot, ← blochRot_conjTranspose]
    have final_test (j : Fin 3) :
        ((blochRot (TwoAngleKak.UM G)ᴴ).mulVec
          ((blochRot UM).mulVec (cartanProbeRows x y z w j))) 0 = 0 := by
      let r (i j : Fin 3) := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec
        ((blochRot UM).mulVec (cartanProbeRows x y z ((blochRot VM).mulVec (v i)) j))
      have ht : Real.sin (2 * TwoAngleKak.cx G) * T * r 0 j 2 -
          Real.cos (2 * TwoAngleKak.cx G) * T * r 1 j 1 +
          Real.sin (2 * TwoAngleKak.cx G) * D * r 2 j 0 = 0 := hSandwich j
      have h0 : r 0 j = 0 := by
        simp only [r, hv₀, Matrix.mulVec_zero]
        have hRows0 : cartanProbeRows x y z 0 j = 0 := by
          rcases fin3_cases j with rfl | rfl | rfl <;> ext k <;>
            rcases fin3_cases k with rfl | rfl | rfl <;>
            simp [cartanProbeRows, scalarRow, outputRow, caseC_transverseRows, fin3_vec_2]
        rw [hRows0, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [hx, hPi, Real.sin_pi_div_two, Real.cos_pi_div_two, h0] at ht
      have hZero : D * r 2 j 0 = 0 := by simpa only [one_mul, zero_mul, Pi.zero_apply, sub_zero, zero_add, mul_zero] using ht
      exact (mul_eq_zero.mp hZero).resolve_left hD.ne'
    rcases fin2_cases i with rfl | rfl
    · exact final_test 1
    · exact final_test 2
  have hzN : normSq3 z = b ^ 2 := by
    rw [show z = (blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ) from rfl,
      show normSq3 ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ)) = normSq3 (b • axisZ)
        from blochRot_dot _ (TwoAngleKak.vA H) _ _]
    simp [normSq3, dot3, axisZ, Pi.smul_apply, smul_eq_mul, fin3_vec_2, pow_two]
  have hzNe : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hn
    change z 2 = 0 at hz₂
    simp [normSq3, dot3, hn.1, hn.2, hz₂] at hzN
    exact hb.ne' (eq_zero_of_pow_eq_zero hzN.symm)
  have hw0 := caseC_case1b_transverse_tests_separate (z 0) (z 1)
    (Real.sin (2 * x)) (Real.sin (2 * y)) (Real.cos (2 * x)) (Real.cos (2 * y))
    0 (u 2) (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
    (TwoAngleKak.sin_x_pos H) (TwoAngleKak.sin_y_pos H) hzNe (Or.inr hUZ)
    w hwLaw (fun i => by simpa only [zero_mul] using hRows i)
  have hv₂ : cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m 2 = 0 := by
    have h₁ : v 2 = 0 := by
      have he := congrArg ((blochRot VM).transpose.mulVec) hw0
      change (blochRot VM).transpose.mulVec ((blochRot VM).mulVec (v 2)) = _ at he
      have hInv : (blochRot VM).transpose * blochRot VM = 1 :=
        (blochRot_orthogonal _ (TwoAngleKak.vM H)).1
      rwa [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    have hEq := congrArg (R.transpose.mulVec) h₁
    change R.transpose.mulVec (R.mulVec _) = _ at hEq
    have hInv : R.transpose * R = 1 := (blochRot_orthogonal _ (TwoAngleKak.uM G)).1
    rwa [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec, Matrix.mulVec_zero] at hEq
  have hm₁ : m 1 = 0 := by
    have he := congrFun hv₂ 1
    change p 1 * m 1 = 0 at he
    exact (mul_eq_zero.mp he).resolve_left hp₁ne
  have hm₀ : m 0 = 0 := by
    have he := congrFun hv₂ 2
    change m 0 * T + p 1 * m 2 * D = 0 at he
    apply (mul_eq_zero.mp (show m 0 * 1 = 0 by
      linear_combination T * he - p 1 * D * hmEq - m 0 * hTrig - m 0 * D ^ 2 * hp₁)).resolve_right one_ne_zero
  have hm₂ : m 2 = 0 := by
    rw [hm₀, mul_zero, zero_mul] at hmEq
    exact (mul_eq_zero.mp hmEq).resolve_right hT.ne'
  simp [normSq3, dot3, hm₀, hm₁, hm₂] at hmN

/-- At a maximal first and nonmaximal second angle, the pure arm's
input-frame bias cannot lie on the second Cartan axis. The opposite
gate is an arbitrary Case C gate on the mixed arm. -/
theorem caseC_case1b_pure_maximal_first_not_second_axis
    (b : ℝ) (hb : 0 < b ∧ b < 1)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (θ y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (hy : 0 < y ∧ y < Real.pi / 4)
    (hFrame : g = Complex.exp (Complex.I * (θ : ℂ)) •
      ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) y 0 * (VA ⊗ₖ VM)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    (blochRot VA).mulVec ![0, 0, 1] 0 ≠ 0 := by
  let G := TwoAngleKak.mk θ (Real.pi / 4) y UA UM VA VM hUA hUM hVA hVM hy.1 hy.2.le le_rfl
  change g = TwoAngleKak.gate G at hFrame
  subst g
  exact fun he => case1b_maximal_axial_pure_frame_false b hb.1 hb.2 GA GB hAa hBa
    G hg hgU hgC h hh hhU hhC rfl hy.2 he hAnn

open private TwoAngleKak.diagonal_bias_data TwoAngleKak.output_axis_orth_shadow from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private inputAxis_norm outputAxis_norm adj_inputAxis adj_outputAxis
  weightedTraceAxis_shadow_orth cartanTransverseAxis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private cartan_axes from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private planar_dot_identity from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final
open private weighted_square cartanTransverseAxis_norm
  exceptional_angle_bias_bound from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll
open private case2b_head_axis_test from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final
open private preservesZY_or_iswap_of_cartan_seed from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll

open private TwoAngleKak.identity_axis_test cartanGate from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem case2b_strict_transverse_sine_bound (F : TwoAngleKak)
    (hAngles : TwoAngleKak.cy F < TwoAngleKak.cx F)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hp : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 0 ≠ 0) :
    Real.sin (2 * TwoAngleKak.cy F) ^ 2 * normSq3 (cartanTransverseAxis F) <
      Real.cos (2 * TwoAngleKak.cy F) ^ 2 * cartanZCoefficient F ^ 2 := by
  let z := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  let x := 2 * TwoAngleKak.cx F
  let y := 2 * TwoAngleKak.cy F
  let C := Real.cos x
  let D := Real.cos y
  let S := Real.sin x
  let T := Real.sin y
  have hy : 0 ≤ y := by dsimp [y]; linarith [TwoAngleKak.cy_pos F]
  have hyx : y < x := by dsimp [x, y]; linarith
  have hx : x ≤ Real.pi / 2 := by dsimp [x]; linarith [TwoAngleKak.cx_le F]
  have hC : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx⟩
  have hCD : C < D := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hy hx hyx
  have hT : 0 < T := TwoAngleKak.sin_y_pos F
  have hSin : T ≤ S := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) hx hyx.le
  have hProd : C * T < S * D := by
    calc
      C * T < D * T := mul_lt_mul_of_pos_right hCD hT
      _ ≤ D * S := mul_le_mul_of_nonneg_left hSin (hC.trans hCD.le)
      _ = S * D := mul_comm _ _
  have hSq := pow_lt_pow_left₀ hProd (mul_nonneg hC hT.le) (by decide : 2 ≠ 0)
  have hzN : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have hn : normSq3 z = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
    change z 2 = 0 at hz
    simpa only [normSq3, dot3, hz, pow_two, mul_zero, add_zero] using hn
  rw [cartanTransverseAxis_norm]
  change T ^ 2 * (z 0 ^ 2 * (C * T) ^ 2 + z 1 ^ 2 * (S * D) ^ 2) <
    D ^ 2 * (S * T) ^ 2
  have ht := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hSq (sq_pos_of_ne_zero hp)) (sq_pos_of_pos hT)
  nlinarith only [ht, congrArg (fun r : ℝ => T ^ 2 * (S * D) ^ 2 * r) hzN]

private theorem case2b_strict_exceptional_angle_bound
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (F : TwoAngleKak) (u : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (huY : dot3 axisY u = 0) (hvY : dot3 axisY (inputAxis F) = 0)
    (hfY : dot3 axisY (TwoAngleKak.weightedTraceAxis F b) = 0)
    (hfu : dot3 (TwoAngleKak.weightedTraceAxis F b) u = 0)
    (hz : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0)
    (hRatio : dot3 (inputAxis F) u ^ 2 = a * b / (a * b - c))
    (hAngles : TwoAngleKak.cy F < TwoAngleKak.cx F)
    (hp : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 0 ≠ 0) :
    a * Real.sin (2 * TwoAngleKak.cy F) ^ 2 <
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
  have hBound : T ^ 2 * N < D ^ 2 * K ^ 2 := case2b_strict_transverse_sine_bound F hAngles hz hp
  apply lt_of_mul_lt_mul_right _ (sq_nonneg K)
  calc
    _ = (-c * b) * (T ^ 2 * N) := by linear_combination -(T ^ 2) * hProduct
    _ < (-c * b) * (D ^ 2 * K ^ 2) :=
      mul_lt_mul_of_pos_left hBound (mul_pos (neg_pos.mpr hc) hb)
    _ = _ := by ring

private theorem case2b_weak_bound_exceptional_has_seed
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hBound : (-c) * Real.cos (2 * TwoAngleKak.cy G) * Real.cos (2 * TwoAngleKak.cy H) ≤
      Real.sin (2 * TwoAngleKak.cy G) * Real.sin (2 * TwoAngleKak.cy H))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (hRatio : dot3 (inputAxis H) (outputAxis G) ^ 2 = a * b / (a * b - c)) :
    HasEqualAngleCartanFrame (TwoAngleKak.gate H) ∨ HasMaxFirstAngleCartanFrame (TwoAngleKak.gate H) ∨
      HasAxialInputCartanFrame (TwoAngleKak.gate H) := by
  let F := TwoAngleKak.adj G
  have hg' : TwoAngleKak.gate F ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
  have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by rw [TwoAngleKak.adj_gate]; exact hBa _ hh
  have hab : c ≠ a * b := (hc.trans (mul_pos ha hb)).ne
  have hba : c ≠ b * a := (hc.trans (mul_pos hb ha)).ne
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hProbeG := hAnn _ (genByLocal_siteA hg')
  have hProbeH := hSwap _ (genByLocal_siteA hh)
  obtain ⟨hzG, _, _⟩ := TwoAngleKak.diagonal_bias_data F a b c hab hProbeG
  obtain ⟨hzH, hmH, _⟩ := TwoAngleKak.diagonal_bias_data H b a c hba hProbeH
  have hu : dot3 axisY (outputAxis G) = 0 := TwoAngleKak.output_axis_orth_shadow G a b c hab hProbeG
  have hv : dot3 axisY (inputAxis H) = 0 := (dot_axisZ_eq H axisY).trans hmH
  have hBack : dot3 (inputAxis F) (outputAxis (TwoAngleKak.adj H)) ^ 2 =
      b * a / (b * a - c) := by
    rw [show inputAxis F = outputAxis G from adj_inputAxis G, adj_outputAxis, dot3_swap (outputAxis G),
      mul_comm b a]
    exact hRatio
  have hReverse := exceptional_angle_bias_bound b a c hb ha hc F
    (outputAxis (TwoAngleKak.adj H)) (outputAxis_norm _) (by rw [adj_outputAxis]; exact hv)
    (by rw [show inputAxis F = outputAxis G from adj_inputAxis G]; exact hu)
    (weightedTraceAxis_shadow_orth _ a b c hab a hProbeG)
    (case2b_head_axis_test b a c hba GB GA _ _ hh' hg' hSwap) hzG hBack
  let s := Real.sin (2 * TwoAngleKak.cy G)
  let t := Real.sin (2 * TwoAngleKak.cy H)
  let x := Real.cos (2 * TwoAngleKak.cy G)
  let y := Real.cos (2 * TwoAngleKak.cy H)
  change b * s ^ 2 ≤ (-c) * a * x ^ 2 at hReverse
  by_cases hEqual : TwoAngleKak.cx H = TwoAngleKak.cy H
  · exact Or.inl ⟨TwoAngleKak.θ H, TwoAngleKak.cy H, TwoAngleKak.UA H, TwoAngleKak.UM H,
      TwoAngleKak.VA H, TwoAngleKak.VM H, TwoAngleKak.uA H, TwoAngleKak.uM H,
      TwoAngleKak.vA H, TwoAngleKak.vM H, TwoAngleKak.cy_pos H,
      (TwoAngleKak.cy_le H).trans (TwoAngleKak.cx_le H),
      by simp only [TwoAngleKak.gate, cartanGate, hEqual]⟩
  by_cases hAxial : (blochRot (TwoAngleKak.VA H)).mulVec axisZ 0 = 0
  · by_cases hMax : TwoAngleKak.cx H = Real.pi / 4
    · exact Or.inr (Or.inl ⟨TwoAngleKak.θ H, TwoAngleKak.cy H, TwoAngleKak.UA H, TwoAngleKak.UM H,
        TwoAngleKak.VA H, TwoAngleKak.VM H, TwoAngleKak.uA H, TwoAngleKak.uM H,
        TwoAngleKak.vA H, TwoAngleKak.vM H, TwoAngleKak.cy_pos H,
        (TwoAngleKak.cy_le H).trans (TwoAngleKak.cx_le H),
        by simp only [TwoAngleKak.gate, cartanGate, hMax]⟩)
    · exact Or.inr (Or.inr ⟨TwoAngleKak.θ H, TwoAngleKak.cx H, TwoAngleKak.cy H,
        TwoAngleKak.UA H, TwoAngleKak.UM H, TwoAngleKak.VA H, TwoAngleKak.VM H,
        TwoAngleKak.uA H, TwoAngleKak.uM H, TwoAngleKak.vA H, TwoAngleKak.vM H,
        TwoAngleKak.cy_pos H, TwoAngleKak.cy_le H,
        lt_of_le_of_ne (TwoAngleKak.cx_le H) hMax, rfl, Or.inl hAxial⟩)
  have hForward := case2b_strict_exceptional_angle_bound a b c ha hb hc H (outputAxis G)
    (outputAxis_norm G) hu hv (weightedTraceAxis_shadow_orth H b a c hba b hProbeH)
    (case2b_head_axis_test a b c hab GA GB G H hg hh hAnn) hzH hRatio
    (lt_of_le_of_ne (TwoAngleKak.cy_le H) (fun h => hEqual h.symm)) hAxial
  change a * t ^ 2 < (-c) * b * y ^ 2 at hForward
  have hxa : 0 < (-c) * a * x ^ 2 :=
    (mul_pos hb (sq_pos_of_pos (TwoAngleKak.sin_y_pos G))).trans_le hReverse
  have hProduct : (b * s ^ 2) * (a * t ^ 2) < ((-c) * a * x ^ 2) * ((-c) * b * y ^ 2) := calc
    _ ≤ ((-c) * a * x ^ 2) * (a * t ^ 2) :=
      mul_le_mul_of_nonneg_right hReverse (mul_nonneg ha.le (sq_nonneg t))
    _ < _ := mul_lt_mul_of_pos_left hForward hxa
  have hSq : (s * t) ^ 2 < ((-c) * x * y) ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (mul_nonneg ha.le hb.le)
    nlinarith only [hProduct]
  have cos_nonneg (K : TwoAngleKak) : 0 ≤ Real.cos (2 * TwoAngleKak.cy K) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [TwoAngleKak.cy_pos K, Real.pi_pos],
      by linarith [TwoAngleKak.cy_le K, TwoAngleKak.cx_le K]⟩
  change (-c) * x * y ≤ s * t at hBound
  exact False.elim ((not_lt_of_ge
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc.le) (cos_nonneg G)) (cos_nonneg H))
      hBound 2)) hSq)

private theorem two_angle_caseC (F : TwoAngleKak) : ¬ IsCaseAB (TwoAngleKak.gate F) := by
  intro hab
  have he := TwoAngleKak.identity_axis_test F (inputAxis F) (hab (inputAxis F))
  exact zero_ne_one (he.symm.trans (inputAxis_norm F))

set_option maxHeartbeats 900000 in
/-- The two-bias second-angle criterion includes equality. Under an
exceptional overlap at equality, the forward and reverse bounds force
an equal-angle, maximal-first-angle, or axial frame on each arm. -/
theorem caseC_case2b_two_bias_ppt_of_weak_second_angle_bound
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
        (-c) * Real.cos (2 * y) * Real.cos (2 * z) ≤ Real.sin (2 * y) * Real.sin (2 * z))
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
  by_cases hI : (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h)
  · exact caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa (fun _ _ => hI) hAnn W hW ρ hρ
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨g, h, y, z, hg, hh, _, _, hF, hG, hBound⟩ := hSeeds hcNeg hasA hasB
  obtain ⟨θ, x, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hgEq⟩ := hF
  obtain ⟨φ, w, UB, UN, VB, VN, hUB, hUN, hVB, hVN, hz, hzw, hw, hhEq⟩ := hG
  let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx hx
  let H := TwoAngleKak.mk φ w z UB UN VB VN hUB hUN hVB hVN hz hzw hw
  change g = TwoAngleKak.gate G at hgEq
  change h = TwoAngleKak.gate H at hhEq
  subst g h
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  by_cases he : ∃ E F : TwoAngleKak, (E = G ∨ E = TwoAngleKak.adj G) ∧
      (F = H ∨ F = TwoAngleKak.adj H) ∧ dot3 (inputAxis F) (outputAxis E) ^ 2 = a * b / (a * b - c)
  · obtain ⟨E, F, hE, hF, he⟩ := he
    have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
    have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by rw [TwoAngleKak.adj_gate]; exact hBa _ hh
    have hE' : TwoAngleKak.gate E ∈ GA := hE.elim (· ▸ hg) (· ▸ hg')
    have hF' : TwoAngleKak.gate F ∈ GB := hF.elim (· ▸ hh) (· ▸ hh')
    have hBound' : (-c) * Real.cos (2 * TwoAngleKak.cy E) * Real.cos (2 * TwoAngleKak.cy F) ≤
        Real.sin (2 * TwoAngleKak.cy E) * Real.sin (2 * TwoAngleKak.cy F) := by
      rcases hE with rfl | rfl <;> rcases hF with rfl | rfl <;> exact hBound
    have hSeedB := case2b_weak_bound_exceptional_has_seed a b c ha hb hcNeg
      GA GB hAa hBa E F hE' hF' hBound' hAnn he
    have hEa : TwoAngleKak.gate (TwoAngleKak.adj E) ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hE'
    have hFa : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GB := by rw [TwoAngleKak.adj_gate]; exact hBa _ hF'
    have hReverse : dot3 (inputAxis (TwoAngleKak.adj E)) (outputAxis (TwoAngleKak.adj F)) ^ 2 =
        b * a / (b * a - c) := by
      rw [adj_inputAxis, adj_outputAxis, dot3_swap (outputAxis E), mul_comm b a]
      exact he
    have hRevBound : (-c) * Real.cos (2 * TwoAngleKak.cy (TwoAngleKak.adj F)) *
        Real.cos (2 * TwoAngleKak.cy (TwoAngleKak.adj E)) ≤
        Real.sin (2 * TwoAngleKak.cy (TwoAngleKak.adj F)) *
          Real.sin (2 * TwoAngleKak.cy (TwoAngleKak.adj E)) := by
      change (-c) * Real.cos (2 * TwoAngleKak.cy F) * Real.cos (2 * TwoAngleKak.cy E) ≤
        Real.sin (2 * TwoAngleKak.cy F) * Real.sin (2 * TwoAngleKak.cy E)
      rwa [mul_right_comm (-c), mul_comm (Real.sin (2 * TwoAngleKak.cy F))]
    have hSeedA := case2b_weak_bound_exceptional_has_seed b a c hb ha hcNeg
      GB GA hBa hAa _ _ hFa hEa hRevBound hSwap hReverse
    have hA := preservesZY_or_iswap_of_cartan_seed a b ha hb hc GA GB hAa hBa
      _ _ hEa hF' (hBu _ hF') (two_angle_caseC F) hSeedA hAnn
    have hB := preservesZY_or_iswap_of_cartan_seed b a hb ha hc' GB GA hBa hAa
      _ _ hF' hEa (hAu _ hEa) (two_angle_caseC _) hSeedB hSwap
    exact ⟨⟨_, hEa, two_angle_caseC _, hA.resolve_right (fun hi => hI (Or.inl ⟨_, hEa, hi⟩))⟩,
      ⟨_, hF', two_angle_caseC _, hB.resolve_right (fun hi => hI (Or.inr ⟨_, hF', hi⟩))⟩⟩
  · have hAxes (E F : TwoAngleKak) (hE : E = G ∨ E = TwoAngleKak.adj G)
        (hF : F = H ∨ F = TwoAngleKak.adj H) :
        dot3 (inputAxis F) (outputAxis E) ^ 2 ≠ a * b / (a * b - c) :=
      fun h => he ⟨E, F, hE, hF, h⟩
    have hA₁ : dot3 (inputAxis H) (outputAxis G) ^ 2 ≠ a * b / (a * b - c) :=
      hAxes G H (Or.inl rfl) (Or.inl rfl)
    have hA₂ : dot3 (inputAxis H) (inputAxis G) ^ 2 ≠ a * b / (a * b - c) := by
      simpa only [adj_outputAxis] using hAxes _ H (Or.inr rfl) (Or.inl rfl)
    have hB₁ : dot3 (inputAxis G) (outputAxis H) ^ 2 ≠ b * a / (b * a - c) := by
      have ht := hAxes (TwoAngleKak.adj G) (TwoAngleKak.adj H) (Or.inr rfl) (Or.inr rfl)
      rw [adj_inputAxis, adj_outputAxis, dot3_swap (outputAxis H)] at ht
      simpa only [mul_comm b a] using ht
    have hB₂ : dot3 (inputAxis G) (inputAxis H) ^ 2 ≠ b * a / (b * a - c) := by
      simpa only [dot3_swap (inputAxis G), mul_comm b a] using hA₂
    have hA := caseC_case2b_preservesZY_of_nonexceptional_axes a b c ha.ne' hc GA GB hAa
      _ _ hg hh _ _ _ _ (cartan_axes G) (cartan_axes H) hA₁ hA₂ hAnn
    have hB := caseC_case2b_preservesZY_of_nonexceptional_axes b a c hb.ne' hc' GB GA hBa
      _ _ hh hg _ _ _ _ (cartan_axes H) (cartan_axes G) hB₁ hB₂ hSwap
    exact ⟨⟨_, hg, two_angle_caseC G, hA⟩, ⟨_, hh, two_angle_caseC H, hB⟩⟩

open private adj_matter_axis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem pure_cartan_data
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate)
    (G : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    p 2 = 0 ∧ traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m := by
  have hp := case1b_probe_at_siteA 1 b hb (TwoAngleKak.gate G)
    (by simpa only [one_mul] using hAnn _ (genByLocal_siteA hg))
  simpa only [one_smul] using TwoAngleKak.case1b_data G 1 hp

private theorem pure_output_cartan_planar
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let q := (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ
    Real.cos (2 * TwoAngleKak.cx G) * q 0 * p 1 =
      Real.cos (2 * TwoAngleKak.cy G) * q 1 * p 0 →
    dot3 axisY (outputAxis G) = 0 := by
  intro p q hAxes
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let n := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let C := Real.cos (2 * TwoAngleKak.cx G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  let R := blochRot (TwoAngleKak.UM G)
  let f := TwoAngleKak.weightedTraceAxis H b
  let F := R.transpose.mulVec f
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
  obtain ⟨hp₂, hm⟩ := pure_cartan_data b hb GA GB G hg hAnn
  obtain ⟨_, hn⟩ := pure_cartan_data b hb GA GB (TwoAngleKak.adj G) hg' hAnn
  have hpN : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have ht : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
    change p 2 = 0 at hp₂
    simpa only [normSq3, dot3, hp₂, mul_zero, add_zero, pow_two] using ht
  have hp : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra! hp
    rw [hp.1, hp.2] at hpN
    norm_num at hpN
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans
    (by simp [dot3, axisY, fin3_vec_2])
  have hDepth := case1b_middle_trace_laws b hb GA GB G H hg hh hAnn
  have hR : R.mulVec F = f := by
    dsimp only [F]
    rw [Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM G)).2, Matrix.one_mulVec]
  have hRow (i : Fin 3) :
      dot3 F (cartanProbeRows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p m i) = 0 := by
    rw [← blochRot_dot _ (TwoAngleKak.uM G), show (blochRot (TwoAngleKak.UM G)).mulVec F = f from hR]
    exact (traceKernelLaw_eq_dot H b _).mp (hDepth i)
  obtain ⟨hFw, hFz⟩ := dot3_span_of_transverse_rows G p m F hp hmN hm (hRow 1) (hRow 2)
  have hf₂ : F 2 = 0 := by simpa [dot3, axisZ, fin3_vec_2] using hFz
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hH := case1b_probe_at_siteA b 1 zero_lt_one (TwoAngleKak.gate H)
    (by simpa only [mul_one] using hSwap _ (genByLocal_siteA hh))
  have hFY : dot3 F n = 0 := by
    rw [← blochRot_dot _ (TwoAngleKak.uM G), show (blochRot (TwoAngleKak.UM G)).mulVec F = f from hR]
    have hBack : (blochRot (TwoAngleKak.UM G)).mulVec n = axisY := by
      dsimp only [n]
      rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM G)).2,
        Matrix.one_mulVec]
    rw [hBack]
    exact (traceKernelLaw_eq_dot H b axisY).mp (TwoAngleKak.case1b_data H b hH).2
  have hNonzero : F 0 * F 0 + F 1 * F 1 ≠ 0 := by
    intro h
    have he : normSq3 F = 0 := by simpa [normSq3, dot3, hf₂] using h
    have ht : normSq3 f = normSq3 F := by rw [← hR]; exact blochRot_dot _ (TwoAngleKak.uM G) _ _
    exact TwoAngleKak.weighted_axis_nonzero H b (ht.trans he)
  have hPlane : p 0 * T * n 1 = p 1 * S * n 0 := by
    change dot3 F ![p 0 * T, p 1 * S, 0] = 0 at hFw
    simp only [dot3, hf₂, zero_mul, mul_zero, add_zero, fin3_vec_0, fin3_vec_1, fin3_vec_2] at hFw hFY
    apply mul_left_cancel₀ hNonzero
    linear_combination (F 0 * n 1 - F 1 * n 0) * hFw +
      (F 1 * p 0 * T - F 0 * p 1 * S) * hFY
  change n 2 * S * T + q 0 * n 1 * C * T - q 1 * n 0 * S * D = 0 at hn
  change C * q 0 * p 1 = D * q 1 * p 0 at hAxes
  have hEq : q 0 * n 1 * C * T = q 1 * n 0 * S * D := by
    by_cases hp₀ : p 0 = 0
    · have hp₁ := hp.resolve_left (fun h => h hp₀)
      have hn₀ : n 0 = 0 := by
        rw [hp₀, zero_mul, zero_mul] at hPlane
        exact (mul_eq_zero.mp hPlane.symm).resolve_left
          (mul_ne_zero hp₁ (TwoAngleKak.sin_x_pos G).ne')
      have hq : C * q 0 = 0 := by
        rw [hp₀, mul_zero] at hAxes
        exact (mul_eq_zero.mp hAxes).resolve_right hp₁
      rw [hn₀, mul_zero, zero_mul, zero_mul]
      linear_combination n 1 * T * hq
    · apply mul_left_cancel₀ hp₀
      linear_combination (C * q 0) * hPlane + (n 0 * S) * hAxes
  have hn₂ : n 2 = 0 := by
    rw [hEq, add_sub_cancel_right] at hn
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (TwoAngleKak.sin_y_pos G).ne')).resolve_right
      (TwoAngleKak.sin_x_pos G).ne'
  rw [← adj_inputAxis]
  exact (dot_axisZ_eq (TwoAngleKak.adj G) axisY).trans hn₂

private theorem case1b_pure_preservesZY_of_axial_max_first
    (b : ℝ) (hb : 0 < b ∧ b < 1) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA)
    (hgU : (TwoAngleKak.gate G)ᴴ * TwoAngleKak.gate G = 1 ∧
      TwoAngleKak.gate G * (TwoAngleKak.gate G)ᴴ = 1)
    (h : Gate) (hh : h ∈ GB) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hx : TwoAngleKak.cx G = Real.pi / 4) (hy : TwoAngleKak.cy G < Real.pi / 4)
    (hPin : let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
      p 0 = 0 ∨ p 1 = 0)
    (hPout : let q := (blochRot (TwoAngleKak.UA G)ᴴ).mulVec axisZ
      q 0 = 0 ∨ q 1 = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY (TwoAngleKak.gate G) := by
  let F := TwoAngleKak.adj G
  let p := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let q := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  have hg' : TwoAngleKak.gate F ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
  have hgU' : (TwoAngleKak.gate F)ᴴ * TwoAngleKak.gate F = 1 ∧
      TwoAngleKak.gate F * (TwoAngleKak.gate F)ᴴ = 1 := by
    rw [TwoAngleKak.adj_gate, Matrix.conjTranspose_conjTranspose]
    exact ⟨hgU.2, hgU.1⟩
  have hp₁ : p 1 = 0 := hPin.resolve_left (fun hp =>
    case1b_maximal_axial_pure_frame_false b hb.1 hb.2 GA GB hAa hBa G hg hgU
      (two_angle_caseC G) h hh hhU hhC hx hy hp hAnn)
  have hq₁ : q 1 = 0 := by
    have hz := (pure_cartan_data b hb.1 GA GB F hg' hAnn).1
    have hq := adj_matter_axis G hz
    change q = -((blochRot (TwoAngleKak.UA G)ᴴ).mulVec axisZ) at hq
    have ht : q 0 = 0 ∨ q 1 = 0 := by
      rw [hq, Pi.neg_apply, Pi.neg_apply, neg_eq_zero, neg_eq_zero]
      exact hPout
    exact ht.resolve_left (fun hq =>
      case1b_maximal_axial_pure_frame_false b hb.1 hb.2 GA GB hAa hBa F hg' hgU'
        (two_angle_caseC F) h hh hhU hhC hx hy hq hAnn)
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hProbe := case1b_probe_at_siteA b 1 zero_lt_one h
    (by simpa only [mul_one] using hSwap _ (genByLocal_siteA hh))
  obtain ⟨H, rfl, _, _⟩ := TwoAngleKak.exists_of_annihilation h hhU hhC _ _
    (by simp [normSq3, dot3, axisY, fin3_vec_2]) hProbe
  have hOut := pure_output_cartan_planar b hb.1 GA GB hAa G H hg hh hAnn (by
    change _ * q 0 * p 1 = _ * q 1 * p 0
    rw [hp₁, hq₁, mul_zero, mul_zero, zero_mul])
  have hX : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ = p := by
    have hZ : pauliZᴴ = pauliZ := pauliZ_herm.eq
    change (blochRot (pauliZ * ((TwoAngleKak.VA G)ᴴ * pauliZ)ᴴ)).mulVec axisZ = p
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ,
      ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
  have hIn : dot3 axisY (inputAxis G) = 0 := by
    rw [← adj_outputAxis]
    exact pure_output_cartan_planar b hb.1 GA GB hAa F H hg' hh hAnn (by
      rw [show (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ = p from hX]
      change _ * p 0 * q 1 = _ * p 1 * q 0
      rw [hp₁, hq₁, mul_zero, mul_zero, zero_mul])
  exact caseC_case1b_preservesZY_of_planar_axes 1 b zero_lt_one hb.1 GA GB hAa _ _ hg hh
    hhU hhC _ _ (cartan_axes G) hIn hOut (by simpa only [one_mul] using hAnn)

/-- The pure–mixed Case 1b return covers iSWAPs and the maximal-first
boundary with axial matter directions at both ends of each pure gate.
The frame hypothesis is used only when both alphabets contain Case C. -/
theorem caseC_case1b_pureMixed_ppt_of_axial_maximal_first
    (b : ℝ) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag 1 b b).PosSemidef) (hSep : IsPSDProductSum (omegaDiag 1 b b))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hFrames : (∃ h ∈ GB, ¬ IsCaseAB h) → ∀ g ∈ GA, ¬ IsCaseAB g →
      IsIswapU g ∨ ∃ (θ y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
        (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
        (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
        0 < y ∧ y < Real.pi / 4 ∧
        g = Complex.exp (Complex.I * (θ : ℂ)) •
          ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) y 0 * (VA ⊗ₖ VM)) ∧
        (let p := (blochRot VA).mulVec ![0, 0, 1]; p 0 = 0 ∨ p 1 = 0) ∧
        (let q := (blochRot UAᴴ).mulVec ![0, 0, 1]; q 0 = 0 ∨ q 1 = 0))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 1 b b ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case1b_pureMixed_ppt_of_preservesZY b hb hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasB g hg hgC
  obtain ⟨h, hh, hhC⟩ := hasB
  rcases hFrames ⟨h, hh, hhC⟩ g hg hgC with hI | hF
  · obtain ⟨u, v, hFrame, hu, hv⟩ := caseC_case1b_pure_iswap_planar b hb.1 GA GB hAa g hg hI hAnn
    exact caseC_case1b_preservesZY_of_planar_axes 1 b zero_lt_one hb.1 GA GB hAa g h hg hh (hBu h hh)
      hhC u v hFrame hu hv (by simpa only [one_mul] using hAnn)
  · obtain ⟨θ, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hy', he, hp, hq⟩ := hF
    let G := TwoAngleKak.mk θ (Real.pi / 4) y UA UM VA VM hUA hUM hVA hVM hy hy'.le le_rfl
    change g = TwoAngleKak.gate G at he
    subst g
    exact case1b_pure_preservesZY_of_axial_max_first b hb GA GB hAa hBa G hg (hAu _ hg)
      h hh (hBu h hh) hhC rfl hy' hp hq hAnn

/-- Normalized forward and reverse sandwich equations force both signed
Cartan overlaps to vanish, including zero first-angle cosine. -/
theorem caseC_case1b_pure_sandwich_scalar_return
    (b C D S T p q p' q' μ μ' ν l l' γ γ' : ℝ)
    (hb : 0 < b ∧ b < 1) (hC : 0 ≤ C) (hCD : C ≤ D) (hD : D < 1)
    (hS : S ≠ 0) (hT : T ≠ 0) (hSinX : S ^ 2 + C ^ 2 = 1)
    (hSinY : T ^ 2 + D ^ 2 = 1) (hUnit : p ^ 2 + q ^ 2 = 1)
    (hUnit' : p' ^ 2 + q' ^ 2 = 1)
    (hl : 0 < l) (hl' : 0 < l')
    (hL : l ^ 2 = p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2)
    (hL' : l' ^ 2 = p' ^ 2 * T ^ 2 + q' ^ 2 * S ^ 2)
    (hBias : b ^ 2 = μ ^ 2 - 2 * μ * ν) (hMu : μ' ^ 2 = μ ^ 2) :
    let A := D * p * p' + C * q * q'
    let B := C * p * p' * T ^ 2 + D * q * q' * S ^ 2
    let R := C * q * p' - D * p * q'
    let R' := D * q * p' - C * p * q'
    γ ^ 2 * (l ^ 2 + R ^ 2) = l ^ 2 →
    γ' ^ 2 * (l' ^ 2 + R' ^ 2) = l' ^ 2 →
    B * l = μ * (S * T) * γ * (l ^ 2 * A + R ^ 2) →
    R' * l = μ * (S * T) * γ * R * (1 - A) →
    R * l' = -(μ' * (S * T) * γ') * R' * (1 - A) →
    ν * (S * T) * l = γ * B →
    R = 0 ∧ R' = 0 := by
  intro A B R R' hγ hγ' hDiag hCross hCross' hν
  let k := μ * (S * T) * γ / l
  let k' := -(μ' * (S * T) * γ') / l'
  have hDg : B = k * (l ^ 2 * A + R ^ 2) := by
    dsimp only [k]
    field_simp [hl.ne']
    linear_combination hDiag
  have hCr : R' = k * R * (1 - A) := by
    dsimp only [k]
    field_simp [hl.ne']
    linear_combination hCross
  have hCr' : R = k' * R' * (1 - A) := by
    dsimp only [k']
    field_simp [hl'.ne']
    linear_combination hCross'
  by_cases h0 : R = 0
  · exact ⟨h0, by simp [h0] at hCr; exact hCr⟩
  exfalso
  have hRdiff : R ^ 2 - R' ^ 2 = (C ^ 2 - D ^ 2) * (p' ^ 2 - p ^ 2) := by
    dsimp only [R, R']
    linear_combination (C ^ 2 - D ^ 2) * (p' ^ 2 * hUnit - p ^ 2 * hUnit')
  have hTotal : l ^ 2 + R ^ 2 = l' ^ 2 + R' ^ 2 := by
    linear_combination hL - hL' + hRdiff + (p ^ 2 - p' ^ 2) * (hSinY - hSinX) +
      S ^ 2 * (hUnit - hUnit')
  have hK : k ^ 2 * (l ^ 2 + R ^ 2) = (S * T) ^ 2 * μ ^ 2 := by
    dsimp only [k]
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hl.ne')]
    linear_combination (S * T) ^ 2 * μ ^ 2 * hγ
  have hK' : k' ^ 2 * (l' ^ 2 + R' ^ 2) = (S * T) ^ 2 * μ ^ 2 := by
    dsimp only [k']
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hl'.ne'), neg_sq]
    linear_combination (S * T) ^ 2 * μ' ^ 2 * hγ' + (S * T) ^ 2 * l' ^ 2 * hMu
  have hKK : k ^ 2 = k' ^ 2 := by
    rw [← hTotal] at hK'
    exact mul_right_cancel₀ (by positivity : l ^ 2 + R ^ 2 ≠ 0) (hK.trans hK'.symm)
  have hCrSq : R' ^ 2 = (k ^ 2 * (1 - A) ^ 2) * R ^ 2 := by rw [hCr]; ring
  have hCrSq' : R ^ 2 = (k ^ 2 * (1 - A) ^ 2) * R' ^ 2 := by
    conv_lhs => rw [hCr']
    rw [hKK]
    ring
  have hFac : (k ^ 2 * (1 - A) ^ 2) ^ 2 = 1 := by
    have he : ((k ^ 2 * (1 - A) ^ 2) ^ 2 - 1) * R ^ 2 = 0 := by
      linear_combination -hCrSq' - (k ^ 2 * (1 - A) ^ 2) * hCrSq
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 h0))
  have hRSq : R' ^ 2 = R ^ 2 := by
    have he : (k ^ 2 * (1 - A) ^ 2) ^ 2 = (1 : ℝ) ^ 2 := by simpa only [one_pow] using hFac
    have hOne := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right
      (by
        intro he'
        have hn : 0 ≤ k ^ 2 * (1 - A) ^ 2 := by positivity
        linarith)
    rw [hOne, one_mul] at hCrSq
    exact hCrSq
  have hRestrict {e : ℝ} (he : R' = e * R) :
      B * (1 - A) = e * (l ^ 2 * A + R ^ 2) := by
    have hk : k * (1 - A) = e := by
      apply mul_right_cancel₀ h0
      linear_combination he - hCr
    rw [hDg]
    linear_combination (l ^ 2 * A + R ^ 2) * hk
  rcases lt_or_eq_of_le hCD with hLt | hEq
  swap
  · have hR : R' = 1 * R := by simp [R, R', hEq]
    have hB : B = l ^ 2 * A := by
      dsimp only [A, B]
      rw [hEq]
      have hx := hSinX
      rw [hEq] at hx
      have hST : T ^ 2 = S ^ 2 := by linarith only [hx, hSinY]
      rw [hST]
      have hlS : l ^ 2 = S ^ 2 := by
        rw [hST] at hL
        linear_combination hL + S ^ 2 * hUnit
      rw [hlS]
      ring
    have he := hRestrict hR
    rw [hB] at he
    nlinarith only [he, sq_nonneg (l * A), sq_pos_of_ne_zero h0]
  have hDiff : D ^ 2 - C ^ 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (pow_lt_pow_left₀ hLt hC (by decide : 2 ≠ 0)).ne'
  have hpSq : p' ^ 2 = p ^ 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left hDiff
    linear_combination hRdiff + hRSq
  have hqSq : q' ^ 2 = q ^ 2 := by linarith only [hUnit, hUnit', hpSq]
  have habs : A ^ 2 < 1 := by
    have ha₁ : |A| ≤ D := calc
      _ ≤ |D * (p * p')| + |C * (q * q')| := by
        dsimp only [A]
        rw [mul_assoc D, mul_assoc C]
        exact abs_add_le _ _
      _ = D * p ^ 2 + C * q ^ 2 := by
        rw [abs_mul D, abs_mul C, abs_of_nonneg (hC.trans hCD), abs_of_nonneg hC]
        have hp₀ : |p * p'| = p ^ 2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpSq with he | he <;>
            simp [he, ← sq, abs_of_nonneg (sq_nonneg p)]
        have hq₀ : |q * q'| = q ^ 2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hqSq with he | he <;>
            simp [he, ← sq, abs_of_nonneg (sq_nonneg q)]
        rw [hp₀, hq₀]
      _ ≤ D * (p ^ 2 + q ^ 2) := by
        calc
          _ ≤ D * p ^ 2 + D * q ^ 2 := by gcongr
          _ = _ := by ring
      _ = D := by rw [hUnit, mul_one]
    simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ (ha₁.trans_lt hD) (abs_nonneg A)
      (by decide : 2 ≠ 0)
  have signed_factor (u v : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
      (hp' : p' = u * p) (hq' : q' = v * q) :
      -C * D + C * u + D * v = 0 := by
    have hR : R' = (-u * v) * R := by
      dsimp only [R, R']
      rw [hp', hq']
      linear_combination -D * u * p * q * hv + C * v * p * q * hu
    have he := hRestrict hR
    have hFact : B * (1 - A) + u * v * (l ^ 2 * A + R ^ 2) =
        (-C * D + C * u + D * v) * (1 - A ^ 2) := by
      have ha : A = D * u * p ^ 2 + C * v * q ^ 2 := by
        dsimp only [A]
        rw [hp', hq']
        ring
      have hB : B = C * u * p ^ 2 * (1 - D ^ 2) + D * v * q ^ 2 * (1 - C ^ 2) := by
        dsimp only [B]
        rw [hp', hq', show T ^ 2 = 1 - D ^ 2 by linarith only [hSinY],
          show S ^ 2 = 1 - C ^ 2 by linarith only [hSinX]]
        ring
      have hR2 : R ^ 2 = (C * u - D * v) ^ 2 * p ^ 2 * q ^ 2 := by
        dsimp only [R]
        rw [hp', hq']
        ring
      rw [ha, hB, hR2, hL, show T ^ 2 = 1 - D ^ 2 by linarith only [hSinY],
        show S ^ 2 = 1 - C ^ 2 by linarith only [hSinX]]
      rw [show q ^ 2 = 1 - p ^ 2 by linarith only [hUnit]]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u ^ 2 = (1 : ℝ) ^ 2 by simpa using hu) with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show v ^ 2 = (1 : ℝ) ^ 2 by simpa using hv) with rfl | rfl <;>
        ring
    exact (mul_eq_zero.mp (show (-C * D + C * u + D * v) * (1 - A ^ 2) = 0 by
      linear_combination he - hFact)).resolve_right (sub_ne_zero.mpr habs.ne')
  have hCases (u v : ℝ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
      (he : -C * D + C * u + D * v = 0) :
      u = -1 ∧ v = 1 ∧ D - C = C * D := by
    have hPos : 0 < D := hC.trans_lt hLt
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num at he ⊢
    · nlinarith only [he, hC, hPos, mul_nonneg hC (sub_nonneg.mpr hD.le)]
    · nlinarith only [he, hLt, mul_nonneg hC hPos.le]
    · linarith only [he]
    · nlinarith only [he, hPos, hC, mul_nonneg (sub_nonneg.mpr hD.le) hC]
  obtain ⟨u, hu, hp'⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ p' = u * p := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpSq with he | he
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
  obtain ⟨v, hv, hq'⟩ : ∃ v : ℝ, (v = 1 ∨ v = -1) ∧ q' = v * q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hqSq with he | he
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
  have huSq : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hvSq : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> norm_num
  obtain ⟨rfl, rfl, hCurve⟩ := hCases u v hu hv (signed_factor u v huSq hvSq hp' hq')
  have hc : 0 < C := by
    by_contra! h
    have hz : C = 0 := le_antisymm h hC
    simp [hz] at hCurve
    exact hLt.ne (hz.trans hCurve.symm)
  have hd : 0 < D := hc.trans_le hCD
  have hR : R' = R := by dsimp only [R, R']; rw [hp', hq']; ring
  have hk : k * (1 - A) = 1 := by
    apply mul_right_cancel₀ h0
    linear_combination hR - hCr
  let M := D ^ 2 * p ^ 2 + C ^ 2 * q ^ 2
  have hM : M = C * D * (1 - A) := by
    dsimp only [M, A]
    rw [hp', hq']
    linear_combination (D * p ^ 2 - C * q ^ 2) * hCurve + C * D * hUnit
  have hkM : k * M = C * D := by rw [hM]; linear_combination C * D * hk
  have hMR : C * D * R = p * q * (C ^ 2 - D ^ 2) := by
    dsimp only [R]
    rw [hp', hq']
    linear_combination p * q * (C + D) * hCurve
  have hMnorm : (S * T) ^ 2 * M ^ 2 * μ ^ 2 =
      C ^ 2 * D ^ 2 * l ^ 2 + p ^ 2 * q ^ 2 * (C ^ 2 - D ^ 2) ^ 2 := by
    have hSqu := congrArg (fun x : ℝ => x ^ 2) hkM
    have hSqu' := congrArg (fun x : ℝ => x ^ 2) hMR
    dsimp only at hSqu hSqu'
    linear_combination -M ^ 2 * hK + (l ^ 2 + R ^ 2) * hSqu + hSqu'
  have hMweight : (S * T) ^ 2 * M * (μ * ν) =
      -C * D * (p ^ 2 * T ^ 2 * C - q ^ 2 * S ^ 2 * D) := by
    have hkl : k * l = μ * (S * T) * γ := by dsimp only [k]; field_simp
    have hMb : (S * T) ^ 2 * M * (μ * ν) = C * D * B := by
      apply mul_right_cancel₀ hl.ne'
      linear_combination μ * (S * T) * M * hν - M * B * hkl + B * l * hkM
    rw [hMb]
    dsimp only [B]
    rw [hp', hq']
    ring
  have hSq := caseC_case1b_pure_sandwich_bias_sq_eq_one b C D S T p q μ ν hc hd hS hT
    hSinX hSinY hUnit hCurve (by rw [← hL]; exact hMnorm) hMweight hBias
  nlinarith only [hSq, mul_pos (sub_pos.mpr hb.2) (show 0 < 1 + b by linarith [hb.1])]

/-! ## Pure–mixed Case 1b -/

open private undo_bloch_rotation correlationAxis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private mixed_matter_axes_align cartan_cos_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll
open private cartan_dual_of_product_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem mixed_cartan_frame
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b)
    (GA GB : Set Gate) (hAa : ∀ k ∈ GA, kᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ F : TwoAngleKak, g = TwoAngleKak.gate F ∧
      let p := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
      let q := (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ
      let v := (blochRot (TwoAngleKak.VM F)ᴴ).mulVec
        ![q 0 * Real.sin (2 * TwoAngleKak.cy F), q 1 * Real.sin (2 * TwoAngleKak.cx F), 0]
      p 2 = 0 ∧ (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0 ∧
      (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0 ∧
      correlationAxis F = correlationAxis F 1 • axisY ∧ v = v 1 • axisY ∧
      (inputAxis F = outputAxis F ∨ inputAxis F = -outputAxis F) ∧
      (TwoAngleKak.cy F = Real.pi / 4 ∨
        (q = p ∨ q = -p) ∧ (TwoAngleKak.cx F = TwoAngleKak.cy F ∨ p 0 = 0 ∨ p 1 = 0)) := by
  obtain ⟨θ, x, y, UA, UM, VA, VM, hy, hyx, hx, hU, he, hm, hn, hw, hv, hAlign⟩ :=
    caseC_case1b_mixed_correlation_axis a b ha.1 ha.2 hb GA GB hAa g h hg hh hgU hhU hgC hhC hAnn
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
  have hIn := cartan_dual_of_product_trace F a ha.1.ne' hm
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg)))
  have hOut := cartan_dual_of_product_trace (TwoAngleKak.adj F) a ha.1.ne' hn
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hf)))
  have hAdj := adj_matter_axis F hOut.1
  change (blochRot (TwoAngleKak.VA (TwoAngleKak.adj F))).mulVec axisZ = -q at hAdj
  have hp₂ : p 2 = 0 := hIn.1
  have hq₂ : q 2 = 0 := by
    have e := hOut.1
    rw [hAdj, Pi.neg_apply, neg_eq_zero] at e
    exact e
  refine ⟨F, rfl, hp₂, hm, hn, hw, hv, hAlign, ?_⟩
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


private structure MiddleCartan (H : TwoAngleKak) where
  p : Fin 3 → ℝ
  d : ℝ
  k : ℝ
  c : ℝ
  σ : ℝ
  δ : ℝ
  ε : ℝ
  planar : p 2 = 0
  norm : normSq3 p = 1
  dpos : 0 < d
  kpos : 0 < k
  trig : k ^ 2 + c ^ 2 = 1
  sigma : σ ^ 2 = 1
  delta : δ ^ 2 = 1
  epsilon : ε ^ 2 = 1
  inputY : (blochRot (TwoAngleKak.VM H)).mulVec axisY = σ • p
  outputY : correlationAxis H = (δ * d) • axisY
  outputZ : outputAxis H = ε • inputAxis H
  sin0d : p 0 * Real.sin (2 * TwoAngleKak.cy H) = d * p 0
  sin1d : p 1 * Real.sin (2 * TwoAngleKak.cx H) = d * p 1
  sin0k : p 0 * Real.sin (2 * TwoAngleKak.cx H) = k * p 0
  sin1k : p 1 * Real.sin (2 * TwoAngleKak.cy H) = k * p 1
  cos0 : (blochRot (TwoAngleKak.VA H)).mulVec axisZ 0 * Real.cos (2 * TwoAngleKak.cx H) = c * p 0
  cos1 : (blochRot (TwoAngleKak.VA H)).mulVec axisZ 1 * Real.cos (2 * TwoAngleKak.cy H) = c * p 1

private theorem master_y_norm : normSq3 axisY = 1 := by
  simp [normSq3, dot3, axisY, fin3_vec_2]

private theorem master_norm_smul (s : ℝ) (v : Fin 3 → ℝ) :
    normSq3 (s • v) = s ^ 2 * normSq3 v := by
  simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 700000 in
private theorem middle_cartan_shape (H : TwoAngleKak)
    (hp : (blochRot (TwoAngleKak.VA H)).mulVec axisZ 2 = 0)
    (hm : (blochRot (TwoAngleKak.VM H)).mulVec axisY 2 = 0)
    (ho : correlationAxis H = correlationAxis H 1 • axisY)
    (hAlign : inputAxis H = outputAxis H ∨ inputAxis H = -outputAxis H) :
    let q := (blochRot (TwoAngleKak.UA H)ᴴ).mulVec axisZ
    let p := (blochRot (TwoAngleKak.VA H)).mulVec axisZ
    let w := (blochRot (TwoAngleKak.VM H)ᴴ).mulVec
      (![q 0 * Real.sin (2 * TwoAngleKak.cy H), q 1 * Real.sin (2 * TwoAngleKak.cx H), 0] : Fin 3 → ℝ)
    w = w 1 • axisY →
    (TwoAngleKak.cy H = Real.pi / 4 ∨
      (q = p ∨ q = -p) ∧ (TwoAngleKak.cx H = TwoAngleKak.cy H ∨ p 0 = 0 ∨ p 1 = 0)) →
    Nonempty (MiddleCartan H) := by
  intro q p w hw hCase
  change p 2 = 0 at hp
  let U := Real.sin (2 * TwoAngleKak.cx H)
  let V := Real.sin (2 * TwoAngleKak.cy H)
  let C := Real.cos (2 * TwoAngleKak.cx H)
  let D := Real.cos (2 * TwoAngleKak.cy H)
  let m := (blochRot (TwoAngleKak.VM H)).mulVec axisY
  let v : Fin 3 → ℝ := ![p 0 * V, p 1 * U, 0]
  let y := correlationAxis H 1
  have hpN : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA H) _ _).trans axisZ_norm
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM H) _ _).trans master_y_norm
  have hyN : y ^ 2 = normSq3 v := by
    have he : normSq3 (correlationAxis H) = normSq3 v := blochRot_dot _ (TwoAngleKak.uM H) _ _
    conv_lhs at he => rw [ho, master_norm_smul, master_y_norm, mul_one]
    exact he
  obtain ⟨ε, heps, heZ⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ outputAxis H = ε • inputAxis H := by
    rcases hAlign with he | he
    · exact ⟨1, by norm_num, by rw [he, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [he, neg_one_smul, neg_neg]⟩
  rcases hCase with hSwap | ⟨hq, hAngles⟩
  · have hx : TwoAngleKak.cx H = Real.pi / 4 :=
      le_antisymm (TwoAngleKak.cx_le H) (hSwap ▸ TwoAngleKak.cy_le H)
    have hh : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hU : U = 1 := by simp [U, hx, hh]
    have hV : V = 1 := by simp [V, hSwap, hh]
    have hC : C = 0 := by simp [C, hx, hh]
    have hD : D = 0 := by simp [D, hSwap, hh]
    have hv : v = p := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [v, hU, hV, fin3_vec_2, hp]
    rw [hv, hpN] at hyN
    refine ⟨⟨m, 1, 1, 0, 1, y, ε, hm, hmN, one_pos, one_pos, by norm_num, by norm_num,
      hyN, heps, by rw [one_smul], by simpa only [mul_one] using ho, heZ, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change m 0 * V = 1 * m 0
      simp [hV]
    · change m 1 * U = 1 * m 1
      simp [hU]
    · change m 0 * U = 1 * m 0
      simp [hU]
    · change m 1 * V = 1 * m 1
      simp [hV]
    · change p 0 * C = 0 * m 0
      simp [hC]
    · change p 1 * D = 0 * m 1
      simp [hD]
  obtain ⟨d, k, c, hd, hk, htrig, hd0, hd1, hk0, hk1, hc0, hc1⟩ :
      ∃ d k c : ℝ, 0 < d ∧ 0 < k ∧ k ^ 2 + c ^ 2 = 1 ∧
        p 0 * V = d * p 0 ∧ p 1 * U = d * p 1 ∧
        p 0 * U = k * p 0 ∧ p 1 * V = k * p 1 ∧ p 0 * C = c * p 0 ∧ p 1 * D = c * p 1 := by
    rcases hAngles with h | h | h
    · have hU : U = V := by simp [U, V, h]
      have hC : C = D := by simp [C, D, h]
      exact ⟨V, V, D, TwoAngleKak.sin_y_pos H, TwoAngleKak.sin_y_pos H,
        Real.sin_sq_add_cos_sq _, by ring, by rw [hU]; ring, by rw [hU]; ring, by ring,
        by rw [hC]; ring, by ring⟩
    · exact ⟨U, V, D, TwoAngleKak.sin_x_pos H, TwoAngleKak.sin_y_pos H,
        Real.sin_sq_add_cos_sq _, by simp [h], by ring, by simp [h], by ring, by simp [h], by ring⟩
    · exact ⟨V, U, C, TwoAngleKak.sin_y_pos H, TwoAngleKak.sin_x_pos H,
        Real.sin_sq_add_cos_sq _, by ring, by simp [h], by ring, by simp [h], by ring, by simp [h]⟩
  have hv : v = d • p := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hd0
    · exact hd1
    · simp [v, hp, fin3_vec_2]
  let δ := y / d
  rw [hv, master_norm_smul, hpN, mul_one] at hyN
  have hδ : δ ^ 2 = 1 := by
    dsimp only [δ]
    rw [div_pow, hyN, div_self (pow_ne_zero _ hd.ne')]
  have hy : y = δ * d := by dsimp only [δ]; field_simp
  obtain ⟨τ, hτ, hqτ⟩ : ∃ τ : ℝ, τ ^ 2 = 1 ∧ q = τ • p := by
    rcases hq with h | h
    · exact ⟨1, by norm_num, by simpa only [one_smul] using h⟩
    · exact ⟨-1, by norm_num, by simpa only [neg_one_smul] using h⟩
  let w₀ : Fin 3 → ℝ := ![q 0 * V, q 1 * U, 0]
  have hw₀ : w₀ = τ • v := by
    rw [show w₀ = ![q 0 * V, q 1 * U, 0] from rfl, hqτ]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [v, Pi.smul_apply, smul_eq_mul, mul_assoc, fin3_vec_2]
  have hm₀ : w₀ = w 1 • m := by
    have he := undo_bloch_rotation (TwoAngleKak.VM H)ᴴ (TwoAngleKak.uM (TwoAngleKak.adj H))
      w₀ axisY (w 1) hw
    rwa [Matrix.conjTranspose_conjTranspose] at he
  have hW : w 1 ^ 2 = (τ * d) ^ 2 := by
    have he := congrArg normSq3 (hm₀.symm.trans (hw₀.trans (by rw [hv, smul_smul])))
    simpa only [master_norm_smul, hpN, hmN, mul_one] using he
  have hWne : w 1 ≠ 0 := by
    intro hz
    have ht : (τ * d) ^ 2 = d ^ 2 := by rw [mul_pow, hτ, one_mul]
    rw [hz, ht] at hW
    exact (sq_pos_of_pos hd).ne' (by simpa using hW.symm)
  let σ := (τ * d) / w 1
  have hσ : σ ^ 2 = 1 := by dsimp only [σ]; rw [div_pow, ← hW, div_self (pow_ne_zero _ hWne)]
  have hm' : m = σ • p := by
    have he : m = (1 / w 1) • w₀ := by rw [hm₀, smul_smul, one_div_mul_cancel hWne, one_smul]
    rw [he, hw₀, hv, smul_smul, smul_smul]
    congr 1
    dsimp only [σ]
    ring
  exact ⟨⟨p,d,k,c,σ,δ,ε,hp,hpN,hd,hk,htrig,hσ,hδ,heps,hm',
    ho.trans (congrArg (fun t : ℝ => t • axisY) hy),heZ,hd0,hd1,hk0,hk1,hc0,hc1⟩⟩

private theorem cartan_basis_expansion (E : Fin 3 → Fin 3 → ℝ)
    (hE : ∀ i j, dot3 (E i) (E j) = (if i = j then 1 else 0)) (v : Fin 3 → ℝ) :
    v = dot3 (E 0) v • E 0 + dot3 (E 1) v • E 1 + dot3 (E 2) v • E 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of E
  have hA : A * A.transpose = 1 := by
    ext i j
    simpa only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      dot3, Matrix.one_apply] using hE i j
  have hB : A.transpose * A = 1 := mul_eq_one_comm.mp hA
  calc
    v = A.transpose.mulVec (A.mulVec v) := by rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    _ = _ := by
      ext i
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

private theorem cartan_dot_rotation (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (x y : Fin 3 → ℝ) :
    dot3 x ((blochRot U).mulVec y) = dot3 ((blochRot Uᴴ).mulVec x) y := by
  conv_lhs => rw [← show (blochRot U).mulVec ((blochRot Uᴴ).mulVec x) = x by
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal U hU).2, Matrix.one_mulVec]]
  exact blochRot_dot U hU _ _

private def sandwichPair (w v : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, dot3 (w i) x * dot3 (v i) y

private theorem sandwichPair_add_left (w v : Fin 3 → Fin 3 → ℝ) (x y z : Fin 3 → ℝ) :
    sandwichPair w v (x + y) z = sandwichPair w v x z + sandwichPair w v y z := by
  simp only [sandwichPair, dot3_add_right, add_mul, Finset.sum_add_distrib]

private theorem sandwichPair_add_right (w v : Fin 3 → Fin 3 → ℝ) (x y z : Fin 3 → ℝ) :
    sandwichPair w v x (y + z) = sandwichPair w v x y + sandwichPair w v x z := by
  simp only [sandwichPair, dot3_add_right, mul_add, Finset.sum_add_distrib]

private theorem sandwichPair_smul_left (w v : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) (s : ℝ) :
    sandwichPair w v (s • x) y = s * sandwichPair w v x y := by
  simp only [sandwichPair, dot3_smul_right, mul_assoc, Finset.mul_sum]

private theorem sandwichPair_smul_right (w v : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) (s : ℝ) :
    sandwichPair w v x (s • y) = s * sandwichPair w v x y := by
  simp only [sandwichPair, dot3_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem planar_coordinates (p x : Fin 3 → ℝ) (hp₂ : p 2 = 0)
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) (hpx : dot3 p x = 0) :
    let j := p 0 * x 1 - p 1 * x 0
    x 0 = -p 1 * j ∧ x 1 = p 0 * j ∧ normSq3 x = j ^ 2 + x 2 ^ 2 := by
  intro j
  simp only [dot3, hp₂, zero_mul, add_zero] at hpx
  have h0 : x 0 = -p 1 * j := by dsimp only [j]; linear_combination -x 0 * hp + p 0 * hpx
  have h1 : x 1 = p 0 * j := by dsimp only [j]; linear_combination -x 1 * hp + p 1 * hpx
  refine ⟨h0, h1, ?_⟩
  rw [normSq3, dot3, h0, h1]
  linear_combination j ^ 2 * hp

private theorem weighted_transverse_split (x y : ℝ) (a m : Fin 3 → ℝ)
    (h : traceKernelLaw x y a m) :
    let U := Real.sin (2 * x)
    let V := Real.sin (2 * y)
    let C := Real.cos (2 * x)
    let D := Real.cos (2 * y)
    let w : Fin 3 → ℝ := ![a 0 * V, a 1 * U, 0]
    V • outputRow x y a m 0 = m 0 • w + (V * (-m 1 * U + a 0 * m 2 * C)) • axisZ ∧
    U • outputRow x y a m 1 = m 1 • w + (U * (m 0 * V + a 1 * m 2 * D)) • axisZ := by
  intro U V C D w
  change m 2 * U * V + a 0 * m 1 * C * V - a 1 * m 0 * U * D = 0 at h
  have hV : V ^ 2 + D ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hU : U ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  constructor <;> ext i <;> rcases fin3_cases i with rfl | rfl | rfl
  all_goals
    simp only [outputRow, caseC_transverseRows, fin2_vec_0, fin2_vec_1, fin3_vec_0, fin3_vec_1,
      fin3_vec_2, Pi.smul_apply, Pi.add_apply, smul_eq_mul, axisZ, w, mul_zero, mul_one, add_zero, zero_add]
  · change V * (a 0 * m 0) = m 0 * (a 0 * V)
    ring
  · change V * (m 2 * U * D + a 0 * m 1 * C * D + a 1 * m 0 * U * V) = m 0 * (a 1 * U)
    linear_combination D * h + a 1 * m 0 * U * hV
  · rfl
  · change U * (-m 2 * C * V + a 0 * m 1 * U * V + a 1 * m 0 * C * D) = m 1 * (a 0 * V)
    linear_combination -C * h + a 0 * m 1 * V * hU
  · change U * (a 1 * m 1) = m 1 * (a 1 * U)
    ring
  · rfl

private theorem midpoint_unscaled_elimination
    (b r s U V k d w σ ε j z A B P Q : ℝ)
    (hk : k ≠ 0) (hd : d ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hrV : r * V = d * r) (hsU : s * U = d * s)
    (hrU : r * U = k * r) (hsV : s * V = k * s)
    (h₀ : b * w * (σ * r * A - s * j * B) +
      ε * V * (-U * (σ * s * P + r * j * Q) + b * r * z * Q) = 0)
    (h₁ : b * w * (σ * s * A + r * j * B) +
      ε * U * (V * (σ * r * P - s * j * Q) + b * s * z * Q) = 0) :
    r * (b * (w / d) * σ * A + ε * (-k * j + b * z) * Q) -
      s * (b * w * j / k * B + ε * σ * d * P) = 0 ∧
    s * (b * (w / d) * σ * A + ε * (-k * j + b * z) * Q) +
      r * (b * w * j / k * B + ε * σ * d * P) = 0 := by
  constructor
  · apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hV hk) hd))
    rw [mul_zero]
    field_simp [hk, hd]
    linear_combination k * d * h₀ + b * w * (σ * A * (k * hrV) - d * j * B * hsV) +
      d * k * ε * V * σ * P * hsU + d * k * ε * V * j * Q * hrU
  · apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hU hk) hd))
    rw [mul_zero]
    field_simp [hk, hd]
    linear_combination k * d * h₁ + b * w * (σ * A * (k * hsU) + d * j * B * hrU) -
      d * k * ε * U * σ * P * hrV + d * k * ε * U * j * Q * hsV

private theorem midpoint_normal_elimination
    (b r s k d c δ σ ε j z n A B P Q : ℝ)
    (hk : 0 < k) (hd : 0 < d) (hσ : σ ^ 2 = 1) (hδ : δ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hTrig : k ^ 2 + c ^ 2 = 1) (hMatter : r ^ 2 + s ^ 2 = 1)
    (hNorm : j ^ 2 + z ^ 2 = 1) (hZ : z * k = -b * c * j)
    (hn : n ≠ 0) (hnj : n ^ 2 = j ^ 2)
    (hLeft : r * (b * δ * σ * A + ε * (-k * j + b * (c * z)) * (z * (-A) + n * Q)) -
      s * (b * (δ * d) * j / k * B + ε * σ * d * (z * B + n * P)) = 0)
    (hRight : s * (b * δ * σ * A + ε * (-k * j + b * (c * z)) * (z * (-A) + n * Q)) +
      r * (b * (δ * d) * j / k * B + ε * σ * d * (z * B + n * P)) = 0) :
    let μ := (b * δ * σ * ε - b * c) * j / (k * n)
    let ν := z / n
    P = -μ * B ∧ Q = μ * A ∧ b ^ 2 = μ ^ 2 - 2 * μ * ν ∧
      μ ^ 2 = ((b * δ * σ * ε - b * c) / k) ^ 2 := by
  intro μ ν
  let E := b * δ * σ * A + ε * (-k * j + b * (c * z)) * (z * (-A) + n * Q)
  let F := b * (δ * d) * j / k * B + ε * σ * d * (z * B + n * P)
  change r * E - s * F = 0 at hLeft
  change s * E + r * F = 0 at hRight
  have he : E = 0 := by linear_combination r * hLeft + s * hRight - E * hMatter
  have hf : F = 0 := by linear_combination r * hRight - s * hLeft - F * hMatter
  have hj : (-k * j + b * (c * z)) * j = -k := by
    linear_combination -k * hNorm + z * hZ
  have hQ : k * (z * (-A) + n * Q) = b * δ * σ * ε * j * A := by
    dsimp only [E] at he
    linear_combination -ε * j * he + ε ^ 2 * (z * (-A) + n * Q) * hj -
      k * (z * (-A) + n * Q) * hε
  have hP : k * (z * B + n * P) = -(b * δ * σ * ε * j * B) := by
    apply mul_left_cancel₀ hd.ne'
    dsimp only [F] at hf
    field_simp [hk.ne'] at hf
    linear_combination ε * σ * hf -
      ε ^ 2 * d * k * (z * B + n * P) * hσ - d * k * (z * B + n * P) * hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [μ]
    field_simp [hk.ne', hn]
    linear_combination hP - B * hZ
  · dsimp only [μ]
    field_simp [hk.ne', hn]
    linear_combination hQ + A * hZ
  · symm
    dsimp only [μ, ν]
    field_simp [hk.ne', hn]
    have hSigns : (δ * σ * ε) ^ 2 = 1 := by rw [mul_pow, mul_pow, hδ, hσ, hε, mul_one, mul_one]
    linear_combination -2 * (b * δ * σ * ε - b * c) * j * hZ -
      b ^ 2 * k ^ 2 * hnj + b ^ 2 * j ^ 2 * hSigns - b ^ 2 * j ^ 2 * hTrig
  · dsimp only [μ]
    rw [div_pow, div_pow, mul_pow, mul_pow, ← hnj]
    field_simp [hk.ne', hn]

set_option maxHeartbeats 1200000 in
private theorem middle_sandwich_response
    (b : ℝ) (H : TwoAngleKak) (M : MiddleCartan H)
    (weights rows : Fin 3 → Fin 3 → ℝ) (L N : Fin 3 → ℝ)
    (hFrame : ∀ i j, dot3 (![axisY, L, N] i) (![axisY, L, N] j) = if i = j then 1 else 0)
    (hRows : ∀ i : Fin 3, rows i = dot3 axisY (rows i) • axisY + dot3 L (rows i) • L)
    (hLawL : traceKernelLaw (TwoAngleKak.cx H) (TwoAngleKak.cy H)
      ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ)) ((blochRot (TwoAngleKak.VM H)).mulVec L))
    (hLaw : ∀ i : Fin 3, traceKernelLaw (TwoAngleKak.cx H) (TwoAngleKak.cy H)
      ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ)) ((blochRot (TwoAngleKak.VM H)).mulVec (rows i)))
    (hSand : ∀ j : Fin 2, ∑ i : Fin 3, dot3 (weights i) ((blochRot (TwoAngleKak.UM H)).mulVec
      (outputRow (TwoAngleKak.cx H) (TwoAngleKak.cy H)
        ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
        ((blochRot (TwoAngleKak.VM H)).mulVec (rows i)) j)) = 0) :
    let B := sandwichPair weights rows
    B L axisY = B axisY L → B L L = -B axisY axisY →
    ∃ μ ν : ℝ, B N axisY = -μ * B axisY L ∧ B N L = μ * B axisY axisY ∧
      b ^ 2 = μ ^ 2 - 2 * μ * ν ∧ μ ^ 2 = ((b * M.δ * M.σ * M.ε - b * M.c) / M.k) ^ 2 ∧
      dot3 (inputAxis H) N ≠ 0 ∧ ν = dot3 (inputAxis H) L / dot3 (inputAxis H) N ∧
      inputAxis H = dot3 (inputAxis H) L • L + dot3 (inputAxis H) N • N := by
  intro B hSym hTrace
  let R := blochRot (TwoAngleKak.VM H)
  let O := blochRot (TwoAngleKak.UM H)
  let U := Real.sin (2 * TwoAngleKak.cx H)
  let V := Real.sin (2 * TwoAngleKak.cy H)
  let C := Real.cos (2 * TwoAngleKak.cx H)
  let D := Real.cos (2 * TwoAngleKak.cy H)
  let a := (blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ)
  let p := M.p 0
  let q := M.p 1
  let k := M.k
  let d := M.d
  let σ := M.σ
  let ε := M.ε
  let δ := M.δ
  let l := R.mulVec L
  let Z := inputAxis H
  let j := p * l 1 - q * l 0
  let z := l 2
  let n := dot3 Z N
  have hU := (TwoAngleKak.sin_x_pos H).ne'
  have hV := (TwoAngleKak.sin_y_pos H).ne'
  have hP : p ^ 2 + q ^ 2 = 1 := by
    simpa only [normSq3, dot3, M.planar, mul_zero, add_zero, pow_two] using M.norm
  have hσ : σ ≠ 0 := by intro h; have ht := M.sigma; change σ ^ 2 = 1 at ht; simp [h] at ht
  have hPerp : dot3 M.p l = 0 := by
    have hp := hFrame 0 1
    change dot3 axisY L = 0 at hp
    rw [← blochRot_dot _ (TwoAngleKak.vM H), M.inputY, dot3_smul_left] at hp
    exact (mul_eq_zero.mp hp).resolve_left hσ
  obtain ⟨hl₀, hl₁, hln⟩ := planar_coordinates M.p l M.planar hP hPerp
  change l 0 = -q * j at hl₀
  change l 1 = p * j at hl₁
  have hNorm : j ^ 2 + z ^ 2 = 1 := by
    rw [← show normSq3 l = j ^ 2 + z ^ 2 from hln]
    exact (blochRot_dot _ (TwoAngleKak.vM H) _ _).trans (hFrame 1 1)
  have hZ₂ : dot3 Z L = z := by
    rw [dot3_swap]
    exact dot_axisZ_eq H L
  have hZY : dot3 axisY Z = 0 := by
    rw [show dot3 axisY Z = (R.mulVec axisY) 2 from dot_axisZ_eq H axisY,
      show R.mulVec axisY = σ • M.p from M.inputY]
    simp only [Pi.smul_apply, smul_eq_mul, M.planar, mul_zero]
  have hZLine : Z = z • L + n • N := by
    have he := cartan_basis_expansion _ hFrame Z
    change Z = dot3 axisY Z • axisY + dot3 L Z • L + dot3 N Z • N at he
    rwa [hZY, zero_smul, zero_add, dot3_swap L, dot3_swap N, hZ₂] at he
  have hNormZ : z ^ 2 + n ^ 2 = 1 := by
    have he : dot3 Z Z = 1 := inputAxis_norm H
    rw [hZLine, dot3_add_left, dot3_smul_left, dot3_smul_left,
      dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right] at he
    have hLL : dot3 L L = 1 := hFrame 1 1
    have hLN : dot3 L N = 0 := hFrame 1 2
    have hNL : dot3 N L = 0 := hFrame 2 1
    have hNN : dot3 N N = 1 := hFrame 2 2
    rw [hLL, hLN, hNL, hNN] at he
    linear_combination he
  have hNj : n ^ 2 = j ^ 2 := by linarith only [hNormZ, hNorm]
  have hCos₀ : a 0 * C = b * M.c * p := by
    have ht := M.cos0
    simp only [a, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination b * ht
  have hCos₁ : a 1 * D = b * M.c * q := by
    have ht := M.cos1
    simp only [a, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination b * ht
  have hZ : z * k = -b * M.c * j := by
    change z * U * V + a 0 * l 1 * C * V - a 1 * l 0 * U * D = 0 at hLawL
    have he : z * U * V + (a 0 * C) * l 1 * V - (a 1 * D) * l 0 * U = 0 := by
      linear_combination hLawL
    rw [hCos₀, hCos₁, hl₀, hl₁] at he
    have hpU : p * U = k * p := M.sin0k
    have hqV : q * V = k * q := M.sin1k
    apply mul_left_cancel₀ (mul_ne_zero hU hV)
    linear_combination k * he + b * M.c * j * (p * V * hpU + q * U * hqV) -
      b * M.c * j * U * V * hP
  have hn : n ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hNj
    have hj : j = 0 := eq_zero_of_pow_eq_zero hNj.symm
    have hz : z = 0 := by
      rw [hj, mul_zero] at hZ
      exact (mul_eq_zero.mp hZ).resolve_right M.kpos.ne'
    norm_num [hz, hj] at hNorm
  let A := B axisY axisY
  let T := B axisY L
  let P := B Z axisY
  let Q := B Z L
  let y i := dot3 axisY (rows i)
  let t i := dot3 L (rows i)
  let m i := R.mulVec (rows i)
  have hVM (i : Fin 3) : m i = (y i * σ) • M.p + t i • l := by
    dsimp only [m]
    conv_lhs => rw [hRows i]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, show R.mulVec axisY = σ • M.p from M.inputY,
      smul_smul, l, y, t]
  have hm0 (i : Fin 3) : m i 0 = σ * p * y i - q * j * t i := by
    have he := congrFun (hVM i) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₀] at he
    linear_combination he
  have hm1 (i : Fin 3) : m i 1 = σ * q * y i + p * j * t i := by
    have he := congrFun (hVM i) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₁] at he
    linear_combination he
  have hm2 (i : Fin 3) : m i 2 = t i * z := by
    have he := congrFun (hVM i) 2
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M.planar, mul_zero, zero_add] using he
  have hMat : O.mulVec ![a 0 * V, a 1 * U, 0] = (b * (δ * d)) • axisY := by
    have hVec : ![a 0 * V, a 1 * U, 0] =
        b • ![(blochRot (TwoAngleKak.VA H)).mulVec axisZ 0 * V,
          (blochRot (TwoAngleKak.VA H)).mulVec axisZ 1 * U, 0] := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [a, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, fin3_vec_2]
    rw [hVec, Matrix.mulVec_smul]
    change b • correlationAxis H = _
    rw [M.outputY, smul_smul]
  have hOut : O.mulVec axisZ = ε • Z := M.outputZ
  let α i := dot3 (weights i) axisY
  let β i := dot3 (weights i) Z
  let f (j : Fin 2) (i : Fin 3) :=
    dot3 (weights i) (O.mulVec (outputRow (TwoAngleKak.cx H) (TwoAngleKak.cy H) a (m i) j))
  have h₀ (i : Fin 3) :
      V * f 0 i = b * (δ * d) * α i * (σ * p * y i - q * j * t i) +
        ε * V * β i * (-U * (σ * q * y i + p * j * t i) + b * M.c * p * (t i * z)) := by
    have ht := congrArg (fun v => dot3 (weights i) (O.mulVec v))
      (weighted_transverse_split _ _ a (m i) (hLaw i)).1
    change _ = _ at ht
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dot3_add_right, dot3_smul_right, hOut] at ht
    rw [show O.mulVec ![a 0 * Real.sin (2 * TwoAngleKak.cy H),
        a 1 * Real.sin (2 * TwoAngleKak.cx H), 0] = (b * (δ * d)) • axisY from hMat,
      dot3_smul_right] at ht
    change V * f 0 i = m i 0 * (b * (δ * d) * α i) +
      (V * (-m i 1 * U + a 0 * m i 2 * C)) * (ε * β i) at ht
    rw [hm0, hm1, hm2] at ht
    linear_combination ht + V * t i * z * ε * β i * hCos₀
  have h₁ (i : Fin 3) :
      U * f 1 i = b * (δ * d) * α i * (σ * q * y i + p * j * t i) +
        ε * U * β i * (V * (σ * p * y i - q * j * t i) + b * M.c * q * (t i * z)) := by
    have ht := congrArg (fun v => dot3 (weights i) (O.mulVec v))
      (weighted_transverse_split _ _ a (m i) (hLaw i)).2
    change _ = _ at ht
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dot3_add_right, dot3_smul_right, hOut] at ht
    rw [show O.mulVec ![a 0 * Real.sin (2 * TwoAngleKak.cy H),
        a 1 * Real.sin (2 * TwoAngleKak.cx H), 0] = (b * (δ * d)) • axisY from hMat,
      dot3_smul_right] at ht
    change U * f 1 i = m i 1 * (b * (δ * d) * α i) +
      (U * (m i 0 * V + a 1 * m i 2 * D)) * (ε * β i) at ht
    rw [hm0, hm1, hm2] at ht
    linear_combination ht + U * t i * z * ε * β i * hCos₁
  have ht₀ : b * (δ * d) * (σ * p * A - q * j * T) +
      ε * V * (-U * (σ * q * P + p * j * Q) + b * p * (M.c * z) * Q) = 0 := by
    have hTot : f 0 0 + f 0 1 + f 0 2 = 0 := by simpa only [Fin.sum_univ_three] using hSand 0
    dsimp only [A, T, P, Q, B, sandwichPair]
    simp only [Fin.sum_univ_three, dot3_swap (rows _)]
    have e₀ := h₀ 0
    have e₁ := h₀ 1
    have e₂ := h₀ 2
    dsimp only [α, β, y, t] at e₀ e₁ e₂
    linear_combination V * hTot - e₀ - e₁ - e₂
  have ht₁ : b * (δ * d) * (σ * q * A + p * j * T) +
      ε * U * (V * (σ * p * P - q * j * Q) + b * q * (M.c * z) * Q) = 0 := by
    have hTot : f 1 0 + f 1 1 + f 1 2 = 0 := by simpa only [Fin.sum_univ_three] using hSand 1
    dsimp only [A, T, P, Q, B, sandwichPair]
    simp only [Fin.sum_univ_three, dot3_swap (rows _)]
    have e₀ := h₁ 0
    have e₁ := h₁ 1
    have e₂ := h₁ 2
    dsimp only [α, β, y, t] at e₀ e₁ e₂
    linear_combination U * hTot - e₀ - e₁ - e₂
  have hZP : P = z * T + n * B N axisY := by
    dsimp only [P, B]
    rw [hZLine, sandwichPair_add_left, sandwichPair_smul_left, sandwichPair_smul_left, show sandwichPair weights rows L axisY = T from hSym]
  have hZQ : Q = z * (-A) + n * B N L := by
    dsimp only [Q, B]
    rw [hZLine, sandwichPair_add_left, sandwichPair_smul_left, sandwichPair_smul_left, show sandwichPair weights rows L L = -A from hTrace]
  obtain ⟨e₀, e₁⟩ := midpoint_unscaled_elimination b p q U V k d (δ * d) σ ε j (M.c * z)
    A T P Q M.kpos.ne' M.dpos.ne' hU hV M.sin0d M.sin1d M.sin0k M.sin1k ht₀ ht₁
  rw [mul_div_cancel_right₀ _ M.dpos.ne', hZP, hZQ] at e₀ e₁
  obtain ⟨h0, h1, h2, h3⟩ := midpoint_normal_elimination b p q k d M.c δ σ ε j z n A T (B N axisY) (B N L)
    M.kpos M.dpos M.sigma M.delta M.epsilon M.trig hP hNorm hZ hn hNj e₀ e₁
  exact ⟨_, _, h0, h1, h2, h3, hn, by rw [hZ₂], by rw [hZ₂]; exact hZLine⟩

private abbrev inputMatter (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.VA F)).mulVec axisZ

private abbrev outputMatter (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ

private def pureRowProbe (F : TwoAngleKak) (i : Fin 3) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UM F)).mulVec
    (cartanProbeRows (TwoAngleKak.cx F) (TwoAngleKak.cy F) (inputMatter F)
      ((blochRot (TwoAngleKak.VM F)).mulVec axisY) i)

private def purePlaneE (F : TwoAngleKak) (l : ℝ) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UM F)).mulVec
    ![inputMatter F 0 * Real.sin (2 * TwoAngleKak.cy F) / l,
      inputMatter F 1 * Real.sin (2 * TwoAngleKak.cx F) / l, 0]

private def purePlaneN (F : TwoAngleKak) (l : ℝ) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UM F)).mulVec
    ![-inputMatter F 1 * Real.sin (2 * TwoAngleKak.cx F) / l,
      inputMatter F 0 * Real.sin (2 * TwoAngleKak.cy F) / l, 0]

private def pureEndWeight (F : TwoAngleKak) : Fin 3 → Fin 3 → ℝ :=
  let Q := blochRot (TwoAngleKak.UM F)
  let x := 2 * TwoAngleKak.cx F
  let y := 2 * TwoAngleKak.cy F
  ![Q.mulVec axisZ, (-Real.cos x / Real.sin x) • Q.mulVec axisY,
    (Real.cos y / Real.sin y) • Q.mulVec ![1, 0, 0]]

private def purePlaneL (F : TwoAngleKak) (l γ η : ℝ) : Fin 3 → ℝ :=
  (-η) • purePlaneE F l + γ • outputAxis F

private theorem rotate_plane_basis (F : TwoAngleKak) (l : ℝ) (hl : l ≠ 0)
    (hLen : l ^ 2 = inputMatter F 0 ^ 2 * Real.sin (2 * TwoAngleKak.cy F) ^ 2 +
      inputMatter F 1 ^ 2 * Real.sin (2 * TwoAngleKak.cx F) ^ 2) :
    ∀ i j, dot3 (![purePlaneE F l, outputAxis F, purePlaneN F l] i)
      (![purePlaneE F l, outputAxis F, purePlaneN F l] j) = if i = j then 1 else 0 := by
  intro i j
  let Q := blochRot (TwoAngleKak.UM F)
  let x := inputMatter F 0 * Real.sin (2 * TwoAngleKak.cy F) / l
  let y := inputMatter F 1 * Real.sin (2 * TwoAngleKak.cx F) / l
  let e : Fin 3 → ℝ := ![x,y,0]
  let n : Fin 3 → ℝ := ![-y,x,0]
  have hn : purePlaneN F l = Q.mulVec n := by
    unfold purePlaneN
    change Q.mulVec ![-inputMatter F 1 * Real.sin (2 * TwoAngleKak.cx F) / l, x, 0] = Q.mulVec n
    congr 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [n,y,fin3_vec_2, neg_div]
  have he (a : Fin 3) : ![purePlaneE F l, outputAxis F, purePlaneN F l] a =
      Q.mulVec (![e,axisZ,n] a) := by
    rcases fin3_cases a with rfl | rfl | rfl
    · rfl
    · rfl
    · exact hn
  rw [he, he, blochRot_dot _ (TwoAngleKak.uM F)]
  have h : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x,y]
    field_simp [hl]
    nlinarith only [hLen]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [e,n,axisZ,dot3,fin3_vec_2] <;> linarith only [h]

private theorem rotate_plane_in_plane (E U N : Fin 3 → ℝ) (γ η : ℝ)
    (hE : ∀ i j, dot3 (![E, U, N] i) (![E, U, N] j) = if i = j then 1 else 0)
    (hLen : γ ^ 2 + η ^ 2 = 1) :
    let Y := γ • E + η • U
    let L := (-η) • E + γ • U
    ∀ i j, dot3 (![Y, L, N] i) (![Y, L, N] j) = if i = j then 1 else 0 := by
  dsimp only
  intro i j
  have h00 : dot3 E E = 1 := hE 0 0
  have h01 : dot3 E U = 0 := hE 0 1
  have h02 : dot3 E N = 0 := hE 0 2
  have h10 : dot3 U E = 0 := hE 1 0
  have h11 : dot3 U U = 1 := hE 1 1
  have h12 : dot3 U N = 0 := hE 1 2
  have h20 : dot3 N E = 0 := hE 2 0
  have h21 : dot3 N U = 0 := hE 2 1
  have h22 : dot3 N N = 1 := hE 2 2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [fin3_vec_0, fin3_vec_1, fin3_vec_2, dot3_add_left, dot3_add_right,
      dot3_smul_left, dot3_smul_right, h00, h01, h02, h10, h11, h12, h20, h21, h22,
      Fin.reduceEq, if_true, if_false] <;> nlinarith only [hLen]

private structure PurePlane (F H : TwoAngleKak) (b : ℝ) where
  l : ℝ
  γ : ℝ
  η : ℝ
  pos : 0 < l
  length_sq : l ^ 2 = inputMatter F 0 ^ 2 * Real.sin (2 * TwoAngleKak.cy F) ^ 2 +
    inputMatter F 1 ^ 2 * Real.sin (2 * TwoAngleKak.cx F) ^ 2
  gamma_eta_sq : γ ^ 2 + η ^ 2 = 1
  shadow : axisY = γ • purePlaneE F l + η • outputAxis F
  kernel_l : dot3 (TwoAngleKak.weightedTraceAxis H b) (purePlaneL F l γ η) = 0
  row_expansion : ∀ i, pureRowProbe F i = dot3 axisY (pureRowProbe F i) • axisY +
    dot3 (purePlaneL F l γ η) (pureRowProbe F i) • purePlaneL F l γ η

set_option maxHeartbeats 1000000 in
private theorem pure_plane_exists
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate)
    (F H : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    Nonempty (PurePlane F H b) := by
  let p := inputMatter F
  let m := (blochRot (TwoAngleKak.VM F)).mulVec axisY
  let S := Real.sin (2 * TwoAngleKak.cx F)
  let T := Real.sin (2 * TwoAngleKak.cy F)
  let l := Real.sqrt (p 0 ^ 2 * T ^ 2 + p 1 ^ 2 * S ^ 2)
  let E := purePlaneE F l
  let U := outputAxis F
  let N := purePlaneN F l
  let f := TwoAngleKak.weightedTraceAxis H b
  let M := blochRot (TwoAngleKak.UM F)
  let k := M.transpose.mulVec f
  let w := ![p 0 * T, p 1 * S, 0]
  obtain ⟨hp₂, hTrace⟩ := pure_cartan_data b hb GA GB F hf hAnn
  have hpN : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans axisZ_norm
  have hp : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    change p 2 = 0 at hp₂
    by_contra! hn
    simp [normSq3, dot3, hp₂, hn.1, hn.2] at hpN
  have hmN : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM F) _ _).trans master_y_norm
  have hpos : 0 < p 0 ^ 2 * T ^ 2 + p 1 ^ 2 * S ^ 2 := by
    rcases hp with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_pos (TwoAngleKak.sin_y_pos F)))
        (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_pos (TwoAngleKak.sin_x_pos F)))
  have hl : 0 < l := Real.sqrt_pos.mpr hpos
  have hLen : l ^ 2 = _ := Real.sq_sqrt hpos.le
  have hBasis := rotate_plane_basis F l hl.ne' hLen
  have hBack : M.mulVec k = f := by
    dsimp only [k]
    rw [Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM F)).2, Matrix.one_mulVec]
  have hLaws := case1b_middle_trace_laws b hb GA GB F H hf hh hAnn
  have hFrow (i : Fin 3) : dot3 f (pureRowProbe F i) = 0 :=
    (traceKernelLaw_eq_dot H b _).mp (hLaws i)
  have hrow (i : Fin 3) :
      dot3 k (cartanProbeRows (TwoAngleKak.cx F) (TwoAngleKak.cy F) p m i) = 0 := by
    rw [← blochRot_dot _ (TwoAngleKak.uM F), show (blochRot (TwoAngleKak.UM F)).mulVec k = f from hBack]
    exact hFrow i
  obtain ⟨hw, hU⟩ := dot3_span_of_transverse_rows F p m k hp hmN hTrace (hrow 1) (hrow 2)
  have hfU : dot3 f U = 0 := by
    change dot3 f (M.mulVec axisZ) = 0
    rw [← hBack, blochRot_dot _ (TwoAngleKak.uM F)]
    exact hU
  have hfE : dot3 f E = 0 := by
    have he : ![p 0 * T / l, p 1 * S / l, 0] = (1 / l) • w := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [w, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, fin3_vec_2]
    change dot3 f (M.mulVec ![p 0 * T / l, p 1 * S / l, 0]) = 0
    rw [he, Matrix.mulVec_smul, dot3_smul_right, ← hBack, blochRot_dot _ (TwoAngleKak.uM F), hw, mul_zero]
  have hfline : f = dot3 N f • N := by
    have he := cartan_basis_expansion _ hBasis f
    change f = dot3 E f • E + dot3 U f • U + dot3 N f • N at he
    simpa only [dot3_swap E, dot3_swap U, hfE, hfU, zero_smul, zero_add] using he
  have hN : dot3 N f ≠ 0 := by
    intro he
    have hzero : f = 0 := by simpa only [he, zero_smul] using hfline
    have hh := TwoAngleKak.weighted_axis_nonzero H b
    change normSq3 f ≠ 0 at hh
    apply hh
    simp [hzero, normSq3, dot3]
  have hfY : dot3 f axisY = 0 := by
    have hs := swap_genByLocal_annihilation GA GB _ hAnn
    rw [swapPathMatrix_omegaDiag] at hs
    have hH := case1b_probe_at_siteA b 1 zero_lt_one _ (by simpa only [mul_one] using hs _ (genByLocal_siteA hh))
    exact (traceKernelLaw_eq_dot H b axisY).mp (TwoAngleKak.case1b_data H b hH).2
  have hNY : dot3 N axisY = 0 := by
    rw [hfline, dot3_smul_left] at hfY
    exact (mul_eq_zero.mp hfY).resolve_left hN
  let γ := dot3 E axisY
  let η := dot3 U axisY
  have hY : axisY = γ • E + η • U := by
    have he := cartan_basis_expansion _ hBasis axisY
    change axisY = γ • E + η • U + dot3 N axisY • N at he
    simpa only [hNY, zero_smul, add_zero] using he
  have hUnit : γ ^ 2 + η ^ 2 = 1 := by
    have h := master_y_norm
    change dot3 axisY axisY = 1 at h
    rw [hY, dot3_add_left, dot3_smul_left, dot3_smul_left, dot3_add_right, dot3_add_right,
      dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right] at h
    have hEE : dot3 E E = 1 := hBasis 0 0
    have hEU : dot3 E U = 0 := hBasis 0 1
    have hUE : dot3 U E = 0 := hBasis 1 0
    have hUU : dot3 U U = 1 := hBasis 1 1
    rw [hEE, hEU, hUE, hUU] at h
    linear_combination h
  let L := purePlaneL F l γ η
  have hFrame : ∀ i j, dot3 (![axisY, L, N] i) (![axisY, L, N] j) = if i = j then 1 else 0 := by
    rw [hY]
    exact rotate_plane_in_plane E U N γ η hBasis hUnit
  have hNL : dot3 f L = 0 := by
    change dot3 f ((-η) • E + γ • U) = 0
    rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hfE, hfU, mul_zero, mul_zero, add_zero]
  refine ⟨⟨l,γ,η,hl,hLen,hUnit,hY,hNL,?_⟩⟩
  intro i
  have hnrow : dot3 N (pureRowProbe F i) = 0 := by
    have hr := hFrow i
    rw [hfline, dot3_smul_left] at hr
    exact (mul_eq_zero.mp hr).resolve_left hN
  have he := cartan_basis_expansion _ hFrame (pureRowProbe F i)
  change _ = _ + _ + dot3 N (pureRowProbe F i) • N at he
  simpa only [hnrow, zero_smul, add_zero] using he

private theorem pure_sandwich_contraction
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (j : Fin 2) :
    ∑ i : Fin 3, dot3 (pureEndWeight G i) ((blochRot (TwoAngleKak.UM H)).mulVec
      (outputRow (TwoAngleKak.cx H) (TwoAngleKak.cy H)
        ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
        ((blochRot (TwoAngleKak.VM H)).mulVec (pureRowProbe G i)) j)) = 0 := by
  let O := blochRot (TwoAngleKak.UM H)
  let r i := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec (O.mulVec (outputRow
    (TwoAngleKak.cx H) (TwoAngleKak.cy H) ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
    ((blochRot (TwoAngleKak.VM H)).mulVec (pureRowProbe G i)) j))
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  let C := Real.cos (2 * TwoAngleKak.cx G)
  let D := Real.cos (2 * TwoAngleKak.cy G)
  have he : S * T * r 0 2 - C * T * r 1 1 + S * D * r 2 0 = 0 := by
    rcases fin2_cases j with rfl | rfl
    · exact caseC_case1b_pure_end_sandwich_trace b hb GA GB hAa G H hg hh hAnn 1
    · exact caseC_case1b_pure_end_sandwich_trace b hb GA GB hAa G H hg hh hAnn 2
  have hDot (i : Fin 3) (z : Fin 3 → ℝ) :
      dot3 ((blochRot (TwoAngleKak.UM G)).mulVec z)
        (O.mulVec (outputRow (TwoAngleKak.cx H) (TwoAngleKak.cy H)
          ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
          ((blochRot (TwoAngleKak.VM H)).mulVec (pureRowProbe G i)) j)) = dot3 z (r i) := by
    rw [dot3_swap, cartan_dot_rotation _ (TwoAngleKak.uM G), dot3_swap]
  simp only [Fin.sum_univ_three, pureEndWeight, fin3_vec_0, fin3_vec_1, fin3_vec_2, dot3_smul_left]
  rw [hDot, hDot, hDot]
  change _ + _ + _ = 0
  simp only [dot3, axisZ, axisY, fin3_vec_0, fin3_vec_1, fin3_vec_2, zero_mul, one_mul, zero_add, add_zero]
  change r 0 2 + (-C / S) * r 1 1 + (D / T) * r 2 0 = 0
  have hs : S ≠ 0 := (TwoAngleKak.sin_x_pos G).ne'
  have ht : T ≠ 0 := (TwoAngleKak.sin_y_pos G).ne'
  field_simp [hs, ht]
  linear_combination he

private theorem pure_end_plane_rows (G : TwoAngleKak) (l : ℝ) (hl : l ≠ 0)
    (hp₂ : inputMatter G 2 = 0)
    (hp : inputMatter G 0 ^ 2 + inputMatter G 1 ^ 2 = 1)
    (hLaw : traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G) (inputMatter G)
      ((blochRot (TwoAngleKak.VM G)).mulVec axisY))
    (a p' q' : ℝ) :
    let p := inputMatter G 0
    let q := inputMatter G 1
    let S := Real.sin (2 * TwoAngleKak.cx G)
    let T := Real.sin (2 * TwoAngleKak.cy G)
    let C := Real.cos (2 * TwoAngleKak.cx G)
    let D := Real.cos (2 * TwoAngleKak.cy G)
    let A := D * p * p' + C * q * q'
    let R := C * q * p' - D * p * q'
    let R' := D * q * p' - C * p * q'
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    m 0 = a * p' * T → m 1 = a * q' * S → m 2 = a * R' →
    pureRowProbe G 0 = (l * a * A) • purePlaneE G l + (a * R) • outputAxis G ∧
    pureRowProbe G 1 = (l * a * p') • purePlaneE G l + (a * (C * p * R' - S ^ 2 * q')) • outputAxis G ∧
    pureRowProbe G 2 = (l * a * q') • purePlaneE G l + (a * (D * q * R' + T ^ 2 * p')) • outputAxis G := by
  intro p q S T C D A R R' m hm₀ hm₁ hm₂
  let w : Fin 3 → ℝ := ![p * T, q * S, 0]
  let rot := blochRot (TwoAngleKak.UM G)
  have hw : rot.mulVec w = l • purePlaneE G l := by
    rw [purePlaneE, ← Matrix.mulVec_smul]
    congr 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [w, p, q, S, T, Pi.smul_apply, smul_eq_mul, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero] <;>
      field_simp [hl]
  have hpVec : inputMatter G = ![p, q, 0] := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rfl
    · rfl
    · exact hp₂
  have hData := caseC_case1b_pure_cartan_rows (TwoAngleKak.cx G) (TwoAngleKak.cy G) p q m hp
    (by
      rw [hpVec] at hLaw
      exact hLaw)
  have hScale₀ := congrArg rot.mulVec hData.1
  have hScale₁ := congrArg rot.mulVec hData.2.1
  have hScale₂ := congrArg rot.mulVec hData.2.2
  have rotate (r s : ℝ) : rot.mulVec (r • w + s • axisZ) =
      (r * l) • purePlaneE G l + s • outputAxis G := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw, smul_smul]
    rfl
  have ht₀ : (S * T) • pureRowProbe G 0 =
      ((S * D * p * m 0 + T * C * q * m 1) * l) • purePlaneE G l +
        (S * C * q * m 0 - T * D * p * m 1) • outputAxis G := by
    change rot.mulVec ((S*T) • scalarRow _ _ ![p,q,0] m) = rot.mulVec (_ • w + _ • axisZ) at hScale₀
    rw [rotate, Matrix.mulVec_smul, ← hpVec] at hScale₀
    exact hScale₀
  have ht₁ : (S * T) • pureRowProbe G 1 =
      (S * m 0 * l) • purePlaneE G l + (S * T * (C * p * m 2 - S * m 1)) • outputAxis G := by
    change rot.mulVec ((S*T) • outputRow _ _ ![p,q,0] m 0) = rot.mulVec (_ • w + _ • axisZ) at hScale₁
    rw [rotate, Matrix.mulVec_smul, ← hpVec] at hScale₁
    exact hScale₁
  have ht₂ : (S * T) • pureRowProbe G 2 =
      (T * m 1 * l) • purePlaneE G l + (S * T * (D * q * m 2 + T * m 0)) • outputAxis G := by
    change rot.mulVec ((S*T) • outputRow _ _ ![p,q,0] m 1) = rot.mulVec (_ • w + _ • axisZ) at hScale₂
    rw [rotate, Matrix.mulVec_smul, ← hpVec] at hScale₂
    exact hScale₂
  have hST : S * T ≠ 0 := mul_ne_zero (TwoAngleKak.sin_x_pos G).ne' (TwoAngleKak.sin_y_pos G).ne'
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> apply mul_left_cancel₀ hST
  · have he := congrFun ht₀ i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he ⊢
    rw [hm₀, hm₁] at he
    dsimp only [A, R]
    linear_combination he
  · have he := congrFun ht₁ i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he ⊢
    rw [hm₀, hm₁, hm₂] at he
    linear_combination he
  · have he := congrFun ht₂ i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he ⊢
    rw [hm₀, hm₁, hm₂] at he
    linear_combination he

set_option maxHeartbeats 1200000 in
private theorem pure_cartan_pair_entries (G : TwoAngleKak) (l a p' q' : ℝ) (hl : 0 < l)
    (hp₂ : inputMatter G 2 = 0) (hp : inputMatter G 0 ^ 2 + inputMatter G 1 ^ 2 = 1)
    (hLaw : traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G) (inputMatter G)
      ((blochRot (TwoAngleKak.VM G)).mulVec axisY)) :
    let p := inputMatter G 0
    let q := inputMatter G 1
    let S := Real.sin (2 * TwoAngleKak.cx G)
    let T := Real.sin (2 * TwoAngleKak.cy G)
    let C := Real.cos (2 * TwoAngleKak.cx G)
    let D := Real.cos (2 * TwoAngleKak.cy G)
    let A := D * p * p' + C * q * q'
    let B := C * p * p' * T ^ 2 + D * q * q' * S ^ 2
    let R := C * q * p' - D * p * q'
    let R' := D * q * p' - C * p * q'
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    l ^ 2 = p ^ 2 * T ^ 2 + q ^ 2 * S ^ 2 →
    m 0 = a * p' * T → m 1 = a * q' * S → m 2 = a * R' →
    let E := purePlaneE G l
    let U := outputAxis G
    let N := purePlaneN G l
    let P := sandwichPair (pureEndWeight G) (pureRowProbe G)
    P E E = -(a * R) ∧ P U E = l * a * A ∧ P E U = l * a * A ∧ P U U = a * R ∧
    P N E = -(a * B) / (S * T) ∧ P N U = -(l * a * R') / (S * T) := by
  intro p q S T C D A B R R' m hL hm0 hm1 hm2 E U N P
  have ht : T ^ 2 + D ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hs : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hS : S ≠ 0 := (TwoAngleKak.sin_x_pos G).ne'
  have hT : T ≠ 0 := (TwoAngleKak.sin_y_pos G).ne'
  obtain ⟨h0,h1,h2⟩ := pure_end_plane_rows G l hl.ne' hp₂ hp hLaw a p' q' hm0 hm1 hm2
  change pureRowProbe G 0 = (l * a * A) • E + (a * R) • U at h0
  change pureRowProbe G 1 = (l * a * p') • E + (a * (C * p * R' - S ^ 2 * q')) • U at h1
  change pureRowProbe G 2 = (l * a * q') • E + (a * (D * q * R' + T ^ 2 * p')) • U at h2
  have hFrame := rotate_plane_basis G l hl.ne' hL
  have hEE : dot3 E E = 1 := hFrame 0 0
  have hEU : dot3 E U = 0 := hFrame 0 1
  have hUE : dot3 U E = 0 := hFrame 1 0
  have hUU : dot3 U U = 1 := hFrame 1 1
  let Q := blochRot (TwoAngleKak.UM G)
  let e : Fin 3 → ℝ := ![p*T/l,q*S/l,0]
  let n : Fin 3 → ℝ := ![-q*S/l,p*T/l,0]
  let X : Fin 3 → ℝ := ![1,0,0]
  have hWeights (i : Fin 3) (v : Fin 3 → ℝ) :
      dot3 (pureEndWeight G i) (Q.mulVec v) =
        (![dot3 axisZ v, (-C/S) * dot3 axisY v, (D/T) * dot3 X v] : Fin 3 → ℝ) i := by
    rcases fin3_cases i with rfl | rfl | rfl
    · change dot3 (Q.mulVec axisZ) (Q.mulVec v) = dot3 axisZ v
      exact blochRot_dot _ (TwoAngleKak.uM G) _ _
    · change dot3 ((-C/S) • Q.mulVec axisY) (Q.mulVec v) = (-C/S) * dot3 axisY v
      rw [dot3_smul_left, blochRot_dot _ (TwoAngleKak.uM G)]
    · change dot3 ((D/T) • Q.mulVec X) (Q.mulVec v) = (D/T) * dot3 X v
      rw [dot3_smul_left, blochRot_dot _ (TwoAngleKak.uM G)]
  have wtE (i : Fin 3) :
      dot3 (pureEndWeight G i) E = (![0, -C*q/l, D*p/l] : Fin 3 → ℝ) i := by
    change dot3 (pureEndWeight G i) (Q.mulVec e) = _
    rw [hWeights]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [e, X, axisY, axisZ, dot3, fin3_vec_2] <;>
      field_simp [hS,hT,hl.ne']
  have wtU (i : Fin 3) :
      dot3 (pureEndWeight G i) U = (![1, 0, 0] : Fin 3 → ℝ) i := by
    change dot3 (pureEndWeight G i) (Q.mulVec axisZ) = _
    rw [hWeights]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [X,axisY,axisZ,dot3,fin3_vec_2]
  have wtN (i : Fin 3) :
      dot3 (pureEndWeight G i) N = (![0, -C*p*T/(S*l), -D*q*S/(T*l)] : Fin 3 → ℝ) i := by
    change dot3 (pureEndWeight G i) (Q.mulVec n) = _
    rw [hWeights]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [n, X, axisY, axisZ, dot3, fin3_vec_2] <;>
      field_simp [hS,hT,hl.ne']
  have he0 : T ^ 2 - l ^ 2 + q ^ 2 * (D ^ 2 - C ^ 2) = 0 := by
    linear_combination -hL - T ^ 2 * hp + q ^ 2 * (ht - hs)
  have he1 : S ^ 2 - l ^ 2 - p ^ 2 * (D ^ 2 - C ^ 2) = 0 := by
    linear_combination -hL - S ^ 2 * hp + p ^ 2 * (hs - ht)
  have he2 : C ^ 2*p^2*T^2 + D^2*q^2*S^2 + S^2*T^2 = l^2 := by
    linear_combination -hL + p ^ 2 * T ^ 2 * hs + q ^ 2 * S ^ 2 * ht - (S*T)^2*hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [P, sandwichPair, Fin.sum_univ_three, wtE, wtU, wtN,
      fin3_vec_0, fin3_vec_1, fin3_vec_2, h0, h1, h2, dot3_add_left, dot3_smul_left,
      hEE, hEU, hUE, hUU, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
  · dsimp only [R]
    field_simp [hl.ne']
    ring
  · dsimp only [A, R']
    field_simp [hl.ne']
    linear_combination a*D*p*p' * he0 + a*C*q*q' * he1
  · dsimp only [B]
    field_simp [hl.ne',hS,hT]
    ring
  · field_simp [hl.ne',hS,hT]
    dsimp only [R']
    linear_combination -a * (D*q*p'-C*p*q') * he2


private theorem plane_sandwich_rotation
    (w v : Fin 3 → Fin 3 → ℝ) (E U N : Fin 3 → ℝ) (γ η α β χ ζ : ℝ)
    (h00 : sandwichPair w v E E = -β)
    (h10 : sandwichPair w v U E = α) (h01 : sandwichPair w v E U = α)
    (h11 : sandwichPair w v U U = β)
    (h20 : sandwichPair w v N E = χ) (h21 : sandwichPair w v N U = ζ) :
    let P := sandwichPair w v
    let Y := γ • E + η • U
    let L := (-η) • E + γ • U
    P Y Y = (η ^ 2 - γ ^ 2) * β + 2 * γ * η * α ∧
    P Y L = 2 * γ * η * β + (γ ^ 2 - η ^ 2) * α ∧
    P L Y = P Y L ∧ P L L = -P Y Y ∧
    P N Y = γ * χ + η * ζ ∧ P N L = -η * χ + γ * ζ := by
  intro P Y L
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Y, L, P, sandwichPair_add_left, sandwichPair_add_right,
      sandwichPair_smul_left, sandwichPair_smul_right, h00,h01,h10,h11,h20,h21] <;> ring

private theorem pure_sandwich_normalization
    (S T l a A B R R' γ η μ : ℝ) (hS : S ≠ 0) (hT : T ≠ 0) (ha : a ≠ 0)
    (hUnit : γ ^ 2 + η ^ 2 = 1) (hη : l * η = γ * R) :
    let α := l * a * A
    let β := a * R
    let χ := -(a * B) / (S * T)
    let ζ := -(l * a * R') / (S * T)
    γ * χ + η * ζ = -μ * (2 * γ * η * β + (γ ^ 2 - η ^ 2) * α) →
    -η * χ + γ * ζ = μ * ((η ^ 2 - γ ^ 2) * β + 2 * γ * η * α) →
    B * l = μ * (S * T) * γ * (l ^ 2 * A + R ^ 2) ∧
    R' * l = μ * (S * T) * γ * R * (1 - A) := by
  intro α β χ ζ hNY hNL
  have hχ : χ = -μ * (γ * α + η * β) := by
    linear_combination γ * hNY - η * hNL - (χ + μ * (γ * α + η * β)) * hUnit
  have hζ : ζ = μ * (-γ * β + η * α) := by
    linear_combination η * hNY + γ * hNL - (ζ - μ * (-γ * β + η * α)) * hUnit
  dsimp only [χ,ζ,α,β] at hχ hζ
  field_simp [hS,hT] at hχ hζ
  constructor
  · apply mul_left_cancel₀ ha
    linear_combination -l*a*hχ + μ*(S*T)*a*R*hη
  · apply mul_left_cancel₀ ha
    linear_combination -a*hζ - μ*(S*T)*a*A*hη

private theorem pure_adjoint_inputMatter (G : TwoAngleKak) :
    inputMatter (TwoAngleKak.adj (TwoAngleKak.adj G)) = inputMatter G := by
  have hZ : pauliZᴴ = pauliZ := pauliZ_herm.eq
  change (blochRot (pauliZ * ((TwoAngleKak.VA G)ᴴ * pauliZ)ᴴ)).mulVec axisZ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]

private theorem plane_shadow_coordinates {G H : TwoAngleKak} {b : ℝ} (P : PurePlane G H b) :
    (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY =
      ![P.γ * inputMatter G 0 * Real.sin (2 * TwoAngleKak.cy G) / P.l,
        P.γ * inputMatter G 1 * Real.sin (2 * TwoAngleKak.cx G) / P.l, P.η] := by
  let Q := blochRot (TwoAngleKak.UM G)ᴴ
  have hAux (v : Fin 3 → ℝ) : Q.mulVec ((blochRot (TwoAngleKak.UM G)).mulVec v) = v := by
    dsimp only [Q]
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal _ (TwoAngleKak.uM G)).1,
      Matrix.one_mulVec]
  have h := congrArg Q.mulVec P.shadow
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h
  change Q.mulVec axisY = P.γ • Q.mulVec ((blochRot (TwoAngleKak.UM G)).mulVec
    ![inputMatter G 0 * Real.sin (2 * TwoAngleKak.cy G) / P.l,
      inputMatter G 1 * Real.sin (2 * TwoAngleKak.cx G) / P.l, 0]) +
    P.η • Q.mulVec ((blochRot (TwoAngleKak.UM G)).mulVec axisZ) at h
  rw [hAux, hAux] at h
  rw [h]
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [axisZ, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc, fin3_vec_2]

private theorem pure_plane_gamma_eq {G H : TwoAngleKak} {b : ℝ} (P : PurePlane G H b)
    (q₂ : inputMatter (TwoAngleKak.adj G) 2 = 0)
    (hTrace : traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G)
      (inputMatter (TwoAngleKak.adj G)) ((blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY)) :
    let C := Real.cos (2 * TwoAngleKak.cx G)
    let D := Real.cos (2 * TwoAngleKak.cy G)
    let p := inputMatter G
    let q := outputMatter G
    let R := C * p 1 * q 0 - D * p 0 * q 1
    P.l * P.η = P.γ * R ∧ P.γ ^ 2 * (P.l ^ 2 + R ^ 2) = P.l ^ 2 ∧ P.γ ≠ 0 := by
  intro C D p q R
  let S := Real.sin (2 * TwoAngleKak.cx G)
  let T := Real.sin (2 * TwoAngleKak.cy G)
  have hS : S ≠ 0 := (TwoAngleKak.sin_x_pos G).ne'
  have hT : T ≠ 0 := (TwoAngleKak.sin_y_pos G).ne'
  have he := adj_matter_axis G q₂
  change inputMatter (TwoAngleKak.adj G) = -q at he
  change ((blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY) 2 * S * T +
    inputMatter (TwoAngleKak.adj G) 0 * ((blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY) 1 * C * T -
    inputMatter (TwoAngleKak.adj G) 1 * ((blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY) 0 * S * D = 0 at hTrace
  rw [he, plane_shadow_coordinates P] at hTrace
  simp only [Pi.neg_apply, fin3_vec_0, fin3_vec_1, fin3_vec_2] at hTrace
  have hη : P.l * P.η = P.γ * R := by
    apply mul_left_cancel₀ (mul_ne_zero hS hT)
    field_simp [P.pos.ne'] at hTrace
    dsimp only [R]
    linear_combination hTrace
  have hNorm : P.γ ^ 2 * (P.l ^ 2 + R ^ 2) = P.l ^ 2 := by
    have he := congrArg (fun x : ℝ => x ^ 2) hη
    dsimp only at he
    linear_combination P.l ^ 2 * P.gamma_eta_sq - he
  refine ⟨hη, hNorm, fun he => ?_⟩
  exact (pow_ne_zero 2 P.pos.ne') (by simpa [he] using hNorm.symm)

private theorem master_adj_adj (G : TwoAngleKak) : TwoAngleKak.adj (TwoAngleKak.adj G) = G := by
  have hZ : pauliZᴴ = pauliZ := pauliZ_herm.eq
  cases G
  simp only [TwoAngleKak.adj, neg_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hZ, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
  congr 1
  rw [← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]

set_option maxHeartbeats 3000000 in
private theorem actual_pure_sandwich
    (b : ℝ) (hb : 0 < b) (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (M : MiddleCartan H) (P : PurePlane G H b) (P' : PurePlane (TwoAngleKak.adj G) H b)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (hRev : dot3 (TwoAngleKak.weightedTraceAxis (TwoAngleKak.adj G) 1) (inputAxis H) = 0) :
    let p := inputMatter G
    let q := outputMatter G
    let S := Real.sin (2 * TwoAngleKak.cx G)
    let T := Real.sin (2 * TwoAngleKak.cy G)
    let C := Real.cos (2 * TwoAngleKak.cx G)
    let D := Real.cos (2 * TwoAngleKak.cy G)
    let A := D * p 0 * q 0 + C * p 1 * q 1
    let B := C * p 0 * q 0 * T^2 + D * p 1 * q 1 * S^2
    let R := C * p 1 * q 0 - D * p 0 * q 1
    let R' := D * p 1 * q 0 - C * p 0 * q 1
    ∃ μ ν : ℝ, b ^ 2 = μ ^ 2 - 2 * μ * ν ∧
      μ ^ 2 = ((b * M.δ * M.σ * M.ε - b * M.c) / M.k) ^ 2 ∧
      B * P.l = μ * (S * T) * P.γ * (P.l ^ 2 * A + R ^ 2) ∧
      R' * P.l = μ * (S * T) * P.γ * R * (1 - A) ∧
      ν * (S * T) * P.l = P.γ * B := by
  intro p q S T C D A B R R'
  let G' := TwoAngleKak.adj G
  let F := TwoAngleKak.weightedTraceAxis G' 1
  let E := purePlaneE G P.l
  let U := outputAxis G
  let N := purePlaneN G P.l
  let L := purePlaneL G P.l P.γ P.η
  let Z := inputAxis H
  let K := sandwichPair (pureEndWeight G) (pureRowProbe G)
  let a := -P'.γ / P'.l
  have hS : S ≠ 0 := (TwoAngleKak.sin_x_pos G).ne'
  have hT : T ≠ 0 := (TwoAngleKak.sin_y_pos G).ne'
  have hg' : TwoAngleKak.gate G' ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
  obtain ⟨hp₂, ht⟩ := pure_cartan_data b hb GA GB G hg hAnn
  obtain ⟨hq₂, ht'⟩ := pure_cartan_data b hb GA GB G' hg' hAnn
  have hp : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have he : normSq3 p = 1 := (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
    change p 2 = 0 at hp₂
    simpa only [normSq3, dot3, hp₂, mul_zero, add_zero, pow_two] using he
  have hq : inputMatter G' = -q := adj_matter_axis G hq₂
  have hp' : outputMatter G' = -p := by
    have hp₂' : inputMatter (TwoAngleKak.adj G') 2 = 0 := by rw [pure_adjoint_inputMatter]; exact hp₂
    have he := adj_matter_axis G' hp₂'
    change inputMatter (TwoAngleKak.adj G') = -outputMatter G' at he
    rw [pure_adjoint_inputMatter] at he
    simpa only [neg_neg] using (congrArg Neg.neg he).symm
  obtain ⟨hη, _, _⟩ := pure_plane_gamma_eq P hq₂ ht'
  have ht'' : traceKernelLaw (TwoAngleKak.cx G') (TwoAngleKak.cy G')
      (inputMatter (TwoAngleKak.adj G')) ((blochRot (TwoAngleKak.UM G')ᴴ).mulVec axisY) := by
    change traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G)
        (inputMatter (TwoAngleKak.adj G')) ((blochRot (TwoAngleKak.VM G)ᴴᴴ).mulVec axisY)
    rw [pure_adjoint_inputMatter, Matrix.conjTranspose_conjTranspose]
    exact ht
  obtain ⟨hη', _, hγ'⟩ :=
    pure_plane_gamma_eq P' (by rw [pure_adjoint_inputMatter]; exact hp₂) ht''
  change P.l * P.η = P.γ * R at hη
  have hR' : P'.l * P'.η = -P'.γ * R' := by
    change P'.l * P'.η = P'.γ *
      (C * inputMatter G' 1 * outputMatter G' 0 - D * inputMatter G' 0 * outputMatter G' 1) at hη'
    rw [hq, hp', Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply] at hη'
    dsimp only [R']
    linear_combination hη'
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hγ') P'.pos.ne'
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  have hm : m = ![a * q 0 * T, a * q 1 * S, a * R'] := by
    have he := plane_shadow_coordinates P'
    change (blochRot (TwoAngleKak.VM G)ᴴᴴ).mulVec axisY =
      ![P'.γ * inputMatter G' 0 * T / P'.l, P'.γ * inputMatter G' 1 * S / P'.l, P'.η] at he
    rw [Matrix.conjTranspose_conjTranspose, hq, Pi.neg_apply, Pi.neg_apply] at he
    change m = _ at he
    rw [he]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp only [fin3_vec_0, fin3_vec_1, fin3_vec_2] <;>
      dsimp only [a] <;> field_simp [P'.pos.ne']
    linear_combination hR'
  obtain ⟨h00,h10,h01,h11,h20,h21⟩ := pure_cartan_pair_entries G P.l a (q 0) (q 1) P.pos hp₂ hp ht
    P.length_sq (congrFun hm 0) (congrFun hm 1) (congrFun hm 2)
  change K E E = -(a * R) at h00
  change K U E = P.l * a * A at h10
  change K E U = P.l * a * A at h01
  change K U U = a * R at h11
  change K N E = -(a * B) / (S * T) at h20
  change K N U = -(P.l * a * R') / (S * T) at h21
  have hRotation := plane_sandwich_rotation _ _ E U N P.γ P.η _ _ _ _ h00 h10 h01 h11 h20 h21
  change K (P.γ • E + P.η • U) (P.γ • E + P.η • U) = _ ∧
    K (P.γ • E + P.η • U) L = _ ∧ K L (P.γ • E + P.η • U) = K (P.γ • E + P.η • U) L ∧
    K L L = -K (P.γ • E + P.η • U) (P.γ • E + P.η • U) ∧
    K N (P.γ • E + P.η • U) = _ ∧ K N L = _ at hRotation
  rw [← show axisY = P.γ • E + P.η • U from P.shadow] at hRotation
  obtain ⟨hYY,hYL,hLY,hLL,hNY,hNL⟩ := hRotation
  have hFrame : ∀ i j, dot3 (![axisY, L, N] i) (![axisY, L, N] j) = if i = j then 1 else 0 := by
    rw [P.shadow]
    exact rotate_plane_in_plane _ _ _ _ _ (rotate_plane_basis G P.l P.pos.ne' P.length_sq) P.gamma_eta_sq
  obtain ⟨μ,ν,hNY',hNL',hBias,hMu,hZNe,hNu,hZ⟩ :=
    middle_sandwich_response b H M (pureEndWeight G) (pureRowProbe G) L N hFrame P.row_expansion
      ((traceKernelLaw_eq_dot H b L).mpr P.kernel_l)
      (case1b_middle_trace_laws b hb GA GB G H hg hh hAnn)
      (pure_sandwich_contraction b hb GA GB hAa G H hg hh hAnn) hLY hLL
  change K N axisY = -μ * K axisY L at hNY'
  change K N L = μ * K axisY axisY at hNL'
  rw [hNY,hYL] at hNY'
  rw [hNL,hYY] at hNL'
  obtain ⟨hDiag,hCross⟩ := pure_sandwich_normalization S T P.l a A B R R' P.γ P.η μ hS hT ha
    P.gamma_eta_sq hη hNY' hNL'
  refine ⟨μ,ν,hBias,hMu,hDiag,hCross,?_⟩
  have hFY : dot3 F axisY = 0 := by
    apply (traceKernelLaw_eq_dot G' 1 axisY).mp
    simpa only [one_smul] using ht'
  have hFU : dot3 F U = S * T := by
    have he := weightedTraceAxis_dot_input G' 1
    rw [adj_inputAxis] at he
    exact he
  have hFL : P.γ * dot3 F L = S * T := by
    rw [P.shadow, dot3_add_right, dot3_smul_right, dot3_smul_right] at hFY
    change P.γ * dot3 F E + P.η * dot3 F U = 0 at hFY
    have he : dot3 F L = -P.η * dot3 F E + P.γ * dot3 F U := by
      change dot3 F ((-P.η) • E + P.γ • U) = _
      rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
    linear_combination P.γ * he - P.η * hFY + hFU + dot3 F U * P.gamma_eta_sq
  have hFN : dot3 F N = -B / P.l := by
    let O := blochRot (TwoAngleKak.UM G)
    have hF : F = O.mulVec ![q 1 * S * D, -q 0 * C * T, S * T] := by
      unfold F TwoAngleKak.weightedTraceAxis
      change (blochRot (TwoAngleKak.UM G)ᴴᴴ).mulVec ![-1 * inputMatter G' 1 * S * D,
        1 * inputMatter G' 0 * C * T, S * T] = _
      rw [Matrix.conjTranspose_conjTranspose, hq, Pi.neg_apply, Pi.neg_apply]
      congr 1
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3_vec_2]
    rw [hF]
    change dot3 (O.mulVec ![q 1 * S * D, -q 0 * C * T, S * T])
      (O.mulVec ![-p 1 * S / P.l, p 0 * T / P.l, 0]) = _
    rw [blochRot_dot _ (TwoAngleKak.uM G)]
    simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero, add_zero]
    dsimp only [B]
    field_simp [P.pos.ne']
    ring
  change dot3 F Z = 0 at hRev
  change ν = dot3 Z L / dot3 Z N at hNu
  change Z = dot3 Z L • L + dot3 Z N • N at hZ
  rw [hZ, dot3_add_right, dot3_smul_right, dot3_smul_right, hFN] at hRev
  have hEq : dot3 Z L * dot3 F L = (dot3 Z N * B) / P.l := by
    rw [mul_div_assoc]
    linear_combination hRev
  have hMul := (eq_div_iff P.pos.ne').mp hEq
  change dot3 Z N ≠ 0 at hZNe
  rw [hNu, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hZNe]
  linear_combination P.γ * hMul - (dot3 Z L * P.l) * hFL

open private TwoAngleKak.case1b_mixed_corr_direction from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

set_option maxHeartbeats 2000000 in
private theorem pure_mixed_planar_frames
    (b : ℝ) (hb : 0 < b ∧ b < 1) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ u v : Fin 3 → ℝ, HasTwoAngleCartanAxes g u v ∧
      dot3 axisY u = 0 ∧ dot3 axisY v = 0 := by
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hSwap' : ∀ W, GenByLocal GB GA W →
      partialTraceRight (W * (omegaDiag b 1 (b * 1) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    simpa only [mul_one] using hSwap
  have hYnorm : normSq3 axisY = 1 := by norm_num [normSq3, dot3, axisY, fin3_vec_2]
  have hProbe := case1b_probe_at_siteA 1 b hb.1 g
    (by simpa only [one_mul] using hAnn _ (genByLocal_siteA hg))
  obtain ⟨G, rfl, _, _⟩ := TwoAngleKak.exists_of_annihilation g hgU hgC _ _ hYnorm hProbe
  obtain ⟨H, rfl, hpH, hmH, hnH, hoH, hwH, hAlign, hShape⟩ :=
    mixed_cartan_frame b 1 hb zero_lt_one GB GA hBa h _ hh hg hhU hgU hhC hgC hSwap'
  obtain ⟨M⟩ := middle_cartan_shape H hpH hmH hoH hAlign hwH hShape
  let G' := TwoAngleKak.adj G
  have hg' : TwoAngleKak.gate G' ∈ GA := by rw [TwoAngleKak.adj_gate]; exact hAa _ hg
  obtain ⟨P⟩ := pure_plane_exists b hb.1 GA GB G H hg hh hAnn
  obtain ⟨P'⟩ := pure_plane_exists b hb.1 GA GB G' H hg' hh hAnn
  have P'' : PurePlane (TwoAngleKak.adj G') H b := by
    rw [show TwoAngleKak.adj G' = G from master_adj_adj G]
    exact P
  have hReverse (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA) :
      dot3 (TwoAngleKak.weightedTraceAxis F 1) (inputAxis H) = 0 := by
    have h := (TwoAngleKak.case1b_mixed_corr_direction H F b 1 hb.1 zero_lt_one
      (case1b_probe_at_siteA b 1 zero_lt_one _ (hSwap' _ (genByLocal_siteA hh)))
      (case1b_probe_at_siteA 1 b hb.1 _ (by simpa only [one_mul] using hAnn _ (genByLocal_siteA hf)))
      hmH hnH (hSwap' _ (GenByLocal.mul_siteB hf (genByLocal_siteA hh)))).2.1
    change dot3 (TwoAngleKak.weightedTraceAxis F 1) (outputAxis H) = 0 at h
    rcases hAlign with he | he
    · rwa [he]
    · rw [he, show -(outputAxis H) = (-1 : ℝ) • outputAxis H by simp, dot3_smul_right, h, mul_zero]
  obtain ⟨μ,ν,hBias,hμ,hDiag,hCross,hν⟩ :=
    actual_pure_sandwich b hb.1 GA GB hAa G H hg hh M P P' hAnn (hReverse G' hg')
  obtain ⟨μ',_,_,hμ',_,hCross',_⟩ :=
    actual_pure_sandwich b hb.1 GA GB hAa G' H hg' hh M P' P'' hAnn
      (by rw [show TwoAngleKak.adj G' = G from master_adj_adj G]; exact hReverse G hg)
  obtain ⟨hp₂,ht⟩ := pure_cartan_data b hb.1 GA GB G hg hAnn
  obtain ⟨hq₂,ht'⟩ := pure_cartan_data b hb.1 GA GB G' hg' hAnn
  have hd : TwoAngleKak.adj G' = G := master_adj_adj G
  have hq : inputMatter G' = -outputMatter G := adj_matter_axis G hq₂
  have hp' : outputMatter G' = -inputMatter G := by
    have h := adj_matter_axis G' (by rwa [hd])
    change inputMatter (TwoAngleKak.adj G') = -outputMatter G' at h
    rw [hd] at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  obtain ⟨hEta,hNorm,_⟩ := pure_plane_gamma_eq P hq₂ ht'
  have ht'' : traceKernelLaw (TwoAngleKak.cx G') (TwoAngleKak.cy G')
      (inputMatter (TwoAngleKak.adj G')) ((blochRot (TwoAngleKak.UM G')ᴴ).mulVec axisY) := by
    change traceKernelLaw (TwoAngleKak.cx G) (TwoAngleKak.cy G)
      (inputMatter (TwoAngleKak.adj G')) ((blochRot (TwoAngleKak.VM G)ᴴᴴ).mulVec axisY)
    rw [hd, Matrix.conjTranspose_conjTranspose]
    exact ht
  obtain ⟨hEta',hNorm',_⟩ := pure_plane_gamma_eq P' (by rwa [hd]) ht''
  let p := inputMatter G
  let q := outputMatter G
  let x := 2 * TwoAngleKak.cx G
  let y := 2 * TwoAngleKak.cy G
  let C := Real.cos x
  let D := Real.cos y
  let S := Real.sin x
  let T := Real.sin y
  let A := D * p 0 * q 0 + C * p 1 * q 1
  let R := C * p 1 * q 0 - D * p 0 * q 1
  let R' := D * p 1 * q 0 - C * p 0 * q 1
  have hLen' : P'.l ^ 2 = q 0 ^ 2 * T ^ 2 + q 1 ^ 2 * S ^ 2 := by
    have h := P'.length_sq
    change P'.l ^ 2 = inputMatter G' 0 ^ 2 * T ^ 2 + inputMatter G' 1 ^ 2 * S ^ 2 at h
    simpa only [hq, Pi.neg_apply, neg_sq] using h
  have hUnit (F : TwoAngleKak) (h₂ : inputMatter F 2 = 0) :
      inputMatter F 0 ^ 2 + inputMatter F 1 ^ 2 = 1 := by
    have h := (blochRot_dot _ (TwoAngleKak.vA F) axisZ axisZ).trans axisZ_norm
    change normSq3 (inputMatter F) = 1 at h
    simpa only [normSq3, dot3, h₂, mul_zero, add_zero, pow_two] using h
  have hUnit' : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    simpa only [hq, Pi.neg_apply, neg_sq] using hUnit G' hq₂
  have hy : 0 < y := mul_pos (by norm_num) (TwoAngleKak.cy_pos G)
  have hyx : y ≤ x := mul_le_mul_of_nonneg_left (TwoAngleKak.cy_le G) (by norm_num)
  have hx : x ≤ Real.pi / 2 := by
    dsimp only [x]
    linarith [TwoAngleKak.cx_le G]
  have hC : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
  have hCD : C ≤ D := Real.cos_le_cos_of_nonneg_of_le_pi hy.le (by linarith [Real.pi_pos]) hyx
  have hD : D < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (hyx.trans hx) hy
  have hA' : D * inputMatter G' 0 * outputMatter G' 0 + C * inputMatter G' 1 * outputMatter G' 1 = A := by
    rw [hq,hp']
    simp only [Pi.neg_apply]
    dsimp only [A,p,q]
    ring
  have hRot' : C * inputMatter G' 1 * outputMatter G' 0 - D * inputMatter G' 0 * outputMatter G' 1 = -R' := by
    rw [hq,hp']
    simp only [Pi.neg_apply]
    dsimp only [R',p,q]
    ring
  have hRot : D * inputMatter G' 1 * outputMatter G' 0 - C * inputMatter G' 0 * outputMatter G' 1 = -R := by
    rw [hq,hp']
    simp only [Pi.neg_apply]
    dsimp only [R,p,q]
    ring
  change P.l * P.η = P.γ * R at hEta
  change P'.l * P'.η = P'.γ * _ at hEta'
  change P'.γ ^ 2 * (P'.l ^ 2 + (C * inputMatter G' 1 * outputMatter G' 0 -
    D * inputMatter G' 0 * outputMatter G' 1) ^ 2) = P'.l ^ 2 at hNorm'
  rw [hRot'] at hNorm'
  change P'.l * P'.η = P'.γ * (C * inputMatter G' 1 * outputMatter G' 0 -
    D * inputMatter G' 0 * outputMatter G' 1) at hEta'
  rw [hRot'] at hEta'
  change (_ : ℝ) = ((b * M.δ * M.σ * M.ε - b * M.c) / M.k) ^ 2 at hμ hμ'
  change (D * inputMatter G' 1 * outputMatter G' 0 - C * inputMatter G' 0 * outputMatter G' 1) * P'.l =
    μ' * (S * T) * P'.γ * (C * inputMatter G' 1 * outputMatter G' 0 -
      D * inputMatter G' 0 * outputMatter G' 1) *
      (1 - (D * inputMatter G' 0 * outputMatter G' 0 + C * inputMatter G' 1 * outputMatter G' 1)) at hCross'
  rw [hRot,hRot',hA'] at hCross'
  have hCross'' : R * P'.l = -(μ' * (S * T) * (-P'.γ)) * R' * (1 - A) := by
    linear_combination -hCross'
  obtain ⟨hZero,hZero'⟩ :=
    caseC_case1b_pure_sandwich_scalar_return b C D S T (p 0) (p 1) (q 0) (q 1) μ μ' ν
      P.l P'.l P.γ (-P'.γ) hb hC hCD hD (TwoAngleKak.sin_x_pos G).ne'
      (TwoAngleKak.sin_y_pos G).ne' (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
      (hUnit G hp₂) hUnit' P.pos P'.pos P.length_sq hLen' hBias (hμ'.trans hμ.symm)
      hNorm (by simpa only [neg_sq] using hNorm') hDiag hCross hCross'' hν
  change R = 0 at hZero
  change R' = 0 at hZero'
  have hEta₀ : P.η = 0 := by rw [hZero,mul_zero] at hEta; exact (mul_eq_zero.mp hEta).resolve_left P.pos.ne'
  have hEta₀' : P'.η = 0 := by
    rw [hZero',neg_zero,mul_zero] at hEta'
    exact (mul_eq_zero.mp hEta').resolve_left P'.pos.ne'
  have out (F : TwoAngleKak) (Q : PurePlane F H b) (he : Q.η = 0) :
      dot3 axisY (outputAxis F) = 0 := by
    rw [← adj_inputAxis]
    change dot3 axisY ((blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))ᴴ).mulVec axisZ) = 0
    rw [dot_axisZ_eq]
    change (blochRot (TwoAngleKak.UM F)ᴴ).mulVec axisY 2 = 0
    rw [plane_shadow_coordinates Q]
    exact he
  exact ⟨inputAxis G, outputAxis G, cartan_axes G, by simpa only [adj_outputAxis] using out G' P' hEta₀',
    out G P hEta₀⟩

/-- Case 1b PPT for every generated word at a product path state with two positive biases. -/
theorem caseC_case1b_ppt
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b))) :
    D2MatterPpt (omegaDiag a b (a * b)) := by
  refine caseC_case1b_ppt_of_pureMixed ?_ a b ha hb hPSD hSep
  intro t ht ht' hPSD' hSep' GA GB hAu hAm hAa hBu hBm hBa hAnn W hW ρ hρ
  apply caseC_case1b_pureMixed_ppt_of_planar_axes t ⟨ht,ht'⟩ hPSD' hSep'
    GA GB hAu hAm hAa hBu hBm hBa _ hAnn W hW ρ hρ
  rintro ⟨h,hh,hhC⟩ g hg hgC
  exact pure_mixed_planar_frames t ⟨ht,ht'⟩ GA GB hAa hBa
    g h hg hh (hAu g hg) (hBu h hh) hgC hhC hAnn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Master
