import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final

open HeadlineShadowGQuantumB2R12PairsD2
open HeadlineShadowGQuantumB2R12PairsD2Close
open HeadlineShadowGQuantumB2R12PairsD2Finish
open HeadlineShadowGQuantumB2R12PairsD2Complete
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private swapPathMatrix_omegaDiag swap_genByLocal_annihilation
  d2MatterPpt_of_swap omegaDiag_product from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private abbrev Gate := CMatrix (Qubit × Qubit) (Qubit × Qubit)

private theorem diag_swap (a b c : ℝ)
    (h : D2MatterPpt (omegaDiag b a c)) :
    D2MatterPpt (omegaDiag a b c) := by
  apply d2MatterPpt_of_swap
  rwa [swapPathMatrix_omegaDiag]

private theorem diag_swap_psd {a b c : ℝ} (h : (omegaDiag a b c).PosSemidef) :
    (omegaDiag b a c).PosSemidef := by
  rw [← swapPathMatrix_omegaDiag]
  exact h.submatrix (Equiv.prodComm Qubit Qubit)

private theorem diag_swap_sep {a b c : ℝ} (h : IsPSDProductSum (omegaDiag a b c)) :
    IsPSDProductSum (omegaDiag b a c) := by
  rw [← swapPathMatrix_omegaDiag]
  exact isPSDProductSum_swap h

/-- Extend the checked Case 1b results to arbitrary alphabets once the
pure–mixed opposite Case C branch is discharged. -/
theorem caseC_case1b_ppt_of_pureMixed
    (pureMixed : ∀ b : ℝ, 0 < b → b < 1 →
      (omegaDiag 1 b b).PosSemidef → IsPSDProductSum (omegaDiag 1 b b) →
      D2MatterPpt (omegaDiag 1 b b))
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b))) :
    D2MatterPpt (omegaDiag a b (a * b)) := by
  rcases lt_or_eq_of_le ha.2 with ha' | rfl
  · rcases lt_or_eq_of_le hb.2 with hb' | rfl
    · exact caseC_case1b_mixed_ppt a b ⟨ha.1, ha'⟩ ⟨hb.1, hb'⟩ hPSD hSep
    · rw [mul_one] at hPSD hSep ⊢
      exact diag_swap a 1 a (pureMixed a ha.1 ha' (diag_swap_psd hPSD) (diag_swap_sep hSep))
  · rw [one_mul] at hPSD hSep ⊢
    rcases lt_or_eq_of_le hb.2 with hb' | rfl
    · exact pureMixed b hb.1 hb' hPSD hSep
    · intro GA GB hAu _ _ hBu _ _ hAnn W hW ρ hρ
      exact case1b_pure_pure_genByLocal_ppt GA GB hAu hBu hAnn W hW ρ hρ

/-- All-word Case 1b PPT with a Case A/B alphabet on at least one arm,
including the pure–mixed boundary. -/
theorem caseC_case1b_ppt_of_caseAB_arm
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b)))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAB : (∀ g ∈ GA, IsCaseAB g) ∨ (∀ h ∈ GB, IsCaseAB h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b (a * b) ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · exact caseAB_case1b_ppt GA GB hAu hAm hAa hA hBu hBm hBa hB a b ha hb _
        hPSD hSep (omegaDiag_product a b) hAnn W hW ρ hρ
    · obtain ⟨h, hh⟩ := not_forall.mp hB
      have hh' : h ∈ GB ∧ ¬ IsCaseAB h := by simpa only [Classical.not_imp] using hh
      apply ppt_of_swap_sites GA GB _ _ W hW ρ hρ
      rw [swapPathMatrix_omegaDiag, mul_comm a b]
      have hAnn' := swap_genByLocal_annihilation GA GB _ hAnn
      rw [swapPathMatrix_omegaDiag, mul_comm a b] at hAnn'
      have hPSD' := diag_swap_psd hPSD
      have hSep' := diag_swap_sep hSep
      rw [mul_comm a b] at hPSD' hSep'
      exact caseC_case1b_caseAB_ppt GB GA hBu hBa hAu hAm hAa hA b a hb.1 ha.1 _
        hPSD' hSep' (by simp only [omegaDiag, Matrix.one_kronecker_one, one_div])
        hAnn' h hh'.1 hh'.2
  · obtain ⟨g, hg⟩ := not_forall.mp hA
    have hg' : g ∈ GA ∧ ¬ IsCaseAB g := by simpa only [Classical.not_imp] using hg
    exact caseC_case1b_caseAB_ppt GA GB hAu hAa hBu hBm hBa (hAB.resolve_left hA) a b ha.1 hb.1 _
      hPSD hSep (by simp only [omegaDiag, Matrix.one_kronecker_one, one_div])
      hAnn g hg'.1 hg'.2 W hW ρ hρ

private theorem omegaDiag_reduced_b_zero (a c : ℝ) :
    omegaDiag a 0 c = (1 / 4 : ℂ) • ((1 : CMatrix Path Path) +
      (a : ℂ) • (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) +
      (c : ℂ) • (pauliZ ⊗ₖ pauliZ)) := by
  simp only [omegaDiag, Matrix.one_kronecker_one, Complex.ofReal_zero, zero_smul, add_zero, one_div]

/-- All-word Case 2b PPT with a Case A/B alphabet and a positive bias
on that arm, with arbitrary correlation sign and arbitrary opposite bias. -/
theorem caseC_case2b_ppt_of_biased_caseAB_arm
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAB : (0 < a ∧ ∀ g ∈ GA, IsCaseAB g) ∨ (0 < b ∧ ∀ h ∈ GB, IsCaseAB h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · apply caseAB_case2b_ppt GA GB hAu hAm hAa hA hBu hBm hBa hB
        a b c ha hb (hAB.imp And.left And.left) hc _ hPSD hSep
      · simp only [omegaDiag, Matrix.one_kronecker_one, one_div]
      · exact hAnn
      · exact hW
      · exact hρ
    · obtain ⟨h, hh⟩ := not_forall.mp hB
      have hh' : h ∈ GB ∧ ¬ IsCaseAB h := by simpa only [Classical.not_imp] using hh
      have ha' : 0 < a := (hAB.resolve_right (fun h => hB h.2)).1
      apply ppt_of_swap_sites GA GB _ _ W hW ρ hρ
      rw [swapPathMatrix_omegaDiag]
      have hAnn' := swap_genByLocal_annihilation GA GB _ hAnn
      rw [swapPathMatrix_omegaDiag] at hAnn'
      exact caseC_case2b_caseAB_biased_ppt b a c ha' (by rwa [mul_comm b a])
        (diag_swap_psd hPSD) (diag_swap_sep hSep) GB GA hBa hAu hAm hAa hA
        h hh'.1 (hBu h hh'.1) hh'.2 hAnn'
  · obtain ⟨g, hg⟩ := not_forall.mp hA
    have hg' : g ∈ GA ∧ ¬ IsCaseAB g := by simpa only [Classical.not_imp] using hg
    obtain ⟨hb', hB⟩ := hAB.resolve_left (fun h => hA h.2)
    exact caseC_case2b_caseAB_biased_ppt a b c hb' hc hPSD hSep GA GB hAa hBu hBm hBa hB
      g hg'.1 (hAu g hg'.1) hg'.2 hAnn W hW ρ hρ

/-- The scalar diagonal-block criterion applies directly to the
single-bias matter state in the common mediator frame. -/
theorem caseC_case2b_singleBias_ppt_of_scalar_blocks
    (a c : ℝ) (hPSD : (omegaDiag a 0 c).PosSemidef)
    (GA GB : Set Gate)
    (hA : ∀ g ∈ GA, ∀ P : Gate,
      (∃ c0 c1 c2 c3 : ℂ, P = c0 • 1 + c1 • (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) +
        c2 • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) + c3 • (pauliX ⊗ₖ pauliZ)) →
      (∃ d0 d1 d2 d3 : ℂ, gᴴ * P * g = d0 • 1 + d1 • (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) +
        d2 • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) + d3 • (pauliX ⊗ₖ pauliZ)) ∧
      (∃ e0 e1 e2 e3 : ℂ, g * P * gᴴ = e0 • 1 + e1 • (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) +
        e2 • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) + e3 • (pauliX ⊗ₖ pauliZ)))
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBZ : ∀ h ∈ GB, PreservesAxisM ![0, 0, 1] h)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef :=
  v12_scalarDiagBlocks_genByLocal_ppt GA GB a c _ hPSD (omegaDiag_reduced_b_zero a c)
    hA hBu hBZ W hW ρ hρ

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy
  TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VA TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.gate
  TwoAngleKak.diagonal_bias_data TwoAngleKak.output_axis_orth_shadow
  TwoAngleKak.adj TwoAngleKak.adj_gate TwoAngleKak.weightedTraceAxis
  dot_axisZ_eq axisY axisZ from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private inputAxis outputAxis outputAxis_norm adj_inputAxis adj_outputAxis dot3_swap
  preservesZY_adj genByLocal_subset from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private cartan_axes dot_zero_sign mixed_cartan_axis_test input_axis_sign_nonperp
  not_maximal_of_weighted_axis_test weighted_orth_excludes_parallel weightedTraceAxis_dot_input
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

private theorem diagonal_aligned_frame
    (a b c : ℝ) (hc : c ≠ a * b)
    (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ F : TwoAngleKak, g = TwoAngleKak.gate F ∧
      (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0 ∧
      (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0 ∧
      (inputAxis F = outputAxis F ∨ inputAxis F = -outputAxis F) := by
  obtain ⟨n, _, _, hAxis⟩ :=
    caseC_case2b_common_mediator_axis a b c hc GA GB hAa hAu g h hg hh hhU hgC hhC hAnn
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hy, hyx, hx, hU, hEq, hOut, hIn⟩ := hAxis g hg hgC
  let F := TwoAngleKak.mk θ cx cy UA UM VA VM
    (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) hy hyx hx
  have he : g = TwoAngleKak.gate F := hEq
  subst g
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  change outputAxis F = n ∨ outputAxis F = -n at hOut
  change inputAxis F = n ∨ inputAxis F = -n at hIn
  refine ⟨F, rfl, (TwoAngleKak.diagonal_bias_data F a b c hc
    (hAnn _ (genByLocal_siteA hg))).2.1,
    (TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj F) a b c hc
      (hAnn _ (genByLocal_siteA hg'))).2.1, ?_⟩
  rcases hOut with e | e <;> rcases hIn with f | f <;> simp [e, f]

set_option maxHeartbeats 400000 in
/-- A signed-Pauli-preserving opposite pair in Case 1b consists of
iSWAPs, including at a pure endpoint. A correlation change on the
restricted alphabets supplies the diagonal Cartan frames. -/
theorem caseC_case1b_pair_iswap_of_preservesZY
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hgZY : PreservesZY g) (hhZY : PreservesZY h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g ∧ IsIswapU h := by
  let AA : Set Gate := {g ∈ GA | PreservesZY g}
  let BB : Set Gate := {h ∈ GB | PreservesZY h}
  have hAu' : ∀ k ∈ AA, kᴴ * k = 1 ∧ k * kᴴ = 1 := fun k hk => hAu k hk.1
  have hBu' : ∀ k ∈ BB, kᴴ * k = 1 ∧ k * kᴴ = 1 := fun k hk => hBu k hk.1
  have hAa' : ∀ k ∈ AA, kᴴ ∈ AA := fun k hk => ⟨hAa k hk.1, preservesZY_adj (hAu' k hk).1 hk.2⟩
  have hBa' : ∀ k ∈ BB, kᴴ ∈ BB := fun k hk => ⟨hBa k hk.1, preservesZY_adj (hBu' k hk).1 hk.2⟩
  have hg' : g ∈ AA := ⟨hg, hgZY⟩
  have hh' : h ∈ BB := ⟨hh, hhZY⟩
  have hc : 0 ≠ a * b := (mul_ne_zero ha.1.ne' hb.1.ne').symm
  have hc' : 0 ≠ b * a := by rwa [mul_comm b a]
  have hAnn0 : ∀ W, GenByLocal AA BB W →
      partialTraceRight (W * (omegaDiag a b 0 ⊗ₖ pauliY) * Wᴴ) = 0 := by
    intro W hW
    exact genByLocal_diagonal_annihilation_change_correlation a b (a * b) 0 AA BB
      (fun _ hk => hk.2) (fun _ hk => hk.2) hW
      (hAnn W (genByLocal_subset (fun _ hk => hk.1) (fun _ hk => hk.1) hW))
  have hSwap0 := swap_genByLocal_annihilation AA BB _ hAnn0
  rw [swapPathMatrix_omegaDiag] at hSwap0
  obtain ⟨G, rfl, hmG, hnG, hAlignG⟩ :=
    diagonal_aligned_frame a b 0 hc AA BB hAa' hAu' g h hg' hh' (hBu h hh) hgC hhC hAnn0
  obtain ⟨H, rfl, hmH, hnH, hAlignH⟩ :=
    diagonal_aligned_frame b a 0 hc' BB AA hBa' hBu' h _ hh' hg' (hAu _ hg) hhC hgC hSwap0
  by_cases hPerp : dot3 (outputAxis H) (outputAxis G) = 0
  · exact caseC_case2b_iswap_of_perpendicular_cartan_axes a b 0 ha.1.ne' hb.1.ne' hc
      AA BB hAa' hBa' _ _ hg' hh' (inputAxis G) (outputAxis G) (inputAxis H) (outputAxis H)
      (cartan_axes G) (cartan_axes H) hPerp (dot_zero_sign hPerp hAlignH (Or.inl rfl))
      (dot_zero_sign hPerp (Or.inl rfl) hAlignG) (dot_zero_sign hPerp hAlignH hAlignG) hAnn0
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hG := mixed_cartan_axis_test b a hb.1 ha.1 GB GA H G hh hg hmH hnH hSwap
  have hH := mixed_cartan_axis_test a b ha.1 hb.1 GA GB G H hg hh hmG hnG hAnn
  have hCrossG : dot3 (outputAxis G) (outputAxis H) ≠ 0 := by rwa [dot3_swap]
  have hGy := not_maximal_of_weighted_axis_test G a (outputAxis H) hG
    (input_axis_sign_nonperp hAlignG hCrossG)
  have hHy := not_maximal_of_weighted_axis_test H b (outputAxis G) hH
    (input_axis_sign_nonperp hAlignH hPerp)
  have hSq := weighted_orth_excludes_parallel H b _ (outputAxis_norm G) hH
  have hSq' : dot3 (outputAxis H) (outputAxis G) ^ 2 < 1 := by
    rcases hAlignH with e | e
    · rwa [e] at hSq
    · rw [e] at hSq
      have hNeg : dot3 (-outputAxis H) (outputAxis G) =
          -dot3 (outputAxis H) (outputAxis G) := by
        simp only [dot3, Pi.neg_apply, neg_mul]
        ring
      rwa [hNeg, neg_sq] at hSq
  have hY (F : TwoAngleKak)
      (hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0) :
      dot3 axisY (outputAxis F) = 0 := by
    rw [← adj_inputAxis]
    exact (dot_axisZ_eq (TwoAngleKak.adj F) axisY).trans hn
  exfalso
  apply caseC_case1b_mixed_oblique_impossible a b ha hb GA GB hAa hBa _ _ hg hh hAnn
  refine ⟨TwoAngleKak.θ G, TwoAngleKak.cx G, TwoAngleKak.cy G,
    TwoAngleKak.θ H, TwoAngleKak.cx H, TwoAngleKak.cy H,
    TwoAngleKak.UA G, TwoAngleKak.UM G, TwoAngleKak.VA G, TwoAngleKak.VM G,
    TwoAngleKak.UA H, TwoAngleKak.UM H, TwoAngleKak.VA H, TwoAngleKak.VM H,
    TwoAngleKak.cy_pos G, TwoAngleKak.cy_le G, TwoAngleKak.cx_le G, hGy,
    TwoAngleKak.cy_pos H, TwoAngleKak.cy_le H, TwoAngleKak.cx_le H, hHy,
    ?_, rfl, rfl, hAlignG, hAlignH, hY G hnG, hY H hnH, sq_pos_of_ne_zero hPerp, hSq'⟩
  intro U hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TwoAngleKak.uA G
  · exact TwoAngleKak.uM G
  · exact TwoAngleKak.vA G
  · exact TwoAngleKak.vM G
  · exact TwoAngleKak.uA H
  · exact TwoAngleKak.uM H
  · exact TwoAngleKak.vA H
  · exact TwoAngleKak.vM H

/-- Pure–mixed Case 1b reduces to checking signed-product preservation
on the pure arm when both alphabets contain a Case C gate. -/
theorem caseC_case1b_pureMixed_ppt_of_preservesZY
    (b : ℝ) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag 1 b b).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag 1 b b))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hPure : (∃ h ∈ GB, ¬ IsCaseAB h) → ∀ g ∈ GA, ¬ IsCaseAB g → PreservesZY g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 1 b b ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hAB : (∀ g ∈ GA, IsCaseAB g) ∨ (∀ h ∈ GB, IsCaseAB h)
  · simpa only [one_mul] using caseC_case1b_ppt_of_caseAB_arm 1 b
      ⟨zero_lt_one, le_rfl⟩ ⟨hb.1, hb.2.le⟩ (by simpa only [one_mul] using hPSD)
      (by simpa only [one_mul] using hSep) GA GB hAu hAm hAa hBu hBm hBa hAB
      (by simpa only [one_mul] using hAnn) W hW ρ hρ
  have ⟨hNA, hNB⟩ := not_or.mp hAB
  obtain ⟨g, hg, hgC⟩ : ∃ g ∈ GA, ¬ IsCaseAB g := by push_neg at hNA; exact hNA
  obtain ⟨h, hh, hhC⟩ : ∃ h ∈ GB, ¬ IsCaseAB h := by push_neg at hNB; exact hNB
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have mixed_zy (k l : Gate) (hk : k ∈ GA) (hl : l ∈ GB)
      (hkC : ¬ IsCaseAB k) (hlC : ¬ IsCaseAB l) : PreservesZY l :=
    caseC_case1b_mixed_preservesZY b 1 hb.1 hb.2 zero_lt_one GB GA hBa l k hl hk
      (hBu l hl) (hAu k hk) hlC hkC (by simpa only [mul_one] using hSwap)
  have pair (k l : Gate) (hk : k ∈ GA) (hl : l ∈ GB)
      (hkC : ¬ IsCaseAB k) (hlC : ¬ IsCaseAB l) :=
    caseC_case1b_pair_iswap_of_preservesZY 1 b ⟨zero_lt_one, le_rfl⟩ ⟨hb.1, hb.2.le⟩
      GA GB hAu hBu hAa hBa k l hk hl hkC hlC (hPure ⟨l, hl, hlC⟩ k hk hkC)
      (mixed_zy k l hk hl hkC hlC) (by simpa only [one_mul] using hAnn)
  exact iswap_pair_forces_real_ppt 1 b b (Or.inl one_ne_zero) (Or.inl one_ne_zero) (Or.inl hb.1.ne')
    hPSD GA GB hAu hBu hAm hAa hBm hBa
    (fun k hk hkC => (pair k h hk hh hkC hhC).1)
    (fun l hl hlC => (pair g l hg hl hgC hlC).2)
    g h hg hh (pair g h hg hh hgC hhC).1 (pair g h hg hh hgC hhC).2 hAnn W hW ρ hρ

open private omegaDiag_bias_strict from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

/-- Signed-product preservation on opposite Case C witnesses also
suffices in Case 2b, with no restriction on the sign of the correlation. -/
theorem caseC_case2b_two_bias_ppt_of_preservesZY
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeed : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, ¬ IsCaseAB g ∧ PreservesZY g) ∧
      (∃ h ∈ GB, ¬ IsCaseAB h ∧ PreservesZY h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨⟨g, hg, hgC, hgZY⟩, ⟨h, hh, hhC, hhZY⟩⟩ := hSeed hasA hasB
  obtain ⟨ha', hb'⟩ := omegaDiag_bias_strict a b c hc hPSD
  let AA : Set Gate := {g ∈ GA | PreservesZY g}
  let BB : Set Gate := {h ∈ GB | PreservesZY h}
  have hAa' : ∀ k ∈ AA, kᴴ ∈ AA :=
    fun k hk => ⟨hAa k hk.1, preservesZY_adj (hAu k hk.1).1 hk.2⟩
  have hBa' : ∀ k ∈ BB, kᴴ ∈ BB :=
    fun k hk => ⟨hBa k hk.1, preservesZY_adj (hBu k hk.1).1 hk.2⟩
  have hAnn' : ∀ W, GenByLocal AA BB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0 := by
    intro W hW
    exact genByLocal_diagonal_annihilation_change_correlation a b c (a * b) AA BB
      (fun _ hk => hk.2) (fun _ hk => hk.2) hW
      (hAnn W (genByLocal_subset (fun _ hk => hk.1) (fun _ hk => hk.1) hW))
  exact Or.inl ⟨g, hg, (caseC_case1b_pair_iswap_of_preservesZY a b ⟨ha, ha'.le⟩ ⟨hb, hb'.le⟩
    AA BB (fun k hk => hAu k hk.1) (fun k hk => hBu k hk.1) hAa' hBa'
    g h ⟨hg, hgZY⟩ ⟨hh, hhZY⟩ hgC hhC hgZY hhZY hAnn').1⟩

open private TwoAngleKak.weighted_axis_orth from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private inputAxis_norm correlationAxis diagonal_word_trace_tests
  weightedTraceAxis_shadow_orth weighted_axis_orth_of_trace
  parallel_shadow_of_nonorthogonal_tests weightedTraceAxis_split
  cartanZCoefficient cartanZCoefficient_pos cartanTransverseAxis
  transverse_axis_orth_input preserves_zy_of_correlations from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem planar_dot_identity (u v w : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (hv : normSq3 v = 1)
    (huY : dot3 axisY u = 0) (hvY : dot3 axisY v = 0) (hwY : dot3 axisY w = 0)
    (huw : dot3 w u = 0) :
    (1 - dot3 v u ^ 2) * dot3 w w = dot3 v w ^ 2 := by
  simp only [dot3, axisY, fin3_vec_0, fin3_vec_1, fin3_vec_2,
    zero_mul, one_mul, zero_add, add_zero] at huY hvY hwY
  simp only [normSq3, dot3, huY, hvY, hwY, mul_zero, add_zero] at hu hv huw ⊢
  have hId :
      (v 0 * u 0 + v 2 * u 2) ^ 2 + (v 0 * u 2 - v 2 * u 0) ^ 2 = 1 := by
    linear_combination (v 0 * v 0 + v 2 * v 2) * hu + hv
  have hDet : (v 0 * u 2 - v 2 * u 0) ^ 2 * (w 0 * w 0 + w 2 * w 2) =
      (v 0 * w 0 + v 2 * w 2) ^ 2 := by
    linear_combination
      (v 0 * w 0 + v 2 * w 2) ^ 2 * hu -
      ((v 0 ^ 2 - v 2 ^ 2) * (u 0 * w 0 - u 2 * w 2) +
        2 * v 0 * v 2 * (u 0 * w 2 + u 2 * w 0)) * huw
  linear_combination hDet - (w 0 * w 0 + w 2 * w 2) * hId

private theorem negative_weight_degenerate_angle
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (F : TwoAngleKak) (u : Fin 3 → ℝ) (hu : normSq3 u = 1)
    (huY : dot3 axisY u = 0)
    (hnY : dot3 axisY (inputAxis F) = 0)
    (hfY : dot3 axisY (TwoAngleKak.weightedTraceAxis F b) = 0)
    (hfu : dot3 (TwoAngleKak.weightedTraceAxis F b) u = 0)
    (hpf : dot3 (TwoAngleKak.weightedTraceAxis F (c / a))
      (TwoAngleKak.weightedTraceAxis F b) = 0) :
    dot3 (inputAxis F) u ^ 2 = a * b / (a * b - c) := by
  let f := TwoAngleKak.weightedTraceAxis F b
  let p := TwoAngleKak.weightedTraceAxis F (c / a)
  let n := inputAxis F
  let k := cartanZCoefficient F
  let l := cartanTransverseAxis F
  have hnl : dot3 n l = 0 := by rw [dot3_swap]; exact transverse_axis_orth_input F
  have hln : dot3 l n = 0 := transverse_axis_orth_input F
  have hnn : dot3 n n = 1 := inputAxis_norm F
  have hfEq : f = k • n + b • l := weightedTraceAxis_split F b
  have hpEq : p = k • n + (c / a) • l := weightedTraceAxis_split F (c / a)
  have hnf : dot3 n f = k := weightedTraceAxis_dot_input F b |> fun h =>
    (dot3_swap n f).trans h
  have hff : dot3 f f = k ^ 2 + b ^ 2 * dot3 l l := by
    rw [hfEq]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hln hnn ⊢
    linear_combination k ^ 2 * hnn + 2 * k * b * hln
  have hpf' : k ^ 2 + (c / a) * b * dot3 l l = 0 := by
    change dot3 p f = 0 at hpf
    rw [hpEq, hfEq] at hpf
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnl hln hnn hpf ⊢
    linear_combination hpf - k ^ 2 * hnn - k * b * hnl - (c / a) * k * hln
  have hgeom := planar_dot_identity u n f hu (inputAxis_norm F) huY hnY hfY hfu
  rw [hnf, hff] at hgeom
  have hEq : (a * b - c) * (1 - dot3 n u ^ 2) = -c := by
    apply (mul_right_inj' (pow_ne_zero 2 (cartanZCoefficient_pos F).ne')).mp
    have hClear : a * k ^ 2 + c * b * dot3 l l = 0 := by
      have hCoeff : a * (c / a) = c := by field_simp
      linear_combination a * hpf' - b * dot3 l l * hCoeff
    linear_combination -c * hgeom + b * (1 - dot3 n u ^ 2) * hClear
  apply (eq_div_iff (sub_ne_zero.mpr hc.symm)).mpr
  linear_combination -hEq

private theorem correlation_axis_of_nonexceptional_angle
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (G H : TwoAngleKak)
    (hGY : dot3 axisY (outputAxis G) = 0)
    (hAngle : dot3 (inputAxis H) (outputAxis G) ^ 2 ≠ a * b / (a * b - c))
    (GA GB : Set Gate)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hHAnn := hSwap _ (genByLocal_siteA hh)
  obtain ⟨hz, hm, _⟩ := TwoAngleKak.diagonal_bias_data H b a c hc' hHAnn
  obtain ⟨hWeighted, hCorrelation, _, hPerp⟩ := diagonal_word_trace_tests a b c hc G H
    (hAnn _ (genByLocal_siteA hg)) (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  have hfu := TwoAngleKak.weighted_axis_orth H b hz (outputAxis G) hWeighted
  have hpw := weighted_axis_orth_of_trace H a c ha hz (correlationAxis G) hCorrelation
  have hpf : dot3 (TwoAngleKak.weightedTraceAxis H (c / a))
      (TwoAngleKak.weightedTraceAxis H b) ≠ 0 := by
    intro hZero
    exact hAngle (negative_weight_degenerate_angle a b c ha hc H _
      (outputAxis_norm G) hGY ((dot_axisZ_eq H axisY).trans hm)
      (weightedTraceAxis_shadow_orth H b a c hc' b hHAnn) hfu hZero)
  exact parallel_shadow_of_nonorthogonal_tests _ _ _ _ (outputAxis_norm G) hGY
    (weightedTraceAxis_shadow_orth H b a c hc' (c / a) hHAnn) hfu hpf hPerp hpw

set_option maxHeartbeats 800000 in
/-- Failure of signed-product preservation in Case 2b requires the
squared overlap of an opposite input axis with an active input or
output axis to equal the exceptional bias–correlation ratio. -/
theorem caseC_case2b_preservesZY_of_nonexceptional_axes
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (uIn uOut vIn vOut : Fin 3 → ℝ)
    (hgFrame : HasTwoAngleCartanAxes g uIn uOut)
    (hhFrame : HasTwoAngleCartanAxes h vIn vOut)
    (hForward : dot3 vIn uOut ^ 2 ≠ a * b / (a * b - c))
    (hBackward : dot3 vIn uIn ^ 2 ≠ a * b / (a * b - c))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hEq, hin, hout⟩ := hgFrame
  let G := TwoAngleKak.mk θ cx cy UA UM VA VM hUA hUM hVA hVM hy hyx hx
  obtain ⟨φ, dx, dy, UB, UN, VB, VN, hUB, hUN, hVB, hVN, hd, hdyx, hdx, hEq', hvin, _⟩ := hhFrame
  let H := TwoAngleKak.mk φ dx dy UB UN VB VN hUB hUN hVB hVN hd hdyx hdx
  change g = TwoAngleKak.gate G at hEq
  change h = TwoAngleKak.gate H at hEq'
  subst g h
  change uIn = inputAxis G at hin
  change uOut = outputAxis G at hout
  change vIn = inputAxis H at hvin
  subst uIn uOut vIn
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hG := hAnn _ (genByLocal_siteA hg)
  have hG' := hAnn _ (genByLocal_siteA hg')
  have hOut := TwoAngleKak.output_axis_orth_shadow G a b c hc hG'
  have hIn : dot3 axisY (outputAxis (TwoAngleKak.adj G)) = 0 := by
    rw [adj_outputAxis]
    exact (dot_axisZ_eq G axisY).trans (TwoAngleKak.diagonal_bias_data G a b c hc hG).2.1
  obtain ⟨hz, _, hd⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, hd'⟩ := TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj G) a b c hc hG'
  exact preserves_zy_of_correlations G ⟨hz, hd⟩ ⟨hz', hd'⟩
    (correlation_axis_of_nonexceptional_angle a b c ha hc G H hOut hForward GA GB hg hh hAnn)
    (correlation_axis_of_nonexceptional_angle a b c ha hc (TwoAngleKak.adj G) H hIn
      (by rwa [adj_outputAxis]) GA GB hg' hh hAnn)

private theorem omegaDiag_off_diagonal (a b c : ℝ) (p q : Path) (hpq : p ≠ q) :
    omegaDiag a b c p q = 0 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    first
    | exact (hpq rfl).elim
    | simp [omegaDiag, Matrix.kroneckerMap_apply, pauliZ]

/-- Case 2a closes when one arm is entirely local, one arm preserves its
matter Z line, or both alphabets have only Case A/B gates. -/
theorem caseC_case2a_ppt_of_local_or_classical_arm
    (c : ℝ) (hc : 0 < c ∧ c ≤ 1)
    (hPSD : (omegaDiag 0 0 c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag 0 0 c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hBranch : (∀ g ∈ GA, IsLocalProduct g) ∨ (∀ h ∈ GB, IsLocalProduct h) ∨
      (∀ g ∈ GA, PreservesAxisA ![0, 0, 1] g) ∨ (∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h) ∨
      ((∀ g ∈ GA, IsCaseAB g) ∧ (∀ h ∈ GB, IsCaseAB h)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 0 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 0 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  rcases hBranch with hA | hB | hA | hB | ⟨hA, hB⟩
  · exact purelyLocal_A_genByLocal_ppt GA GB hA _ hSep W hW ρ hρ
  · exact purelyLocal_B_genByLocal_ppt GA GB hB _ hSep W hW ρ hρ
  · exact oneSite_z_genByLocal_ppt_A GA GB hAu hA _ hPSD
      (fun i k j l hik => omegaDiag_off_diagonal 0 0 c (i, j) (k, l)
        (fun he => hik (congrArg Prod.fst he))) W hW ρ hρ
  · exact oneSite_z_genByLocal_ppt_B GA GB hBu hB _ hPSD
      (fun i k j l hjl => omegaDiag_off_diagonal 0 0 c (i, j) (k, l)
        (fun he => hjl (congrArg Prod.snd he))) W hW ρ hρ
  · have hReduced := omegaDiag_reduced_b_zero 0 c
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hReduced
    rw [hReduced] at hAnn ⊢
    exact caseAB_case2a_ppt GA GB hAu hBu hAm hBm hAa hBa hA hB c hc.1.ne'
      (by rw [abs_of_pos hc.1]; exact hc.2) hAnn W hW ρ hρ

private theorem omegaTypeII_zB_off_diagonal (a b ux uz vz : ℝ)
    (i k j l : Qubit) (hjl : j ≠ l) : omegaTypeII a b ux uz 0 vz (i, j) (k, l) = 0 := by
  rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    first
    | exact (hjl rfl).elim
    | simp [omegaTypeII, Matrix.kroneckerMap_apply, Matrix.one_apply, pauliZ]

/-- Case 2cA closes for a local arm, two Case A/B alphabets, or a
Z-diagonal second site whose alphabet preserves the matter Z line. -/
theorem caseC_case2cA_ppt_of_local_or_classical_arm
    (a b ux uz vx vz : ℝ) (ha : 0 < a) (hux : 0 < ux) (hv : vx ≠ 0 ∨ vz ≠ 0)
    (hPSD : (omegaTypeII a b ux uz vx vz).PosSemidef)
    (hSep : IsPSDProductSum (omegaTypeII a b ux uz vx vz))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hBranch : (∀ g ∈ GA, IsLocalProduct g) ∨ (∀ h ∈ GB, IsLocalProduct h) ∨
      (vx = 0 ∧ ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h) ∨
      ((∀ g ∈ GA, IsCaseAB g) ∧ (∀ h ∈ GB, IsCaseAB h)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaTypeII a b ux uz vx vz ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaTypeII a b ux uz vx vz ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  rcases hBranch with hA | hB | ⟨rfl, hB⟩ | ⟨hA, hB⟩
  · exact purelyLocal_A_genByLocal_ppt GA GB hA _ hSep W hW ρ hρ
  · exact purelyLocal_B_genByLocal_ppt GA GB hB _ hSep W hW ρ hρ
  · exact oneSite_z_genByLocal_ppt_B GA GB hBu hB _ hPSD
      (omegaTypeII_zB_off_diagonal a b ux uz vz) W hW ρ hρ
  · exact caseAB_case2cA_ppt GA GB hAu hAm hAa hA hBu hBm hBa hB
      a b ux uz vx vz ha hux hv _ hPSD hSep rfl hAnn W hW ρ hρ

open private TwoAngleKak.exists_of_annihilation TwoAngleKak.case1b_mixed_corr_direction
  case1b_probe_at_siteA from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private mixed_cartan_dual_tests
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

set_option maxHeartbeats 500000 in
/-- In the product-state case, a Case C gate whose two mediator axes
lie in the plane orthogonal to Y preserves signed Z⊗Y in the presence
of an opposite Case C gate. This includes a pure active bias. -/
theorem caseC_case1b_preservesZY_of_planar_axes
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (uIn uOut : Fin 3 → ℝ) (hgFrame : HasTwoAngleCartanAxes g uIn uOut)
    (hIn : dot3 ![0, 1, 0] uIn = 0) (hOut : dot3 ![0, 1, 0] uOut = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g := by
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hEq, hin, hout⟩ := hgFrame
  let G := TwoAngleKak.mk θ cx cy UA UM VA VM hUA hUM hVA hVM hy hyx hx
  change g = TwoAngleKak.gate G at hEq
  subst g
  change uIn = inputAxis G at hin
  change uOut = outputAxis G at hout
  subst uIn uOut
  have hm : (blochRot (TwoAngleKak.VM G)).mulVec axisY 2 = 0 :=
    (dot_axisZ_eq G axisY).symm.trans hIn
  have hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj G))).mulVec axisY 2 = 0 := by
    apply (dot_axisZ_eq (TwoAngleKak.adj G) axisY).symm.trans
    change dot3 axisY (inputAxis (TwoAngleKak.adj G)) = 0
    rwa [adj_inputAxis]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hYnorm : normSq3 axisY = 1 := by norm_num [normSq3, dot3, axisY, fin3_vec_2]
  have hHp := case1b_probe_at_siteA b a ha h (hSwap _ (genByLocal_siteA hh))
  obtain ⟨H, rfl, _, _⟩ := TwoAngleKak.exists_of_annihilation h hhU hhC _ _ hYnorm hHp
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have corr (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA)
      (hmF : (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0)
      (hnF : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0) :
      correlationAxis F = correlationAxis F 1 • axisY :=
    (TwoAngleKak.case1b_mixed_corr_direction F H a b ha hb
      (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hf))) hHp hmF hnF
      (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hf)))).1
  have hAdj := mixed_cartan_dual_tests a b ha hb GA GB hAa G hg hm hn hAnn
  have hnn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj (TwoAngleKak.adj G)))).mulVec axisY 2 = 0 :=
    by simpa only [TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hm
  exact preserves_zy_of_correlations G hAdj.1 hAdj.2 (corr G hg hm hn)
    (corr (TwoAngleKak.adj G) hg' hn hnn)

open private conjugate_alphabet from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem omegaDiag_flip_B (a b c : ℝ) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliX) * omegaDiag a b c *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliX)ᴴ = omegaDiag a (-b) (-c) := by
  have hXZ : pauliX * pauliZ * pauliX = -pauliZ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [omegaDiag, kronecker_conjTranspose, Matrix.conjTranspose_one, pauliX_herm.eq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, pauliX_sq, hXZ,
    kronecker_neg, Complex.ofReal_neg, smul_neg, neg_smul]

/-- A matter bit flip negates both the second bias and the correlation.
In the single-bias case this transfers the positive correlation law to
negative correlations in the original frame. -/
theorem caseC_case2b_ppt_of_flip_second_site (a b c : ℝ)
    (hFlipped : D2MatterPpt (omegaDiag a (-b) (-c))) :
    D2MatterPpt (omegaDiag a b c) := by
  have hX : pauliXᴴ * pauliX = 1 ∧ pauliX * pauliXᴴ = 1 := by
    rw [pauliX_herm.eq, pauliX_sq]
    exact ⟨rfl, rfl⟩
  have hXK : let U := pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor <;> simp only [kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hX.1, hX.2, Matrix.one_kronecker_one]
  intro GA GB hAu hAm hAa hBu hBm hBa hAnn W hW ρ hρ
  apply ppt_of_local_frame_change 1 pauliX 1 ⟨by simp, by simp⟩ hX
    ⟨by simp, by simp⟩ (by simp) GA GB _ hAnn _ W hW ρ hρ
  intro AA BB Ω hAnn' W' hW' ρ' hρ'
  have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = 1 ∧
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = 1 := by
    simp
  obtain ⟨hAu', hAm', hAa'⟩ := conjugate_alphabet _ h1 GA hAu hAm hAa
  obtain ⟨hBu', hBm', hBa'⟩ := conjugate_alphabet _ hXK GB hBu hBm hBa
  have hΩ : Ω = omegaDiag a (-b) (-c) := omegaDiag_flip_B a b c
  rw [hΩ] at hAnn' ⊢
  exact hFlipped AA BB hAu' hAm' hAa' hBu' hBm' hBa' hAnn' W' hW' ρ' hρ'

/-- Pure–mixed Case 1b PPT from planar Cartan frames on the pure arm
in the opposite Case C branch. -/
theorem caseC_case1b_pureMixed_ppt_of_planar_axes
    (b : ℝ) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag 1 b b).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag 1 b b))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hPlanar : (∃ h ∈ GB, ¬ IsCaseAB h) → ∀ g ∈ GA, ¬ IsCaseAB g →
      ∃ u v : Fin 3 → ℝ, HasTwoAngleCartanAxes g u v ∧
        dot3 ![0, 1, 0] u = 0 ∧ dot3 ![0, 1, 0] v = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 b b ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 1 b b ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case1b_pureMixed_ppt_of_preservesZY b hb hPSD hSep GA GB hAu hAm hAa
    hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasB g hg hgC
  obtain ⟨u, v, hFrame, hu, hv⟩ := hPlanar hasB g hg hgC
  obtain ⟨h, hh, hhC⟩ := hasB
  exact caseC_case1b_preservesZY_of_planar_axes 1 b zero_lt_one hb.1 GA GB hAa g h hg hh
    (hBu h hh) hhC u v hFrame hu hv (by simpa only [one_mul] using hAnn)

/-- Two positive biases with arbitrary correlation sign give the
all-word PPT return from one pair of opposite Case C frames whose
four cross overlaps avoid the exceptional squared overlap. -/
theorem caseC_case2b_two_bias_ppt_of_nonexceptional_axes
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      ∃ (g h : Gate) (u v : Bool → Fin 3 → ℝ), g ∈ GA ∧ h ∈ GB ∧
        ¬ IsCaseAB g ∧ ¬ IsCaseAB h ∧
        HasTwoAngleCartanAxes g (u false) (u true) ∧
        HasTwoAngleCartanAxes h (v false) (v true) ∧
        ∀ i j, dot3 (v i) (u j) ^ 2 ≠ a * b / (a * b - c))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨g, h, u, v, hg, hh, hgC, hhC, hgFrame, hhFrame, hAngle⟩ := hSeeds hasA hasB
  have hA := caseC_case2b_preservesZY_of_nonexceptional_axes a b c ha.ne' hc GA GB hAa
    g h hg hh _ _ _ _ hgFrame hhFrame (hAngle false true) (hAngle false false) hAnn
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hB := caseC_case2b_preservesZY_of_nonexceptional_axes b a c hb.ne' hc' GB GA hBa
    h g hh hg _ _ _ _ hhFrame hgFrame
    (by simpa only [mul_comm b a, dot3_swap (u false) (v true)] using hAngle true false)
    (by simpa only [mul_comm b a, dot3_swap (u false) (v false)] using hAngle false false) hSwap
  exact ⟨⟨g, hg, hgC, hA⟩, ⟨h, hh, hhC, hB⟩⟩

open private TwoAngleKak.diagonal_frames_for axisZ_norm
  TwoAngleKak.weighted_axis_nonzero parallel_shadow_of_two_axis_tests
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private pauli_axis_y pauli_axis_z from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

/-!
The exceptional overlap can survive all tests through length two. The
following exact matrix control was evaluated in SymPy over a tower of
quadratic extensions of ℚ.

Use a = b = 1/30 and c = -40625/67344, with minimum diagonal entry
37049/448960. Write X, Y, Z for the Pauli matrices, and set

* p = 7/25, q = 24/25, U = p Z + q Y, V = q Z - p Y.
* Cx = 4/9, Cy = 4/5, Sx = √65/9, Sy = 3/5, k = Sx Sy.
* ℓ² = 22448/46875, m = p Cx Sy / ℓ, n = q Cy Sx / ℓ.
* J² = k² + a² ℓ², d = a ℓ / J, e = k / J.
* r = √65/13, t = 1/3, K = √((1 + r²)(1 + t²)).

Take the positive roots ℓ and J. For right-handed axes T, Y, N, take
`D(m,n;N,T) = (U ⊗ (-m T + n Y) + r I ⊗ N - t X ⊗ I
  + r t V ⊗ (n T + m Y)) / K`.
Use g = D(m,n;Z,X) and h = D(-m,-n;d Z + e X,d X - e Z).
In the Pauli frames (U,V,X) and (n T + m Y,-m T + n Y,N),
D is the product of the first matter Pauli and second mediator Pauli
with the two-angle Cartan core of tangents r, t. Thus g and h are
involutions with squared opposite overlap d² = a b/(a b-c).

Both cross words of length two have vanishing mediator trace on
omegaDiag a b c ⊗ Y, as do the empty and one-letter words and the
squares. The Y ⊗ Y coefficient in g (Z ⊗ Y) g is 15961456/39459375.
For the three-letter word g h g the X ⊗ I ⊗ I coefficient on the
unscaled probe 4 omegaDiag a b c ⊗ Y is √65 (A ℓ - B J), with
A = 926953288356612566/1382728398718970479725 and
B = 2612853510862037632/92181893247931365315. This is nonzero
since (A/B)² ℓ² < J².
-/

private theorem diagonal_word_scalar_trace
    (a b c : ℝ) (hc : c ≠ a * b) (G H : TwoAngleKak)
    (hG : partialTraceRight (localLiftA (TwoAngleKak.gate G) *
      (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA (TwoAngleKak.gate G))ᴴ) = 0)
    (hHG : let W := localLiftB (TwoAngleKak.gate H) * localLiftA (TwoAngleKak.gate G)
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    let q := z 1 * m 0 * Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) -
      z 0 * m 1 * Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G)
    let v := (blochRot (TwoAngleKak.UM G)).mulVec
      ![m 0 * Real.cos (2 * TwoAngleKak.cy G), m 1 * Real.cos (2 * TwoAngleKak.cx G), 0]
    partialTraceM2 (TwoAngleKak.gate H *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec v +
        (q : ℂ) • (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ
          pauliVec (outputAxis G))) * (TwoAngleKak.gate H)ᴴ) = 0 := by
  let BI : CMatrix Qubit Qubit := 1 + (b : ℂ) • pauliZ
  let BZ : CMatrix Qubit Qubit := (a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ
  have hω : omegaDiag a b c =
      (4 : ℂ)⁻¹ • ((1 : CMatrix Qubit Qubit) ⊗ₖ BI + pauliZ ⊗ₖ BZ) := by
    simp only [omegaDiag, BI, BZ, Matrix.kronecker_add, Matrix.kronecker_smul]
    congr 1
    abel
  dsimp only at hHG
  rw [hω, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_smul_qubit] at hHG
  have hAnn := (smul_eq_zero.mp hHG).resolve_left (by norm_num)
  obtain ⟨hz, hm, hd⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  have hNorm : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  have hTests := caseC_extract_u3_and_wB (TwoAngleKak.θ G) (TwoAngleKak.cx G) (TwoAngleKak.cy G)
    (TwoAngleKak.UA G) (TwoAngleKak.UM G) (TwoAngleKak.VA G) (TwoAngleKak.VM G)
    (TwoAngleKak.uA G) (TwoAngleKak.uM G) (TwoAngleKak.vA G) (TwoAngleKak.vM G)
    (TwoAngleKak.cy_pos G) (TwoAngleKak.cy_le G) (TwoAngleKak.cx_le G)
    axisZ axisY axisZ_norm hNorm hz hm hd BI BZ (TwoAngleKak.gate H)
    (by rwa [pauli_axis_z, pauli_axis_y])
  exact hTests.2.2.1

private theorem balanced_cartan_scalar_affine
    (G : TwoAngleKak) (hEq : TwoAngleKak.cx G = TwoAngleKak.cy G)
    (hc : TwoAngleKak.cy G < Real.pi / 4)
    (hz : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 2 = 0)
    (hm : (blochRot (TwoAngleKak.VM G)).mulVec axisY 2 = 0)
    (hLaw : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 0 *
        Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) *
        (blochRot (TwoAngleKak.VM G)).mulVec axisY 1 =
      (blochRot (TwoAngleKak.VA G)).mulVec axisZ 1 *
        Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) *
        (blochRot (TwoAngleKak.VM G)).mulVec axisY 0) :
    let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
    let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
    let v := (blochRot (TwoAngleKak.UM G)).mulVec
      ![m 0 * Real.cos (2 * TwoAngleKak.cy G), m 1 * Real.cos (2 * TwoAngleKak.cx G), 0]
    (z 1 * m 0 * Real.cos (2 * TwoAngleKak.cx G) * Real.sin (2 * TwoAngleKak.cy G) -
      z 0 * m 1 * Real.sin (2 * TwoAngleKak.cx G) * Real.cos (2 * TwoAngleKak.cy G) = 0) ∧
    ∃ t : ℝ, t ≠ 0 ∧ v = t • correlationAxis G := by
  intro z m v
  let C := Real.cos (2 * TwoAngleKak.cy G)
  let S := Real.sin (2 * TwoAngleKak.cy G)
  have hC : 0 < C := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, TwoAngleKak.cy_pos G], by linarith⟩
  have hS : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith [TwoAngleKak.cy_pos G])
    (by linarith [Real.pi_pos])
  rw [hEq] at hLaw
  have hd : z 0 * m 1 - z 1 * m 0 = 0 := by
    have h : C * S * (z 0 * m 1 - z 1 * m 0) = 0 := by
      dsimp only [C, S, z, m]
      linear_combination hLaw
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hC.ne' hS.ne')
  constructor
  · rw [hEq]
    change z 1 * m 0 * C * S - z 0 * m 1 * S * C = 0
    linear_combination -(C * S) * hd
  have hzN : normSq3 z = 1 :=
    (blochRot_dot _ (TwoAngleKak.vA G) _ _).trans axisZ_norm
  have hmN : normSq3 m = 1 :=
    (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans
      (by simp [dot3, axisY, fin3_vec_2])
  have hdSq : dot3 z m ^ 2 = 1 := by
    change z 2 = 0 at hz
    change m 2 = 0 at hm
    simp only [normSq3, dot3, hz, hm, mul_zero, add_zero] at hzN hmN ⊢
    linear_combination (m 0 * m 0 + m 1 * m 1) * hzN + hmN -
      (z 0 * m 1 - z 1 * m 0) * hd
  have hmZ := unit_parallel_of_dot_sq_eq_one z m hzN hmN hdSq
  let d := dot3 z m
  have hdne : d ≠ 0 := fun h => by
    change dot3 z m = 0 at h
    rw [h] at hdSq
    norm_num at hdSq
  refine ⟨C * d / S, div_ne_zero (mul_ne_zero hC.ne' hdne) hS.ne', ?_⟩
  change m = d • z at hmZ
  let R := blochRot (TwoAngleKak.UM G)
  have hv : v = R.mulVec ((C * d / S) • ![z 0 * S, z 1 * S, 0]) := by
    dsimp only [v]
    rw [hEq, show Real.cos (2 * TwoAngleKak.cy G) = C from rfl, hmZ]
    congr 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [fin3_vec_0, fin3_vec_1, fin3_vec_2, Pi.smul_apply, smul_eq_mul, mul_zero]
    · field_simp
    · field_simp
  rw [hv]
  change _ = _ • R.mulVec ![z 0 * Real.sin (2 * TwoAngleKak.cy G),
    z 1 * Real.sin (2 * TwoAngleKak.cx G), 0]
  rw [hEq, Matrix.mulVec_smul]

private theorem balanced_cartan_corr_along_shadow
    (a b c : ℝ) (hc : c ≠ a * b)
    (G H : TwoAngleKak)
    (hEq : TwoAngleKak.cx G = TwoAngleKak.cy G)
    (hStrict : TwoAngleKak.cy G < Real.pi / 4)
    (hGY : dot3 axisY (outputAxis G) = 0)
    (GA GB : Set Gate)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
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
  obtain ⟨hz, hm, hl⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hZero, t, ht, hv⟩ := balanced_cartan_scalar_affine G hEq hStrict hz hm hl
  dsimp only at hScalar hZero hv
  rw [hZero, hv] at hScalar
  have hCorr : partialTraceM2 (TwoAngleKak.gate H *
      (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec (correlationAxis G)) *
      (TwoAngleKak.gate H)ᴴ) = 0 := by
    simp only [Complex.ofReal_zero, zero_smul, add_zero, pauliVec_smul,
      Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at hScalar
    exact (smul_eq_zero.mp hScalar).resolve_left (Complex.ofReal_ne_zero.mpr ht)
  exact parallel_shadow_of_two_axis_tests (outputAxis G) (TwoAngleKak.weightedTraceAxis H b)
    (correlationAxis G) (outputAxis_norm G) (TwoAngleKak.weighted_axis_nonzero H b)
    hGY (weightedTraceAxis_shadow_orth H b a c hc' b hH)
    (TwoAngleKak.weighted_axis_orth H b hHz _ hHead) hPerp
    (TwoAngleKak.weighted_axis_orth H b hHz _ hCorr)

/-- A Cartan frame with two equal nonzero angles and vanishing third angle. -/
def HasEqualAngleCartanFrame (g : Gate) : Prop :=
  ∃ (θ x : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < x ∧ x ≤ Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore x x 0 * (VA ⊗ₖ VM))

set_option maxHeartbeats 600000 in
theorem caseC_case2b_equal_angle_preservesZY_or_iswap
    (a b c : ℝ) (hc : c ≠ a * b)
    (GA GB : Set Gate) (hAa : ∀ k ∈ GA, kᴴ ∈ GA)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgFrame : HasEqualAngleCartanFrame g)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g ∨ IsIswapU g := by
  obtain ⟨θ, x, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hx, hxπ, hEq⟩ := hgFrame
  rcases lt_or_eq_of_le hxπ with hx' | rfl
  · left
    let G := TwoAngleKak.mk θ x x UA UM VA VM hUA hUM hVA hVM hx le_rfl hxπ
    change g = TwoAngleKak.gate G at hEq
    subst g
    have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
    rw [swapPathMatrix_omegaDiag] at hSwap
    have hc' : c ≠ b * a := by rwa [mul_comm b a]
    have hHAnn := hSwap _ (genByLocal_siteA hh)
    obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h hhU hhC b a c hc' hHAnn
    let G' := TwoAngleKak.adj G
    have hg' : TwoAngleKak.gate G' ∈ GA := by
      rw [show TwoAngleKak.gate G' = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
      exact hAa _ hg
    have hG := hAnn _ (genByLocal_siteA hg)
    have hG' := hAnn _ (genByLocal_siteA hg')
    have hY := TwoAngleKak.output_axis_orth_shadow G a b c hc hG'
    have hY' : dot3 axisY (outputAxis G') = 0 := by
      rw [show outputAxis G' = inputAxis G from adj_outputAxis G]
      exact (dot_axisZ_eq G axisY).trans (TwoAngleKak.diagonal_bias_data G a b c hc hG).2.1
    obtain ⟨hz, _, ld⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
    obtain ⟨hz', _, ld'⟩ := TwoAngleKak.diagonal_bias_data G' a b c hc hG'
    exact preserves_zy_of_correlations G ⟨hz, ld⟩ ⟨hz', ld'⟩
      (balanced_cartan_corr_along_shadow a b c hc G H rfl hx' hY GA GB hg hh hAnn)
      (balanced_cartan_corr_along_shadow a b c hc G' H rfl hx' hY' GA GB hg' hh hAnn)
  · exact Or.inr ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hEq⟩

/-- Equal-angle Case C witnesses on both arms suffice for two-positive-bias
PPT, including when their squared overlap has the exceptional value. -/
theorem caseC_case2b_two_bias_ppt_of_equal_angle_seeds
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, ¬ IsCaseAB g ∧ HasEqualAngleCartanFrame g) ∧
      (∃ h ∈ GB, ¬ IsCaseAB h ∧ HasEqualAngleCartanFrame h))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hSeed : (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h)
  · exact caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa (fun _ _ => hSeed) hAnn W hW ρ hρ
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨⟨g, hg, hgC, hG⟩, ⟨h, hh, hhC, hH⟩⟩ := hSeeds hasA hasB
  have hA := (caseC_case2b_equal_angle_preservesZY_or_iswap a b c hc GA GB hAa g h hg hh
    hG (hBu h hh) hhC hAnn).resolve_right (fun hI => hSeed (Or.inl ⟨g, hg, hI⟩))
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hB := (caseC_case2b_equal_angle_preservesZY_or_iswap b a c hc' GB GA hBa h g hh hg
    hH (hAu g hg) hgC hSwap).resolve_right (fun hI => hSeed (Or.inr ⟨h, hh, hI⟩))
  exact ⟨⟨g, hg, hgC, hA⟩, ⟨h, hh, hhC, hB⟩⟩

open private TwoAngleKak.case1b_data TwoAngleKak.first_seed TwoAngleKak.transverse_bias_nonzero
  traceKernelLaw traceKernelLaw_transported scalarRow outputRow case1b_unscaled_ann
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

private theorem product_output_axis_test
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set Gate) (G H : TwoAngleKak)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 (TwoAngleKak.weightedTraceAxis H b) (outputAxis G) = 0 := by
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  obtain ⟨hz, hl⟩ := TwoAngleKak.case1b_data G a
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg)))
  obtain ⟨hzH, _⟩ := TwoAngleKak.case1b_data H b
    (case1b_probe_at_siteA b a ha _ (hSwap _ (genByLocal_siteA hh)))
  let z := (blochRot (TwoAngleKak.VA G)).mulVec (a • axisZ)
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let R := blochRot (TwoAngleKak.UM G)
  let n : Fin 3 → ℝ := ![-z 1 * Real.sin (2 * TwoAngleKak.cx G),
    z 0 * Real.sin (2 * TwoAngleKak.cy G), 0]
  let v₀ := R.mulVec (scalarRow (TwoAngleKak.cx G) (TwoAngleKak.cy G) z m)
  let v₁ := R.mulVec (outputRow (TwoAngleKak.cx G) (TwoAngleKak.cy G) z m 0)
  let v₂ := R.mulVec (outputRow (TwoAngleKak.cx G) (TwoAngleKak.cy G) z m 1)
  have hDepth2 := case1b_unscaled_ann b a _
    (hSwap _ (GenByLocal.mul_siteA hh (genByLocal_siteB hg)))
  have hSeed := TwoAngleKak.first_seed G (b • axisZ) (a • axisZ) axisY hz hl
  have hChain : (localLiftA (TwoAngleKak.gate H) * localLiftB (TwoAngleKak.gate G)) *
      (((1 + pauliVec (b • axisZ)) ⊗ₖ (1 + pauliVec (a • axisZ))) ⊗ₖ pauliVec axisY) *
      (localLiftA (TwoAngleKak.gate H) * localLiftB (TwoAngleKak.gate G))ᴴ =
      localLiftA (TwoAngleKak.gate H) *
        (localLiftB (TwoAngleKak.gate G) *
          (((1 + pauliVec (b • axisZ)) ⊗ₖ (1 + pauliVec (a • axisZ))) ⊗ₖ pauliVec axisY) *
          (localLiftB (TwoAngleKak.gate G))ᴴ) * (localLiftA (TwoAngleKak.gate H))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hChain, hSeed] at hDepth2
  obtain ⟨_, h₁, h₂⟩ := traceKernelLaw_transported H G (b • axisZ) v₀ v₁ v₂ hzH hDepth2
  have hNorm : normSq3 (a • axisZ) ≠ 0 := by
    simp [normSq3, dot3, axisZ, fin3_vec_2, ha.ne']
  have hIn : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    rcases TwoAngleKak.transverse_bias_nonzero G _ hNorm hz with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hM : normSq3 m = 1 :=
    (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans (by simp [dot3, axisY, fin3_vec_2])
  have hSpan := (caseC_r1r2_span_plane (TwoAngleKak.cx G) (TwoAngleKak.cy G) z m
    (TwoAngleKak.cy_pos G) (TwoAngleKak.cy_le G) (TwoAngleKak.cx_le G)
    hIn (by simpa only [normSq3, dot3, pow_two] using hM) hl).1
  have hPerp : dot3 axisZ n = 0 := by simp [dot3, axisZ, n, fin3_vec_2]
  obtain ⟨r, s, hv⟩ := hSpan axisZ hPerp
  have hAxis : outputAxis G = r • v₁ + s • v₂ := by
    change R.mulVec axisZ = _
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  have hLaw (v : Fin 3 → ℝ)
      (h : traceKernelLaw (TwoAngleKak.cx H) (TwoAngleKak.cy H)
        ((blochRot (TwoAngleKak.VA H)).mulVec (b • axisZ))
        ((blochRot (TwoAngleKak.VM H)).mulVec v)) :
      dot3 (TwoAngleKak.weightedTraceAxis H b) v = 0 := by
    unfold TwoAngleKak.weightedTraceAxis
    rw [← blochRot_dot _ (TwoAngleKak.vM H), blochRot_conjTranspose, Matrix.mulVec_mulVec,
      (blochRot_orthogonal _ (TwoAngleKak.vM H)).2, Matrix.one_mulVec]
    simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
    simp only [traceKernelLaw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  rw [hAxis]
  have h1 := hLaw v₁ h₁
  have h2 := hLaw v₂ h₂
  simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination r * h1 + s * h2

/-- The mediator direction of the partial trace on the biased affine
matter probe, in a two-angle Cartan frame. -/
def HasWeightedCartanTraceAxis (h : Gate) (b : ℝ) (v : Fin 3 → ℝ) : Prop :=
  ∃ H : TwoAngleKak, h = TwoAngleKak.gate H ∧ v = TwoAngleKak.weightedTraceAxis H b

private theorem product_weighted_trace_axes_collinear
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set Gate) (G H J : TwoAngleKak)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hj : TwoAngleKak.gate J ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ t : ℝ, TwoAngleKak.weightedTraceAxis J b = t • TwoAngleKak.weightedTraceAxis H b := by
  let n := inputAxis G
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  have hN : normSq3 n = 1 := inputAxis_norm G
  have hn : n 0 ≠ 0 ∨ n 2 ≠ 0 := by
    by_contra h
    push_neg at h
    have hN₁ : n 1 * n 1 = 1 := by
      simpa [normSq3, dot3, h.1, h.2] using hN
    have hm₂ : m 2 = n 1 := by
      simpa [axisY, dot3, fin3_vec_2] using (dot_axisZ_eq G axisY).symm
    have hmN : normSq3 m = 1 :=
      (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans (by simp [dot3, axisY, fin3_vec_2])
    have hm₀ : m 0 = 0 := by
      simp only [normSq3, dot3, hm₂, hN₁] at hmN
      nlinarith only [hmN, mul_self_nonneg (m 1), sq_nonneg (m 0)]
    have hm₁ : m 1 = 0 := by
      simp only [normSq3, dot3, hm₀, mul_zero, zero_add, hm₂, hN₁] at hmN
      nlinarith
    have hl := (TwoAngleKak.case1b_data G a (case1b_probe_at_siteA a b hb _
      (hAnn _ (genByLocal_siteA hg)))).2
    change traceKernelLaw _ _ _ m at hl
    simp only [traceKernelLaw, hm₀, hm₁, mul_zero, zero_mul, add_zero, sub_zero] at hl
    have hmne : m 2 ≠ 0 := by
      rw [hm₂]
      intro he
      rw [he, zero_mul] at hN₁
      exact zero_ne_one hN₁
    exact (mul_ne_zero (mul_ne_zero hmne
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [TwoAngleKak.cy_pos G, TwoAngleKak.cy_le G])
        (by linarith [TwoAngleKak.cx_le G, Real.pi_pos])).ne')
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [TwoAngleKak.cy_pos G])
        (by linarith [TwoAngleKak.cy_le G, TwoAngleKak.cx_le G, Real.pi_pos])).ne') hl
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hNPerp (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GB) :
      dot3 (TwoAngleKak.weightedTraceAxis F b) n = 0 := by
    simpa only [adj_outputAxis, n] using
      product_output_axis_test a b ha hb GA GB (TwoAngleKak.adj G) F hg' hf hAnn
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hY (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GB) :
      TwoAngleKak.weightedTraceAxis F b 1 = 0 := by
    have hProbe := case1b_probe_at_siteA b a ha _ (hSwap _ (genByLocal_siteA hf))
    have hz := (TwoAngleKak.case1b_data F b hProbe).1
    have hz' : (blochRot (TwoAngleKak.VA F)).mulVec axisZ 2 = 0 := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hb.ne'
    have hT := TwoAngleKak.weighted_axis_orth F b hz' axisY
      (by simpa only [pauliVec_smul, pauli_axis_z] using hProbe)
    simpa [dot3, axisY, fin3_vec_2] using hT
  let f := TwoAngleKak.weightedTraceAxis H b
  let p := TwoAngleKak.weightedTraceAxis J b
  have hf₁ : f 1 = 0 := hY H hh
  have hp₁ : p 1 = 0 := hY J hj
  have hhN : dot3 f n = 0 := hNPerp H hh
  have hjN : dot3 p n = 0 := hNPerp J hj
  simp only [dot3, hf₁, hp₁, zero_mul, add_zero] at hhN hjN
  have hDet : f 0 * p 2 - f 2 * p 0 = 0 := by
    rcases hn with h0 | h2
    · apply (mul_eq_zero.mp (show n 0 * (f 0 * p 2 - f 2 * p 0) = 0 by
        linear_combination p 2 * hhN - f 2 * hjN)).resolve_left h0
    · apply (mul_eq_zero.mp (show n 2 * (f 0 * p 2 - f 2 * p 0) = 0 by
        linear_combination f 0 * hjN - p 0 * hhN)).resolve_left h2
  by_cases hf₀ : f 0 = 0
  · have hf₂ : f 2 ≠ 0 := by
      intro h
      have ht := TwoAngleKak.weighted_axis_nonzero H b
      change normSq3 f ≠ 0 at ht
      exact ht (by simp [normSq3, dot3, hf₀, hf₁, h])
    have hp₀ : p 0 = 0 := by
      rw [hf₀, zero_mul, zero_sub, neg_eq_zero] at hDet
      exact (mul_eq_zero.mp hDet).resolve_left hf₂
    refine ⟨p 2 / f 2, ?_⟩
    change p = (p 2 / f 2) • f
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [hf₀, hp₀]
    · simp [hf₁, hp₁]
    · simp only [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hf₂]
  · refine ⟨p 0 / f 0, ?_⟩
    change p = (p 0 / f 0) • f
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hf₀]
    · simp [hf₁, hp₁]
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hDet

/-- An active Case C gate forces the opposite weighted trace axes to
lie on a common line. The active bias can reach the pure endpoint. -/
theorem caseC_case1b_opposite_weighted_axes_collinear
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h k : Gate) (hg : g ∈ GA) (hh : h ∈ GB) (hk : k ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hgC : ¬ IsCaseAB g)
    (u v : Fin 3 → ℝ) (hu : HasWeightedCartanTraceAxis h b u)
    (hv : HasWeightedCartanTraceAxis k b v)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ t : ℝ, v = t • u := by
  obtain ⟨H, rfl, rfl⟩ := hu
  obtain ⟨J, rfl, rfl⟩ := hv
  have hY : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  obtain ⟨G, rfl, _, _⟩ := TwoAngleKak.exists_of_annihilation g hgU hgC _ _ hY
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg)))
  exact product_weighted_trace_axes_collinear a b ha hb GA GB G H J hAa hg hh hk hAnn

/-!
In the pure–mixed case, the following finite local groups pass every
two-letter test and every sandwich with the mixed arm at both ends.
The pure-arm Cartan input axis is tilted.

Use omegaDiag 1 (2/5) (2/5). Write X, Y, Z for the Pauli matrices,
M₁ = -Z, M₂ = (3 X + 4 Y)/5, M₃ = (4 X - 3 Y)/5, and
R(P,u,v) = u I + i v P. Take

* g = (R(Y,1/√2,1/√2) ⊗ R(M₃,1/√2,-1/√2))
    R(Z ⊗ M₁,2/√5,1/√5) R(X ⊗ M₂,2/√5,1/√5).
* h = R(Z ⊗ Y,1/√2,1/√2) R(X ⊗ X,1/√2,-1/√2).

The local alphabets are all powers of g and h respectively, with
g⁴ = h⁴ = I. Exact SymPy multiplication verifies the assertions on
the lengths above. The mediator trace of g (I ⊗ Y) gᴴ equals
(-96/125) Y on the pure arm, so its Cartan input axis cannot be
orthogonal to Y in any two-angle Cartan frame. For the three-letter
word g h g, the mediator trace on the unscaled probe
4 omegaDiag 1 (2/5) (2/5) ⊗ Y equals
(-13608/15625) Y ⊗ X + (13344/15625) Y ⊗ Z.
-/

open private TwoAngleKak.identity_axis_test cartanGate
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private biased_weighted_axis_along_input correlation_axis_of_bias_weight axial_caseC_frames
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

/-!
In the single-bias branch, the biased gate can remain axial and the
unbiased gate can be an iSWAP through every three-letter test.

Take omegaDiag (1/5) 0 (3/5), and use the local involutions

* g = (Y ⊗ I) (I + i Z ⊗ Y) (2 I + i X ⊗ X) / √10.
* h = (Y ⊗ I) (I + i Z ⊗ Y) (I + i X ⊗ Z) / 2.

The respective second Cartan angles are arctan(1/2) and π/4.
Exact SymPy multiplication verifies vanishing through length three.
For g h g h, acting by the rightmost letter first, the mediator trace
of the unscaled probe 4 omegaDiag (1/5) 0 (3/5) ⊗ Y is
(-24/125) Y ⊗ X. This coefficient is
-2 (1/5) sin(2 arctan(1/2)) cos(2 arctan(1/2)).
For the family replacing (2 I + i X ⊗ X) / √5 by
(I + i t X ⊗ X) / √(1 + t²) and the probe by
4 omegaDiag a 0 c ⊗ Y, the coefficient is
4 a t (t² - 1) / (1 + t²)².
-/

/-- At a nonmaximal second Cartan angle, both input and output frames
send the biased matter and shadow mediator directions to the first axis. -/
def HasBiasedAxialCartanFrame (g : Gate) : Prop :=
  ∃ (θ y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < y ∧ y < Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) •
      ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) y 0 * (VA ⊗ₖ VM)) ∧
    ∃ e s r t : ℝ, IsSign e ∧ IsSign s ∧ IsSign r ∧ IsSign t ∧
      (blochRot VA).mulVec ![0, 0, 1] = e • ![1, 0, 0] ∧
      (blochRot VM).mulVec ![0, 1, 0] = r • ![1, 0, 0] ∧
      (blochRot UA).mulVec ![1, 0, 0] = t • ![0, 0, 1] ∧
      (blochRot UM).mulVec ![1, 0, 0] = s • ![0, 1, 0]

set_option maxHeartbeats 600000 in
/-- With a single positive bias and opposite Case C gates, the biased
gate either has two maximal angles or has the indicated signed axial
frames with a maximal first angle. -/
theorem caseC_case2b_singleBias_iswap_or_axial
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0)
    (GA GB : Set Gate)
    (hAu : ∀ k ∈ GA, kᴴ * k = 1 ∧ k * kᴴ = 1)
    (hBu : ∀ k ∈ GB, kᴴ * k = 1 ∧ k * kᴴ = 1)
    (hAa : ∀ k ∈ GA, kᴴ ∈ GA) (hBa : ∀ k ∈ GB, kᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g ∨ HasBiasedAxialCartanFrame g := by
  have hc₁ : c ≠ a * 0 := by simpa only [mul_zero] using hc
  have hc₂ : c ≠ 0 * a := by simpa only [zero_mul] using hc
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨G, rfl, _, _, _⟩ := diagonal_aligned_frame a 0 c hc₁ GA GB hAa hAu
    g h hg hh (hBu h hh) hgC hhC hAnn
  obtain ⟨H, rfl, _, _, hHAlign⟩ := diagonal_aligned_frame 0 a c hc₂ GB GA hBa hBu
    h _ hh hg (hAu _ hg) hhC hgC hSwap
  let G' := TwoAngleKak.adj G
  have hg' : TwoAngleKak.gate G' ∈ GA := by
    rw [show TwoAngleKak.gate G' = (TwoAngleKak.gate G)ᴴ from TwoAngleKak.adj_gate G]
    exact hAa _ hg
  have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hh
  have hTest (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA) :
      dot3 (outputAxis H) (outputAxis F) = 0 := by
    have h := (diagonal_word_trace_tests a 0 c hc₁ F H (hAnn _ (genByLocal_siteA hf))
      (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hf)))).1
    have hOrth : dot3 (inputAxis H) (outputAxis F) = 0 := by
      rw [dot3_swap]
      exact TwoAngleKak.identity_axis_test H _ (by
        simpa only [Complex.ofReal_zero, zero_smul, add_zero] using h)
    rcases hHAlign with he | he
    · rwa [he] at hOrth
    · rw [he] at hOrth
      simp only [dot3, Pi.neg_apply] at hOrth ⊢
      linear_combination -hOrth
  have hHY : dot3 (outputAxis H) axisY = 0 := by
    rw [dot3_swap]
    exact TwoAngleKak.output_axis_orth_shadow H 0 a c hc₂ (hSwap _ (genByLocal_siteA hh'))
  have hWeighted (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA)
      (hPerp : dot3 (outputAxis H) (inputAxis F) = 0) :=
    biased_weighted_axis_along_input F a 0 c ha.ne' hc₁ (hAnn _ (genByLocal_siteA hf))
      (outputAxis H) (outputAxis_norm H) hHY hPerp
      (diagonal_word_trace_tests 0 a c hc₂ H F (hSwap _ (genByLocal_siteA hh))
        (hSwap _ (GenByLocal.mul_siteB hf (genByLocal_siteA hh)))).1
  obtain ⟨hx, hq, _⟩ := hWeighted G hg (hTest G' hg')
  by_cases hy : TwoAngleKak.cy G = Real.pi / 4
  · exact Or.inl ⟨TwoAngleKak.θ G, TwoAngleKak.UA G, TwoAngleKak.UM G,
      TwoAngleKak.VA G, TwoAngleKak.VM G, TwoAngleKak.uA G, TwoAngleKak.uM G,
      TwoAngleKak.vA G, TwoAngleKak.vM G, by
        change _ = Complex.exp _ • _
        simp only [TwoAngleKak.gate, cartanGate, hx, hy]⟩
  have hy' := lt_of_le_of_ne ((TwoAngleKak.cy_le G).trans (TwoAngleKak.cx_le G)) hy
  obtain ⟨_, hq', _⟩ := hWeighted G' hg' (by simpa only [G', adj_inputAxis] using hTest G hg)
  have hG := hAnn _ (genByLocal_siteA hg)
  have hG' := hAnn _ (genByLocal_siteA hg')
  obtain ⟨hz, hm, _⟩ := TwoAngleKak.diagonal_bias_data G a 0 c hc₁ hG
  have hz' := (TwoAngleKak.diagonal_bias_data G' a 0 c hc₁ hG').1
  have hY := TwoAngleKak.output_axis_orth_shadow G a 0 c hc₁ hG'
  have hY' : dot3 axisY (outputAxis G') = 0 :=
    (dot_axisZ_eq G axisY).trans hm
  have hCorr := correlation_axis_of_bias_weight a 0 c ha (by simp) hc₁ G H hY GA GB hg hh hAnn
  have hCorr' := correlation_axis_of_bias_weight a 0 c ha (by simp) hc₁ G' H hY' GA GB hg' hh hAnn
  refine Or.inr ⟨TwoAngleKak.θ G, TwoAngleKak.cy G, TwoAngleKak.UA G, TwoAngleKak.UM G,
    TwoAngleKak.VA G, TwoAngleKak.VM G, TwoAngleKak.uA G, TwoAngleKak.uM G,
    TwoAngleKak.vA G, TwoAngleKak.vM G, TwoAngleKak.cy_pos G, hy', ?_, ?_⟩
  · simp only [TwoAngleKak.gate, cartanGate, hx]
  · exact axial_caseC_frames G hz hz' hq hq' hy' hCorr hCorr'

open private dot3_add_left dot3_smul_left from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem case2b_head_axis_test
    (a b c : ℝ) (hc : c ≠ a * b)
    (GA GB : Set Gate) (G H : TwoAngleKak)
    (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 (TwoAngleKak.weightedTraceAxis H b) (outputAxis G) = 0 := by
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hs
  have hz := (TwoAngleKak.diagonal_bias_data H b a c hc' (hs _ (genByLocal_siteA hh))).1
  have ht := (diagonal_word_trace_tests a b c hc G H (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))).1
  exact TwoAngleKak.weighted_axis_orth H b hz _ ht

private theorem max_first_matter_second_ne_zero
    (G : TwoAngleKak) (hMax : TwoAngleKak.cx G = Real.pi / 4)
    (a : ℝ) (v : Fin 3 → ℝ)
    (hf : dot3 (TwoAngleKak.weightedTraceAxis G a) v = 0)
    (hv : dot3 (inputAxis G) v ≠ 0) :
    (blochRot (TwoAngleKak.VA G)).mulVec axisZ 1 ≠ 0 := by
  intro hz
  have hp : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have he : TwoAngleKak.weightedTraceAxis G a =
      Real.sin (2 * TwoAngleKak.cy G) • inputAxis G := by
    unfold TwoAngleKak.weightedTraceAxis inputAxis
    rw [← Matrix.mulVec_smul]
    refine congrArg ((blochRot (TwoAngleKak.VM G)ᴴ).mulVec) ?_
    rw [hz]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [hMax, hp, axisZ, fin3_vec_2]
  rw [he, dot3_smul_left] at hf
  have hs : 0 < Real.sin (2 * TwoAngleKak.cy G) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [TwoAngleKak.cy_pos G])
      (by linarith [TwoAngleKak.cy_le G, TwoAngleKak.cx_le G, Real.pi_pos])
  exact mul_ne_zero hs.ne' hv hf

private theorem first_maximal_axis_geometry (G : TwoAngleKak)
    (hx : TwoAngleKak.cx G = Real.pi / 4)
    (hz₀ : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 0 = 0)
    (hn₀ : (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY 0 = 0)
    (hn₂ : (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY 2 = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  let n := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY
  let R := blochRot (TwoAngleKak.UM G)
  change n 0 = 0 at hn₀
  change n 2 = 0 at hn₂
  have hn : n = n 1 • axisY := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa only [Pi.smul_apply, smul_eq_mul, axisY, fin3_vec_0, mul_zero] using hn₀
    · simp only [Pi.smul_apply, smul_eq_mul, axisY, fin3_vec_1, mul_one]
    · simpa only [Pi.smul_apply, smul_eq_mul, axisY, fin3_vec_2, mul_zero] using hn₂
  have hBack : R.mulVec n = axisY := by
    dsimp only [R, n]
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec,
      (blochRot_orthogonal _ (TwoAngleKak.uM G)).2, Matrix.one_mulVec]
  have hY : n 1 • R.mulVec axisY = axisY :=
    (Matrix.mulVec_smul _ _ _).symm.trans ((congrArg R.mulVec hn).symm.trans hBack)
  have hn₁ : n 1 ≠ 0 := by
    intro he
    rw [he, zero_smul] at hY
    have h := congrFun hY 1
    norm_num [axisY, fin3_vec_1] at h
  let t := (blochRot (TwoAngleKak.VA G)).mulVec axisZ 1
  have hPi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hCorr : correlationAxis G = t • R.mulVec axisY := by
    rw [← Matrix.mulVec_smul]
    change R.mulVec ![_ * _, t * _, 0] = _
    rw [hx, hPi, Real.sin_pi_div_two, hz₀, zero_mul, mul_one]
    refine congrArg R.mulVec ?_
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisY, fin3_vec_2]
  have he : correlationAxis G = (t / n 1) • axisY := by
    calc
      correlationAxis G = t • R.mulVec axisY := hCorr
      _ = (t / n 1) • (n 1 • R.mulVec axisY) := by rw [smul_smul, div_mul_cancel₀ _ hn₁]
      _ = (t / n 1) • axisY := congrArg ((t / n 1) • ·) hY
  rw [he]
  simp [axisY]

set_option maxHeartbeats 900000 in
private theorem first_maximal_correlation_axis
    (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hx : TwoAngleKak.cx G = Real.pi / 4) (hy : TwoAngleKak.cy G < Real.pi / 4)
    (hp : (blochRot (TwoAngleKak.VA G)).mulVec axisZ 1 ≠ 0)
    (hp' : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj G))).mulVec axisZ 1 ≠ 0)
    (hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA)
    (hCross : dot3 (inputAxis H) (outputAxis G) ≠ 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    correlationAxis G = correlationAxis G 1 • axisY := by
  let z := (blochRot (TwoAngleKak.VA G)).mulVec axisZ
  let m := (blochRot (TwoAngleKak.VM G)).mulVec axisY
  let n := (blochRot (TwoAngleKak.UM G)ᴴ).mulVec axisY
  let u := outputAxis G
  have hPi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hC : 0 < Real.cos (2 * TwoAngleKak.cy G) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [TwoAngleKak.cy_pos G, Real.pi_pos], by linarith⟩
  have hLocal := hAnn _ (genByLocal_siteA hg)
  obtain ⟨_, hm₂, hDual⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hLocal
  obtain ⟨_, hn₂, hDual'⟩ :=
    TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj G) a b c hc (hAnn _ (genByLocal_siteA hg'))
  have hm₀ : m 0 = 0 := by
    have h := hDual.symm
    simp only [hx, hPi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul,
      mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hC.ne')
  have hn₀ : n 0 = 0 := by
    have hx' : TwoAngleKak.cx (TwoAngleKak.adj G) = Real.pi / 4 := hx
    have h := hDual'.symm
    simp only [hx', hPi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul,
      mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp' hC.ne')
  have hYnorm : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
  have hmNorm : normSq3 m = 1 := (blochRot_dot _ (TwoAngleKak.vM G) _ _).trans hYnorm
  change m 2 = 0 at hm₂
  have hm₁ : m 1 ≠ 0 := by
    intro h
    simp [normSq3, dot3, hm₀, hm₂, h] at hmNorm
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hs
  have hHz := (TwoAngleKak.diagonal_bias_data H b a c hc' (hs _ (genByLocal_siteA hh))).1
  have hTraceNe : partialTraceM2 (TwoAngleKak.gate H *
      (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ pauliVec u) *
      (TwoAngleKak.gate H)ᴴ) ≠ 0 := by
    intro hZero
    have hpZero := weighted_axis_orth_of_trace H a c ha hHz u hZero
    have hfZero := case2b_head_axis_test a b c hc GA GB G H hg hh hAnn
    change dot3 (TwoAngleKak.weightedTraceAxis H b) u = 0 at hfZero
    simp only [weightedTraceAxis_split, dot3_add_left, dot3_smul_left] at hpZero hfZero
    have hDiff : c / a - b ≠ 0 := by
      intro he
      exact hc (((div_eq_iff ha).mp (sub_eq_zero.mp he)).trans (mul_comm b a))
    apply hCross
    apply (mul_eq_zero.mp (show
        (c / a - b) * cartanZCoefficient H * dot3 (inputAxis H) u = 0 by
      linear_combination (c / a) * hfZero - b * hpZero)).resolve_left
      (mul_ne_zero hDiff (cartanZCoefficient_pos H).ne')
  have hScalar := diagonal_word_scalar_trace a b c hc G H hLocal
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  dsimp only at hScalar
  have hm₀' : (blochRot (TwoAngleKak.VM G)).mulVec axisY 0 = 0 := hm₀
  have hVec : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have hPauli0 : pauliVec (0 : Fin 3 → ℝ) = 0 := by simp [pauliVec]
  simp only [hx, hPi, Real.cos_pi_div_two, Real.sin_pi_div_two, hm₀', mul_zero, zero_mul,
    mul_one, zero_sub, hVec, Matrix.mulVec_zero, hPauli0, Matrix.kronecker_zero, zero_add,
    Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at hScalar
  have hz₀ : z 0 = 0 := by
    have he := Complex.ofReal_eq_zero.mp
      ((smul_eq_zero.mp hScalar).resolve_right hTraceNe)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_right hC.ne')).resolve_right hm₁
  exact first_maximal_axis_geometry G hx hz₀ hn₀ hn₂

open private unit_axes_of_common_perp from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

/-- A two-angle Cartan frame whose larger angle is maximal. -/
def HasMaxFirstAngleCartanFrame (g : Gate) : Prop :=
  ∃ (θ y : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
    (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
    (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
    0 < y ∧ y ≤ Real.pi / 4 ∧
    g = Complex.exp (Complex.I * (θ : ℂ)) •
      ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) y 0 * (VA ⊗ₖ VM))

set_option maxHeartbeats 1400000 in
/-- The scalar row controls the oblique branch even at the exceptional
squared overlap when the active gate has maximal first Cartan angle. -/
theorem caseC_case2b_max_first_preservesZY_or_iswap
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ a * b)
    (GA GB : Set Gate)
    (hAa : ∀ k ∈ GA, kᴴ ∈ GA) (hBa : ∀ k ∈ GB, kᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB)
    (hgFrame : HasMaxFirstAngleCartanFrame g)
    (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    PreservesZY g ∨ IsIswapU g := by
  obtain ⟨θ, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyπ, hEq⟩ := hgFrame
  rcases lt_or_eq_of_le hyπ with hy' | rfl
  swap
  · exact Or.inr ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hEq⟩
  left
  let G := TwoAngleKak.mk θ (Real.pi / 4) y UA UM VA VM hUA hUM hVA hVM hy hyπ le_rfl
  change g = TwoAngleKak.gate G at hEq
  subst g
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hs
  have hHAnn := hs _ (genByLocal_siteA hh)
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h hhU hhC b a c hc' hHAnn
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hh
  have hG := hAnn _ (genByLocal_siteA hg)
  have hG' := hAnn _ (genByLocal_siteA hg')
  obtain ⟨hz, hm, hLaw⟩ := TwoAngleKak.diagonal_bias_data G a b c hc hG
  obtain ⟨hz', _, hLaw'⟩ := TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj G) a b c hc hG'
  have hY := TwoAngleKak.output_axis_orth_shadow G a b c hc hG'
  have hY' : dot3 axisY (outputAxis (TwoAngleKak.adj G)) = 0 :=
    (dot_axisZ_eq G axisY).trans hm
  have hAlign := unit_axes_of_common_perp (outputAxis G) (outputAxis (TwoAngleKak.adj G))
    (TwoAngleKak.weightedTraceAxis H b) (outputAxis_norm G) (outputAxis_norm _)
    (TwoAngleKak.weighted_axis_nonzero H b) hY hY'
    (weightedTraceAxis_shadow_orth H b a c hc' b (hs _ (genByLocal_siteA hh)))
    (case2b_head_axis_test a b c hc GA GB G H hg hh hAnn)
    (case2b_head_axis_test a b c hc GA GB (TwoAngleKak.adj G) H hg' hh hAnn)
  by_cases hCross : dot3 (inputAxis H) (outputAxis G) = 0
  · have hCross' := dot_zero_sign hCross (Or.inl rfl) hAlign
    have hRatio : a * b / (a * b - c) ≠ 0 :=
      div_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hc.symm)
    have hNe (x : ℝ) (hx : x = 0) : x ^ 2 ≠ a * b / (a * b - c) := by
      simpa [hx] using Ne.symm hRatio
    exact preserves_zy_of_correlations G ⟨hz, hLaw⟩ ⟨hz', hLaw'⟩
      (correlation_axis_of_nonexceptional_angle a b c ha hc G H hY (hNe _ hCross) GA GB hg hh hAnn)
      (correlation_axis_of_nonexceptional_angle a b c ha hc (TwoAngleKak.adj G) H hY'
        (hNe _ hCross') GA GB hg' hh hAnn)
  have hCross' : dot3 (inputAxis H) (outputAxis (TwoAngleKak.adj G)) ≠ 0 := by
    rcases hAlign with he | he
    · rwa [he]
    · intro h
      rw [he] at h
      apply hCross
      simp only [dot3, Pi.neg_apply] at h ⊢
      linear_combination -h
  have hWeight (F : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA) :
      dot3 (TwoAngleKak.weightedTraceAxis F a) (inputAxis H) = 0 := by
    simpa only [adj_outputAxis] using
      case2b_head_axis_test b a c hc' GB GA (TwoAngleKak.adj H) F hh' hf hs
  have hp := max_first_matter_second_ne_zero G rfl a (inputAxis H) (hWeight G hg)
    (by simpa only [← adj_outputAxis G, dot3_swap] using hCross')
  have hp' := max_first_matter_second_ne_zero (TwoAngleKak.adj G) rfl a (inputAxis H)
    (hWeight _ hg') (by simpa only [adj_inputAxis, dot3_swap] using hCross)
  have hGcorr := first_maximal_correlation_axis a b c ha hc GA GB G H hg hh rfl hy'
    hp hp' hg' hCross hAnn
  have hg'' : TwoAngleKak.gate (TwoAngleKak.adj (TwoAngleKak.adj G)) ∈ GA := by
    rw [TwoAngleKak.adj_gate, TwoAngleKak.adj_gate, Matrix.conjTranspose_conjTranspose]
    exact hg
  have hp'' : (blochRot (TwoAngleKak.VA (TwoAngleKak.adj (TwoAngleKak.adj G)))).mulVec axisZ 1 ≠ 0 := by
    change (blochRot (pauliZ * (VAᴴ * pauliZ)ᴴ)).mulVec axisZ 1 ≠ 0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_herm.eq,
      ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
    exact hp
  exact preserves_zy_of_correlations G ⟨hz, hLaw⟩ ⟨hz', hLaw'⟩ hGcorr
    (first_maximal_correlation_axis a b c ha hc GA GB (TwoAngleKak.adj G) H hg' hh rfl hy'
      hp' hp'' hg'' hCross' hAnn)

/-- Either an equal-angle witness or a maximal first-angle witness on
each arm suffices in the two-positive-bias case, for either sign of correlation. -/
theorem caseC_case2b_two_bias_ppt_of_equal_or_max_first_seeds
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      (∃ g ∈ GA, ¬ IsCaseAB g ∧ (HasEqualAngleCartanFrame g ∨ HasMaxFirstAngleCartanFrame g)) ∧
      (∃ h ∈ GB, ¬ IsCaseAB h ∧ (HasEqualAngleCartanFrame h ∨ HasMaxFirstAngleCartanFrame h)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hSeed : (∃ g ∈ GA, IsIswapU g) ∨ (∃ h ∈ GB, IsIswapU h)
  · exact caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa (fun _ _ => hSeed) hAnn W hW ρ hρ
  refine caseC_case2b_two_bias_ppt_of_preservesZY a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  intro hasA hasB
  obtain ⟨⟨g, hg, hgC, hG⟩, ⟨h, hh, hhC, hH⟩⟩ := hSeeds hasA hasB
  have hA : PreservesZY g ∨ IsIswapU g := by
    rcases hG with hEq | hMax
    · exact caseC_case2b_equal_angle_preservesZY_or_iswap a b c hc GA GB hAa g h hg hh
        hEq (hBu h hh) hhC hAnn
    · exact caseC_case2b_max_first_preservesZY_or_iswap a b c ha.ne' hb.ne' hc GA GB
        hAa hBa g h hg hh hMax (hBu h hh) hhC hAnn
  have hc' : c ≠ b * a := by rwa [mul_comm b a]
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hs
  have hB : PreservesZY h ∨ IsIswapU h := by
    rcases hH with hEq | hMax
    · exact caseC_case2b_equal_angle_preservesZY_or_iswap b a c hc' GB GA hBa h g hh hg
        hEq (hAu g hg) hgC hs
    · exact caseC_case2b_max_first_preservesZY_or_iswap b a c hb.ne' ha.ne' hc' GB GA
        hBa hAa h g hh hg hMax (hAu g hg) hgC hs
  exact ⟨⟨g, hg, hgC, hA.resolve_right (fun hI => hSeed (Or.inl ⟨g, hg, hI⟩))⟩,
    ⟨h, hh, hhC, hB.resolve_right (fun hI => hSeed (Or.inr ⟨h, hh, hI⟩))⟩⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final
