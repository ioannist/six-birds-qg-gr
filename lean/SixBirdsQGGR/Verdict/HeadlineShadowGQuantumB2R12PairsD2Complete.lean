import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.gate TwoAngleKak.adj
  TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.cy TwoAngleKak.UA TwoAngleKak.UM
  TwoAngleKak.VA TwoAngleKak.VM TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM
  TwoAngleKak.cy_pos TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.case1b_mixed_corr_direction
  TwoAngleKak.weightedTraceAxis case1b_probe_at_siteA dot_axisZ_eq axisY axisZ
  swap_genByLocal_annihilation swapPathMatrix_omegaDiag
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private inputAxis outputAxis inputAxis_norm outputAxis_norm adj_outputAxis adj_inputAxis
  weightedTraceAxis_split cartanTransverseAxis transverse_axis_orth_input cartanZCoefficient
  cartanZCoefficient_pos weightedTraceAxis_of_iswap dot3_swap dot3_smul_left dot3_add_left flip_dot_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem omegaDiag_bias_strict (a b c : ℝ) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef) : a < 1 ∧ b < 1 := by
  have d₀₁ := (Complex.nonneg_iff.mp (hPSD.diag_nonneg (i := (0, 1)))).1
  have d₁₀ := (Complex.nonneg_iff.mp (hPSD.diag_nonneg (i := (1, 0)))).1
  have d₁₁ := (Complex.nonneg_iff.mp (hPSD.diag_nonneg (i := (1, 1)))).1
  norm_num [omegaDiag, pauliZ, Matrix.kroneckerMap_apply] at d₀₁ d₁₀ d₁₁
  have ha : a ≤ 1 := by linarith
  have hb : b ≤ 1 := by linarith
  constructor
  · refine lt_of_le_of_ne ha ?_
    intro h
    apply hc
    rw [h, one_mul]
    linarith
  · refine lt_of_le_of_ne hb ?_
    intro h
    apply hc
    rw [h, mul_one]
    linarith

open private TwoAngleKak.adj_gate from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private CartanDualData cartan_dual_of_product_trace nonmaximal_plane_alignment
  undo_bloch_rotation adj_matter_axis
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private def inputMatterAxis (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.VA F)).mulVec axisZ

private def outputMatterAxisInCore (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UA F)ᴴ).mulVec axisZ

private def inputShadowInCore (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.VM F)).mulVec axisY

private def outputShadowInCore (F : TwoAngleKak) : Fin 3 → ℝ :=
  (blochRot (TwoAngleKak.UM F)ᴴ).mulVec axisY

private def cartanSineAxis (F : TwoAngleKak) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * Real.sin (2 * TwoAngleKak.cy F), p 1 * Real.sin (2 * TwoAngleKak.cx F), 0]

private def CartanCorrelationAlongY (F : TwoAngleKak) : Prop :=
  (∃ r : ℝ, cartanSineAxis F (inputMatterAxis F) = r • outputShadowInCore F) ∧
  (∃ s : ℝ, cartanSineAxis F (outputMatterAxisInCore F) = s • inputShadowInCore F)

private theorem unitary_adjoint {U : CMatrix Qubit Qubit}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) : Uᴴᴴ * Uᴴ = 1 ∧ Uᴴ * Uᴴᴴ = 1 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using ⟨hU.2, hU.1⟩

private theorem norm_axisY : normSq3 axisY = 1 := by simp [normSq3, dot3, axisY, fin3_vec_2]
private theorem norm_axisZ : normSq3 axisZ = 1 := by simp [normSq3, dot3, axisZ, fin3_vec_2]

private theorem inputMatterAxis_norm (F : TwoAngleKak) : normSq3 (inputMatterAxis F) = 1 :=
  (blochRot_dot _ (TwoAngleKak.vA F) _ _).trans norm_axisZ

private theorem dual_cartan_alignment (F : TwoAngleKak) (hy : TwoAngleKak.cy F < Real.pi / 4)
    (hF : CartanDualData F) (hAdj : CartanDualData (TwoAngleKak.adj F))
    (hW : CartanCorrelationAlongY F) :
    let p := inputMatterAxis F
    p 2 = 0 ∧ (TwoAngleKak.cx F = TwoAngleKak.cy F ∨ p 0 * p 1 = 0) ∧
      ∃ e f t : ℝ, IsSign e ∧ IsSign f ∧ IsSign t ∧
        inputShadowInCore F = e • p ∧ outputShadowInCore F = f • p ∧
        outputMatterAxisInCore F = t • p := by
  intro p
  let q := outputMatterAxisInCore F
  let m := inputShadowInCore F
  let n := outputShadowInCore F
  obtain ⟨hp₂, hp⟩ := hF
  obtain ⟨hq₂, hq⟩ := hAdj
  have hAdjAxis : inputMatterAxis (TwoAngleKak.adj F) = -q := adj_matter_axis F hq₂
  change inputMatterAxis (TwoAngleKak.adj F) 2 = 0 at hq₂
  rw [hAdjAxis, Pi.neg_apply, neg_eq_zero] at hq₂
  change (inputMatterAxis (TwoAngleKak.adj F)) 0 * Real.cos (2 * TwoAngleKak.cx F) *
      Real.sin (2 * TwoAngleKak.cy F) * n 1 =
    (inputMatterAxis (TwoAngleKak.adj F)) 1 * Real.sin (2 * TwoAngleKak.cx F) *
      Real.cos (2 * TwoAngleKak.cy F) * n 0 at hq
  have hDualQ : q 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F) * n 1 =
      q 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F) * n 0 := by
    simpa only [hAdjAxis, Pi.neg_apply, neg_mul, neg_inj] using hq
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hW
  exact ⟨hp₂, nonmaximal_plane_alignment _ _ (TwoAngleKak.cy_pos F) (TwoAngleKak.cy_le F)
    (TwoAngleKak.cx_le F) hy p q m n (inputMatterAxis_norm F)
    ((blochRot_dot _ (unitary_adjoint (TwoAngleKak.uA F)) _ _).trans norm_axisZ)
    ((blochRot_dot _ (TwoAngleKak.vM F) _ _).trans norm_axisY)
    ((blochRot_dot _ (unitary_adjoint (TwoAngleKak.uM F)) _ _).trans norm_axisY)
    hp₂ hq₂ r s hr hs hp hDualQ⟩

private theorem mixed_cartan_frame
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ F : TwoAngleKak, g = (TwoAngleKak.gate F) ∧
      (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0 ∧
      (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0 ∧
      (inputAxis F = outputAxis F ∨ inputAxis F = -outputAxis F) := by
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hy, hyx, hx, hU, he, hm, hn, _, _, hAxis⟩ :=
    caseC_case1b_mixed_correlation_axis a b ha.1 ha.2 hb GA GB hAa g h hg hh hgU hhU hgC hhC hAnn
  exact ⟨TwoAngleKak.mk θ cx cy UA UM VA VM
    (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) hy hyx hx,
    he, hm, hn, hAxis⟩

private theorem cartan_axes (F : TwoAngleKak) :
    HasTwoAngleCartanAxes (TwoAngleKak.gate F) (inputAxis F) (outputAxis F) :=
  ⟨(TwoAngleKak.θ F), (TwoAngleKak.cx F), (TwoAngleKak.cy F), (TwoAngleKak.UA F), (TwoAngleKak.UM F), (TwoAngleKak.VA F), (TwoAngleKak.VM F), (TwoAngleKak.uA F), (TwoAngleKak.uM F), (TwoAngleKak.vA F), (TwoAngleKak.vM F),
    (TwoAngleKak.cy_pos F), (TwoAngleKak.cy_le F), (TwoAngleKak.cx_le F), rfl, rfl, rfl⟩

private theorem dot_zero_sign {u v : Fin 3 → ℝ} (h : dot3 u v = 0)
    {u' v' : Fin 3 → ℝ} (hu : u' = u ∨ u' = -u) (hv : v' = v ∨ v' = -v) :
    dot3 u' v' = 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [dot3] at h ⊢ <;> linarith

private theorem weightedTraceAxis_dot_input (F : TwoAngleKak) (b : ℝ) :
    dot3 (TwoAngleKak.weightedTraceAxis F b) (inputAxis F) = cartanZCoefficient F := by
  rw [weightedTraceAxis_split, dot3_add_left, dot3_smul_left, dot3_smul_left,
    transverse_axis_orth_input, show dot3 (inputAxis F) (inputAxis F) = 1 from inputAxis_norm F]
  ring

private theorem weighted_orth_excludes_parallel (F : TwoAngleKak) (b : ℝ)
    (u : Fin 3 → ℝ) (hu : normSq3 u = 1)
    (h : dot3 (TwoAngleKak.weightedTraceAxis F b) u = 0) :
    dot3 (inputAxis F) u ^ 2 < 1 := by
  let v := inputAxis F
  have hv := inputAxis_norm F
  have hN (w : Fin 3 → ℝ) : 0 ≤ normSq3 w := by
    simp only [normSq3, dot3]
    nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hBound : dot3 v u ^ 2 ≤ 1 := by
    have he := hN (u - dot3 v u • v)
    simp only [normSq3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he hu hv ⊢
    nlinarith only [he,
      congrArg (fun x : ℝ => x * (v 0 * u 0 + v 1 * u 1 + v 2 * u 2) ^ 2) hv, hu]
  apply lt_of_le_of_ne hBound
  intro e
  have hEq := unit_parallel_of_dot_sq_eq_one v u hv hu e
  have hK := cartanZCoefficient_pos F
  have hDot := weightedTraceAxis_dot_input F b
  have hf : ∀ (x : ℝ), dot3 (TwoAngleKak.weightedTraceAxis F b) (x • v) =
      x * cartanZCoefficient F := by
    intro x
    rw [dot3_swap, dot3_smul_left, dot3_swap v]
    exact congrArg (x * ·) hDot
  rw [hEq, hf] at h
  have hz := (mul_eq_zero.mp h).resolve_right hK.ne'
  rw [hz] at e
  norm_num at e

private theorem mixed_cartan_axis_test (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hm : (blochRot (TwoAngleKak.VM G)).mulVec axisY 2 = 0)
    (hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj G))).mulVec axisY 2 = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 (TwoAngleKak.weightedTraceAxis H b) (outputAxis G) = 0 := by
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hs
  exact (TwoAngleKak.case1b_mixed_corr_direction G H a b ha hb
    (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg)))
    (case1b_probe_at_siteA b a ha _ (hs _ (genByLocal_siteA hh)))
    hm hn (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))).2.1

private theorem not_maximal_of_weighted_axis_test (F : TwoAngleKak) (b : ℝ)
    (u : Fin 3 → ℝ)
    (hTest : dot3 (TwoAngleKak.weightedTraceAxis F b) u = 0)
    (hNonperp : dot3 (inputAxis F) u ≠ 0) :
    TwoAngleKak.cy F < Real.pi / 4 := by
  apply lt_of_le_of_ne ((TwoAngleKak.cy_le F).trans (TwoAngleKak.cx_le F))
  intro hy
  have hx := le_antisymm (TwoAngleKak.cx_le F) (hy ▸ TwoAngleKak.cy_le F)
  exact hNonperp (by rwa [weightedTraceAxis_of_iswap F b hx hy] at hTest)

private theorem input_axis_sign_nonperp {u u' v : Fin 3 → ℝ}
    (hu : u' = u ∨ u' = -u) (h : dot3 u v ≠ 0) : dot3 u' v ≠ 0 := by
  rcases hu with rfl | rfl
  · exact h
  · intro hz
    apply h
    simpa only [show -u = (-1 : ℝ) • u by simp, dot3_smul_left, neg_one_mul, neg_eq_zero]
      using hz

/-- Two aligned Cartan frames with a strictly oblique angle between the
opposite mediator axes and with smaller angles below their Weyl boundary. -/
def HasObliqueCartanPair
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : Prop :=
  ∃ (θg xg yg θh xh yh : ℝ) (Ag Mg Bg Ng Ah Mh Bh Nh : CMatrix Qubit Qubit),
    0 < yg ∧ yg ≤ xg ∧ xg ≤ Real.pi / 4 ∧ yg < Real.pi / 4 ∧
    0 < yh ∧ yh ≤ xh ∧ xh ≤ Real.pi / 4 ∧ yh < Real.pi / 4 ∧
    (∀ U ∈ ({Ag, Mg, Bg, Ng, Ah, Mh, Bh, Nh} : Set (CMatrix Qubit Qubit)),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
    g = Complex.exp (Complex.I * (θg : ℂ)) •
      ((Ag ⊗ₖ Mg) * kakCore xg yg 0 * (Bg ⊗ₖ Ng)) ∧
    h = Complex.exp (Complex.I * (θh : ℂ)) •
      ((Ah ⊗ₖ Mh) * kakCore xh yh 0 * (Bh ⊗ₖ Nh)) ∧
    let u := (blochRot Mg).mulVec ![0, 0, 1]
    let v := (blochRot Mh).mulVec ![0, 0, 1]
    let u' := (blochRot Ngᴴ).mulVec ![0, 0, 1]
    let v' := (blochRot Nhᴴ).mulVec ![0, 0, 1]
    (u' = u ∨ u' = -u) ∧ (v' = v ∨ v' = -v) ∧
    dot3 ![0, 1, 0] u = 0 ∧ dot3 ![0, 1, 0] v = 0 ∧
    0 < dot3 v u ^ 2 ∧ dot3 v u ^ 2 < 1

set_option maxHeartbeats 400000 in
/-- For opposite Case C gates in the mixed product state, the perpendicular
branch yields two iSWAPs. Every remaining pair has aligned input and output
axes on each arm, a strictly oblique opposite pair, and nonmaximal second
angles in the selected Cartan frames. -/
theorem caseC_case1b_mixed_pair_axis_dichotomy
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    (IsIswapU g ∧ IsIswapU h) ∨
      HasObliqueCartanPair g h := by
  obtain ⟨G, rfl, hmG, hnG, hAlignG⟩ :=
    mixed_cartan_frame a b ha hb.1 GA GB hAa g h hg hh (hAu g hg) (hBu h hh) hgC hhC hAnn
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hs
  obtain ⟨H, rfl, hmH, hnH, hAlignH⟩ :=
    mixed_cartan_frame b a hb ha.1 GB GA hBa h _ hh hg (hBu h hh) (hAu _ hg) hhC hgC hs
  by_cases hPerp : dot3 (outputAxis H) (outputAxis G) = 0
  · exact Or.inl (caseC_case1b_mixed_iswap_of_perpendicular_cartan_axes a b ha hb GA GB
      hAu hBu hAa hBa _ _ hg hh hgC hhC _ _ _ _ (cartan_axes G) (cartan_axes H) hPerp
      (dot_zero_sign hPerp hAlignH (Or.inl rfl))
      (dot_zero_sign hPerp (Or.inl rfl) hAlignG)
      (dot_zero_sign hPerp hAlignH hAlignG) hAnn)
  · have hG := mixed_cartan_axis_test b a hb.1 ha.1 GB GA H G hh hg hmH hnH hs
    have hH := mixed_cartan_axis_test a b ha.1 hb.1 GA GB G H hg hh hmG hnG hAnn
    have hCrossG : dot3 (outputAxis G) (outputAxis H) ≠ 0 := by rwa [dot3_swap]
    have hNonH := input_axis_sign_nonperp hAlignH hPerp
    have hNonG := input_axis_sign_nonperp hAlignG hCrossG
    have hGy := not_maximal_of_weighted_axis_test G a (outputAxis H) hG hNonG
    have hHy := not_maximal_of_weighted_axis_test H b (outputAxis G) hH hNonH
    have hSq := weighted_orth_excludes_parallel H b _ (outputAxis_norm G) hH
    have hSq' : dot3 (outputAxis H) (outputAxis G) ^ 2 < 1 := by
      rcases hAlignH with h | h
      · rwa [h] at hSq
      · have hDot : dot3 (inputAxis H) (outputAxis G) =
            -dot3 (outputAxis H) (outputAxis G) := by
          rw [h, show -outputAxis H = (-1 : ℝ) • outputAxis H by simp,
            dot3_smul_left, neg_one_mul]
        rwa [hDot, neg_sq] at hSq
    have hY (F : TwoAngleKak)
        (hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0) :
        dot3 axisY (outputAxis F) = 0 := by
      rw [← adj_inputAxis]
      exact (dot_axisZ_eq (TwoAngleKak.adj F) axisY).trans hn
    refine Or.inr ⟨TwoAngleKak.θ G, TwoAngleKak.cx G, TwoAngleKak.cy G,
      TwoAngleKak.θ H, TwoAngleKak.cx H, TwoAngleKak.cy H,
      TwoAngleKak.UA G, TwoAngleKak.UM G, TwoAngleKak.VA G, TwoAngleKak.VM G,
      TwoAngleKak.UA H, TwoAngleKak.UM H, TwoAngleKak.VA H, TwoAngleKak.VM H,
      TwoAngleKak.cy_pos G, TwoAngleKak.cy_le G, TwoAngleKak.cx_le G,
      hGy,
      TwoAngleKak.cy_pos H, TwoAngleKak.cy_le H, TwoAngleKak.cx_le H,
      hHy,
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



/-- In the nonnegative diagonal rank-two case, positivity makes both
nonzero biases strictly mixed. Correlation transfer then gives the same
opposite-pair dichotomy as for the product state. -/
theorem caseC_case2b_nonnegative_pair_axis_dichotomy
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 ≤ c) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    (IsIswapU g ∧ IsIswapU h) ∨ HasObliqueCartanPair g h := by
  obtain ⟨ha', hb'⟩ := omegaDiag_bias_strict a b c hc hPSD
  obtain ⟨hg', hh', hAa', hBa', _, _, hAnn'⟩ :=
    caseC_case2b_nonnegative_pair_to_case1b a b c ha hb hc₀ hc
      GA GB hAu hAm hAa hBu hBm hBa g h hg hh hgC hhC hAnn
  exact caseC_case1b_mixed_pair_axis_dichotomy a b ⟨ha, ha'⟩ ⟨hb, hb'⟩ _ _
    (fun k hk => hAu k hk.1) (fun k hk => hBu k hk.1) hAa' hBa'
    g h hg' hh' hgC hhC hAnn'

open private PauliString PauliStep PauliStep.rotate PauliStep.sign PauliStep.act
  PauliStep.shape PauliStep.weight PauliChoice PauliChoice.unchanged PauliChoice.cosine PauliChoice.sine
  PauliPath pauliPaths pauliPathValue stringPhase pauliPhase pauliCoefficient pauliWord
  pauliWord_append pauliWordTerms pauliWordTerms_coefficient pauliWordCoefficients_eq_backward
  backwardPauliCoefficient_eq_paths eval_pauliWordTerms axialMatterTerms axialMatterSupport
  axialMatterTerms_support axialMatterCoefficient_IIY axialMatterCoefficient_ZIY
  axialMatterCoefficient_IZY eval_axialMatterTerms pauliCoefficient_eq_zero_of_partialTrace
  axialStepsG axialStepsH
  Case1bSignedAxialParameters.stepsA Case1bSignedAxialParameters.stepsB
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private PauliTerms PauliStep.onTerms PauliStep.onCoefficients
  PauliStep.coefficient_onTerms stringAnti stringLabelMul stringAnti_labelMul stringLabelMul_involutive
  pauliAnti pauliLabelMul
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private def ZeroMatterCoefficients (L : PauliTerms) : Prop :=
  ∀ i j : Fin 4, pauliCoefficient (i, j, 0) L = 0

private theorem pauliWordTerms_append (xs ys : List PauliStep) (L : PauliTerms) :
    pauliWordTerms (xs ++ ys) L = pauliWordTerms ys (pauliWordTerms xs L) :=
  List.foldl_append

private theorem pauli_phase_inverse (i j : Fin 4) :
    pauliPhase i (pauliLabelMul i j) * pauliPhase i j = 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliPhase, pauliLabelMul, fin4_vec_0, fin4_vec_1, fin4_vec_2, fin4_vec_3,
      Complex.I_mul_I]

private theorem string_phase_inverse (p q : PauliString) :
    stringPhase p (stringLabelMul p q) * stringPhase p q = 1 := by
  simp only [stringPhase, stringLabelMul]
  calc
    _ = (pauliPhase p.1 (pauliLabelMul p.1 q.1) * pauliPhase p.1 q.1) *
        (pauliPhase p.2.1 (pauliLabelMul p.2.1 q.2.1) * pauliPhase p.2.1 q.2.1) *
        (pauliPhase p.2.2 (pauliLabelMul p.2.2 q.2.2) * pauliPhase p.2.2 q.2.2) := by ring
    _ = 1 := by simp only [pauli_phase_inverse, mul_one]

private theorem zeroMatter_remove_sign (p : PauliString) (c : ℂ) (hc : c ≠ 0)
    (L : PauliTerms)
    (hz : ZeroMatterCoefficients (PauliStep.onTerms (PauliStep.sign p c) L)) :
    ZeroMatterCoefficients L := by
  intro i j
  have he := hz i j
  rw [PauliStep.coefficient_onTerms] at he
  simp only [PauliStep.onCoefficients] at he
  split at he
  · exact (mul_eq_zero.mp he).resolve_left hc
  · exact he

private theorem zeroMatter_remove_rotation (p : PauliString) (c s : ℂ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hLocal : p.2.2 = 0 ∨ p.1 = 0 ∧ p.2.1 = 0)
    (L : PauliTerms)
    (hz : ZeroMatterCoefficients (PauliStep.onTerms (PauliStep.rotate p c s) L)) :
    ZeroMatterCoefficients L := by
  intro i j
  let q : PauliString := (i, j, 0)
  let r := stringLabelMul p q
  let f : PauliString → ℂ := fun t => pauliCoefficient t L
  have h₁ : PauliStep.onCoefficients (PauliStep.rotate p c s) f q = 0 := by
    rw [← PauliStep.coefficient_onTerms]
    exact hz i j
  by_cases hAnti : stringAnti p q = true
  · have hr : r.2.2 = 0 := by
      rcases hLocal with hm | ⟨ha, hb⟩
      · change pauliLabelMul p.2.2 0 = 0
        rw [hm]
        rfl
      · have hZero (k : Fin 4) : pauliAnti 0 k = false := by fin_cases k <;> decide
        have hZero' (k : Fin 4) : pauliAnti k 0 = false := by fin_cases k <;> decide
        simp only [stringAnti, q, ha, hb, hZero, hZero'] at hAnti
        contradiction
    have h₂ : PauliStep.onCoefficients (PauliStep.rotate p c s) f r = 0 := by
      rw [← PauliStep.coefficient_onTerms]
      rcases r with ⟨i', j', k'⟩
      change k' = 0 at hr
      subst k'
      exact hz i' j'
    have hAntiR : stringAnti p r = true := (stringAnti_labelMul p q).trans hAnti
    have hInv : stringLabelMul p r = q := stringLabelMul_involutive p q
    change (if stringAnti p q then c * f q + (Complex.I * stringPhase p r) * s * f r
      else f q) = 0 at h₁
    change (if stringAnti p r then c * f r +
      (Complex.I * stringPhase p (stringLabelMul p r)) * s * f (stringLabelMul p r) else f r) = 0 at h₂
    rw [if_pos hAnti] at h₁
    rw [if_pos hAntiR, hInv] at h₂
    change f q = 0
    have he : (Complex.I * stringPhase p r) * (Complex.I * stringPhase p q) = -1 := by
      have h := string_phase_inverse p q
      change stringPhase p r * stringPhase p q = 1 at h
      calc
        _ = Complex.I ^ 2 * (stringPhase p r * stringPhase p q) := by ring
        _ = _ := by rw [h, mul_one, Complex.I_sq]
    linear_combination c * h₁ - (Complex.I * stringPhase p r) * s * h₂ -
      f q * hcs + s ^ 2 * f q * he
  · simpa only [PauliStep.onCoefficients, hAnti, if_false, f, q] using h₁


private def axialCoreG (Cx Sx Cy Sy : ℂ) : List PauliStep :=
  [PauliStep.rotate (2, 0, 1) Cy Sy, PauliStep.rotate (3, 0, 2) Cx Sx]

private def axialCoreH (Dx Tx Dy Ty c s : ℂ) : List PauliStep :=
  [PauliStep.rotate (0, 0, 2) c (-s), PauliStep.rotate (0, 2, 3) Dy (-Ty),
   PauliStep.rotate (0, 3, 2) Dx Tx]

private def phasedAxialStepsG (Cx Sx Cy Sy A B C D u v : ℂ) : List PauliStep :=
  axialStepsG Cx Sx Cy Sy A B C D ++ [PauliStep.rotate (3, 0, 0) u v]

private def phasedAxialStepsH (Dx Tx Dy Ty E F G H c s p q : ℂ) : List PauliStep :=
  axialStepsH Dx Tx Dy Ty E F G H c s ++ [PauliStep.rotate (0, 3, 0) p q]

private theorem gH_YXI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D u v : ℂ) :
    pauliCoefficient (2, 1, 0)
        (pauliWordTerms ((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)) (axialMatterTerms a b)) =
      -B*C*D*Sy*Ty*u*(Dx*b*c + Tx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [chooseCos, sine (2, 3, 3), chooseCos, chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)]),
      ((0, 0, 2), [sine (2, 2, 2), sine (2, 0, 1), sine (2, 0, 3), chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [phasedAxialStepsG, axialCoreH, axialStepsG, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsG, axialCoreH, axialStepsG, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_IZY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem gH_XXI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D u v : ℂ) :
    pauliCoefficient (1, 1, 0)
        (pauliWordTerms ((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)) (axialMatterTerms a b)) =
      -B*C*D*Sy*Ty*v*(Dx*b*c + Tx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [chooseCos, sine (1, 3, 3), chooseCos, sine (2, 3, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)]),
      ((0, 0, 2), [sine (1, 2, 2), sine (1, 0, 1), sine (1, 0, 3), sine (2, 0, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)).reverse.map PauliStep.shape) (1, 1, 0) = paths := by
    simp only [phasedAxialStepsG, axialCoreH, axialStepsG, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsG, axialCoreH, axialStepsG, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_IZY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem hG_XYI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s E F G H p q : ℂ) :
    pauliCoefficient (1, 2, 0)
        (pauliWordTerms ((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)) (axialMatterTerms a b)) =
      -F*G*Sy*Ty*p*(-Cx*a*c + Sx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [chooseCos, sine (3, 2, 1), chooseCos, chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay]),
      ((0, 0, 2), [sine (2, 2, 2), sine (0, 2, 3), chooseCos, sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)).reverse.map PauliStep.shape) (1, 2, 0) = paths := by
    simp only [phasedAxialStepsH, axialCoreG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsH, axialCoreG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem hG_XXI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s E F G H p q : ℂ) :
    pauliCoefficient (1, 1, 0)
        (pauliWordTerms ((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)) (axialMatterTerms a b)) =
      -F*G*Sy*Ty*q*(-Cx*a*c + Sx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [chooseCos, sine (3, 1, 1), sine (3, 2, 1), chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay]),
      ((0, 0, 2), [sine (2, 1, 2), sine (0, 1, 3), sine (0, 2, 3), sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)).reverse.map PauliStep.shape) (1, 1, 0) = paths := by
    simp only [phasedAxialStepsH, axialCoreG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsH, axialCoreG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem hgH_XYI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H u v p q : ℂ) :
    pauliCoefficient (1, 2, 0)
        (pauliWordTerms ((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)) (axialMatterTerms a b)) =
      -F*G*Sy*Ty*(-A*Cx*Dx*a*c*p*u + A*Dx*Sx*p*s*u - B*Cx*D*Tx*q*s*v - B*D*Sx*Tx*a*c*q*v) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [chooseCos, stay, stay, chooseCos, stay, chooseCos, stay, stay, chooseCos, sine (3, 2, 1), chooseCos, chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay]),
      ((0, 0, 2), [chooseCos, stay, stay, chooseCos, stay, chooseCos, stay, stay, sine (2, 2, 2), sine (0, 2, 3), chooseCos, sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay]),
      ((0, 0, 2), [sine (1, 1, 2), stay, stay, sine (2, 1, 2), chooseCos, stay, chooseCos, stay, chooseCos, sine (0, 1, 3), sine (0, 2, 3), sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay]),
      ((3, 0, 2), [sine (1, 1, 2), stay, stay, sine (2, 1, 2), chooseCos, stay, chooseCos, stay, sine (1, 1, 0), sine (3, 1, 1), sine (3, 2, 1), chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)).reverse.map PauliStep.shape) (1, 2, 0) = paths := by
    simp only [phasedAxialStepsH, phasedAxialStepsG, axialCoreH, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsH, phasedAxialStepsG, axialCoreH, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem hgH_YYI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H u v p q : ℂ) :
    pauliCoefficient (2, 2, 0)
        (pauliWordTerms ((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)) (axialMatterTerms a b)) =
      F*G*Sy*Ty*(-A*Cx*Dx*a*c*p*v + A*Dx*Sx*p*s*v + B*Cx*D*Tx*q*s*u + B*D*Sx*Tx*a*c*q*u) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [chooseCos, stay, stay, sine (1, 2, 0), stay, chooseCos, stay, stay, chooseCos, sine (3, 2, 1), chooseCos, chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay]),
      ((0, 0, 2), [chooseCos, stay, stay, sine (1, 2, 0), stay, chooseCos, stay, stay, sine (2, 2, 2), sine (0, 2, 3), chooseCos, sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay]),
      ((0, 0, 2), [sine (2, 1, 2), stay, stay, chooseCos, chooseCos, stay, chooseCos, stay, chooseCos, sine (0, 1, 3), sine (0, 2, 3), sine (0, 2, 1), chooseCos, stay, stay, chooseCos, stay, sine (0, 0, 2), stay]),
      ((3, 0, 2), [sine (2, 1, 2), stay, stay, chooseCos, chooseCos, stay, chooseCos, stay, sine (1, 1, 0), sine (3, 1, 1), sine (3, 2, 1), chooseCos, chooseCos, stay, stay, chooseCos, stay, sine (3, 0, 2), stay])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (axialCoreH Dx Tx Dy Ty c s)).reverse.map PauliStep.shape) (2, 2, 0) = paths := by
    simp only [phasedAxialStepsH, phasedAxialStepsG, axialCoreH, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsH, phasedAxialStepsG, axialCoreH, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem ghG_YXI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H u v p q : ℂ) :
    pauliCoefficient (2, 1, 0)
        (pauliWordTerms ((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)) (axialMatterTerms a b)) =
      -B*C*D*Sy*Ty*(Cx*Dx*E*b*c*p*u + Cx*E*Tx*p*s*u - Dx*F*H*Sx*q*s*v + F*H*Sx*Tx*b*c*q*v) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [chooseCos, stay, chooseCos, stay, stay, chooseCos, stay, stay, chooseCos, sine (2, 3, 3), chooseCos, chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)]),
      ((0, 0, 2), [chooseCos, stay, chooseCos, stay, stay, chooseCos, stay, stay, sine (2, 2, 2), sine (2, 0, 1), sine (2, 0, 3), chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)]),
      ((0, 0, 2), [sine (1, 1, 2), stay, sine (1, 2, 2), stay, chooseCos, stay, chooseCos, stay, chooseCos, sine (1, 0, 1), sine (1, 0, 3), sine (2, 0, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)]),
      ((0, 3, 2), [sine (1, 1, 2), stay, sine (1, 2, 2), stay, chooseCos, stay, chooseCos, stay, sine (1, 1, 0), sine (1, 3, 3), chooseCos, sine (2, 3, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [phasedAxialStepsG, phasedAxialStepsH, axialCoreG, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsG, phasedAxialStepsH, axialCoreG, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_IZY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem ghG_YYI_phased_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H u v p q : ℂ) :
    pauliCoefficient (2, 2, 0)
        (pauliWordTerms ((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)) (axialMatterTerms a b)) =
      B*C*D*Sy*Ty*(Cx*Dx*E*b*c*q*u + Cx*E*Tx*q*s*u + Dx*F*H*Sx*p*s*v - F*H*Sx*Tx*b*c*p*v) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let stay := PauliChoice.unchanged
  let chooseCos := PauliChoice.cosine
  let sine := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [chooseCos, stay, sine (2, 1, 0), stay, stay, chooseCos, stay, stay, chooseCos, sine (2, 3, 3), chooseCos, chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)]),
      ((0, 0, 2), [chooseCos, stay, sine (2, 1, 0), stay, stay, chooseCos, stay, stay, sine (2, 2, 2), sine (2, 0, 1), sine (2, 0, 3), chooseCos, chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)]),
      ((0, 0, 2), [sine (1, 2, 2), stay, chooseCos, stay, chooseCos, stay, chooseCos, stay, chooseCos, sine (1, 0, 1), sine (1, 0, 3), sine (2, 0, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 0, 2)]),
      ((0, 3, 2), [sine (1, 2, 2), stay, chooseCos, stay, chooseCos, stay, chooseCos, stay, sine (1, 1, 0), sine (1, 3, 3), chooseCos, sine (2, 3, 3), chooseCos, stay, chooseCos, chooseCos, stay, sine (0, 3, 2)])]
  have hPaths : pauliPaths axialMatterSupport
      (((phasedAxialStepsG Cx Sx Cy Sy A B C D u v) ++ (phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) ++ (axialCoreG Cx Sx Cy Sy)).reverse.map PauliStep.shape) (2, 2, 0) = paths := by
    simp only [phasedAxialStepsG, phasedAxialStepsH, axialCoreG, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, stay, chooseCos, sine]
  simp only [phasedAxialStepsG, phasedAxialStepsH, axialCoreG, axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_IZY, stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring


private def axialStepsAdjG (Cx Sx Cy Sy A B C D : ℂ) : List PauliStep :=
  [PauliStep.sign (1, 0, 0) B, PauliStep.sign (2, 0, 0) A, PauliStep.sign (0, 0, 1) D,
    PauliStep.sign (0, 0, 2) C, PauliStep.rotate (3, 0, 2) Cx (-Sx),
    PauliStep.rotate (2, 0, 1) Cy (-Sy)]

private def axialStepsAdjH (Dx Tx Dy Ty E F G H c s : ℂ) : List PauliStep :=
  [PauliStep.rotate (0, 0, 2) c (-s), PauliStep.sign (0, 1, 0) F,
    PauliStep.sign (0, 2, 0) E, PauliStep.sign (0, 0, 1) H, PauliStep.sign (0, 0, 2) G,
    PauliStep.rotate (0, 3, 2) Dx (-Tx), PauliStep.rotate (0, 2, 3) Dy Ty,
    PauliStep.rotate (0, 0, 2) c s]

private theorem hg_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (2, 1, 0)
        (pauliWordTerms ((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s)) (axialMatterTerms a b)) =
      -B*C*D*E*Sy*Ty*(Dx*b*c + Tx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s)).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem gh_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (1, 2, 0)
        (pauliWordTerms ((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D)) (axialMatterTerms a b)) =
      -A*F*G*Sy*Ty*(-Cx*a*c + Sx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D)).reverse.map PauliStep.shape) (1, 2, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem hgh_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (2, 1, 0)
        (pauliWordTerms ((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s)) (axialMatterTerms a b)) =
      -B*D*E*Sy*Ty*(C*Dx*E*F*H*b*c + C*Dy*H*Tx*s + Cx*Dy*F*G*Tx*s + Dy*F*G*Sx*Tx*a*c) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 3, 2), [u, u, v, u, u, v, w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2), u, v, v, v, u, u, u, u]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, w (1, 2, 0), w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 0, 2), [u, u, v, u, u, w (2, 2, 2), w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2), u, u, u, v, u, u, v, u])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s)).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem ghg_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (1, 2, 0)
        (pauliWordTerms ((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D)) (axialMatterTerms a b)) =
      -A*D*F*Sy*Ty*(-A*B*Cx*G*a*c + B*C*Cy*Dx*H*Sx*s - B*C*Cy*H*Sx*Tx*b*c + Cy*G*Sx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((3, 0, 2), [u, v, u, u, v, w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u, v, v, v, u, u, u]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, v, w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [u, v, u, u, w (2, 2, 2), v, u, v, u, v, u, w (2, 1, 0), w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2)]),
      ((0, 0, 2), [u, v, u, u, w (2, 2, 2), w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u, u, u, v, u, u, v])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D)).reverse.map PauliStep.shape) (1, 2, 0) = paths := by
    simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem adjHgh_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (2, 1, 0)
        (pauliWordTerms ((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsAdjH Dx Tx Dy Ty E F G H c s)) (axialMatterTerms a b)) =
      -B*D*G*H*Sy*Ty*(-C*Dx*E^2*F^2*H*b*c + C*Dy*Tx*s - Cx*Dy*F^2*Tx*s - Dy*F^2*Sx*Tx*a*c) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 0, 2), [u, v, w (2, 2, 2), u, v, u, v, u, v, u, v, u, v, w (0, 2, 3), w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u]),
      ((3, 0, 2), [u, v, w (2, 2, 2), u, v, u, v, u, v, u, v, u, w (1, 2, 0), w (3, 2, 1), v, v, u, u, v, u, w (3, 0, 2), u]),
      ((0, 3, 2), [u, w (2, 3, 3), v, v, v, v, v, v, v, u, v, v, u, w (0, 3, 2), u, v, v, v, u, u, u, u]),
      ((0, 0, 2), [u, w (2, 3, 3), w (2, 0, 1), v, u, u, u, w (2, 0, 3), v, u, v, v, u, w (0, 0, 2), u, u, u, v, u, u, v, u])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsAdjH Dx Tx Dy Ty E F G H c s)).reverse.map PauliStep.shape) (2, 1, 0) = paths := by
    simp only [axialStepsG, axialStepsH, axialStepsAdjH, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, axialStepsAdjH, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring

private theorem adjGhg_axial_coefficient
    (a b Cx Sx Cy Sy Dx Tx Dy Ty c s A B C D E F G H : ℂ) :
    pauliCoefficient (1, 2, 0)
        (pauliWordTerms ((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsAdjG Cx Sx Cy Sy A B C D)) (axialMatterTerms a b)) =
      C*D*F*Sy*Ty*(-A^2*B^2*Cx*G*a*c + B^2*Cy*D*Dx*H*Sx*s - B^2*Cy*D*H*Sx*Tx*b*c - Cy*D*G*Sx*s) := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward,
    backwardPauliCoefficient_eq_paths _ axialMatterSupport (axialMatterTerms_support a b)]
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let w := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 0, 2), [v, w (2, 2, 2), u, v, u, v, u, v, u, v, u, v, w (2, 0, 1), w (2, 0, 3), v, u, v, v, u, w (0, 0, 2)]),
      ((0, 3, 2), [v, w (2, 2, 2), u, v, u, v, u, v, u, v, u, w (2, 1, 0), w (2, 3, 3), v, v, u, v, v, u, w (0, 3, 2)]),
      ((3, 0, 2), [w (3, 2, 1), v, v, u, v, v, v, v, u, u, v, u, w (3, 0, 2), u, v, v, v, u, u, u]),
      ((0, 0, 2), [w (3, 2, 1), w (0, 2, 3), v, v, u, u, w (0, 2, 1), v, u, u, v, u, w (0, 0, 2), u, u, u, v, u, u, v])]
  have hPaths : pauliPaths axialMatterSupport
      (((axialStepsG Cx Sx Cy Sy A B C D) ++ (axialStepsH Dx Tx Dy Ty E F G H c s) ++ (axialStepsAdjG Cx Sx Cy Sy A B C D)).reverse.map PauliStep.shape) (1, 2, 0) = paths := by
    simp only [axialStepsG, axialStepsH, axialStepsAdjG, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, PauliStep.shape]
    decide
  rw [hPaths]
  dsimp only [paths, u, v, w]
  simp only [axialStepsG, axialStepsH, axialStepsAdjG, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pauliPathValue, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
    PauliStep.weight, axialMatterCoefficient_IIY, axialMatterCoefficient_ZIY, axialMatterCoefficient_IZY,
    stringPhase, pauliPhase, Complex.I_mul_I,
    one_mul, mul_one, mul_neg, neg_mul, neg_neg, add_zero]
  ring


private theorem sign_square {k : ℝ} (h : IsSign k) : k ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem normalize_h_sandwich
    (x y v C E F G H : ℝ) (hx : 0 < x) (hx' : x < 1) (hv : 0 ≤ v)
    (hC : IsSign C) (hE : IsSign E) (hF : IsSign F) (hH : IsSign H)
    (hf : C * E * F * H * x = v * (C * H * x + F * G))
    (ha : v * (1 - C * x) = C * H * x) (hg : G = C * y) (hy : IsSign y) :
    H = C ∧ E = C * y ∧ F = -y ∧ v * (1 - C * x) = x := by
  have hFactor : 0 < 1 - C * x := by
    rcases hC with rfl | rfl <;> linarith
  have hCH : C * H = 1 := by
    rcases hC with rfl | rfl <;> rcases hH with rfl | rfl <;>
      (norm_num at ha ⊢ <;> nlinarith only [hx, ha, mul_nonneg hv hFactor.le])
  have hh : H = C := by
    nlinarith only [congrArg (C * ·) hCH, congrArg (H * ·) (sign_square hC)]
  have hae : v * (1 - C * x) = x := by rw [hCH, one_mul] at ha; exact ha
  have hv' : v ≠ 0 := by intro e; rw [e, zero_mul] at hae; linarith
  have hEq : x + F * (C * y) = E * F * (1 - C * x) := by
    apply (mul_left_cancel₀ hv')
    rw [hg] at hf
    linear_combination -hf - E * F * hae + (E * F * x - v * x) * hCH
  refine ⟨hh, ?_, ?_, hae⟩ <;>
    rcases hC with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hE with rfl | rfl <;> rcases hF with rfl | rfl <;>
    norm_num at hEq
  all_goals solve | norm_num | linarith

private theorem normalize_g_sandwich
    (y u A B C D G : ℝ) (hy : 0 < y) (hy' : y < 1) (hu : 0 ≤ u)
    (hA : IsSign A) (hB : IsSign B) (hC : IsSign C) (hD : IsSign D)
    (hf : u * (B * C * C + y * G) = y * A * B * G)
    (ha : u * (D * C - D * G * y) = y * G) (hG : IsSign G) :
    G = C * D ∧ A = C * D ∧ B = -C ∧ u * (1 - D * y) = y := by
  have hh : D * C * G = 1 := by
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;> rcases hG with rfl | rfl <;>
      (norm_num at ha ⊢ <;> nlinarith only [ha, hy, hy', hu, mul_nonneg hu hy.le, mul_nonneg hu (sub_nonneg.mpr hy'.le)])
  have hg : G = C * D := by
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;> rcases hG with rfl | rfl <;>
      (norm_num at hh <;> norm_num)
  have hae : u * (1 - D * y) = y := by
    linear_combination y * (sign_square hG) + u * D * y * (sign_square hG) - u * hh + G * ha
  have hu' : u ≠ 0 := by intro e; rw [e, zero_mul] at hae; linarith
  have hEq : B + y * (C * D) = A * B * (C * D) * (1 - D * y) := by
    apply (mul_left_cancel₀ hu')
    rw [hg] at hf
    linear_combination hf - u * B * (sign_square hC) - A * B * C * D * hae
  refine ⟨hg, ?_, ?_, hae⟩ <;>
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;>
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    norm_num at hEq
  all_goals solve | norm_num | linarith

/-- Independent sign choices in the two axial actions before applying the
short alternating-word tests. The right action is expressed in its own tilted
mediator frame. -/
structure Case1bAxialCoordinates where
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
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  F : ℝ
  G : ℝ
  H : ℝ
  hA : IsSign A
  hB : IsSign B
  hC : IsSign C
  hD : IsSign D
  hE : IsSign E
  hF : IsSign F
  hG : IsSign G
  hH : IsSign H
  hx : 0 < Cx ∧ Cx < 1
  hy : 0 < Dx ∧ Dx < 1
  hCy : 0 ≤ Cy ∧ Cy < 1
  hDy : 0 ≤ Dy ∧ Dy < 1
  hSy : Sy ≠ 0
  hTy : Ty ≠ 0
  hc : c ≠ 0
  hCircle : c ^ 2 + s ^ 2 = 1
  hSquareG : Sx ^ 2 + Cx ^ 2 = 1
  hSquareH : Tx ^ 2 + Dx ^ 2 = 1

private def Case1bAxialCoordinates.stepsA (P : Case1bAxialCoordinates) : List PauliStep :=
  axialStepsG P.Cx P.Sx P.Cy P.Sy P.A P.B P.C P.D

private def Case1bAxialCoordinates.stepsB (P : Case1bAxialCoordinates) : List PauliStep :=
  axialStepsH P.Dx P.Tx P.Dy P.Ty P.E P.F P.G P.H P.c P.s

private def Case1bAxialCoordinates.stepsAdjA (P : Case1bAxialCoordinates) : List PauliStep :=
  axialStepsAdjG P.Cx P.Sx P.Cy P.Sy P.A P.B P.C P.D

private def Case1bAxialCoordinates.stepsAdjB (P : Case1bAxialCoordinates) : List PauliStep :=
  axialStepsAdjH P.Dx P.Tx P.Dy P.Ty P.E P.F P.G P.H P.c P.s

/-- The forward and adjoint actions on the whole carrier in the same Pauli frame. -/
def Case1bAxialCoordinates.Realizes (P : Case1bAxialCoordinates)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : Prop :=
  (∀ M, localLiftA g * M * (localLiftA g)ᴴ = pauliWord P.stepsA M) ∧
  (∀ M, localLiftB h * M * (localLiftB h)ᴴ = pauliWord P.stepsB M) ∧
  (∀ M, localLiftA gᴴ * M * (localLiftA gᴴ)ᴴ = pauliWord P.stepsAdjA M) ∧
  (∀ M, localLiftB hᴴ * M * (localLiftB hᴴ)ᴴ = pauliWord P.stepsAdjB M)

private theorem normalize_axial_coefficients (P : Case1bAxialCoordinates)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hHG : P.Dx * b * P.c + P.Tx * P.s = 0)
    (hGH : -P.Cx * a * P.c + P.Sx * P.s = 0)
    (hHGH : P.C * P.Dx * P.E * P.F * P.H * b * P.c + P.C * P.Dy * P.H * P.Tx * P.s +
      P.Cx * P.Dy * P.F * P.G * P.Tx * P.s + P.Dy * P.F * P.G * P.Sx * P.Tx * a * P.c = 0)
    (hGHG : -P.A * P.B * P.Cx * P.G * a * P.c + P.B * P.C * P.Cy * P.Dx * P.H * P.Sx * P.s -
      P.B * P.C * P.Cy * P.H * P.Sx * P.Tx * b * P.c + P.Cy * P.G * P.Sx * P.s = 0)
    (hAdjHGH : -P.C * P.Dx * P.E ^ 2 * P.F ^ 2 * P.H * b * P.c +
      P.C * P.Dy * P.Tx * P.s - P.Cx * P.Dy * P.F ^ 2 * P.Tx * P.s -
      P.Dy * P.F ^ 2 * P.Sx * P.Tx * a * P.c = 0)
    (hAdjGHG : -P.A ^ 2 * P.B ^ 2 * P.Cx * P.G * a * P.c +
      P.B ^ 2 * P.Cy * P.D * P.Dx * P.H * P.Sx * P.s -
      P.B ^ 2 * P.Cy * P.D * P.H * P.Sx * P.Tx * b * P.c -
      P.Cy * P.D * P.G * P.Sx * P.s = 0) :
    P.A = P.C * P.D ∧ P.B = -P.C ∧ P.E = P.C * P.D ∧ P.F = -P.D ∧
    P.G = P.C * P.D ∧ P.H = P.C ∧
    P.Cy * (1 - P.D * P.Dx) = P.Dx ∧ P.Dy * (1 - P.C * P.Cx) = P.Cx := by
  have hybc := mul_ne_zero (mul_ne_zero P.hy.1.ne' hb.ne') P.hc
  have hxac := mul_ne_zero (mul_ne_zero P.hx.1.ne' ha.ne') P.hc
  have hfH : P.Cx * (P.Tx * (P.Cx * P.s + P.Sx * a * P.c)) = -(P.Dx * b * P.c) := by
    linear_combination P.Tx * P.s * P.hSquareG - P.Sx * P.Tx * hGH + hHG
  have hfG : P.Dx * (P.Sx * (P.Dx * P.s - P.Tx * b * P.c)) = P.Cx * a * P.c := by
    linear_combination P.Sx * P.s * P.hSquareH - P.Sx * P.Tx * hHG + hGH
  have hForwardH : P.C * P.E * P.F * P.H * P.Cx =
      P.Dy * (P.C * P.H * P.Cx + P.F * P.G) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show
      (P.C * P.E * P.F * P.H * P.Cx - P.Dy * (P.C * P.H * P.Cx + P.F * P.G)) *
        (P.Dx * b * P.c) = 0 by
      linear_combination P.Cx * hHGH - P.C * P.Dy * P.H * P.Cx * hHG -
        P.Dy * P.F * P.G * hfH)).resolve_right hybc
  have hForwardG : P.Cy * (P.B * P.C * P.H + P.Dx * P.G) =
      P.Dx * P.A * P.B * P.G := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show
      (P.Cy * (P.B * P.C * P.H + P.Dx * P.G) - P.Dx * P.A * P.B * P.G) *
        (P.Cx * a * P.c) = 0 by
      linear_combination P.Dx * hGHG - P.B * P.C * P.Cy * P.H * hfG -
        P.Cy * P.G * P.Dx * hGH)).resolve_right hxac
  simp only [sign_square P.hE, sign_square P.hF, mul_one] at hAdjHGH
  rw [sign_square P.hA, sign_square P.hB] at hAdjGHG
  simp only [mul_one, one_mul, neg_mul] at hAdjGHG
  have hBackH : P.Dy * (1 - P.C * P.Cx) = P.C * P.H * P.Cx := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (P.Dy * (1 - P.C * P.Cx) - P.C * P.H * P.Cx) *
      (P.Dx * b * P.c) = 0 by
      linear_combination P.Cx * hAdjHGH - P.Cx * P.C * P.Dy * hHG +
        P.Dy * hfH)).resolve_right hybc
  have hBackG : P.Cy * (P.D * P.H - P.D * P.G * P.Dx) = P.Dx * P.G := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show
      (P.Cy * (P.D * P.H - P.D * P.G * P.Dx) - P.Dx * P.G) * (P.Cx * a * P.c) = 0 by
      linear_combination P.Dx * hAdjGHG - P.Cy * P.D * P.H * hfG +
        P.Cy * P.D * P.G * P.Dx * hGH)).resolve_right hxac
  have hCH : P.H = P.C := by
    by_contra h
    have he : P.C * P.H = -1 := by
      rcases P.hC with hC | hC <;> rcases P.hH with hH | hH <;> simp_all
    have hc : 0 ≤ 1 - P.C * P.Cx := by
      rcases P.hC with hC | hC <;> rw [hC] <;> linarith [P.hx.1, P.hx.2]
    rw [he] at hBackH
    linarith [mul_nonneg P.hDy.1 hc, P.hx.1]
  rw [hCH] at hForwardG hBackG
  obtain ⟨hG, hA, hB, hCy⟩ :=
    normalize_g_sandwich P.Dx P.Cy P.A P.B P.C P.D P.G P.hy.1 P.hy.2 P.hCy.1
      P.hA P.hB P.hC P.hD hForwardG hBackG P.hG
  obtain ⟨_, hE, hF, hDy⟩ :=
    normalize_h_sandwich P.Cx P.D P.Dy P.C P.E P.F P.G P.H P.hx.1 P.hx.2 P.hDy.1
      P.hC P.hE P.hF P.hH hForwardH hBackH (by simpa using hG) P.hD
  exact ⟨hA, hB, hE, hF, hG, hCH, hCy, hDy⟩


private theorem realized_coefficient_zero (a b : ℝ) (i j : Fin 4)
    (steps : List PauliStep) (U : CMatrix (Whole Qubit) (Whole Qubit))
    (hEq : ∀ M, pauliWord steps M = U * M * Uᴴ)
    (hAnn : partialTraceRight (U * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Uᴴ) = 0) :
    pauliCoefficient (i, j, 0) (pauliWordTerms steps (axialMatterTerms a b)) = 0 := by
  apply pauliCoefficient_eq_zero_of_partialTrace
  rw [eval_pauliWordTerms, hEq, eval_axialMatterTerms, Matrix.mul_smul,
    Matrix.smul_mul, partialTraceRight_smul_qubit, hAnn, smul_zero]

private theorem zeroMatter_truncate_G (Cx Sx Cy Sy A B C D u v : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hPhase : u ^ 2 + v ^ 2 = 1) (L : PauliTerms)
    (hz : ZeroMatterCoefficients (pauliWordTerms
      (phasedAxialStepsG Cx Sx Cy Sy A B C D u v) L)) :
    ZeroMatterCoefficients (pauliWordTerms (axialCoreG Cx Sx Cy Sy) L) := by
  rw [show phasedAxialStepsG Cx Sx Cy Sy A B C D u v =
    axialCoreG Cx Sx Cy Sy ++ [PauliStep.sign (0, 0, 2) C, PauliStep.sign (0, 0, 1) D,
      PauliStep.sign (2, 0, 0) A, PauliStep.sign (1, 0, 0) B,
      PauliStep.rotate (3, 0, 0) u v] from rfl, pauliWordTerms_append] at hz
  exact zeroMatter_remove_sign (0, 0, 2) C hC _
    (zeroMatter_remove_sign (0, 0, 1) D hD _
      (zeroMatter_remove_sign (2, 0, 0) A hA _
        (zeroMatter_remove_sign (1, 0, 0) B hB _
          (zeroMatter_remove_rotation (3, 0, 0) u v hPhase (Or.inl rfl) _ hz))))

private theorem zeroMatter_truncate_H (Dx Tx Dy Ty E F G H c s p q : ℂ)
    (hE : E ≠ 0) (hF : F ≠ 0) (hG : G ≠ 0) (hH : H ≠ 0)
    (hTilt : c ^ 2 + s ^ 2 = 1) (hPhase : p ^ 2 + q ^ 2 = 1) (L : PauliTerms)
    (hz : ZeroMatterCoefficients (pauliWordTerms
      (phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q) L)) :
    ZeroMatterCoefficients (pauliWordTerms (axialCoreH Dx Tx Dy Ty c s) L) := by
  rw [show phasedAxialStepsH Dx Tx Dy Ty E F G H c s p q =
    axialCoreH Dx Tx Dy Ty c s ++ [PauliStep.sign (0, 0, 2) G, PauliStep.sign (0, 0, 1) H,
      PauliStep.sign (0, 2, 0) E, PauliStep.sign (0, 1, 0) F,
      PauliStep.rotate (0, 0, 2) c s, PauliStep.rotate (0, 3, 0) p q] from rfl,
    pauliWordTerms_append] at hz
  exact zeroMatter_remove_sign (0, 0, 2) G hG _
    (zeroMatter_remove_sign (0, 0, 1) H hH _
      (zeroMatter_remove_sign (0, 2, 0) E hE _
        (zeroMatter_remove_sign (0, 1, 0) F hF _
          (zeroMatter_remove_rotation (0, 0, 2) c s hTilt (Or.inr ⟨rfl, rfl⟩) _
            (zeroMatter_remove_rotation (0, 3, 0) p q hPhase (Or.inl rfl) _ hz)))))

private def phaseStepsA (P : Case1bAxialCoordinates) (u v : ℝ) : List PauliStep :=
  phasedAxialStepsG P.Cx P.Sx P.Cy P.Sy P.A P.B P.C P.D u v

private def phaseStepsB (P : Case1bAxialCoordinates) (p q : ℝ) : List PauliStep :=
  phasedAxialStepsH P.Dx P.Tx P.Dy P.Ty P.E P.F P.G P.H P.c P.s p q

private theorem eq_zero_of_circle_test {x y z : ℂ} (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : x * z = 0) (hy : y * z = 0) : z = 0 := by
  linear_combination x * hx + y * hy - z * hxy

private theorem phase_sines_zero_of_coefficients (P : Case1bAxialCoordinates)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u v p q : ℂ) (hU : u ^ 2 + v ^ 2 = 1) (hP : p ^ 2 + q ^ 2 = 1)
    (hHG : (P.Dx : ℂ) * b * P.c + P.Tx * (P.s : ℂ) = 0)
    (hGH : -(P.Cx : ℂ) * a * P.c + P.Sx * (P.s : ℂ) = 0)
    (hHQv : -(P.A : ℂ)*P.Cx*P.Dx*a*P.c*p*u + P.A*P.Dx*P.Sx*p*P.s*u -
      P.B*P.Cx*P.D*P.Tx*q*P.s*v - P.B*P.D*P.Sx*P.Tx*a*P.c*q*v = 0)
    (hHQu : -(P.A : ℂ)*P.Cx*P.Dx*a*P.c*p*v + P.A*P.Dx*P.Sx*p*P.s*v +
      P.B*P.Cx*P.D*P.Tx*q*P.s*u + P.B*P.D*P.Sx*P.Tx*a*P.c*q*u = 0)
    (hGVq : (P.Cx : ℂ)*P.Dx*P.E*b*P.c*p*u + P.Cx*P.E*P.Tx*p*P.s*u -
      P.Dx*P.F*P.H*P.Sx*q*P.s*v + P.F*P.H*P.Sx*P.Tx*b*P.c*q*v = 0)
    (hGVp : (P.Cx : ℂ)*P.Dx*P.E*b*P.c*q*u + P.Cx*P.E*P.Tx*q*P.s*u +
      P.Dx*P.F*P.H*P.Sx*p*P.s*v - P.F*P.H*P.Sx*P.Tx*b*P.c*p*v = 0) :
    v = 0 ∧ q = 0 := by
  have hc {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hGS : (P.Sx : ℂ) ^ 2 + (P.Cx : ℂ) ^ 2 = 1 := by exact_mod_cast P.hSquareG
  have hHS : (P.Tx : ℂ) ^ 2 + (P.Dx : ℂ) ^ 2 = 1 := by exact_mod_cast P.hSquareH
  let d := (P.B : ℂ) * P.D * ((P.Cx : ℂ) * P.Tx * P.s + P.Sx * P.Tx * a * P.c)
  let e := (P.F : ℂ) * P.H * ((P.Dx : ℂ) * P.Sx * P.s - P.Sx * P.Tx * b * P.c)
  have hd : d ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (hc P.hB.ne_zero) (hc P.hD.ne_zero))
    intro hz
    have hz' : (P.Cx : ℂ) * ((P.Cx : ℂ) * P.Tx * P.s + P.Sx * P.Tx * a * P.c) =
        -((P.Dx : ℂ) * b * P.c) := by
      linear_combination (P.Tx : ℂ) * P.s * hGS - (P.Sx : ℂ) * P.Tx * hGH + hHG
    rw [hz, mul_zero, eq_comm, neg_eq_zero] at hz'
    exact mul_ne_zero (mul_ne_zero (hc P.hy.1.ne') (hc hb.ne')) (hc P.hc) hz'
  have he : e ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (hc P.hF.ne_zero) (hc P.hH.ne_zero))
    intro hz
    have hz' : (P.Dx : ℂ) * ((P.Dx : ℂ) * P.Sx * P.s - P.Sx * P.Tx * b * P.c) =
        (P.Cx : ℂ) * a * P.c := by
      linear_combination (P.Sx : ℂ) * P.s * hHS - (P.Sx : ℂ) * P.Tx * hHG + hGH
    rw [hz, mul_zero, eq_comm] at hz'
    exact mul_ne_zero (mul_ne_zero (hc P.hx.1.ne') (hc ha.ne')) (hc P.hc) hz'
  have hq1 : u * q = 0 :=
    (mul_eq_zero.mp (show d * (u * q) = 0 by
      dsimp only [d]
      linear_combination hHQu - (P.A : ℂ) * P.Dx * p * v * hGH)).resolve_left hd
  have hq2 : v * q = 0 :=
    (mul_eq_zero.mp (show d * (v * q) = 0 by
      dsimp only [d]
      linear_combination -hHQv + (P.A : ℂ) * P.Dx * p * u * hGH)).resolve_left hd
  have hv1 : p * v = 0 :=
    (mul_eq_zero.mp (show e * (p * v) = 0 by
      dsimp only [e]
      linear_combination hGVp - (P.Cx : ℂ) * P.E * q * u * hHG)).resolve_left he
  have hv2 : q * v = 0 :=
    (mul_eq_zero.mp (show e * (q * v) = 0 by
      dsimp only [e]
      linear_combination -hGVq + (P.Cx : ℂ) * P.E * p * u * hHG)).resolve_left he
  exact ⟨eq_zero_of_circle_test hP hv1 hv2, eq_zero_of_circle_test hU hq1 hq2⟩

set_option maxHeartbeats 500000 in
private theorem phase_sines_zero (P : Case1bAxialCoordinates)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u v p q : ℝ) (hU : u ^ 2 + v ^ 2 = 1) (hP : p ^ 2 + q ^ 2 = 1)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hg : g ∈ GA) (hh : h ∈ GB)
    (hA : ∀ M, localLiftA g * M * (localLiftA g)ᴴ = pauliWord (phaseStepsA P u v) M)
    (hB : ∀ M, localLiftB h * M * (localLiftB h)ᴴ = pauliWord (phaseStepsB P p q) M)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    v = 0 ∧ q = 0 := by
  let L := axialMatterTerms (a : ℂ) (b : ℂ)
  let A := phaseStepsA P u v
  let B := phaseStepsB P p q
  let Ag := localLiftA g
  let Bh := localLiftB h
  have hGenA := genByLocal_siteA (GB := GB) hg
  have hGenB := genByLocal_siteB (GA := GA) hh
  have hRead (steps : List PauliStep) (W : CMatrix (Whole Qubit) (Whole Qubit))
      (hW : GenByLocal GA GB W) (hEq : ∀ M, pauliWord steps M = W * M * Wᴴ) :
      ZeroMatterCoefficients (pauliWordTerms steps L) :=
    fun i j => realized_coefficient_zero a b i j steps W hEq (hAnn W hW)
  have h₁ : ZeroMatterCoefficients (pauliWordTerms (A ++ B) L) :=
    hRead _ (Bh * Ag) (genByLocal_mul hGenB hGenA) (fun M => by
      simp only [A, B, Ag, Bh, pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
        Matrix.mul_assoc])
  have h₂ : ZeroMatterCoefficients (pauliWordTerms (B ++ A) L) :=
    hRead _ (Ag * Bh) (genByLocal_mul hGenA hGenB) (fun M => by
      simp only [A, B, Ag, Bh, pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
        Matrix.mul_assoc])
  have h₃ : ZeroMatterCoefficients (pauliWordTerms (B ++ A ++ B) L) :=
    hRead _ (Bh * (Ag * Bh)) (genByLocal_mul hGenB (genByLocal_mul hGenA hGenB))
      (fun M => by simp only [A, B, Ag, Bh, pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
        Matrix.mul_assoc])
  have h₄ : ZeroMatterCoefficients (pauliWordTerms (A ++ B ++ A) L) :=
    hRead _ (Ag * (Bh * Ag)) (genByLocal_mul hGenA (genByLocal_mul hGenB hGenA))
      (fun M => by simp only [A, B, Ag, Bh, pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
        Matrix.mul_assoc])
  have hc {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hU' : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast hU
  have hP' : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hP
  have hTilt : (P.c : ℂ) ^ 2 + (P.s : ℂ) ^ 2 = 1 := by exact_mod_cast P.hCircle
  have trimA (X : PauliTerms) (hX : ZeroMatterCoefficients (pauliWordTerms A X)) :
      ZeroMatterCoefficients (pauliWordTerms (axialCoreG P.Cx P.Sx P.Cy P.Sy) X) :=
    zeroMatter_truncate_G _ _ _ _ _ _ _ _ _ _ (hc P.hA.ne_zero) (hc P.hB.ne_zero)
      (hc P.hC.ne_zero) (hc P.hD.ne_zero) hU' X hX
  have trimB (X : PauliTerms) (hX : ZeroMatterCoefficients (pauliWordTerms B X)) :
      ZeroMatterCoefficients (pauliWordTerms (axialCoreH P.Dx P.Tx P.Dy P.Ty P.c P.s) X) :=
    zeroMatter_truncate_H _ _ _ _ _ _ _ _ _ _ _ _ (hc P.hE.ne_zero) (hc P.hF.ne_zero)
      (hc P.hG.ne_zero) (hc P.hH.ne_zero) hTilt hP' X hX
  rw [pauliWordTerms_append] at h₁ h₂
  rw [pauliWordTerms_append] at h₃ h₄
  have H₁ := trimB _ h₁
  have H₂ := trimA _ h₂
  have H₃ := trimB _ h₃
  have H₄ := trimA _ h₄
  rw [← pauliWordTerms_append] at H₁ H₂ H₃ H₄
  have hg1 := H₁ 2 1
  have hg2 := H₁ 1 1
  have hh1 := H₂ 1 2
  have hh2 := H₂ 1 1
  have hqv := H₃ 1 2
  have hqu := H₃ 2 2
  have hvq := H₄ 2 1
  have hvp := H₄ 2 2
  simp only [A, B, phaseStepsA, phaseStepsB, L,
    gH_YXI_phased_coefficient, gH_XXI_phased_coefficient,
    hG_XYI_phased_coefficient, hG_XXI_phased_coefficient,
    hgH_XYI_phased_coefficient, hgH_YYI_phased_coefficient,
    ghG_YXI_phased_coefficient, ghG_YYI_phased_coefficient]
      at hg1 hg2 hh1 hh2 hqv hqu hvq hvp
  simp only [mul_eq_zero, neg_eq_zero, hc P.hB.ne_zero, hc P.hC.ne_zero, hc P.hD.ne_zero,
    hc P.hF.ne_zero, hc P.hG.ne_zero, hc P.hSy, hc P.hTy, false_or] at hg1 hg2 hh1 hh2 hqv hqu hvq hvp
  have hHG := eq_zero_of_circle_test hU' (mul_eq_zero.mpr hg1) (mul_eq_zero.mpr hg2)
  have hGH := eq_zero_of_circle_test hP' (mul_eq_zero.mpr hh1) (mul_eq_zero.mpr hh2)
  obtain ⟨hv', hq'⟩ := phase_sines_zero_of_coefficients P a b ha hb u v p q
    hU' hP' hHG hGH hqv hqu hvq hvp
  exact ⟨by exact_mod_cast hv', by exact_mod_cast hq'⟩

set_option maxHeartbeats 550000 in
/-- The short alternating words fix the signs and the secondary cosines.
For gates realizing these axial coordinates, they supply all parameters
of the checked depth-four exclusion. -/
theorem caseC_case1b_no_axial_pair
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (P : Case1bAxialCoordinates)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hg : g ∈ GA) (hh : h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ¬ P.Realizes g h := by
  rintro ⟨hA, hB, hAdjA, hAdjB⟩
  have hGA := genByLocal_siteA (GB := GB) hg
  have hGB := genByLocal_siteB (GA := GA) hh
  have hGA' := genByLocal_siteA (GB := GB) (hAa g hg)
  have hGB' := genByLocal_siteB (GA := GA) (hBa h hh)
  have hReadHG := realized_coefficient_zero a b 2 1 (P.stepsA ++ P.stepsB) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGB hGA))
  have hReadGH := realized_coefficient_zero a b 1 2 (P.stepsB ++ P.stepsA) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGA hGB))
  have hReadHGH := realized_coefficient_zero a b 2 1 (P.stepsB ++ P.stepsA ++ P.stepsB) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGB (genByLocal_mul hGA hGB)))
  have hReadGHG := realized_coefficient_zero a b 1 2 (P.stepsA ++ P.stepsB ++ P.stepsA) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGA (genByLocal_mul hGB hGA)))
  have hReadAdjHGH := realized_coefficient_zero a b 2 1
    (P.stepsB ++ P.stepsA ++ P.stepsAdjB) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, ← hAdjB, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGB' (genByLocal_mul hGA hGB)))
  have hReadAdjGHG := realized_coefficient_zero a b 1 2
    (P.stepsA ++ P.stepsB ++ P.stepsAdjA) _
    (fun M => by simp only [pauliWord_append, ← hA, ← hB, ← hAdjA, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]) (hAnn _ (genByLocal_mul hGA' (genByLocal_mul hGB hGA)))
  simp only [Case1bAxialCoordinates.stepsA, Case1bAxialCoordinates.stepsB,
    hg_axial_coefficient, gh_axial_coefficient, hgh_axial_coefficient, ghg_axial_coefficient,
    Case1bAxialCoordinates.stepsAdjA, Case1bAxialCoordinates.stepsAdjB,
    adjHgh_axial_coefficient, adjGhg_axial_coefficient]
    at hReadHG hReadGH hReadHGH hReadGHG hReadAdjHGH hReadAdjGHG
  have hc {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hstrip {x y : ℂ} (hx : x ≠ 0) (hxy : x * y = 0) : y = 0 :=
    (mul_eq_zero.mp hxy).resolve_left hx
  have hSG := hc P.hSy
  have hTH := hc P.hTy
  have hHG := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hc P.hB.ne_zero)) (hc P.hC.ne_zero)) (hc P.hD.ne_zero))
      (hc P.hE.ne_zero)) hSG) hTH) hReadHG
  have hGH := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hc P.hA.ne_zero)) (hc P.hF.ne_zero)) (hc P.hG.ne_zero)) hSG) hTH) hReadGH
  have hHGH := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hc P.hB.ne_zero)) (hc P.hD.ne_zero)) (hc P.hE.ne_zero)) hSG) hTH) hReadHGH
  have hGHG := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hc P.hA.ne_zero)) (hc P.hD.ne_zero)) (hc P.hF.ne_zero)) hSG) hTH) hReadGHG
  have hAdjHGH := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hc P.hB.ne_zero)) (hc P.hD.ne_zero)) (hc P.hG.ne_zero))
      (hc P.hH.ne_zero)) hSG) hTH) hReadAdjHGH
  have hAdjGHG := hstrip
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hc P.hC.ne_zero) (hc P.hD.ne_zero)) (hc P.hF.ne_zero)) hSG) hTH) hReadAdjGHG
  obtain ⟨hA', hB', hE', hF', hG', hH', hCy, hDy⟩ :=
    normalize_axial_coefficients P a b ha.1 hb.1
      (by exact_mod_cast hHG) (by exact_mod_cast hGH) (by exact_mod_cast hHGH)
      (by exact_mod_cast hGHG) (by exact_mod_cast hAdjHGH) (by exact_mod_cast hAdjGHG)
  let Q : Case1bSignedAxialParameters a b :=
    ⟨P.Cx, P.Sx, P.Cy, P.Sy, P.Dx, P.Tx, P.Dy, P.Ty, P.c, P.s, P.C, P.D, P.hC, P.hD,
      P.hx, P.hy, P.hCy.2, P.hDy.2, P.hSy, P.hTy, P.hCircle, P.hSquareG, P.hSquareH, P.hc,
      by
        have he : -P.Cx * a * P.c + P.Sx * P.s = 0 := by exact_mod_cast hGH
        linear_combination he,
      by
        have he : P.Dx * b * P.c + P.Tx * P.s = 0 := by exact_mod_cast hHG
        linear_combination he,
      hCy, hDy⟩
  apply caseC_case1b_no_signed_axial_pair a b ha hb Q GA GB g h hg hh hAnn
  change (∀ M, localLiftA g * M * (localLiftA g)ᴴ = pauliWord (Case1bSignedAxialParameters.stepsA Q) M) ∧
    (∀ M, localLiftB h * M * (localLiftB h)ᴴ = pauliWord (Case1bSignedAxialParameters.stepsB Q) M)
  constructor
  · simpa only [Case1bAxialCoordinates.stepsA, hA', hB', Q, Case1bSignedAxialParameters.stepsA, Complex.ofReal_mul, Complex.ofReal_neg] using hA
  · simpa only [Case1bAxialCoordinates.stepsB, hE', hF', hG', hH', Q,
      Case1bSignedAxialParameters.stepsB, Complex.ofReal_mul, Complex.ofReal_neg] using hB

/-- The remaining applicability condition for the mixed product case is
realization of the axial coordinates by the oblique Case C pairs. -/
theorem caseC_case1b_mixed_ppt_of_axial_realization
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b)))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAxial : ∀ g ∈ GA, ∀ h ∈ GB, ¬ IsCaseAB g → ¬ IsCaseAB h →
      HasObliqueCartanPair g h → ∃ P : Case1bAxialCoordinates, P.Realizes g h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b (a * b) ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case1b_mixed_ppt_of_iswap_seed a b ha hb hPSD hSep GA GB hAu hAm hAa
    hBu hBm hBa ?_ hAnn W hW ρ hρ
  rintro ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩
  rcases caseC_case1b_mixed_pair_axis_dichotomy a b ha hb GA GB hAu hBu hAa hBa g h hg hh
      hgC hhC hAnn with ⟨hgI, _⟩ | hOblique
  · exact Or.inl ⟨g, hg, hgI⟩
  · obtain ⟨P, hP⟩ := hAxial g hg h hh hgC hhC hOblique
    exact (caseC_case1b_no_axial_pair a b ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ P
      GA GB hAa hBa g h hg hh hAnn hP).elim

/-- With two positive biases and nonnegative correlation, the same axial
realization condition suffices for the PPT conclusion on the original
diagonal state. -/
theorem caseC_case2b_nonnegative_ppt_of_axial_realization
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 ≤ c) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAxial : ∀ g ∈ GA, ∀ h ∈ GB, ¬ IsCaseAB g → ¬ IsCaseAB h →
      HasObliqueCartanPair g h → ∃ P : Case1bAxialCoordinates, P.Realizes g h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB hAu hAm hAa
    hBu hBm hBa ?_ hAnn W hW ρ hρ
  rintro ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩
  rcases caseC_case2b_nonnegative_pair_axis_dichotomy a b c ha hb hc₀ hc hPSD GA GB
      hAu hAm hAa hBu hBm hBa g h hg hh hgC hhC hAnn with ⟨hgI, _⟩ | hOblique
  · exact Or.inl ⟨g, hg, hgI⟩
  · obtain ⟨P, hP⟩ := hAxial g hg h hh hgC hhC hOblique
    obtain ⟨ha', hb'⟩ := omegaDiag_bias_strict a b c hc hPSD
    obtain ⟨hg', hh', hAa', hBa', _, _, hAnn'⟩ :=
      caseC_case2b_nonnegative_pair_to_case1b a b c ha hb hc₀ hc
        GA GB hAu hAm hAa hBu hBm hBa g h hg hh hgC hhC hAnn
    exact (caseC_case1b_no_axial_pair a b ⟨ha, ha'.le⟩ ⟨hb, hb'.le⟩ P
      _ _ hAa' hBa' g h hg' hh' hAnn' hP).elim

open private PauliString pauliString rotatePauli from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
private def unitaryConjugate {n : Type*} [Fintype n]
    (U X : CMatrix n n) : CMatrix n n := U * X * Uᴴ

private theorem unitaryConjugate_mul {n : Type*} [Fintype n] {U V X : CMatrix n n} :
    unitaryConjugate (U * V) X = unitaryConjugate U (unitaryConjugate V X) := by
  simp only [unitaryConjugate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private def pauliRotor {n : Type*} [DecidableEq n] (x : ℝ) (P : CMatrix n n) :
    CMatrix n n :=
  (Real.cos x : ℂ) • (1 : CMatrix n n) + (Complex.I * (Real.sin x : ℂ)) • P

private theorem pauliRotor_adjoint {n : Type*} [DecidableEq n]
    (x : ℝ) (P : CMatrix n n) (hp : P.IsHermitian) :
    (pauliRotor x P)ᴴ = pauliRotor (-x) P := by
  simp only [pauliRotor, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, hp.eq, Matrix.conjTranspose_one, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem pauliRotor_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U P : CMatrix n n) (hU : U * Uᴴ = 1) (x : ℝ) :
    unitaryConjugate U (pauliRotor x P) = pauliRotor x (unitaryConjugate U P) := by
  simp only [unitaryConjugate, pauliRotor, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU]

private theorem neg_pauliRotor {n : Type*} [DecidableEq n]
    (x : ℝ) (P : CMatrix n n) : pauliRotor x (-P) = pauliRotor (-x) P := by
  simp [pauliRotor, smul_neg, neg_smul]

private theorem pauliString_herm (p : PauliString) : (pauliString p).IsHermitian := by
  change (pauliString p)ᴴ = pauliString p
  simp only [pauliString, kronecker_conjTranspose, (pauli4_herm _).eq]

private theorem rotor_conj_formula {n : Type*} [Fintype n] [DecidableEq n]
    (x : ℝ) (M : CMatrix n n) {P : CMatrix n n} (hp : P.IsHermitian) :
    unitaryConjugate (pauliRotor x P) M =
      ((1 + (Real.cos (2 * x) : ℂ)) / 2) • M +
      ((1 - (Real.cos (2 * x) : ℂ)) / 2) • (P * M * P) +
      (Complex.I * (Real.sin (2 * x) : ℂ) / 2) • (P * M - M * P) := by
  let c : ℂ := Real.cos x
  let s : ℂ := Real.sin x
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hTrig : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast (by linarith only [Real.sin_sq_add_cos_sq x] :
      Real.cos x ^ 2 + Real.sin x ^ 2 = 1)
  have hPlus : (1 + (Real.cos (2 * x) : ℂ)) / 2 = c ^ 2 := by
    dsimp only [c]
    exact_mod_cast (by rw [Real.cos_two_mul]; ring : (1 + Real.cos (2 * x)) / 2 = Real.cos x ^ 2)
  have hMinus : (1 - (Real.cos (2 * x) : ℂ)) / 2 = s ^ 2 := by
    linear_combination -hTrig - hPlus
  have hSin : (Real.sin (2 * x) : ℂ) = 2 * c * s := by
    dsimp only [c, s]
    exact_mod_cast (by rw [Real.sin_two_mul]; ring : Real.sin (2 * x) = 2 * Real.cos x * Real.sin x)
  unfold unitaryConjugate
  rw [pauliRotor_adjoint _ _ hp]
  change pauliRotor x P * M * pauliRotor (-x) P =
    ((1 + (Real.cos (2 * x) : ℂ)) / 2) • M +
      ((1 - (Real.cos (2 * x) : ℂ)) / 2) • (P * M * P) +
      (Complex.I * (Real.sin (2 * x) : ℂ) / 2) • (P * M - M * P)
  rw [hPlus, hMinus, hSin]
  simp only [pauliRotor, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [show (Real.cos x : ℂ) = c from rfl, show (Real.sin x : ℂ) = s from rfl]
  match_scalars <;> first
    | linear_combination -(s ^ 2) * hI
    | ring

private theorem rotor_matches_rotatePauli (p : PauliString) (x : ℝ)
    (M : CMatrix (Whole Qubit) (Whole Qubit)) :
    unitaryConjugate (pauliRotor x (pauliString p)) M =
      rotatePauli p (Real.cos (2 * x)) (Real.sin (2 * x)) M := by
  exact rotor_conj_formula x M (pauliString_herm p)

private def PauliFlip (p : PauliString) (k : ℝ) : CMatrix (Whole Qubit) (Whole Qubit) :=
  if k = 1 then 1 else pauliString p

private theorem pauliFlip_self_adjoint (p : PauliString) (k : ℝ) :
    (PauliFlip p k)ᴴ = PauliFlip p k := by
  by_cases h : k = 1 <;> simp [PauliFlip, h, (pauliString_herm p).eq]

private theorem flip_matches_signPauli (p : PauliString) (k : ℝ) (hk : IsSign k)
    (M : CMatrix (Whole Qubit) (Whole Qubit)) :
    unitaryConjugate (PauliFlip p k) M = rotatePauli p k 0 M := by
  rcases hk with rfl | rfl
  · change unitaryConjugate (PauliFlip p 1) M =
      ((1 + (1 : ℂ)) / 2) • M + ((1 - (1 : ℂ)) / 2) • (pauliString p * M * pauliString p) +
        (Complex.I * 0 / 2) • (pauliString p * M - M * pauliString p)
    norm_num [PauliFlip, unitaryConjugate]
  · simp only [Complex.ofReal_neg, Complex.ofReal_one]
    change unitaryConjugate (PauliFlip p (-1)) M =
      ((1 + (-1 : ℂ)) / 2) • M + ((1 - (-1 : ℂ)) / 2) • (pauliString p * M * pauliString p) +
        (Complex.I * 0 / 2) • (pauliString p * M - M * pauliString p)
    norm_num [PauliFlip, unitaryConjugate, (pauliString_herm p).eq]

private def axialComplement (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![-p 1, p 0, 0]

private theorem planar_cross (p : Fin 3 → ℝ) (hp : p 2 = 0) :
    cross3 axisZ p = axialComplement p := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [cross3, axialComplement, axisZ, hp, fin3_vec_2]

private theorem planar_core_sum_mul (p : Fin 3 → ℝ) (hp₂ : p 2 = 0)
    (hp : normSq3 p = 1) :
    let q := axialComplement p
    let P := pauliVec p ⊗ₖ pauliVec p
    let Q := pauliVec q ⊗ₖ pauliVec q
    let X := pauliX ⊗ₖ pauliX
    let Y := pauliY ⊗ₖ pauliY
    P + Q = X + Y ∧ P * Q = X * Y := by
  intro q P Q X Y
  have hSq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    simpa [normSq3, dot3, hp₂, sq] using hp
  have hSqC : (p 0 : ℂ) * (p 0 : ℂ) + (p 1 : ℂ) * (p 1 : ℂ) = 1 := by
    exact_mod_cast (by simpa only [sq] using hSq : p 0 * p 0 + p 1 * p 1 = 1)
  have hPQ : pauliVec p * pauliVec q = Complex.I • pauliZ := by
    have hd : dot3 p q = 0 := by simp [q, axialComplement, dot3]; ring
    have hc : cross3 p q = ![0, 0, 1] := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [cross3, q, axialComplement, hp₂]
      · simp [cross3, q, axialComplement, hp₂]
      · simp [cross3, q, axialComplement]; nlinarith only [hSq]
    rw [pauliVec_mul_pauliVec, hd, hc]
    simp [pauliVec]
  constructor
  · dsimp only [P, Q, X, Y, q, axialComplement]
    simp only [pauliVec, hp₂, fin3_vec_0, fin3_vec_1, fin3_vec_2, Complex.ofReal_neg,
      Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_kronecker,
      Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul]
    calc
      _ = (((p 0 : ℂ) * (p 0 : ℂ)) + (p 1 : ℂ) * (p 1 : ℂ)) •
          ((pauliX ⊗ₖ pauliX) + (pauliY ⊗ₖ pauliY)) := by module
      _ = _ := by rw [hSqC, one_smul]
  · simp only [P, Q, X, Y, ← Matrix.mul_kronecker_mul, hPQ, pauliX_mul_pauliY]

private theorem planar_kak_core (x y : ℝ) (p : Fin 3 → ℝ) (hp₂ : p 2 = 0)
    (hp : normSq3 p = 1) (hAxis : x = y ∨ p 0 * p 1 = 0) :
    ∃ α β : ℝ,
      ((α = x ∧ β = y ∧ (x = y ∨ p 1 = 0)) ∨ (α = y ∧ β = x ∧ p 0 = 0)) ∧
      kakCore x y 0 =
        pauliRotor α (pauliVec p ⊗ₖ pauliVec p) *
          pauliRotor β (pauliVec (axialComplement p) ⊗ₖ pauliVec (axialComplement p)) := by
  let q := axialComplement p
  let P := pauliVec p ⊗ₖ pauliVec p
  let Q := pauliVec q ⊗ₖ pauliVec q
  let X := pauliX ⊗ₖ pauliX
  let Y := pauliY ⊗ₖ pauliY
  have hCartan (a b : ℝ) : kakCore a b 0 = pauliRotor a X * pauliRotor b Y := by
    simp [kakCore, pauliRotor, X, Y]
  rcases hAxis with rfl | hAxis
  · obtain ⟨hAdd, hMul⟩ := planar_core_sum_mul p hp₂ hp
    refine ⟨x, x, Or.inl ⟨rfl, rfl, Or.inl rfl⟩, ?_⟩
    rw [hCartan]
    change pauliRotor x X * pauliRotor x Y = pauliRotor x P * pauliRotor x Q
    have hExpand (R S : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
        pauliRotor x R * pauliRotor x S =
          ((Real.cos x : ℂ) ^ 2) • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) +
          ((Real.cos x : ℂ) * (Complex.I * (Real.sin x : ℂ))) • (R + S) +
          ((Complex.I * (Real.sin x : ℂ)) ^ 2) • (R * S) := by
      simp only [pauliRotor, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add]
      module
    rw [hExpand, hExpand, hAdd, hMul]
  · have hOne {t : ℝ} (ht : t * t = 1) : (t : ℂ) * (t : ℂ) = 1 := by exact_mod_cast ht
    rcases mul_eq_zero.mp hAxis with hp₀ | hp₁
    · have hNorm : p 1 * p 1 = 1 := by simpa [normSq3, dot3, hp₀, hp₂] using hp
      have hP : P = Y := by
        simp only [P, Y, pauliVec, hp₀, hp₂, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hOne hNorm, one_smul]
      have hQ : Q = X := by
        simp only [Q, X, q, axialComplement, pauliVec, hp₀, fin3_vec_0, fin3_vec_1, fin3_vec_2,
          Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_neg,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, neg_mul, mul_neg, neg_neg,
          hOne hNorm, one_smul]
      refine ⟨y, x, Or.inr ⟨rfl, rfl, hp₀⟩, ?_⟩
      rw [hCartan]
      change pauliRotor x X * pauliRotor y Y = pauliRotor y P * pauliRotor x Q
      rw [hP, hQ]
      have hXY : X * Y = Y * X := by
        simp only [X, Y, ← Matrix.mul_kronecker_mul, pauliX_mul_pauliY, pauliY_mul_pauliX,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, neg_mul_neg]
      simp only [pauliRotor, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, hXY]
      module
    · have hNorm : p 0 * p 0 = 1 := by simpa [normSq3, dot3, hp₁, hp₂] using hp
      have hP : P = X := by
        simp only [P, X, pauliVec, hp₁, hp₂, Complex.ofReal_zero, zero_smul, add_zero,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hOne hNorm, one_smul]
      have hQ : Q = Y := by
        simp only [Q, Y, q, axialComplement, pauliVec, hp₁, fin3_vec_0, fin3_vec_1, fin3_vec_2,
          neg_zero, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hOne hNorm, one_smul]
      refine ⟨x, y, Or.inl ⟨rfl, rfl, Or.inr hp₁⟩, ?_⟩
      rw [hCartan]
      change pauliRotor x X * pauliRotor y Y = pauliRotor x P * pauliRotor y Q
      rw [hP, hQ]

open private unit_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private rotated_adjoint_axis pauli_axis_y pauli_axis_z
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem cross_neg_swap (u v : Fin 3 → ℝ) : cross3 u v = -cross3 v u := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [cross3, fin3_vec_2] <;> ring

private theorem cross_smul_right (u v : Fin 3 → ℝ) (s : ℝ) :
    cross3 u (s • v) = s • cross3 u v := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [cross3, fin3_vec_2] <;> ring

private theorem rotation_inverse_vec {U : CMatrix Qubit Qubit}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (w : Fin 3 → ℝ) :
    (blochRot Uᴴ).mulVec ((blochRot U).mulVec w) = w := by
  rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal _ hU).1,
    Matrix.one_mulVec]

private theorem pauliRotor_sign {n : Type*} [DecidableEq n]
    (x k : ℝ) (hk : IsSign k) (P : CMatrix n n) :
    pauliRotor x ((k : ℂ) • P) = pauliRotor (k * x) P := by
  rcases hk with rfl | rfl
  · simp
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, neg_one_mul]
      using neg_pauliRotor x P

private theorem sign_mul_closed {e f : ℝ} (he : IsSign e) (hf : IsSign f) : IsSign (e * f) := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num [IsSign]

private theorem neg_is_sign {e : ℝ} (he : IsSign e) : IsSign (-e) := by
  rcases he with rfl | rfl <;> norm_num [IsSign]

private theorem angle_with_sign (x e : ℝ) (h : IsSign e) : |e * x| = |x| := by
  rcases h with rfl | rfl <;> simp

private theorem conjugate_kron (U V A B : CMatrix Qubit Qubit) :
    unitaryConjugate (U ⊗ₖ V) (A ⊗ₖ B) =
      unitaryConjugate U A ⊗ₖ unitaryConjugate V B := by
  simp only [unitaryConjugate, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul]

private theorem conjugate_factor {n : Type*} [Fintype n] [DecidableEq n]
    (U X Y : CMatrix n n) (hU : Uᴴ * U = 1) :
    unitaryConjugate U (X * Y) = unitaryConjugate U X * unitaryConjugate U Y := by
  calc
    _ = U * X * (Uᴴ * U) * Y * Uᴴ := by
      simp only [unitaryConjugate, hU, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [unitaryConjugate, Matrix.mul_assoc]

private structure AxialArmData (g : CMatrix (Qubit × Qubit) (Qubit × Qubit)) where
  θ : ℝ
  α : ℝ
  β : ℝ
  r : Fin 3 → ℝ
  n : Fin 3 → ℝ
  LA : CMatrix Qubit Qubit
  LM : CMatrix Qubit Qubit
  hα : 0 < |α| ∧ |α| < Real.pi / 4
  hβ : 0 < |β| ∧ |β| ≤ Real.pi / 4
  hr : normSq3 r = 1
  hrZ : r 2 = 0
  hn : normSq3 n = 1
  hnY : dot3 axisY n = 0
  hLA : LAᴴ * LA = 1 ∧ LA * LAᴴ = 1
  hLM : LMᴴ * LM = 1 ∧ LM * LMᴴ = 1
  matterSign : ℝ
  shadowSign : ℝ
  axisSign : ℝ
  hMatterSign : IsSign matterSign
  hShadowSign : IsSign shadowSign
  hAxisSign : IsSign axisSign
  hMatter : (blochRot LA).mulVec axisZ = matterSign • axisZ
  hShadow : (blochRot LM).mulVec axisY = shadowSign • axisY
  hAxis : (blochRot LM).mulVec n = axisSign • n
  gate_eq : g = Complex.exp (Complex.I * (θ : ℂ)) •
    ((LA ⊗ₖ LM) * pauliRotor α (pauliZ ⊗ₖ pauliY) *
      pauliRotor β (pauliVec r ⊗ₖ pauliVec (cross3 axisY n)))

private theorem factored_oblique_arm (F : TwoAngleKak)
    (hy : TwoAngleKak.cy F < Real.pi / 4)
    (hDual : CartanDualData F) (hDual' : CartanDualData (TwoAngleKak.adj F))
    (hW : CartanCorrelationAlongY F)
    (hAlign : inputAxis F = outputAxis F ∨ inputAxis F = -outputAxis F)
    (hY : dot3 axisY (inputAxis F) = 0)
    (a : ℝ) (otherAxis : Fin 3 → ℝ)
    (hOblique : dot3 (inputAxis F) otherAxis ≠ 0)
    (hTest : dot3 (TwoAngleKak.weightedTraceAxis F a) otherAxis = 0) :
    ∃ A : AxialArmData (TwoAngleKak.gate F), A.n = inputAxis F := by
  let p := inputMatterAxis F
  let q := axialComplement p
  let VA := TwoAngleKak.VA F
  let VM := TwoAngleKak.VM F
  let UA := TwoAngleKak.UA F
  let UM := TwoAngleKak.UM F
  let r := (blochRot VAᴴ).mulVec q
  let n := inputAxis F
  let LA := UA * VA
  let LM := UM * VM
  have hVA := TwoAngleKak.vA F
  have hVM := TwoAngleKak.vM F
  have hUA := TwoAngleKak.uA F
  have hUM := TwoAngleKak.uM F
  obtain ⟨hp₂, hPlane, e, f, t, he, hf, ht, hInput, hOutput, hMatter⟩ :=
    dual_cartan_alignment F hy hDual hDual' hW
  change p 2 = 0 at hp₂
  obtain ⟨α, β, hAngles, hCore⟩ := planar_kak_core _ _ p hp₂ (inputMatterAxis_norm F) hPlane
  have hα : 0 < α ∧ α < Real.pi / 4 := by
    rcases hAngles with ⟨rfl, _, heq | hp₁⟩ | ⟨rfl, _, _⟩
    · exact ⟨(TwoAngleKak.cy_pos F).trans_le (TwoAngleKak.cy_le F), heq.symm ▸ hy⟩
    · refine ⟨(TwoAngleKak.cy_pos F).trans_le (TwoAngleKak.cy_le F),
        lt_of_le_of_ne (TwoAngleKak.cx_le F) ?_⟩
      intro hx
      have hπ : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      have h0 : cartanTransverseAxis F = 0 := by
        change (blochRot VMᴴ).mulVec
          ![-p 1 * Real.sin (2 * TwoAngleKak.cx F) * Real.cos (2 * TwoAngleKak.cy F),
            p 0 * Real.cos (2 * TwoAngleKak.cx F) * Real.sin (2 * TwoAngleKak.cy F), 0] = 0
        simp only [hp₁, neg_zero, zero_mul, hx, hπ, Real.cos_pi_div_two, mul_zero]
        have hv : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
          ext i
          rcases fin3_cases i with rfl | rfl | rfl <;> rfl
        rw [hv, Matrix.mulVec_zero]
      rw [weightedTraceAxis_split, h0, smul_zero, add_zero, dot3_smul_left] at hTest
      exact hOblique ((mul_eq_zero.mp hTest).resolve_left (cartanZCoefficient_pos F).ne')
    · exact ⟨TwoAngleKak.cy_pos F, hy⟩
  have hβ : 0 < β ∧ β ≤ Real.pi / 4 := by
    rcases hAngles with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact ⟨TwoAngleKak.cy_pos F, (TwoAngleKak.cy_le F).trans (TwoAngleKak.cx_le F)⟩
    · exact ⟨(TwoAngleKak.cy_pos F).trans_le (TwoAngleKak.cy_le F), TwoAngleKak.cx_le F⟩
  have hPva : (blochRot VAᴴ).mulVec p = axisZ := rotation_inverse_vec hVA axisZ
  have hPvm : (blochRot VMᴴ).mulVec p = e • axisY := by
    have he' := rotation_inverse_vec hVM axisY
    change (blochRot VM).mulVec axisY = e • p at hInput
    rw [hInput, Matrix.mulVec_smul] at he'
    rcases he with h | h
    · simpa only [h, one_smul] using he'
    · have hNeg := congrArg Neg.neg he'
      simpa only [h, neg_one_smul, neg_neg] using hNeg
  have hQvm : (blochRot VMᴴ).mulVec q = (-e) • cross3 axisY n := by
    change (blochRot VMᴴ).mulVec (axialComplement p) = _
    rw [← planar_cross p hp₂, ← blochRot_cross _ (unitary_adjoint hVM), hPvm]
    change cross3 n (e • axisY) = _
    rw [cross_smul_right, cross_neg_swap n, smul_neg, neg_smul]
  have hrN : normSq3 r = 1 := by
    rw [show normSq3 r = normSq3 q from blochRot_dot _ (unitary_adjoint hVA) _ _]
    have hp := inputMatterAxis_norm F
    change normSq3 p = 1 at hp
    simpa [normSq3, dot3, q, axialComplement] using (show p 1 * p 1 + p 0 * p 0 = 1 by
      simp only [normSq3, dot3, hp₂, mul_zero, add_zero] at hp
      linarith)
  have hrZ : r 2 = 0 := by
    have hd : dot3 r axisZ = dot3 q p := by
      have hdot := blochRot_dot VAᴴ (unitary_adjoint hVA) q p
      rw [hPva] at hdot
      exact hdot
    have heq : dot3 q p = 0 := by simp [dot3, q, axialComplement]; ring
    rw [heq] at hd
    simpa [dot3, axisZ, fin3_vec_2] using hd
  have hLZ : (blochRot LA).mulVec axisZ = t • axisZ := by
    rw [show LA = UA * VA from rfl, blochRot_mul UA VA hUA hVA, ← Matrix.mulVec_mulVec]
    exact rotated_adjoint_axis UA hUA axisZ p t ht hMatter
  have hLY : (blochRot LM).mulVec axisY = (e * f) • axisY := by
    change (blochRot VM).mulVec axisY = e • p at hInput
    rw [show LM = UM * VM from rfl, blochRot_mul UM VM hUM hVM, ← Matrix.mulVec_mulVec,
      hInput, Matrix.mulVec_smul, rotated_adjoint_axis UM hUM axisY p f hf hOutput, smul_smul]
  have hLn : (blochRot LM).mulVec n = outputAxis F := by
    unfold LM
    rw [blochRot_mul UM VM hUM hVM, ← Matrix.mulVec_mulVec]
    change (blochRot UM).mulVec ((blochRot VM).mulVec ((blochRot VMᴴ).mulVec axisZ)) = _
    have hInv := rotation_inverse_vec (unitary_adjoint hVM) axisZ
    rw [Matrix.conjTranspose_conjTranspose] at hInv
    rw [hInv]
    rfl
  obtain ⟨k, hk, hAxis⟩ : ∃ k : ℝ, IsSign k ∧ (blochRot LM).mulVec n = k • n := by
    rcases hAlign with h | h
    · exact ⟨1, Or.inl rfl, by simpa [n, h] using hLn⟩
    · exact ⟨-1, Or.inr rfl, by simpa [n, h] using hLn⟩
  have hV : (VA ⊗ₖ VM)ᴴ * (VA ⊗ₖ VM) = 1 := by
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hVA.1, hVM.1, Matrix.one_kronecker_one]
  have hV' : (VA ⊗ₖ VM) * (VA ⊗ₖ VM)ᴴ = 1 := by
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hVA.2, hVM.2, Matrix.one_kronecker_one]
  let V : CMatrix (Qubit × Qubit) (Qubit × Qubit) := VA ⊗ₖ VM
  have hpK : unitaryConjugate Vᴴ (pauliVec p ⊗ₖ pauliVec p) =
      (e : ℂ) • (pauliZ ⊗ₖ pauliY) := by
    rw [show Vᴴ = VAᴴ ⊗ₖ VMᴴ by dsimp only [V]; rw [kronecker_conjTranspose], conjugate_kron]
    change ((VAᴴ * pauliVec p * VAᴴᴴ) ⊗ₖ (VMᴴ * pauliVec p * VMᴴᴴ)) = _
    rw [conj_pauliVec_eq_blochRot VAᴴ (unitary_adjoint hVA),
      conj_pauliVec_eq_blochRot VMᴴ (unitary_adjoint hVM), hPva, hPvm,
      pauliVec_smul, pauli_axis_z, pauli_axis_y, Matrix.kronecker_smul]
  have hqK : unitaryConjugate Vᴴ (pauliVec q ⊗ₖ pauliVec q) =
      ((-e : ℝ) : ℂ) • (pauliVec r ⊗ₖ pauliVec (cross3 axisY n)) := by
    rw [show Vᴴ = VAᴴ ⊗ₖ VMᴴ by dsimp only [V]; rw [kronecker_conjTranspose], conjugate_kron]
    change ((VAᴴ * pauliVec q * VAᴴᴴ) ⊗ₖ (VMᴴ * pauliVec q * VMᴴᴴ)) = _
    rw [conj_pauliVec_eq_blochRot VAᴴ (unitary_adjoint hVA),
      conj_pauliVec_eq_blochRot VMᴴ (unitary_adjoint hVM), hQvm, pauliVec_smul, Matrix.kronecker_smul]
  have hK : unitaryConjugate Vᴴ (kakCore (TwoAngleKak.cx F) (TwoAngleKak.cy F) 0) =
      pauliRotor (e * α) (pauliZ ⊗ₖ pauliY) *
        pauliRotor ((-e) * β) (pauliVec r ⊗ₖ pauliVec (cross3 axisY n)) := by
    have heU : Vᴴᴴ * Vᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
    have heV : Vᴴ * Vᴴᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
    rw [hCore, conjugate_factor _ _ _ heU, pauliRotor_conj _ _ heV, pauliRotor_conj _ _ heV,
      hpK, hqK, pauliRotor_sign α e he, pauliRotor_sign β (-e) (neg_is_sign he)]
  have hg : TwoAngleKak.gate F =
      Complex.exp (Complex.I * (TwoAngleKak.θ F : ℂ)) •
        ((LA ⊗ₖ LM) * unitaryConjugate Vᴴ (kakCore (TwoAngleKak.cx F) (TwoAngleKak.cy F) 0)) := by
    change _ • ((UA ⊗ₖ UM) * _ * V) = _
    congr 1
    simp only [LA, LM, Matrix.mul_kronecker_mul, ← show VA ⊗ₖ VM = V from rfl,
      unitaryConjugate, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (VA ⊗ₖ VM), hV', Matrix.one_mul]
  rw [hK, ← Matrix.mul_assoc] at hg
  refine ⟨⟨TwoAngleKak.θ F, e * α, (-e) * β, r, n, LA, LM, ?_, ?_, hrN, hrZ,
    inputAxis_norm F, hY, unit_mul hUA hVA, unit_mul hUM hVM, t, e * f, k, ht,
    sign_mul_closed he hf, hk, hLZ, hLY, hAxis, hg⟩, rfl⟩
  · simpa only [angle_with_sign α e he, abs_of_pos hα.1] using hα
  · simpa only [angle_with_sign β (-e) (neg_is_sign he), abs_of_pos hβ.1] using hβ

private theorem pauliRotor_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (x : ℝ) (P : CMatrix n n) (hp : P.IsHermitian) (hP : P * P = 1) :
    (pauliRotor x P)ᴴ * pauliRotor x P = 1 ∧ pauliRotor x P * (pauliRotor x P)ᴴ = 1 := by
  let c : ℂ := Real.cos x
  let s : ℂ := Real.sin x
  have ht : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast (by linarith only [Real.sin_sq_add_cos_sq x] :
      Real.cos x ^ 2 + Real.sin x ^ 2 = 1)
  rw [pauliRotor_adjoint x P hp]
  simp only [pauliRotor, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hP]
  rw [show (Real.cos x : ℂ) = c from rfl, show (Real.sin x : ℂ) = s from rfl]
  constructor <;> match_scalars
  all_goals
    first
    | linear_combination ht - s ^ 2 * Complex.I_sq
    | linear_combination -ht + s ^ 2 * Complex.I_sq
    | ring

private theorem conjugate_of_phase {n : Type*} [Fintype n] (z : ℂ) (hz : star z * z = 1)
    (U M : CMatrix n n) : unitaryConjugate (z • U) M = unitaryConjugate U M := by
  simp only [unitaryConjugate, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hz, one_smul]

private theorem unit_phase (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, ← Complex.exp_add]

private theorem complex_norm_eq_one {z : ℂ} (hz : star z * z = 1) : ‖z‖ = 1 := by
  have hN : Complex.normSq z = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def, Complex.ofReal_one] using hz
  have he : ‖z‖ ^ 2 = 1 := (Complex.normSq_eq_norm_sq z).symm.trans hN
  nlinarith only [he, norm_nonneg z, sq_nonneg (‖z‖ + 1)]

private theorem commute_of_conjugate {n : Type*} [Fintype n] [DecidableEq n]
    {U P Q : CMatrix n n} (hU : Uᴴ * U = 1) (h : unitaryConjugate U P = Q) :
    U * P = Q * U := by
  rw [← h]
  simp only [unitaryConjugate, Matrix.mul_assoc, hU, Matrix.mul_one]

private theorem diagonal_of_commutes_Z (U : CMatrix Qubit Qubit) (h : U * pauliZ = pauliZ * U) :
    U = Matrix.diagonal (fun i => U i i) := by
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ] at e01 e10
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp
  · linear_combination (-1 / 2 : ℂ) * e01
  · linear_combination (1 / 2 : ℂ) * e10

private theorem phase_of_diagonal_unitary (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1)
    (hDiag : U = Matrix.diagonal (fun i => U i i)) :
    ∃ θ φ : ℝ, U = Complex.exp (Complex.I * (θ : ℂ)) • pauliRotor φ pauliZ := by
  let d := fun (i : Qubit) => U i i
  have hd : ∀ i, star (d i) * d i = 1 := by
    have h := hU
    rw [show U = Matrix.diagonal d from hDiag, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] at h
    intro i
    simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using congrFun (congrFun h i) i
  obtain ⟨x, hx⟩ := (Complex.norm_eq_one_iff _).mp (complex_norm_eq_one (hd 0))
  obtain ⟨y, hy⟩ := (Complex.norm_eq_one_iff _).mp (complex_norm_eq_one (hd 1))
  let θ := (x + y) / 2
  let φ := (x - y) / 2
  refine ⟨θ, φ, ?_⟩
  have hp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = d 0 := by
    rw [← Complex.exp_add, ← hx]
    congr 1
    push_cast [θ, φ]
    ring
  have hm : Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = d 1 := by
    rw [← Complex.exp_add, ← hy]
    congr 1
    push_cast [θ, φ]
    ring
  have expForm (z : ℝ) :
      Complex.exp (Complex.I * (z : ℂ)) = (Real.cos z : ℂ) + Complex.I * (Real.sin z : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simpa [pauliRotor, pauliZ, mul_comm (Complex.exp (Complex.I * (θ : ℂ))),
      expForm φ, d] using hp.symm
  · rw [show U 0 1 = 0 by simpa [Matrix.diagonal_apply] using congrFun (congrFun hDiag 0) 1]
    simp [pauliRotor, pauliZ]
  · rw [show U 1 0 = 0 by simpa [Matrix.diagonal_apply] using congrFun (congrFun hDiag 1) 0]
    simp [pauliRotor, pauliZ]
  · rw [expForm (-φ)] at hm
    simpa [pauliRotor, pauliZ, mul_comm (Complex.exp (Complex.I * (θ : ℂ))), d] using hm.symm

private def qubitFlipX (s : ℝ) : CMatrix Qubit Qubit := if s = 1 then 1 else pauliX
private def qubitFlipY (s : ℝ) : CMatrix Qubit Qubit := if s = 1 then 1 else pauliY

private theorem qubitFlipX_herm (s : ℝ) : (qubitFlipX s).IsHermitian := by
  by_cases h : s = 1 <;> simp [qubitFlipX, h, pauliX_herm, Matrix.isHermitian_one]

private theorem qubitFlipY_herm (s : ℝ) : (qubitFlipY s).IsHermitian := by
  by_cases h : s = 1 <;> simp [qubitFlipY, h, pauliY_herm, Matrix.isHermitian_one]

private theorem qubitFlipX_unit (s : ℝ) :
    (qubitFlipX s)ᴴ * qubitFlipX s = 1 ∧ qubitFlipX s * (qubitFlipX s)ᴴ = 1 := by
  by_cases h : s = 1 <;> simp [qubitFlipX, h, pauliX_herm.eq, pauliX_sq]

private theorem qubitFlipY_unit (s : ℝ) :
    (qubitFlipY s)ᴴ * qubitFlipY s = 1 ∧ qubitFlipY s * (qubitFlipY s)ᴴ = 1 := by
  by_cases h : s = 1 <;> simp [qubitFlipY, h, pauliY_herm.eq, pauliY_sq]

private theorem phase_factor_of_Z_sign (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (t : ℝ) (ht : IsSign t)
    (hZ : unitaryConjugate U pauliZ = (t : ℂ) • pauliZ) :
    ∃ θ φ : ℝ, U = Complex.exp (Complex.I * (θ : ℂ)) • (pauliRotor φ pauliZ * qubitFlipX t) := by
  let X := qubitFlipX t
  have hX := qubitFlipX_unit t
  have hZX : unitaryConjugate X pauliZ = (t : ℂ) • pauliZ := by
    rcases ht with rfl | rfl
    · simp [X, qubitFlipX, unitaryConjugate]
    · simp only [X, qubitFlipX, show (-1 : ℝ) ≠ 1 by norm_num, if_false, unitaryConjugate]
      rw [pauliX_herm.eq, pauliX_mul_pauliZ, Matrix.smul_mul, pauliY_mul_pauliX, smul_smul]
      simp [Complex.I_mul_I]
  let V := U * X
  have hV := unit_mul hU hX
  have hVZ : unitaryConjugate V pauliZ = pauliZ := by
    rw [show V = U * X from rfl, unitaryConjugate_mul, hZX]
    have he : unitaryConjugate U ((t : ℂ) • pauliZ) = (t : ℂ) • unitaryConjugate U pauliZ := by
      simp only [unitaryConjugate, Matrix.mul_smul, Matrix.smul_mul]
    rw [he, hZ, smul_smul, ← Complex.ofReal_mul, ← pow_two, sign_square ht,
      Complex.ofReal_one, one_smul]
  obtain ⟨θ, φ, hPhase⟩ := phase_of_diagonal_unitary V hV.1
    (diagonal_of_commutes_Z V (commute_of_conjugate hV.1 hVZ))
  refine ⟨θ, φ, ?_⟩
  calc
    U = V * Xᴴ := by
      change U = U * qubitFlipX t * (qubitFlipX t)ᴴ
      rw [Matrix.mul_assoc, hX.2, Matrix.mul_one]
    _ = _ := by rw [hPhase, Matrix.smul_mul, (qubitFlipX_herm t).eq]
private theorem conjugate_smul {n : Type*} [Fintype n] (U X : CMatrix n n) (k : ℂ) :
    unitaryConjugate U (k • X) = k • unitaryConjugate U X := by
  simp only [unitaryConjugate, Matrix.mul_smul, Matrix.smul_mul]

private theorem scalar_of_commutes_XY (U : CMatrix Qubit Qubit)
    (hx : U * pauliX = pauliX * U) (hy : U * pauliY = pauliY * U) :
    U = U 0 0 • (1 : CMatrix Qubit Qubit) := by
  have h₁ := congrFun (congrFun hx 0) 0
  have h₂ := congrFun (congrFun hx 0) 1
  have h₃ := congrFun (congrFun hy 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliY] at h₁ h₂ h₃
  have h10 : U 1 0 = 0 := by
    apply (mul_eq_zero.mp (show Complex.I * U 1 0 = 0 by
      linear_combination (h₃ - Complex.I * h₁) / 2)).resolve_left Complex.I_ne_zero
  have h01 : U 0 1 = 0 := h₁.trans h10
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [h01, h10, h₂]

private theorem flipX_sign_actions (d : ℝ) (hd : IsSign d) :
    unitaryConjugate (qubitFlipX d) pauliX = pauliX ∧
    unitaryConjugate (qubitFlipX d) pauliY = (d : ℂ) • pauliY := by
  rcases hd with rfl | rfl
  · simp [qubitFlipX, unitaryConjugate]
  · simp only [qubitFlipX, show (-1 : ℝ) ≠ 1 by norm_num, if_false, unitaryConjugate,
      pauliX_herm.eq, pauliX_sq, Matrix.one_mul, pauliX_mul_pauliY, Matrix.smul_mul, pauliZ_mul_pauliX,
      smul_smul, Complex.I_mul_I, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      true_and]

private theorem flipY_sign_actions (c : ℝ) (hc : IsSign c) :
    unitaryConjugate (qubitFlipY c) pauliX = (c : ℂ) • pauliX ∧
    unitaryConjugate (qubitFlipY c) pauliY = pauliY := by
  rcases hc with rfl | rfl
  · simp [qubitFlipY, unitaryConjugate]
  · simp only [qubitFlipY, show (-1 : ℝ) ≠ 1 by norm_num, if_false, unitaryConjugate,
      pauliY_herm.eq, pauliY_sq, Matrix.one_mul, pauliY_mul_pauliX, Matrix.neg_mul, Matrix.smul_mul, pauliZ_mul_pauliY,
      Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, and_true]
    simp only [smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul]

private theorem phase_factor_of_XY_signs (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (c d : ℝ) (hc : IsSign c) (hd : IsSign d)
    (hx : unitaryConjugate U pauliX = (c : ℂ) • pauliX)
    (hy : unitaryConjugate U pauliY = (d : ℂ) • pauliY) :
    ∃ z : ℂ, star z * z = 1 ∧ U = z • (qubitFlipX d * qubitFlipY c) := by
  let D := qubitFlipX d * qubitFlipY c
  have hD := unit_mul (qubitFlipX_unit d) (qubitFlipY_unit c)
  have hDX : unitaryConjugate D pauliX = unitaryConjugate U pauliX := by
    rw [show D = qubitFlipX d * qubitFlipY c from rfl, unitaryConjugate_mul,
      (flipY_sign_actions c hc).1, conjugate_smul, (flipX_sign_actions d hd).1, hx]
  have hDY : unitaryConjugate D pauliY = unitaryConjugate U pauliY := by
    rw [show D = qubitFlipX d * qubitFlipY c from rfl, unitaryConjugate_mul,
      (flipY_sign_actions c hc).2, (flipX_sign_actions d hd).2, hy]
  let V := Dᴴ * U
  have hV := unit_mul (unitary_adjoint hD) hU
  have hFix (P : CMatrix Qubit Qubit)
      (hP : unitaryConjugate D P = unitaryConjugate U P) : unitaryConjugate V P = P := by
    rw [show V = Dᴴ * U from rfl, unitaryConjugate_mul, ← hP, ← unitaryConjugate_mul,
      hD.1]
    simp [unitaryConjugate]
  have hEq := scalar_of_commutes_XY V (commute_of_conjugate hV.1 (hFix _ hDX))
    (commute_of_conjugate hV.1 (hFix _ hDY))
  let z := V 0 0
  change V = z • (1 : CMatrix Qubit Qubit) at hEq
  refine ⟨z, ?_, ?_⟩
  · have he : Vᴴ * V = 1 := hV.1
    rw [hEq] at he
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, smul_smul] at he
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_comm (star z)]
      using congrFun (congrFun he 0) 0
  · calc
      U = D * V := by
        change U = D * (Dᴴ * U)
        have hDD : D * Dᴴ = 1 := hD.2
        rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
      _ = z • D := by rw [hEq, Matrix.mul_smul, Matrix.mul_one]

private theorem circle_rotation_parameter (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos (2 * θ) = c ∧ Real.sin (2 * θ) = s := by
  let z : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  have hN : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [z, pow_two] using h
  have hz : ‖z‖ = 1 := by nlinarith only [hN, norm_nonneg z, sq_nonneg (‖z‖ + 1)]
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff z).mp hz
  have ht' : (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I = z := by
    simpa only [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin] using ht
  refine ⟨t / 2, ?_⟩
  rw [show (2 : ℝ) * (t / 2) = t by ring]
  exact ⟨by simpa [z] using congrArg Complex.re ht', by simpa [z] using congrArg Complex.im ht'⟩
private abbrev WholeMatrix := CMatrix (Whole Qubit) (Whole Qubit)

private structure RealizedPauliStep where
  matrix : WholeMatrix
  step : PauliStep
  adjStep : PauliStep
  forward : ∀ M, unitaryConjugate matrix M = PauliStep.act step M
  backward : ∀ M, unitaryConjugate matrixᴴ M = PauliStep.act adjStep M

private def RealizedPauliStep.spin (p : PauliString) (x : ℝ) : RealizedPauliStep where
  matrix := pauliRotor x (pauliString p)
  step := PauliStep.rotate p (Real.cos (2 * x)) (Real.sin (2 * x))
  adjStep := PauliStep.rotate p (Real.cos (2 * x)) (-(Real.sin (2 * x) : ℂ))
  forward := rotor_matches_rotatePauli p x
  backward M := by
    rw [pauliRotor_adjoint x _ (pauliString_herm p)]
    change _ = rotatePauli p (Real.cos (2 * x)) (-(Real.sin (2 * x) : ℂ)) M
    rw [rotor_matches_rotatePauli, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]

private def RealizedPauliStep.flip (p : PauliString) (k : ℝ) (h : IsSign k) : RealizedPauliStep where
  matrix := PauliFlip p k
  step := PauliStep.sign p k
  adjStep := PauliStep.sign p k
  forward := flip_matches_signPauli p k h
  backward M := by
    rw [pauliFlip_self_adjoint]
    exact flip_matches_signPauli p k h M

private def stepProduct (steps : List RealizedPauliStep) : WholeMatrix :=
  (steps.reverse.map RealizedPauliStep.matrix).prod

private theorem stepProduct_cons (S : RealizedPauliStep) (L : List RealizedPauliStep) :
    stepProduct (S :: L) = stepProduct L * S.matrix := by
  simp [stepProduct]

private theorem stepProduct_forward (L : List RealizedPauliStep) (M : WholeMatrix) :
    unitaryConjugate (stepProduct L) M = pauliWord (L.map RealizedPauliStep.step) M := by
  induction L generalizing M with
  | nil => simp [stepProduct, unitaryConjugate]; rfl
  | cons S L ih =>
    rw [stepProduct_cons, unitaryConjugate_mul, S.forward, ih]
    rfl

private theorem stepProduct_backward (L : List RealizedPauliStep) (M : WholeMatrix) :
    unitaryConjugate (stepProduct L)ᴴ M = pauliWord (L.reverse.map RealizedPauliStep.adjStep) M := by
  induction L generalizing M with
  | nil => simp [stepProduct, unitaryConjugate]; rfl
  | cons S L ih =>
    rw [stepProduct_cons, Matrix.conjTranspose_mul, unitaryConjugate_mul, ih, S.backward,
      List.reverse_cons, List.map_append, pauliWord_append]
    rfl

private theorem liftA_rotor (θ : ℝ) (A B : CMatrix Qubit Qubit) :
    localLiftA (pauliRotor θ (A ⊗ₖ B)) =
      pauliRotor θ ((A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ B) := by
  ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩
  by_cases h : b = d
  · subst d
    simp [pauliRotor, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · simp [pauliRotor, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

private theorem liftB_rotor (θ : ℝ) (A B : CMatrix Qubit Qubit) :
    localLiftB (pauliRotor θ (A ⊗ₖ B)) =
      pauliRotor θ (((1 : CMatrix Qubit Qubit) ⊗ₖ A) ⊗ₖ B) := by
  ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩
  by_cases h : a = c
  · subst c
    simp [pauliRotor, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · simp [pauliRotor, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

private theorem liftA_phase (z : ℂ) (g : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    localLiftA (z • g) = z • localLiftA g := by
  ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩
  by_cases h : b = d <;> simp [h]

private theorem liftB_phase (z : ℂ) (g : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    localLiftB (z • g) = z • localLiftB g := by
  ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩
  by_cases h : a = c <;> simp [h]

open private exists_rz_to_x_4d omegaDiag_conj_diag
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private conjugate_alphabet from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private axisX from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private pauli_axis_x from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private theorem cross_y_z : cross3 axisY axisZ = axisX := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [cross3, axisX, axisY, axisZ, fin3_vec_2]

private theorem cross_y_x : cross3 axisY axisX = -axisZ := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [cross3, axisX, axisY, axisZ, fin3_vec_2]

private theorem cross_z_x : cross3 axisZ axisX = axisY := by
  simpa only [neg_neg] using (cross_neg_swap axisZ axisX).trans (congrArg Neg.neg (show
    cross3 axisX axisZ = -axisY by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [cross3, axisX, axisY, axisZ, fin3_vec_2]))

private theorem rz_align_to_y (r : Fin 3 → ℝ) (hr : normSq3 r = 1) (hr₂ : r 2 = 0) :
    ∃ L : CMatrix Qubit Qubit, (Lᴴ * L = 1 ∧ L * Lᴴ = 1) ∧
      (blochRot L).mulVec axisZ = axisZ ∧ (blochRot L).mulVec r = axisY := by
  let w : Fin 3 → ℝ := ![r 1, -r 0, 0]
  have hw : normSq3 w = 1 := by
    simp only [normSq3, dot3, hr₂, mul_zero, add_zero] at hr
    simp only [normSq3, dot3, w, fin3_vec_0, fin3_vec_1, fin3_vec_2, neg_mul_neg, mul_zero, add_zero]
    linarith only [hr]
  have he : cross3 axisZ w = r := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [cross3, axisZ, w, hr₂, fin3_vec_2]
  obtain ⟨L, hL, hz, hx⟩ := exists_rz_to_x_4d w hw rfl
  have hz' : (blochRot L).mulVec axisZ = axisZ := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot L hL, pauli_axis_z]
  have hx' : (blochRot L).mulVec w = axisX := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot L hL, pauli_axis_x]
  exact ⟨L, hL, hz', by rw [← he, ← blochRot_cross L hL, hz', hx', cross_z_x]⟩

private theorem fixed_axis_conj {U X : CMatrix Qubit Qubit} {u v : Fin 3 → ℝ} {s : ℝ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hX : Xᴴ * X = 1 ∧ X * Xᴴ = 1)
    (h : (blochRot U).mulVec u = s • u) (hx : (blochRot X).mulVec u = v) :
    (blochRot (unitaryConjugate X U)).mulVec v = s • v := by
  unfold unitaryConjugate
  rw [blochRot_mul _ _ (unit_mul hX hU) (unitary_adjoint hX), ← Matrix.mulVec_mulVec,
    blochRot_mul _ _ hX hU, ← Matrix.mulVec_mulVec]
  have hInv : (blochRot Xᴴ).mulVec v = u := by rw [← hx, rotation_inverse_vec hX]
  rw [hInv, h, Matrix.mulVec_smul, hx]

private theorem pauli_axis_conjugate {U : CMatrix Qubit Qubit} (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (p : Fin 3 → ℝ) (s : ℝ) (h : (blochRot U).mulVec p = s • p) :
    unitaryConjugate U (pauliVec p) = (s : ℂ) • pauliVec p := by
  unfold unitaryConjugate
  rw [conj_pauliVec_eq_blochRot U hU, h, pauliVec_smul]

private theorem unitaryConjugate_unit {U X : CMatrix Qubit Qubit}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hX : Xᴴ * X = 1 ∧ X * Xᴴ = 1) :
    (unitaryConjugate X U)ᴴ * unitaryConjugate X U = 1 ∧
      unitaryConjugate X U * (unitaryConjugate X U)ᴴ = 1 :=
  unit_mul (unit_mul hX hU) (unitary_adjoint hX)

private theorem unit_kron {U V : CMatrix Qubit Qubit}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 ∧ (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by
  simp only [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hU.1, hU.2,
    hV.1, hV.2, Matrix.one_kronecker_one, and_self]

private theorem unit_phase_mul {z w : ℂ} (hz : star z * z = 1) (hw : star w * w = 1) :
    star (z * w) * (z * w) = 1 := by
  rw [star_mul']
  calc
    _ = (star z * z) * (star w * w) := by ring
    _ = 1 := by rw [hz, hw, mul_one]

set_option maxHeartbeats 500000 in
private theorem normalize_oblique_arm {g : CMatrix (Qubit × Qubit) (Qubit × Qubit)}
    (D : AxialArmData g) (S R : CMatrix Qubit Qubit)
    (hS : Sᴴ * S = 1 ∧ S * Sᴴ = 1) (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1)
    (hSZ : (blochRot S).mulVec axisZ = axisZ) (hSr : (blochRot S).mulVec D.r = axisY)
    (hRY : (blochRot R).mulVec axisY = axisY)
    (n₀ : Fin 3 → ℝ) (hn₀ : n₀ = axisX ∨ n₀ = axisZ)
    (hRn : (blochRot R).mulVec D.n = n₀) :
    ∃ (z : ℂ) (φ c d : ℝ), star z * z = 1 ∧ IsSign c ∧ IsSign d ∧
      unitaryConjugate (S ⊗ₖ R) g =
        z • (((pauliRotor φ pauliZ * qubitFlipX D.matterSign) ⊗ₖ
          (qubitFlipX d * qubitFlipY c)) * pauliRotor D.α (pauliZ ⊗ₖ pauliY) *
          pauliRotor D.β (pauliY ⊗ₖ pauliVec (cross3 axisY n₀))) := by
  let A := unitaryConjugate S D.LA
  let M := unitaryConjugate R D.LM
  have hAu := unitaryConjugate_unit D.hLA hS
  have hMu := unitaryConjugate_unit D.hLM hR
  have hAZ : unitaryConjugate A pauliZ = (D.matterSign : ℂ) • pauliZ := by
    rw [← pauli_axis_z]
    exact pauli_axis_conjugate hAu axisZ D.matterSign (fixed_axis_conj D.hLA hS D.hMatter hSZ)
  have hMY := fixed_axis_conj D.hLM hR D.hShadow hRY
  have hMn := fixed_axis_conj D.hLM hR D.hAxis hRn
  obtain ⟨c, hc, hMX⟩ : ∃ c : ℝ, IsSign c ∧ (blochRot M).mulVec axisX = c • axisX := by
    rcases hn₀ with hx | hz
    · exact ⟨D.axisSign, D.hAxisSign, by rw [hx] at hMn; exact hMn⟩
    · rw [hz] at hMn
      refine ⟨D.shadowSign * D.axisSign, sign_mul_closed D.hShadowSign D.hAxisSign, ?_⟩
      rw [← cross_y_z, ← blochRot_cross M hMu, hMY, hMn, cross_smul_right]
      have he : cross3 (D.shadowSign • axisY) axisZ = D.shadowSign • axisX := by
        rw [cross_neg_swap, cross_smul_right, cross_neg_swap axisZ, smul_neg, neg_neg, cross_y_z]
      rw [he, smul_smul, mul_comm D.axisSign, cross_y_z]
  obtain ⟨θ, φ, hA⟩ := phase_factor_of_Z_sign A hAu D.matterSign D.hMatterSign hAZ
  obtain ⟨z, hz, hM⟩ := phase_factor_of_XY_signs M hMu c D.shadowSign hc D.hShadowSign
    (by rw [← pauli_axis_x]; exact pauli_axis_conjugate hMu axisX c hMX)
    (by rw [← pauli_axis_y]; exact pauli_axis_conjugate hMu axisY D.shadowSign hMY)
  let e := Complex.exp (Complex.I * (D.θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) * z)
  refine ⟨e, φ, c, D.shadowSign, unit_phase_mul (unit_phase _) (unit_phase_mul (unit_phase _) hz),
    hc, D.hShadowSign, ?_⟩
  have hSR := unit_kron hS hR
  have hK₁ : unitaryConjugate (S ⊗ₖ R) (pauliZ ⊗ₖ pauliY) = pauliZ ⊗ₖ pauliY := by
    rw [conjugate_kron]
    change (S * pauliZ * Sᴴ) ⊗ₖ (R * pauliY * Rᴴ) = _
    rw [← pauli_axis_z, ← pauli_axis_y, conj_pauliVec_eq_blochRot S hS,
      conj_pauliVec_eq_blochRot R hR, hSZ, hRY]
  have hK₂ : unitaryConjugate (S ⊗ₖ R) (pauliVec D.r ⊗ₖ pauliVec (cross3 axisY D.n)) =
      pauliY ⊗ₖ pauliVec (cross3 axisY n₀) := by
    rw [conjugate_kron]
    change (S * pauliVec D.r * Sᴴ) ⊗ₖ (R * pauliVec (cross3 axisY D.n) * Rᴴ) = _
    rw [conj_pauliVec_eq_blochRot S hS, conj_pauliVec_eq_blochRot R hR, hSr, pauli_axis_y,
      ← blochRot_cross R hR, hRY, hRn]
  conv_lhs => rw [D.gate_eq]
  rw [conjugate_smul, conjugate_factor _ _ _ hSR.1, conjugate_factor _ _ _ hSR.1,
    conjugate_kron, pauliRotor_conj _ _ hSR.2, pauliRotor_conj _ _ hSR.2, hK₁, hK₂]
  change _ • ((A ⊗ₖ M) * _ * _) = _
  rw [hA, hM, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul]

private theorem rotorY_axes (θ : ℝ) :
    (blochRot (pauliRotor θ pauliY)).mulVec axisY = axisY ∧
    (blochRot (pauliRotor θ pauliY)).mulVec axisX =
      ![Real.cos (2 * θ), 0, Real.sin (2 * θ)] := by
  let U := pauliRotor θ pauliY
  have hU := pauliRotor_unitary θ pauliY pauliY_herm pauliY_sq
  have hY : unitaryConjugate U pauliY = pauliY := by
    rw [rotor_conj_formula _ _ pauliY_herm]
    simp only [pauliY_sq, Matrix.one_mul, sub_self, smul_zero, add_zero]
    module
  have hX : unitaryConjugate U pauliX =
      (Real.cos (2 * θ) : ℂ) • pauliX + (Real.sin (2 * θ) : ℂ) • pauliZ := by
    rw [rotor_conj_formula _ _ pauliY_herm]
    have e : pauliY * pauliX * pauliY = -pauliX := by
      have ht := (flipY_sign_actions (-1) (Or.inr rfl)).1
      simpa only [qubitFlipY, show (-1 : ℝ) ≠ 1 by norm_num, if_false, unitaryConjugate,
        pauliY_herm.eq, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] using ht
    rw [e, pauliY_mul_pauliX, pauliX_mul_pauliY]
    simp only [← sub_smul, smul_neg, ← neg_smul, smul_smul]
    match_scalars <;> (ring_nf <;> simp [Complex.I_sq])
  constructor <;> apply pauliVec_injective
  · rw [← conj_pauliVec_eq_blochRot U hU, pauli_axis_y]
    exact hY
  · rw [← conj_pauliVec_eq_blochRot U hU, pauli_axis_x]
    change unitaryConjugate U pauliX = _
    simpa only [pauliVec, fin3_vec_0, fin3_vec_1, fin3_vec_2, Complex.ofReal_zero,
      zero_smul, add_zero] using hX

private theorem focus_mediator_frame (n m : Fin 3 → ℝ)
    (hn : normSq3 n = 1) (hm : normSq3 m = 1)
    (hnY : dot3 axisY n = 0) (hmY : dot3 axisY m = 0)
    (hOblique : 0 < dot3 n m ^ 2 ∧ dot3 n m ^ 2 < 1) :
    ∃ (R : CMatrix Qubit Qubit) (θ : ℝ),
      (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧
      (blochRot R).mulVec axisY = axisY ∧ (blochRot R).mulVec n = axisZ ∧
      (blochRot ((pauliRotor θ pauliY)ᴴ * R)).mulVec axisY = axisY ∧
      (blochRot ((pauliRotor θ pauliY)ᴴ * R)).mulVec m = axisX ∧
      Real.cos (2 * θ) ≠ 0 := by
  have hy : n 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hnY
  obtain ⟨R, hR, hRY, hnR⟩ := exists_unitary_ry_to_z n hn hy
  have hY : (blochRot R).mulVec axisY = axisY := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot R hR, pauli_axis_y]
  let m' := (blochRot R).mulVec m
  have hm' : normSq3 m' = 1 := (blochRot_dot R hR m m).trans hm
  have hmY' : dot3 axisY m' = 0 := by
    simpa only [hY] using (blochRot_dot R hR axisY m).trans hmY
  have hm₂ : dot3 n m = m' 2 := by
    have he := blochRot_dot R hR n m
    rw [hnR] at he
    simpa [m', dot3, fin3_vec_2] using he.symm
  let c := m' 0
  let s := m' 2
  have hm'₁ : m' 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hmY'
  have hCircle : c ^ 2 + s ^ 2 = 1 := by
    change m' 0 ^ 2 + m' 2 ^ 2 = 1
    simpa [normSq3, dot3, hm'₁, ← pow_two] using hm'
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_pow (by norm_num), zero_add] at hCircle
    have hs : s ^ 2 < 1 := by simpa only [hm₂] using hOblique.2
    exact (ne_of_lt hs) hCircle
  obtain ⟨θ, hcθ, hsθ⟩ := circle_rotation_parameter c s hCircle
  let T := pauliRotor θ pauliY
  have hT := pauliRotor_unitary θ pauliY pauliY_herm pauliY_sq
  obtain ⟨hTY, hTX⟩ := rotorY_axes θ
  have heX : (blochRot T).mulVec axisX = m' := by
    rw [show T = pauliRotor θ pauliY from rfl, hTX, hcθ, hsθ]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rfl
    · exact hm'₁.symm
    · rfl
  have hAlign (w v : Fin 3 → ℝ) (hw : (blochRot R).mulVec w = (blochRot T).mulVec v) :
      (blochRot (Tᴴ * R)).mulVec w = v := by
    rw [blochRot_mul _ _ (unitary_adjoint hT) hR, ← Matrix.mulVec_mulVec, hw, rotation_inverse_vec hT]
  exact ⟨R, θ, hR, hY, hnR,
    hAlign _ _ (hY.trans hTY.symm), hAlign _ _ heX.symm, hcθ ▸ hc⟩

private abbrev QubitPairMatrix := CMatrix (Qubit × Qubit) (Qubit × Qubit)
private def matterFlips (a b : ℝ) : CMatrix Qubit Qubit := qubitFlipX b * qubitFlipY a

private def axialArmMatrix (α β : ℝ) (second : CMatrix Qubit Qubit)
    (L M : CMatrix Qubit Qubit) : QubitPairMatrix :=
  (L ⊗ₖ M) * pauliRotor α (pauliZ ⊗ₖ pauliY) * pauliRotor β (pauliY ⊗ₖ second)

private def signedCircuitA (α β A B C D : ℝ) (hA : IsSign A) (hB : IsSign B)
    (hC : IsSign C) (hD : IsSign D) : List RealizedPauliStep :=
  [RealizedPauliStep.spin (2, 0, 1) β, RealizedPauliStep.spin (3, 0, 2) α,
   RealizedPauliStep.flip (0, 0, 2) C hC, RealizedPauliStep.flip (0, 0, 1) D hD,
   RealizedPauliStep.flip (2, 0, 0) A hA, RealizedPauliStep.flip (1, 0, 0) B hB]

private def signedCircuitB (α β E F G H τ : ℝ) (hE : IsSign E) (hF : IsSign F)
    (hG : IsSign G) (hH : IsSign H) : List RealizedPauliStep :=
  [RealizedPauliStep.spin (0, 0, 2) (-τ), RealizedPauliStep.spin (0, 2, 3) (-β),
   RealizedPauliStep.spin (0, 3, 2) α,
   RealizedPauliStep.flip (0, 0, 2) G hG, RealizedPauliStep.flip (0, 0, 1) H hH,
   RealizedPauliStep.flip (0, 2, 0) E hE, RealizedPauliStep.flip (0, 1, 0) F hF,
   RealizedPauliStep.spin (0, 0, 2) τ]

private def tiltPair (τ : ℝ) : QubitPairMatrix := 1 ⊗ₖ pauliRotor τ pauliY

private theorem stepProduct_append (L R : List RealizedPauliStep) :
    stepProduct (L ++ R) = stepProduct R * stepProduct L := by
  simp only [stepProduct, List.reverse_append, List.map_append, List.prod_append]

private theorem pauliFlip_A (A B : ℝ) :
    localLiftA (matterFlips A B ⊗ₖ (1 : CMatrix Qubit Qubit)) =
      PauliFlip (1, 0, 0) B * PauliFlip (2, 0, 0) A := by
  have hY : localLiftA (qubitFlipY A ⊗ₖ (1 : CMatrix Qubit Qubit)) = PauliFlip (2, 0, 0) A := by
    by_cases h : A = 1
    · simp only [qubitFlipY, h, if_true, Matrix.one_kronecker_one, localLiftA_one, PauliFlip]
    · simp only [qubitFlipY, h, if_false, localLiftA_kronecker, PauliFlip]
      rfl
  have hX : localLiftA (qubitFlipX B ⊗ₖ (1 : CMatrix Qubit Qubit)) = PauliFlip (1, 0, 0) B := by
    by_cases h : B = 1
    · simp only [qubitFlipX, h, if_true, Matrix.one_kronecker_one, localLiftA_one, PauliFlip]
    · simp only [qubitFlipX, h, if_false, localLiftA_kronecker, PauliFlip]
      rfl
  rw [matterFlips, ← Matrix.mul_one (1 : CMatrix Qubit Qubit), Matrix.mul_kronecker_mul,
    ← localLiftA_mul, hX, hY]

private theorem pauliFlip_B (A B : ℝ) :
    localLiftB (matterFlips A B ⊗ₖ (1 : CMatrix Qubit Qubit)) =
      PauliFlip (0, 1, 0) B * PauliFlip (0, 2, 0) A := by
  have hY : localLiftB (qubitFlipY A ⊗ₖ (1 : CMatrix Qubit Qubit)) = PauliFlip (0, 2, 0) A := by
    by_cases h : A = 1
    · simp only [qubitFlipY, h, if_true, Matrix.one_kronecker_one, localLiftB_one, PauliFlip]
    · simp only [qubitFlipY, h, if_false, localLiftB_kronecker, PauliFlip]
      rfl
  have hX : localLiftB (qubitFlipX B ⊗ₖ (1 : CMatrix Qubit Qubit)) = PauliFlip (0, 1, 0) B := by
    by_cases h : B = 1
    · simp only [qubitFlipX, h, if_true, Matrix.one_kronecker_one, localLiftB_one, PauliFlip]
    · simp only [qubitFlipX, h, if_false, localLiftB_kronecker, PauliFlip]
      rfl
  rw [matterFlips, ← Matrix.mul_one (1 : CMatrix Qubit Qubit), Matrix.mul_kronecker_mul,
    ← localLiftB_mul, hX, hY]

private theorem pauliFlip_mediator (C D : ℝ) :
    ((1 : CMatrix Path Path) ⊗ₖ matterFlips C D) =
      PauliFlip (0, 0, 1) D * PauliFlip (0, 0, 2) C := by
  have hy : ((1 : CMatrix Path Path) ⊗ₖ qubitFlipY C) = PauliFlip (0, 0, 2) C := by
    by_cases h : C = 1
    · simp only [qubitFlipY, h, if_true, Matrix.one_kronecker_one, PauliFlip]
    · simp only [qubitFlipY, h, if_false, PauliFlip]
      change (1 : CMatrix Path Path) ⊗ₖ pauliY = ((1 : CMatrix Qubit Qubit) ⊗ₖ 1) ⊗ₖ pauliY
      rw [Matrix.one_kronecker_one]
  have hx : ((1 : CMatrix Path Path) ⊗ₖ qubitFlipX D) = PauliFlip (0, 0, 1) D := by
    by_cases h : D = 1
    · simp only [qubitFlipX, h, if_true, Matrix.one_kronecker_one, PauliFlip]
    · simp only [qubitFlipX, h, if_false, PauliFlip]
      change (1 : CMatrix Path Path) ⊗ₖ pauliX = ((1 : CMatrix Qubit Qubit) ⊗ₖ 1) ⊗ₖ pauliX
      rw [Matrix.one_kronecker_one]
  rw [matterFlips, ← Matrix.mul_one (1 : CMatrix Path Path), Matrix.mul_kronecker_mul, hx, hy]

private theorem liftA_axial_matrix (α β A B C D : ℝ) (hA : IsSign A) (hB : IsSign B)
    (hC : IsSign C) (hD : IsSign D) :
    localLiftA (axialArmMatrix α β pauliX (matterFlips A B) (matterFlips C D)) =
      stepProduct (signedCircuitA α β A B C D hA hB hC hD) := by
  have hL :
      (matterFlips A B ⊗ₖ matterFlips C D) =
        (matterFlips A B ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ matterFlips C D) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [axialArmMatrix, hL, ← localLiftA_mul, liftA_rotor, pauliFlip_A, signedCircuitA,
    stepProduct_cons, RealizedPauliStep.spin, RealizedPauliStep.flip,
    show stepProduct [] = 1 from rfl, Matrix.one_mul]
  rw [localLiftA_kronecker, Matrix.one_kronecker_one, pauliFlip_mediator]
  simp only [pauliString, pauli4, pauliI, Matrix.mul_assoc]

private theorem liftB_axial_matrix (α β E F G H τ : ℝ) (hE : IsSign E) (hF : IsSign F)
    (hG : IsSign G) (hH : IsSign H) :
    localLiftB (unitaryConjugate (tiltPair τ)
      (axialArmMatrix α (-β) pauliZ (matterFlips E F) (matterFlips G H))) =
      stepProduct (signedCircuitB α β E F G H τ hE hF hG hH) := by
  have hL :
      (matterFlips E F ⊗ₖ matterFlips G H) =
        (matterFlips E F ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ matterFlips G H) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [unitaryConjugate, axialArmMatrix, hL, tiltPair, kronecker_conjTranspose,
    Matrix.conjTranspose_one, pauliRotor_adjoint τ _ pauliY_herm]
  simp only [← localLiftB_mul, liftB_rotor, pauliFlip_B, signedCircuitB, stepProduct_cons,
    RealizedPauliStep.spin, RealizedPauliStep.flip,
    show stepProduct [] = 1 from rfl, Matrix.one_mul]
  rw [localLiftB_kronecker, localLiftB_kronecker, localLiftB_kronecker, Matrix.one_kronecker_one,
    pauliFlip_mediator]
  simp only [pauliString, pauli4, pauliI, Matrix.one_kronecker_one, Matrix.mul_assoc]
  have hr (x : ℝ) : ((1 : CMatrix Path Path) ⊗ₖ pauliRotor x pauliY) =
      pauliRotor x ((1 : CMatrix Path Path) ⊗ₖ pauliY) := by
    simp only [pauliRotor, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  rw [hr τ, hr (-τ)]

private def matterPhase (φ : ℝ) : QubitPairMatrix := pauliRotor φ pauliZ ⊗ₖ 1

private theorem rotor_matterPhase (φ : ℝ) :
    matterPhase φ = pauliRotor φ (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  simp only [matterPhase, pauliRotor, Matrix.add_kronecker, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

private theorem matterPhase_commute_tilt (φ τ : ℝ) :
    Commute (matterPhase φ) (tiltPair τ) := by
  show matterPhase φ * tiltPair τ = tiltPair τ * matterPhase φ
  simp only [matterPhase, tiltPair, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem matterPhase_axial (φ α β : ℝ) (second L M : CMatrix Qubit Qubit) :
    matterPhase φ * axialArmMatrix α β second L M =
      axialArmMatrix α β second (pauliRotor φ pauliZ * L) M := by
  simp only [axialArmMatrix, ← Matrix.mul_assoc, matterPhase, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

private theorem phase_liftA_circuit (φ α β A B C D : ℝ)
    (hA : IsSign A) (hB : IsSign B) (hC : IsSign C) (hD : IsSign D) :
    localLiftA (matterPhase φ * axialArmMatrix α β pauliX (matterFlips A B) (matterFlips C D)) =
      stepProduct (signedCircuitA α β A B C D hA hB hC hD ++
        [RealizedPauliStep.spin (3, 0, 0) φ]) := by
  rw [← localLiftA_mul, liftA_axial_matrix α β A B C D hA hB hC hD,
    rotor_matterPhase, liftA_rotor, stepProduct_append, stepProduct_cons]
  simp only [show stepProduct [] = 1 from rfl, Matrix.one_mul]
  rfl

private theorem phase_liftB_circuit (φ α β E F G H τ : ℝ)
    (hE : IsSign E) (hF : IsSign F) (hG : IsSign G) (hH : IsSign H) :
    localLiftB (matterPhase φ * unitaryConjugate (tiltPair τ)
      (axialArmMatrix α (-β) pauliZ (matterFlips E F) (matterFlips G H))) =
      stepProduct (signedCircuitB α β E F G H τ hE hF hG hH ++
        [RealizedPauliStep.spin (0, 3, 0) φ]) := by
  rw [← localLiftB_mul, liftB_axial_matrix α β E F G H τ hE hF hG hH,
    rotor_matterPhase, liftB_rotor, stepProduct_append, stepProduct_cons]
  simp only [show stepProduct [] = 1 from rfl, Matrix.one_mul]
  rfl

private theorem liftA_circuit_actions {g : QubitPairMatrix} {z : ℂ} (hz : star z * z = 1)
    (L : List RealizedPauliStep) (h : localLiftA g = z • stepProduct L) :
    (∀ M, localLiftA g * M * (localLiftA g)ᴴ = pauliWord (L.map RealizedPauliStep.step) M) ∧
    (∀ M, localLiftA gᴴ * M * (localLiftA gᴴ)ᴴ = pauliWord (L.reverse.map RealizedPauliStep.adjStep) M) := by
  constructor <;> intro M
  · change unitaryConjugate (localLiftA g) M = _
    rw [h, conjugate_of_phase _ hz, stepProduct_forward]
  · rw [← localLiftA_conjTranspose, h, Matrix.conjTranspose_smul]
    change unitaryConjugate (star z • (stepProduct L)ᴴ) M = _
    rw [conjugate_of_phase _ (by simpa only [star_star, mul_comm z] using hz), stepProduct_backward]

private theorem liftB_circuit_actions {g : QubitPairMatrix} {z : ℂ} (hz : star z * z = 1)
    (L : List RealizedPauliStep) (h : localLiftB g = z • stepProduct L) :
    (∀ M, localLiftB g * M * (localLiftB g)ᴴ = pauliWord (L.map RealizedPauliStep.step) M) ∧
    (∀ M, localLiftB gᴴ * M * (localLiftB gᴴ)ᴴ = pauliWord (L.reverse.map RealizedPauliStep.adjStep) M) := by
  constructor <;> intro M
  · change unitaryConjugate (localLiftB g) M = _
    rw [h, conjugate_of_phase _ hz, stepProduct_forward]
  · rw [← localLiftB_conjTranspose, h, Matrix.conjTranspose_smul]
    change unitaryConjugate (star z • (stepProduct L)ᴴ) M = _
    rw [conjugate_of_phase _ (by simpa only [star_star, mul_comm z] using hz), stepProduct_backward]

private theorem rotor_angle_bounds {θ : ℝ} (hpos : 0 < |θ|) (hle : |θ| ≤ Real.pi / 4) :
    (0 ≤ Real.cos (2 * θ) ∧ Real.cos (2 * θ) < 1) ∧ Real.sin (2 * θ) ≠ 0 := by
  have h₁ : 0 < 2 * |θ| := by linarith
  have h₂ : 2 * |θ| ≤ Real.pi / 2 := by linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi h₁ (by linarith [Real.pi_pos, h₂])
  have hcos := Real.cos_nonneg_of_mem_Icc (show 2 * |θ| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], h₂⟩)
  have hlt : Real.cos (2 * |θ|) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * |θ|)]
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h] at hcos hlt hsin
    exact ⟨⟨hcos, hlt⟩, hsin.ne'⟩
  · rw [abs_of_neg h, mul_neg, Real.cos_neg] at hcos hlt
    rw [abs_of_neg h, mul_neg, Real.sin_neg] at hsin
    exact ⟨⟨hcos, hlt⟩, by linarith⟩

private theorem rotor_angle_positive {θ : ℝ} (h : |θ| < Real.pi / 4) :
    0 < Real.cos (2 * θ) := by
  rw [abs_lt] at h
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem phase_to_matter_flips (φ t : ℝ) (ht : IsSign t) (hφ : Real.sin (2 * φ) = 0) :
    ∃ (z : ℂ) (A B : ℝ), star z * z = 1 ∧ IsSign A ∧ IsSign B ∧
      pauliRotor φ pauliZ * qubitFlipX t = z • matterFlips A B := by
  let V := pauliRotor φ pauliZ
  have hV := pauliRotor_unitary φ pauliZ pauliZ_herm pauliZ_sq
  have hCircle := Real.sin_sq_add_cos_sq (2 * φ)
  rw [hφ, zero_pow (by norm_num), zero_add] at hCircle
  have hk : IsSign (Real.cos (2 * φ)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hCircle.trans (one_pow _).symm) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hConj (Q : CMatrix Qubit Qubit) (hQ : pauliZ * Q * pauliZ = -Q) :
      unitaryConjugate V Q = (Real.cos (2 * φ) : ℂ) • Q := by
    rw [rotor_conj_formula _ _ pauliZ_herm, hQ, hφ]
    push_cast
    module
  have hx : pauliZ * pauliX * pauliZ = -pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hy : pauliZ * pauliY * pauliZ = -pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨z, hz, he⟩ := phase_factor_of_XY_signs (V * qubitFlipX t) (unit_mul hV (qubitFlipX_unit t))
    (Real.cos (2 * φ)) (t * Real.cos (2 * φ)) hk (sign_mul_closed ht hk)
    (by rw [unitaryConjugate_mul, (flipX_sign_actions t ht).1, hConj _ hx])
    (by rw [unitaryConjugate_mul, (flipX_sign_actions t ht).2, conjugate_smul, hConj _ hy,
       smul_smul, Complex.ofReal_mul])
  exact ⟨z, _, _, hz, hk, sign_mul_closed ht hk, he⟩

set_option maxHeartbeats 700000 in
private theorem normalized_oblique_realization
    {g h : QubitPairMatrix} (A : AxialArmData g) (B : AxialArmData h)
    (SA SB R : CMatrix Qubit Qubit) (τ : ℝ)
    (hSA : SAᴴ * SA = 1 ∧ SA * SAᴴ = 1) (hSB : SBᴴ * SB = 1 ∧ SB * SBᴴ = 1)
    (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1)
    (hSAZ : (blochRot SA).mulVec axisZ = axisZ) (hSAr : (blochRot SA).mulVec A.r = axisY)
    (hSBZ : (blochRot SB).mulVec axisZ = axisZ) (hSBr : (blochRot SB).mulVec B.r = axisY)
    (hRY : (blochRot R).mulVec axisY = axisY)
    (hRn : (blochRot R).mulVec A.n = axisZ)
    (hRBY : (blochRot ((pauliRotor τ pauliY)ᴴ * R)).mulVec axisY = axisY)
    (hRBn : (blochRot ((pauliRotor τ pauliY)ᴴ * R)).mulVec B.n = axisX)
    (hτ : Real.cos (2 * τ) ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set QubitPairMatrix)
    (hg : unitaryConjugate (SA ⊗ₖ R) g ∈ GA)
    (hh : unitaryConjugate (SB ⊗ₖ R) h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ P : Case1bAxialCoordinates,
      P.Realizes (unitaryConjugate (SA ⊗ₖ R) g) (unitaryConjugate (SB ⊗ₖ R) h) := by
  let T := pauliRotor τ pauliY
  let RB := Tᴴ * R
  have hT := pauliRotor_unitary τ pauliY pauliY_herm pauliY_sq
  have hRB := unit_mul (unitary_adjoint hT) hR
  obtain ⟨z, φ, c, d, hz, hc, hd, eA⟩ :=
    normalize_oblique_arm A SA R hSA hR hSAZ hSAr hRY axisZ (Or.inr rfl) hRn
  obtain ⟨w, ψ, f, j, hw, hf, hj, eB⟩ :=
    normalize_oblique_arm B SB RB hSB hRB hSBZ hSBr hRBY axisX (Or.inl rfl) hRBn
  rw [cross_y_z, pauli_axis_x] at eA
  rw [cross_y_x, show -axisZ = (-1 : ℝ) • axisZ by simp, pauliVec_smul, pauli_axis_z,
    Matrix.kronecker_smul, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, neg_pauliRotor] at eB
  have hAlignB : SB ⊗ₖ R = tiltPair τ * (SB ⊗ₖ RB) := by
    simp only [tiltPair, ← Matrix.mul_kronecker_mul, Matrix.one_mul, RB, T,
      ← Matrix.mul_assoc, hT.2]
  have hOne : IsSign 1 := Or.inl rfl
  have hFlipOne (t : ℝ) : matterFlips 1 t = qubitFlipX t := by
    simp only [matterFlips, qubitFlipY, if_true, Matrix.mul_one]
  let g' := unitaryConjugate (SA ⊗ₖ R) g
  let h' := unitaryConjugate (SB ⊗ₖ R) h
  have gPhase :
      g' = z • (matterPhase φ * axialArmMatrix A.α A.β pauliX
        (matterFlips 1 A.matterSign) (matterFlips c d)) := by
    rw [matterPhase_axial, hFlipOne]
    exact eA
  have hPhase :
      h' = w • (matterPhase ψ * unitaryConjugate (tiltPair τ)
        (axialArmMatrix B.α (-B.β) pauliZ (matterFlips 1 B.matterSign) (matterFlips f j))) := by
    change unitaryConjugate (SB ⊗ₖ R) h = _
    rw [hAlignB, unitaryConjugate_mul, eB, conjugate_smul]
    congr 1
    let K := axialArmMatrix B.α (-B.β) pauliZ (matterFlips 1 B.matterSign) (matterFlips f j)
    have hK : matterPhase ψ * K =
        axialArmMatrix B.α (-B.β) pauliZ (pauliRotor ψ pauliZ * qubitFlipX B.matterSign)
          (matterFlips f j) := by
      rw [show K = axialArmMatrix B.α (-B.β) pauliZ
        (matterFlips 1 B.matterSign) (matterFlips f j) from rfl, matterPhase_axial, hFlipOne]
    change unitaryConjugate (tiltPair τ)
      (axialArmMatrix B.α (-B.β) pauliZ (pauliRotor ψ pauliZ * qubitFlipX B.matterSign)
        (matterFlips f j)) = matterPhase ψ * unitaryConjugate (tiltPair τ) K
    rw [← hK, unitaryConjugate, unitaryConjugate, ← Matrix.mul_assoc (tiltPair τ),
      ← (matterPhase_commute_tilt ψ τ).eq]
    simp only [Matrix.mul_assoc]
  let P : Case1bAxialCoordinates :=
    { Cx := Real.cos (2 * A.α), Sx := Real.sin (2 * A.α)
      Cy := Real.cos (2 * A.β), Sy := Real.sin (2 * A.β)
      Dx := Real.cos (2 * B.α), Tx := Real.sin (2 * B.α)
      Dy := Real.cos (2 * B.β), Ty := Real.sin (2 * B.β)
      c := Real.cos (2 * τ), s := Real.sin (2 * τ)
      A := 1, B := A.matterSign, C := c, D := d
      E := 1, F := B.matterSign, G := f, H := j
      hA := hOne, hB := A.hMatterSign, hC := hc, hD := hd
      hE := hOne, hF := B.hMatterSign, hG := hf, hH := hj
      hx := ⟨rotor_angle_positive A.hα.2, (rotor_angle_bounds A.hα.1 A.hα.2.le).1.2⟩
      hy := ⟨rotor_angle_positive B.hα.2, (rotor_angle_bounds B.hα.1 B.hα.2.le).1.2⟩
      hCy := (rotor_angle_bounds A.hβ.1 A.hβ.2).1
      hDy := (rotor_angle_bounds B.hβ.1 B.hβ.2).1
      hSy := (rotor_angle_bounds A.hβ.1 A.hβ.2).2
      hTy := (rotor_angle_bounds B.hβ.1 B.hβ.2).2
      hc := hτ
      hCircle := Real.cos_sq_add_sin_sq (2 * τ)
      hSquareG := Real.sin_sq_add_cos_sq (2 * A.α)
      hSquareH := Real.sin_sq_add_cos_sq (2 * B.α) }
  have hAg := (liftA_circuit_actions (g := g') hz
    (signedCircuitA A.α A.β 1 A.matterSign c d hOne A.hMatterSign hc hd ++
      [RealizedPauliStep.spin (3, 0, 0) φ]) (by rw [gPhase, liftA_phase, phase_liftA_circuit])).1
  have hBh := (liftB_circuit_actions (g := h') hw
    (signedCircuitB B.α B.β 1 B.matterSign f j τ hOne B.hMatterSign hf hj ++
      [RealizedPauliStep.spin (0, 3, 0) ψ]) (by rw [hPhase, liftB_phase, phase_liftB_circuit])).1
  have hPhaseA :
      ∀ M, localLiftA g' * M * (localLiftA g')ᴴ =
        pauliWord (phaseStepsA P (Real.cos (2 * φ)) (Real.sin (2 * φ))) M := by
    intro M
    exact hAg M
  have hPhaseB :
      ∀ M, localLiftB h' * M * (localLiftB h')ᴴ =
        pauliWord (phaseStepsB P (Real.cos (2 * ψ)) (Real.sin (2 * ψ))) M := by
    intro M
    simpa only [phaseStepsB, Case1bAxialCoordinates.stepsB, axialStepsH, P, signedCircuitB,
      List.map_append, List.map_cons, List.map_nil, RealizedPauliStep.spin, RealizedPauliStep.flip,
      mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] using hBh M
  obtain ⟨hφ, hψ⟩ := phase_sines_zero P a b ha hb _ _ _ _
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) GA GB g' h' hg hh hPhaseA hPhaseB hAnn
  obtain ⟨u, kA, kB, hu, hkA, hkB, hF₁⟩ := phase_to_matter_flips φ A.matterSign A.hMatterSign hφ
  obtain ⟨v, kE, kF, hv, hkE, hkF, hF₂⟩ := phase_to_matter_flips ψ B.matterSign B.hMatterSign hψ
  let Q := {P with A := kA, B := kB, E := kE, F := kF, hA := hkA, hB := hkB, hE := hkE, hF := hkF}
  have gSigned : g' = (z * u) • axialArmMatrix A.α A.β pauliX (matterFlips kA kB) (matterFlips c d) := by
    change unitaryConjugate (SA ⊗ₖ R) g = _
    rw [eA, hF₁, axialArmMatrix, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    rfl
  have hSigned : h' = (w * v) • unitaryConjugate (tiltPair τ)
      (axialArmMatrix B.α (-B.β) pauliZ (matterFlips kE kF) (matterFlips f j)) := by
    change unitaryConjugate (SB ⊗ₖ R) h = _
    rw [hAlignB, unitaryConjugate_mul, eB, hF₂, Matrix.smul_kronecker, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, conjugate_smul]
    rfl
  obtain ⟨hGA, hGA'⟩ := liftA_circuit_actions (g := g') (unit_phase_mul hz hu)
    (signedCircuitA A.α A.β kA kB c d hkA hkB hc hd) (by
    rw [gSigned, liftA_phase, liftA_axial_matrix])
  obtain ⟨hGB, hGB'⟩ := liftB_circuit_actions (g := h') (unit_phase_mul hw hv)
    (signedCircuitB B.α B.β kE kF f j τ hkE hkF hf hj) (by
    rw [hSigned, liftB_phase, liftB_axial_matrix])
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro M
    exact hGA M
  · intro M
    simpa only [Case1bAxialCoordinates.stepsB, axialStepsH, Q, P, signedCircuitB,
      List.map_cons, List.map_nil, RealizedPauliStep.spin, RealizedPauliStep.flip,
      mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] using hGB M
  · intro M
    exact hGA' M
  · intro M
    simpa only [Case1bAxialCoordinates.stepsAdjB, axialStepsAdjH, Q, P, signedCircuitB,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      RealizedPauliStep.spin, RealizedPauliStep.flip, mul_neg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_neg] using hGB' M

private def framedAlphabet (S R : CMatrix Qubit Qubit) (G : Set QubitPairMatrix) :
    Set QubitPairMatrix :=
  {g' | ∃ g ∈ G, g' = unitaryConjugate (S ⊗ₖ R) g}

private theorem unitaryConjugate_adjoint {n : Type*} [Fintype n] (U V : CMatrix n n) :
    (unitaryConjugate U V)ᴴ = unitaryConjugate U Vᴴ := by
  simp only [unitaryConjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem framedAlphabet_adjoint (S R : CMatrix Qubit Qubit) (G : Set QubitPairMatrix)
    (hAdj : ∀ g ∈ G, gᴴ ∈ G) :
    ∀ g ∈ framedAlphabet S R G, gᴴ ∈ framedAlphabet S R G := by
  rintro g ⟨v, hv, rfl⟩
  exact ⟨vᴴ, hAdj v hv, unitaryConjugate_adjoint _ _⟩

private theorem framed_annihilation (SA SB R : CMatrix Qubit Qubit)
    (hSA : SAᴴ * SA = 1 ∧ SA * SAᴴ = 1) (hSB : SBᴴ * SB = 1 ∧ SB * SBᴴ = 1)
    (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1)
    (hSAZ : (blochRot SA).mulVec axisZ = axisZ)
    (hSBZ : (blochRot SB).mulVec axisZ = axisZ)
    (hRY : (blochRot R).mulVec axisY = axisY)
    (a b k : ℝ) (GA GB : Set QubitPairMatrix)
    (hAnn : ∀ W, GenByLocal GA GB W → partialTraceRight (W * (omegaDiag a b k ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∀ W, GenByLocal (framedAlphabet SA R GA) (framedAlphabet SB R GB) W →
      partialTraceRight (W * (omegaDiag a b k ⊗ₖ pauliY) * Wᴴ) = 0 := by
  let U := (SA ⊗ₖ SB) ⊗ₖ R
  have hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor <;> simp only [U, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
      hSA.1, hSA.2, hSB.1, hSB.2, hR.1, hR.2, Matrix.one_kronecker_one]
  have hGen : ∀ W', GenByLocal (framedAlphabet SA R GA) (framedAlphabet SB R GB) W' →
      ∃ W, GenByLocal GA GB W ∧ W' = unitaryConjugate U W := by
    intro W' hW'
    induction hW' with
    | one => exact ⟨1, GenByLocal.one, by rw [unitaryConjugate, Matrix.mul_one, hU.2]⟩
    | @mul_siteA g X hg _ ih =>
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      obtain ⟨X₀, hX₀, rfl⟩ := ih
      refine ⟨localLiftA g₀ * X₀, GenByLocal.mul_siteA hg₀ hX₀, ?_⟩
      rw [conjugate_factor _ _ _ hU.1]
      have h := conj_localLiftA SA SB R hSB.2 g₀
      exact congrArg (· * unitaryConjugate U X₀) h.symm
    | @mul_siteB g X hg _ ih =>
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      obtain ⟨X₀, hX₀, rfl⟩ := ih
      refine ⟨localLiftB g₀ * X₀, GenByLocal.mul_siteB hg₀ hX₀, ?_⟩
      rw [conjugate_factor _ _ _ hU.1]
      have h := conj_localLiftB SA SB R hSA.2 g₀
      exact congrArg (· * unitaryConjugate U X₀) h.symm
  have hAZ : SA * pauliZ * SAᴴ = pauliZ := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot SA hSA, hSAZ]
  have hBZ : SB * pauliZ * SBᴴ = pauliZ := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot SB hSB, hSBZ]
  have hY : R * pauliY * Rᴴ = pauliY := by
    rw [← pauli_axis_y, conj_pauliVec_eq_blochRot R hR, hRY]
  let Ω := omegaDiag a b k ⊗ₖ pauliY
  have hΩ : unitaryConjugate U Ω = Ω := by
    simp only [unitaryConjugate, U, Ω, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hY]
    rw [← kronecker_conjTranspose, omegaDiag_conj_diag SA SB hSA hSB hAZ hBZ]
  intro W' hW'
  obtain ⟨W, hW, rfl⟩ := hGen W' hW'
  change partialTraceRight (unitaryConjugate U W * Ω * (unitaryConjugate U W)ᴴ) = 0
  rw [unitaryConjugate_adjoint, ← hΩ, ← conjugate_factor _ _ _ hU.1,
    ← conjugate_factor _ _ _ hU.1]
  change partialTraceRight (U * (W * Ω * Wᴴ) * Uᴴ) = 0
  rw [partialTraceRight_conj_localWhole SA SB R hR.1, hAnn W hW, Matrix.mul_zero, Matrix.zero_mul]

private theorem dot_sq_of_axis_sign {u v w : Fin 3 → ℝ} (h : u = v ∨ u = -v) :
    dot3 u w ^ 2 = dot3 v w ^ 2 := by
  rcases h with rfl | rfl
  · rfl
  · rw [show -v = (-1 : ℝ) • v by simp, dot3_smul_left, neg_one_mul, neg_sq]

private theorem factored_oblique_pair_realization {g h : QubitPairMatrix}
    (A : AxialArmData g) (B : AxialArmData h)
    (hOblique : 0 < dot3 A.n B.n ^ 2 ∧ dot3 A.n B.n ^ 2 < 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set QubitPairMatrix)
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (SA SB R : CMatrix Qubit Qubit),
      (SAᴴ * SA = 1 ∧ SA * SAᴴ = 1) ∧ (SBᴴ * SB = 1 ∧ SB * SBᴴ = 1) ∧ (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧
      SA * pauliZ * SAᴴ = pauliZ ∧ SB * pauliZ * SBᴴ = pauliZ ∧ R * pauliY * Rᴴ = pauliY ∧
      ∃ P : Case1bAxialCoordinates,
        P.Realizes ((SA ⊗ₖ R) * g * (SA ⊗ₖ R)ᴴ) ((SB ⊗ₖ R) * h * (SB ⊗ₖ R)ᴴ) := by
  obtain ⟨SA, hSA, hSAZ, hSAr⟩ := rz_align_to_y A.r A.hr A.hrZ
  obtain ⟨SB, hSB, hSBZ, hSBr⟩ := rz_align_to_y B.r B.hr B.hrZ
  obtain ⟨R, τ, hR, hRY, hRn, hRBY, hRBn, hτ⟩ :=
    focus_mediator_frame A.n B.n A.hn B.hn A.hnY B.hnY hOblique
  let AA := framedAlphabet SA R GA
  let BB := framedAlphabet SB R GB
  have hg' : unitaryConjugate (SA ⊗ₖ R) g ∈ AA := ⟨g, hg, rfl⟩
  have hh' : unitaryConjugate (SB ⊗ₖ R) h ∈ BB := ⟨h, hh, rfl⟩
  have hAnn' := framed_annihilation SA SB R hSA hSB hR hSAZ hSBZ hRY a b (a * b) GA GB hAnn
  refine ⟨SA, SB, R, hSA, hSB, hR, ?_, ?_, ?_, ?_⟩
  · rw [← pauli_axis_z, conj_pauliVec_eq_blochRot SA hSA, hSAZ]
  · rw [← pauli_axis_z, conj_pauliVec_eq_blochRot SB hSB, hSBZ]
  · rw [← pauli_axis_y, conj_pauliVec_eq_blochRot R hR, hRY]
  · exact normalized_oblique_realization A B SA SB R τ hSA hSB hR hSAZ hSAr hSBZ hSBr
      hRY hRn hRBY hRBn hτ a b ha hb AA BB hg' hh' hAnn'

private theorem mixed_cartan_dual_tests (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set QubitPairMatrix) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (F : TwoAngleKak) (hg : TwoAngleKak.gate F ∈ GA)
    (hm : (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0)
    (hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    CartanDualData F ∧ CartanDualData (TwoAngleKak.adj F) := by
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  exact ⟨cartan_dual_of_product_trace F a ha.ne' hm
      (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg))),
    cartan_dual_of_product_trace (TwoAngleKak.adj F) a ha.ne' hn
      (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hg')))⟩


private theorem cartan_correlation_of_mixed_axes (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set QubitPairMatrix) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (F H : TwoAngleKak) (hg : TwoAngleKak.gate F ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hm : (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0)
    (hn : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0)
    (hDual' : CartanDualData (TwoAngleKak.adj F))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    CartanCorrelationAlongY F := by
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hH := case1b_probe_at_siteA b a ha _ (hSwap _ (genByLocal_siteA hh))
  have hGet (J : TwoAngleKak) (hj : TwoAngleKak.gate J ∈ GA)
      (h₁ : (blochRot (TwoAngleKak.VM J)).mulVec axisY 2 = 0)
      (h₂ : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj J))).mulVec axisY 2 = 0) :
      ∃ s : ℝ, cartanSineAxis J (inputMatterAxis J) = s • outputShadowInCore J := by
    have hC := (TwoAngleKak.case1b_mixed_corr_direction J H a b ha hb
      (case1b_probe_at_siteA a b hb _ (hAnn _ (genByLocal_siteA hj))) hH h₁ h₂
      (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hj)))).1
    let w := (blochRot (TwoAngleKak.UM J)).mulVec (cartanSineAxis J (inputMatterAxis J))
    change w = w 1 • axisY at hC
    exact ⟨w 1, undo_bloch_rotation _ (TwoAngleKak.uM J) _ _ _ hC⟩
  have hDouble : (blochRot (TwoAngleKak.VM (TwoAngleKak.adj (TwoAngleKak.adj F)))).mulVec axisY 2 = 0 := by
    simpa only [TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hm
  obtain ⟨s, hs⟩ := hGet (TwoAngleKak.adj F) hg' hn hDouble
  have hAdjAxis : inputMatterAxis (TwoAngleKak.adj F) = -outputMatterAxisInCore F :=
    adj_matter_axis F hDual'.1
  have hSines : cartanSineAxis (TwoAngleKak.adj F) (inputMatterAxis (TwoAngleKak.adj F)) =
      -cartanSineAxis F (outputMatterAxisInCore F) := by
    rw [hAdjAxis]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [cartanSineAxis, TwoAngleKak.adj, fin3_vec_2]
  have hShadow : outputShadowInCore (TwoAngleKak.adj F) = inputShadowInCore F := by
    simp only [outputShadowInCore, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose,
      inputShadowInCore]
  rw [hSines, hShadow] at hs
  exact ⟨hGet F hg hm hn, ⟨-s, by simpa only [neg_smul, neg_neg] using congrArg Neg.neg hs⟩⟩

private theorem oblique_input_planes (F : TwoAngleKak)
    (hAlign : inputAxis F = outputAxis F ∨ inputAxis F = -outputAxis F)
    (hY : dot3 axisY (outputAxis F) = 0) :
    (blochRot (TwoAngleKak.VM F)).mulVec axisY 2 = 0 ∧
      (blochRot (TwoAngleKak.VM (TwoAngleKak.adj F))).mulVec axisY 2 = 0 := by
  constructor
  · rw [← dot_axisZ_eq F axisY]
    change dot3 axisY (inputAxis F) = 0
    exact dot_zero_sign hY (Or.inl rfl) hAlign
  · rw [← dot_axisZ_eq (TwoAngleKak.adj F) axisY]
    change dot3 axisY (inputAxis (TwoAngleKak.adj F)) = 0
    simpa only [adj_inputAxis] using hY

set_option maxHeartbeats 600000 in
/-- The shared mediator frame and the two matter frames preserve the
diagonal input and the shadow direction. In these frames an oblique Cartan
pair realizes all four axial actions, including those of the adjoints. -/
theorem caseC_case1b_oblique_axial_realization
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set QubitPairMatrix) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : QubitPairMatrix) (hg : g ∈ GA) (hh : h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    HasObliqueCartanPair g h →
    ∃ (SA SB R : CMatrix Qubit Qubit),
      (SAᴴ * SA = 1 ∧ SA * SAᴴ = 1) ∧ (SBᴴ * SB = 1 ∧ SB * SBᴴ = 1) ∧ (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧
      SA * pauliZ * SAᴴ = pauliZ ∧ SB * pauliZ * SBᴴ = pauliZ ∧ R * pauliY * Rᴴ = pauliY ∧
      ∃ P : Case1bAxialCoordinates,
        P.Realizes ((SA ⊗ₖ R) * g * (SA ⊗ₖ R)ᴴ) ((SB ⊗ₖ R) * h * (SB ⊗ₖ R)ᴴ) := by
  rintro ⟨θg, xg, yg, θh, xh, yh, Ag, Mg, Bg, Ng, Ah, Mh, Bh, Nh,
    hyG, hyxG, hxG, hGy, hyH, hyxH, hxH, hHy, hU, hgEq, hhEq,
    hAlignG, hAlignH, hYG, hYH, hDot, hDot'⟩
  let G := TwoAngleKak.mk θg xg yg Ag Mg Bg Ng (hU _ (by simp)) (hU _ (by simp))
    (hU _ (by simp)) (hU _ (by simp)) hyG hyxG hxG
  let H := TwoAngleKak.mk θh xh yh Ah Mh Bh Nh (hU _ (by simp)) (hU _ (by simp))
    (hU _ (by simp)) (hU _ (by simp)) hyH hyxH hxH
  change g = TwoAngleKak.gate G at hgEq
  change h = TwoAngleKak.gate H at hhEq
  subst g h
  change inputAxis G = outputAxis G ∨ inputAxis G = -outputAxis G at hAlignG
  change inputAxis H = outputAxis H ∨ inputAxis H = -outputAxis H at hAlignH
  obtain ⟨hmG, hnG⟩ := oblique_input_planes G hAlignG hYG
  obtain ⟨hmH, hnH⟩ := oblique_input_planes H hAlignH hYH
  have hs := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hs
  have hG := mixed_cartan_axis_test b a hb ha GB GA H G hh hg hmH hnH hs
  have hH := mixed_cartan_axis_test a b ha hb GA GB G H hg hh hmG hnG hAnn
  have hPerp : dot3 (outputAxis H) (outputAxis G) ≠ 0 := by
    intro he
    change 0 < dot3 (outputAxis H) (outputAxis G) ^ 2 at hDot
    simp [he] at hDot
  have hCrossG : dot3 (outputAxis G) (outputAxis H) ≠ 0 := by rwa [dot3_swap]
  have hNonH := input_axis_sign_nonperp hAlignH hPerp
  have hNonG := input_axis_sign_nonperp hAlignG hCrossG
  obtain ⟨hDG, hDG'⟩ := mixed_cartan_dual_tests a b ha hb GA GB hAa G hg hmG hnG hAnn
  obtain ⟨hDH, hDH'⟩ := mixed_cartan_dual_tests b a hb ha GB GA hBa H hh hmH hnH hs
  have hCorrG := cartan_correlation_of_mixed_axes a b ha hb GA GB hAa G H hg hh hmG hnG hDG' hAnn
  have hCorrH := cartan_correlation_of_mixed_axes b a hb ha GB GA hBa H G hh hg hmH hnH hDH' hs
  obtain ⟨A, hAn⟩ := factored_oblique_arm G hGy hDG hDG' hCorrG hAlignG
    ((dot_axisZ_eq G axisY).trans hmG) a (outputAxis H) hNonG hG
  obtain ⟨B, hBn⟩ := factored_oblique_arm H hHy hDH hDH' hCorrH hAlignH
    ((dot_axisZ_eq H axisY).trans hmH) b (outputAxis G) hNonH hH
  have hSq : dot3 A.n B.n ^ 2 = dot3 (outputAxis H) (outputAxis G) ^ 2 := by
    rw [hAn, hBn, dot_sq_of_axis_sign (w := inputAxis H) hAlignG, dot3_swap (outputAxis G),
      dot_sq_of_axis_sign (w := outputAxis G) hAlignH]
  exact factored_oblique_pair_realization A B (by rw [hSq]; exact ⟨hDot, hDot'⟩) a b ha hb GA GB
    hg hh hAnn
/-- The shared-frame realization permits the short-word and depth-four
annihilation tests to exclude the oblique branch of Case 1b. -/
theorem caseC_case1b_mixed_oblique_impossible
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (GA GB : Set QubitPairMatrix) (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : QubitPairMatrix) (hg : g ∈ GA) (hh : h ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ¬ HasObliqueCartanPair g h := by
  intro hOblique
  obtain ⟨SA, SB, R, hSA, hSB, hR, hAZ, hBZ, hY, P, hP⟩ :=
    caseC_case1b_oblique_axial_realization a b ha.1 hb.1 GA GB hAa hBa g h hg hh hAnn hOblique
  have hSAZ : (blochRot SA).mulVec axisZ = axisZ := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot SA hSA, pauli_axis_z]
  have hSBZ : (blochRot SB).mulVec axisZ = axisZ := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot SB hSB, pauli_axis_z]
  have hRY : (blochRot R).mulVec axisY = axisY := by
    apply pauliVec_injective
    rwa [← conj_pauliVec_eq_blochRot R hR, pauli_axis_y]
  exact caseC_case1b_no_axial_pair a b ha hb P _ _
    (framedAlphabet_adjoint SA R GA hAa) (framedAlphabet_adjoint SB R GB hBa)
    _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    (framed_annihilation SA SB R hSA hSB hR hSAZ hSBZ hRY a b (a * b) GA GB hAnn) hP

/-- Two opposite Case C gates with mixed product biases are both iSWAPs. -/
theorem caseC_case1b_mixed_pair_iswap
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g ∧ IsIswapU h := by
  rcases caseC_case1b_mixed_pair_axis_dichotomy a b ha hb GA GB hAu hBu hAa hBa
      g h hg hh hgC hhC hAnn with hIswap | hOblique
  · exact hIswap
  · exact (caseC_case1b_mixed_oblique_impossible a b ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩
      GA GB hAa hBa g h hg hh hAnn hOblique).elim

/-- PPT for Case 1b with both product factors mixed. -/
theorem caseC_case1b_mixed_ppt
    (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b)))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b (a * b) ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case1b_mixed_ppt_of_iswap_seed a b ha hb hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  rintro ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩
  exact Or.inl ⟨g, hg, (caseC_case1b_mixed_pair_iswap a b ha hb GA GB hAu hBu hAa hBa
    g h hg hh hgC hhC hAnn).1⟩

/-- PPT for Case 2b with two positive biases and nonnegative correlation. -/
theorem caseC_case2b_nonnegative_ppt
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 ≤ c) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  refine caseC_case2b_two_bias_ppt_of_iswap_seed a b c ha hb hc hPSD hSep GA GB
    hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
  rintro ⟨g, hg, hgC⟩ ⟨h, hh, hhC⟩
  obtain ⟨ha', hb'⟩ := omegaDiag_bias_strict a b c hc hPSD
  obtain ⟨hg', hh', hAa', hBa', _, _, hAnn'⟩ :=
    caseC_case2b_nonnegative_pair_to_case1b a b c ha hb hc₀ hc
      GA GB hAu hAm hAa hBu hBm hBa g h hg hh hgC hhC hAnn
  have hPair := caseC_case1b_mixed_pair_iswap a b ⟨ha, ha'⟩ ⟨hb, hb'⟩ _ _
    (fun k hk => hAu k hk.1) (fun k hk => hBu k hk.1) hAa' hBa' g h hg' hh' hgC hhC hAnn'
  exact Or.inl ⟨g, hg, hPair.1⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
