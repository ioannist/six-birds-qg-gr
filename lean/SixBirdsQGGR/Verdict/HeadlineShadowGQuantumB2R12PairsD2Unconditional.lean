import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Master

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Unconditional

open HeadlineShadowGQuantumB2R12PairsD2 HeadlineShadowGQuantumB2R12PairsD2Close
open HeadlineShadowGQuantumB2R12PairsD2Finish HeadlineShadowGQuantumB2R12PairsD2Complete
open HeadlineShadowGQuantumB2R12PairsD2Final HeadlineShadowGQuantumB2R12PairsD2CloseAll
open HeadlineShadowGQuantumB2R12PairsD2Master
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Gate := CMatrix (Qubit × Qubit) (Qubit × Qubit)

open private TwoAngleKak TwoAngleKak.mk TwoAngleKak.cy TwoAngleKak.VA
  TwoAngleKak.gate TwoAngleKak.adj TwoAngleKak.adj_gate TwoAngleKak.diagonal_bias_data
  TwoAngleKak.output_axis_orth_shadow TwoAngleKak.weightedTraceAxis
  axisY axisZ dot_axisZ_eq swap_genByLocal_annihilation swapPathMatrix_omegaDiag
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

open private inputAxis outputAxis outputAxis_norm adj_inputAxis adj_outputAxis
  weightedTraceAxis_shadow_orth dot3_swap
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private cartan_axes from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private case2b_head_axis_test from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Final
open private exceptional_angle_bias_bound from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2CloseAll

private theorem exceptional_overlap_second_angle
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (GA GB : Set Gate) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (hRatio : dot3 (inputAxis H) (outputAxis G) ^ 2 = a * b / (a * b - c)) :
    a * Real.sin (2 * TwoAngleKak.cy H) ^ 2 ≤ (-c) * b * Real.cos (2 * TwoAngleKak.cy H) ^ 2 := by
  have hab : c ≠ a * b := (hc.trans (mul_pos ha hb)).ne
  have hba : c ≠ b * a := (hc.trans (mul_pos hb ha)).ne
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hH := hSwap _ (genByLocal_siteA hh)
  obtain ⟨hz, hm, _⟩ := TwoAngleKak.diagonal_bias_data H b a c hba hH
  exact exceptional_angle_bias_bound a b c ha hb hc H (outputAxis G) (outputAxis_norm G)
    (TwoAngleKak.output_axis_orth_shadow G a b c hab (hAnn _ (genByLocal_siteA hg')))
    ((dot_axisZ_eq H axisY).trans hm)
    (weightedTraceAxis_shadow_orth H b a c hba b hH)
    (case2b_head_axis_test a b c hab GA GB G H hg hh hAnn) hz hRatio

set_option maxHeartbeats 1000000 in
/-- A single Cartan second angle above its bias-weighted threshold excludes
every exceptional cross overlap of the two frames and their adjoints. -/
theorem caseC_case2b_two_bias_ppt_of_one_sided_second_angle
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef) (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSeeds : c < 0 → (∃ g ∈ GA, ¬ IsCaseAB g) → (∃ h ∈ GB, ¬ IsCaseAB h) →
      ∃ (g h : Gate) (y z : ℝ), g ∈ GA ∧ h ∈ GB ∧ ¬ IsCaseAB g ∧ ¬ IsCaseAB h ∧
        HasTwoAngleCartanFrameWithSecondAngle g y ∧ HasTwoAngleCartanFrameWithSecondAngle h z ∧
        ((-c) * b * Real.cos (2 * z) ^ 2 < a * Real.sin (2 * z) ^ 2 ∨
         (-c) * a * Real.cos (2 * y) ^ 2 < b * Real.sin (2 * y) ^ 2))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hcn : c < 0
  · refine caseC_case2b_two_bias_ppt_of_nonexceptional_axes a b c ha hb hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa ?_ hAnn W hW ρ hρ
    intro hasA hasB
    obtain ⟨g, h, y, z, hg, hh, hgC, hhC, hG, hH, hBound⟩ := hSeeds hcn hasA hasB
    obtain ⟨θ, x, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hyx, hx, hgEq⟩ := hG
    obtain ⟨φ, w, UB, UN, VB, VN, hUB, hUN, hVB, hVN, hz, hzw, hw, hhEq⟩ := hH
    let G := TwoAngleKak.mk θ x y UA UM VA VM hUA hUM hVA hVM hy hyx hx
    let H := TwoAngleKak.mk φ w z UB UN VB VN hUB hUN hVB hVN hz hzw hw
    change g = TwoAngleKak.gate G at hgEq
    change h = TwoAngleKak.gate H at hhEq
    subst g h
    have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
      rw [TwoAngleKak.adj_gate]
      exact hAa _ hg
    have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
      rw [TwoAngleKak.adj_gate]
      exact hBa _ hh
    have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
    rw [swapPathMatrix_omegaDiag] at hSwap
    have avoid (E F : TwoAngleKak) (he : TwoAngleKak.gate E ∈ GA)
        (hf : TwoAngleKak.gate F ∈ GB) (hy' : TwoAngleKak.cy E = y)
        (hz' : TwoAngleKak.cy F = z) :
        dot3 (inputAxis F) (outputAxis E) ^ 2 ≠ a * b / (a * b - c) := by
      intro hRatio
      rcases hBound with hForward | hReverse
      · apply (not_lt_of_ge _ hForward)
        simpa only [hz'] using exceptional_overlap_second_angle a b c ha hb hcn GA GB hAa E F he hf hAnn hRatio
      · have he' : TwoAngleKak.gate (TwoAngleKak.adj E) ∈ GA := by
          rw [TwoAngleKak.adj_gate]
          exact hAa _ he
        have hf' : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GB := by
          rw [TwoAngleKak.adj_gate]
          exact hBa _ hf
        have hr : dot3 (inputAxis (TwoAngleKak.adj E)) (outputAxis (TwoAngleKak.adj F)) ^ 2 =
            b * a / (b * a - c) := by
          rwa [adj_inputAxis, adj_outputAxis, dot3_swap (outputAxis E), mul_comm b a]
        have ht := exceptional_overlap_second_angle b a c hb ha hcn GB GA hBa
          (TwoAngleKak.adj F) (TwoAngleKak.adj E) hf' he' hSwap hr
        change b * Real.sin (2 * TwoAngleKak.cy E) ^ 2 ≤
          (-c) * a * Real.cos (2 * TwoAngleKak.cy E) ^ 2 at ht
        exact (not_lt_of_ge (hy' ▸ ht)) hReverse
    refine ⟨_, _, (fun i => if i then outputAxis G else inputAxis G),
      (fun i => if i then outputAxis H else inputAxis H), hg, hh, hgC, hhC,
      cartan_axes G, cartan_axes H, ?_⟩
    intro i j
    cases i <;> cases j
    · simpa only [Bool.false_eq_true, if_false, adj_outputAxis] using
        avoid (TwoAngleKak.adj G) H hg' hh rfl rfl
    · simpa only [Bool.false_eq_true, if_false, if_true] using avoid G H hg hh rfl rfl
    · simpa only [Bool.false_eq_true, if_false, if_true, adj_inputAxis, adj_outputAxis] using
        avoid (TwoAngleKak.adj G) (TwoAngleKak.adj H) hg' hh' rfl rfl
    · simpa only [if_true, adj_inputAxis] using avoid G (TwoAngleKak.adj H) hg hh' rfl rfl
  · exact caseC_case2b_nonnegative_ppt a b c ha hb (le_of_not_gt hcn) hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa hAnn W hW ρ hρ


open private PauliStep PauliStep.rotate PauliStep.sign PauliStep.onCoefficients
  PauliString PauliTerms pauliString pauliWordTerms pauliWord
  evalPauliTerms eval_pauliWordTerms pauliCoefficient pauliWordTerms_coefficient
  pauliWordCoefficients_eq_backward backwardPauliCoefficient pauliAnti pauliLabelMul
  stringAnti stringLabelMul pauliPhase stringPhase pauliCoefficient_eq_zero_of_partialTrace
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

open private PauliChoice PauliChoice.unchanged PauliChoice.cosine PauliChoice.sine
  PauliPath PauliStep.weight pauliPathValue pauliPathValue_map
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

/-- A quarter turn has zero cosine. Recording this in the Pauli path
recurrence removes those paths before evaluating their weights. -/
private inductive CartanStep where
  | turn (p : PauliString) (c s : ℂ)
  | flip (p : PauliString) (c : ℂ)
  | quarter (p : PauliString) (s : ℂ)

private def CartanStep.leanStep : CartanStep → PauliStep
  | .turn p c s => PauliStep.rotate p c s
  | .flip p c => PauliStep.sign p c
  | .quarter p s => PauliStep.rotate p 0 s

private def CartanStep.shape : CartanStep → PauliString × Bool × Bool
  | .turn p _ _ => (p, true, true)
  | .flip p _ => (p, true, false)
  | .quarter p _ => (p, false, true)

private def cartanPaths (support : List PauliString) :
    List (PauliString × Bool × Bool) → PauliString → List PauliPath
  | [], q => if q ∈ support then [(q, [])] else []
  | (p, cos, sin) :: w, q =>
    if stringAnti p q then
      (if cos then (cartanPaths support w q).map
        (fun (r, l) => (r, PauliChoice.cosine :: l)) else []) ++
      (if sin then
        let v := stringLabelMul p q
        (cartanPaths support w v).map (fun (r, l) => (r, PauliChoice.sine v :: l)) else [])
    else (cartanPaths support w q).map (fun (r, l) => (r, PauliChoice.unchanged :: l))

private theorem cartanPaths_compute (f : PauliString → ℂ)
    (support : List PauliString) (hf : ∀ q, q ∉ support → f q = 0)
    (word : List CartanStep) (q : PauliString) :
    backwardPauliCoefficient f (word.map CartanStep.leanStep) q =
      ((cartanPaths support (word.map CartanStep.shape) q).map
        (pauliPathValue f (word.map CartanStep.leanStep))).sum := by
  induction word generalizing q with
  | nil =>
    by_cases h : q ∈ support
    · simp [backwardPauliCoefficient, cartanPaths, pauliPathValue, h]
    · simp [backwardPauliCoefficient, cartanPaths, h, hf q h]
  | cons s word ih =>
    cases s <;> simp only [List.map_cons, CartanStep.shape, CartanStep.leanStep,
      backwardPauliCoefficient, PauliStep.onCoefficients, cartanPaths]
    all_goals
      split <;> simp_all [pauliPathValue_map, PauliStep.weight, List.sum_append, -List.map_map]

private def axialProbe (a c p q : ℂ) : PauliTerms :=
  [((0, 0, 2), 1), ((1, 0, 2), a), ((1, 1, 2), c * p), ((1, 2, 2), c * q)]

private def axialBiasedStepsData (C S j k l : ℂ) : List CartanStep :=
  [CartanStep.quarter (0, 0, 3) 1, CartanStep.flip (0, 0, 3) j,
    CartanStep.turn (2, 0, 2) C S, CartanStep.quarter (1, 0, 1) 1,
    CartanStep.flip (0, 0, 1) l, CartanStep.flip (0, 0, 3) k, CartanStep.quarter (0, 0, 3) (-1)]

private def oppositeStepsData (E U F V x y z w ei eo : ℂ) : List CartanStep :=
  [CartanStep.quarter (0, 0, 3) 1, CartanStep.quarter (0, 0, 1) 1, CartanStep.turn (0, 0, 3) x y, CartanStep.flip (0, 0, 1) ei,
    CartanStep.turn (0, 2, 2) F V, CartanStep.turn (0, 1, 1) E U,
    CartanStep.flip (0, 0, 1) eo, CartanStep.turn (0, 0, 3) z (-w), CartanStep.quarter (0, 0, 1) (-1), CartanStep.quarter (0, 0, 3) (-1)]

private def axialBiasedAdjStepsData (C S j k l : ℂ) : List CartanStep :=
  [CartanStep.quarter (0, 0, 3) 1, CartanStep.flip (0, 0, 3) k, CartanStep.flip (0, 0, 1) l,
    CartanStep.quarter (1, 0, 1) (-1), CartanStep.turn (2, 0, 2) C (-S),
    CartanStep.flip (0, 0, 3) j, CartanStep.quarter (0, 0, 3) (-1)]

private def oppositeAdjStepsData (E U F V x y z w ei eo : ℂ) : List CartanStep :=
  [CartanStep.quarter (0, 0, 3) 1, CartanStep.quarter (0, 0, 1) 1, CartanStep.turn (0, 0, 3) z w,
    CartanStep.flip (0, 0, 1) eo, CartanStep.turn (0, 1, 1) E (-U),
    CartanStep.turn (0, 2, 2) F (-V), CartanStep.flip (0, 0, 1) ei,
    CartanStep.turn (0, 0, 3) x (-y), CartanStep.quarter (0, 0, 1) (-1),
    CartanStep.quarter (0, 0, 3) (-1)]

private def axialBiasedSteps (C S j k l : ℂ) : List PauliStep :=
  (axialBiasedStepsData C S j k l).map CartanStep.leanStep

private def oppositeSteps (E U F V x y z w ei eo : ℂ) : List PauliStep :=
  (oppositeStepsData E U F V x y z w ei eo).map CartanStep.leanStep

private def axialBiasedAdjSteps (C S j k l : ℂ) : List PauliStep :=
  (axialBiasedAdjStepsData C S j k l).map CartanStep.leanStep

private def oppositeAdjSteps (E U F V x y z w ei eo : ℂ) : List PauliStep :=
  (oppositeAdjStepsData E U F V x y z w ei eo).map CartanStep.leanStep

private theorem axial_second_angle_scalar (e f z w : ℂ)
    (hzw : z ^ 2 + w ^ 2 = 1)
    (h1 : -e * z + f * w = 0) (h2 : e * w + f * z = 0) :
    e = 0 ∧ f = 0 := by
  constructor
  · linear_combination -z * h1 + w * h2 - e * hzw
  · linear_combination w * h1 + z * h2 - f * hzw

private def axialProbeSupport : List PauliString :=
  [(0, 0, 2), (1, 0, 2), (1, 1, 2), (1, 2, 2)]

private theorem axialProbe_off_support (a c p q : ℂ) (r : PauliString)
    (hr : r ∉ axialProbeSupport) : pauliCoefficient r (axialProbe a c p q) = 0 := by
  simp only [axialProbeSupport, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [axialProbe, pauliCoefficient, Ne.symm hr.1, Ne.symm hr.2.1,
    Ne.symm hr.2.2.1, Ne.symm hr.2.2.2]

private theorem axial_readout_paths (a c p q : ℂ) (words : List CartanStep) (r : PauliString) :
    pauliCoefficient r (pauliWordTerms (words.map CartanStep.leanStep) (axialProbe a c p q)) =
      ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) r).map
        (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
          (words.reverse.map CartanStep.leanStep))).sum := by
  rw [pauliWordTerms_coefficient, pauliWordCoefficients_eq_backward, ← List.map_reverse]
  exact cartanPaths_compute _ _ (axialProbe_off_support a c p q) _ _

set_option maxHeartbeats 2500000 in
private theorem axial_bias_two_letter (a c p q C S E U F V x y z w ei eo j k l : ℂ) :
    pauliCoefficient (3, 0, 0)
      (pauliWordTerms (oppositeSteps E U F V x y z w ei eo ++ axialBiasedSteps C S j k l)
        (axialProbe a c p q)) =
      S * (-E * ei * eo * y * z + F * w * x) := by
  simp only [axialBiasedSteps, oppositeSteps, ← List.map_append]
  rw [axial_readout_paths]
  let words := oppositeStepsData E U F V x y z w ei eo ++ axialBiasedStepsData C S j k l
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let cross := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 0, 2), [u, u, u, (cross (2, 0, 1)), (cross (0, 0, 3)), u, u, u, (cross (0, 0, 2)), v, v, v, u, v, (cross (0, 0,
        1)), u, (cross (0, 0, 2))]),
     ((0, 0, 2), [u, u, u, (cross (2, 0, 1)), (cross (0, 0, 3)), u, u, u, (cross (0, 0, 2)), (cross (0, 0, 1)), u, u, v, u,
        v, u, (cross (0, 0, 2))])]
  have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 0, 0) = paths := by
    simp only [words, paths, u, v, cross, axialBiasedStepsData, oppositeStepsData,
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, CartanStep.shape]
    decide
  change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 0, 0)).map
    (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
      (words.reverse.map CartanStep.leanStep))).sum = _
  rw [hPaths]
  norm_num [paths, words, u, v, cross, axialBiasedStepsData, oppositeStepsData,
    CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
    stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
  ring

set_option maxHeartbeats 2500000 in
private theorem axial_bias_three_letter (a c p q C S E U F V x y z w ei eo j k l : ℂ) :
    let H := oppositeSteps E U F V x y z w ei eo
    let G := axialBiasedSteps C S j k l
    pauliCoefficient (2, 3, 0) (pauliWordTerms (H ++ G ++ oppositeAdjSteps E U F V x y z w ei eo) (axialProbe a c p q)) =
      -S * U * V * a * eo * j * k * (E * ei * eo * w * y + F * x * z) := by
  dsimp only
  simp only [axialBiasedSteps, oppositeSteps, oppositeAdjSteps, ← List.map_append]
  rw [axial_readout_paths]
  let words := oppositeStepsData E U F V x y z w ei eo ++ axialBiasedStepsData C S j k l ++
      oppositeAdjStepsData E U F V x y z w ei eo
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let cross := PauliChoice.sine
  let paths : List PauliPath :=
    [((1, 0, 2), [u, u, u, u, v, (cross (2, 2, 1)), u, v, u, (cross (2, 2, 2)), (cross (2, 2, 1)), v, u, (cross (3, 2, 0)),
        (cross (1, 2, 2)), v, (cross (1, 2, 1)), (cross (1, 2, 2)), (cross (1, 2, 3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1,
        0, 2))]),
     ((1, 0, 2), [u, u, u, u, (cross (2, 1, 2)), v, v, (cross (2, 1, 1)), u, (cross (2, 1, 2)), (cross (2, 1, 1)), v, u, (cross (3, 1, 0)), (cross (1, 1, 2)), v, (cross (1, 1, 1)), (cross (1, 1, 2)), (cross (1, 1, 3)), u, v, (cross (1, 0, 2)), u, v,
        (cross (1, 0, 1)), u, (cross (1, 0, 2))])]
  have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (2, 3, 0) = paths := by
    simp only [words, paths, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData,
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, CartanStep.shape]
    decide
  change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (2, 3, 0)).map
    (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
      (words.reverse.map CartanStep.leanStep))).sum = _
  rw [hPaths]
  norm_num [paths, words, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData,
    CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
    stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
  ring

set_option maxHeartbeats 4500000 in
private theorem axial_bias_four_letter (a c p q C S E U F V x y z w ei eo j k l : ℂ)
    (hEx : E * y = 0) (hFx : F * x = 0)
    (hxy : x ^ 2 + y ^ 2 = 1) (hl : l ^ 2 = 1)
    (hU : U ^ 2 + E ^ 2 = 1) (hV : V ^ 2 + F ^ 2 = 1) :
    let H := oppositeSteps E U F V x y z w ei eo
    let G := axialBiasedSteps C S j k l
    let L := pauliWordTerms (H ++ G ++ oppositeAdjSteps E U F V x y z w ei eo ++ axialBiasedAdjSteps C S j k l) (axialProbe a c p q)
    pauliCoefficient (3, 1, 0) L = S * U * a * ei * eo * C * j * w ∧
      pauliCoefficient (3, 2, 0) L = S * V * a * ei * eo ^ 2 * C * j * z := by
  dsimp only
  constructor
  · simp only [axialBiasedSteps, oppositeSteps, oppositeAdjSteps, axialBiasedAdjSteps, ← List.map_append]
    rw [axial_readout_paths]
    let words := oppositeStepsData E U F V x y z w ei eo ++ axialBiasedStepsData C S j k l ++
          oppositeAdjStepsData E U F V x y z w ei eo ++ axialBiasedAdjStepsData C S j k l
    let u := PauliChoice.unchanged
    let v := PauliChoice.cosine
    let cross := PauliChoice.sine
    let paths : List PauliPath :=
      [((1, 0, 2), [u, u, v, (cross (2, 1, 1)), u, v, (cross (2, 1, 2)), (cross (2, 1, 1)), u, v, u, u, u, u, v, u, (cross (2,
          1, 2)), (cross (2, 1, 1)), v, u, (cross (3, 1, 0)), (cross (1, 1, 2)), v, (cross (1, 1, 1)), (cross (1, 1, 2)), (cross (1, 1,
          3)), u, v, (cross (1, 0, 2)), u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, v, (cross (2, 1, 1)), u, v, (cross (2, 1, 2)), (cross (2, 1, 1)), u, (cross (2, 1, 2)), v, v, v, v,
          (cross (2, 1, 1)), u, (cross (2, 1, 2)), (cross (2, 1, 1)), v, u, (cross (3, 1, 0)), (cross (1, 1, 2)), v, (cross (1, 1, 1)),
          (cross (1, 1, 2)), (cross (1, 1, 3)), u, v, (cross (1, 0, 2)), u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, v, (cross (2, 1, 1)), u, v, (cross (2, 1, 2)), (cross (2, 1, 1)), u, (cross (2, 1, 2)), v, (cross (2, 3,
          0)), (cross (2, 2, 1)), u, v, u, (cross (2, 2, 2)), (cross (2, 2, 1)), v, u, (cross (3, 2, 0)), (cross (1, 2, 2)), v, (cross (1, 2, 1)), (cross (1, 2, 2)), (cross (1, 2, 3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 1, 2)), (cross (0, 1, 3)), v, u, u, u, (cross (0, 1, 2)), v, v, v, v, v, v, (cross (0, 1,
          3)), u, u, u, v, (cross (1, 1, 2)), v, v, (cross (1, 1, 1)), (cross (1, 1, 2)), (cross (1, 1, 3)), u, v, (cross (1, 0, 2)),
          u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 1, 2)), (cross (0, 1, 3)), v, u, u, u, (cross (0, 1, 2)), v, v, v, (cross (0, 0, 3)), v,
          u, (cross (0, 0, 2)), (cross (0, 0, 1)), (cross (0, 0, 2)), v, v, (cross (1, 0, 3)), u, u, u, u, (cross (1, 0, 2)), v, v,
          v, u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 1, 2)), (cross (0, 1, 3)), v, u, u, u, (cross (0, 1, 2)), v, v, v, (cross (0, 0, 3)), v,
          u, (cross (0, 0, 2)), (cross (0, 0, 1)), (cross (0, 0, 2)), v, v, (cross (1, 0, 3)), u, u, u, u, (cross (1, 0, 2)), (cross (1,
          0, 1)), u, u, v, u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 1, 2)), (cross (0, 1, 3)), v, u, u, u, (cross (0, 1, 2)), v, v, (cross (0, 3, 0)), (cross (0,
          2, 1)), u, (cross (0, 2, 2)), (cross (0, 2, 3)), u, u, u, v, (cross (1, 2, 2)), v, v, (cross (1, 2, 1)), (cross (1, 2, 2)),
          (cross (1, 2, 3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 1, 2)), (cross (0, 1, 3)), v, u, u, u, (cross (0, 1, 2)), (cross (0, 1, 1)), u, u, u, u,
          (cross (0, 1, 2)), (cross (0, 1, 3)), u, u, u, v, (cross (1, 1, 2)), v, v, (cross (1, 1, 1)), (cross (1, 1, 2)), (cross (1, 1,
          3)), u, v, (cross (1, 0, 2)), u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))])]
    have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 1, 0) = paths := by
      simp only [words, paths, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData, axialBiasedAdjStepsData,
        List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, CartanStep.shape]
      decide
    change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 1, 0)).map
      (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
        (words.reverse.map CartanStep.leanStep))).sum = _
    rw [hPaths]
    norm_num [paths, words, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData, axialBiasedAdjStepsData,
      CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
      stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
    linear_combination
        (S * U * a * ei * eo) * (
          -C * F * ei * eo * j * k ^ 2 * w * y * hEx +
          C * E * ei * eo * j * l ^ 2 * y * z * hFx -
          C * j * k ^ 2 * F * y * z * hFx - C * j * l ^ 2 * w * F * x * hFx -
          E * ei * eo * k * l ^ 2 * y * z * hFx + F * k * l ^ 2 * w * x * hFx +
          C * j * (k ^ 2 * x * y * z + l ^ 2 * w * x ^ 2) * hV +
          C * j * w * (x ^ 2 + y ^ 2) * hl + C * j * w * hxy)
  · simp only [axialBiasedSteps, oppositeSteps, oppositeAdjSteps, axialBiasedAdjSteps, ← List.map_append]
    rw [axial_readout_paths]
    let words := oppositeStepsData E U F V x y z w ei eo ++ axialBiasedStepsData C S j k l ++
          oppositeAdjStepsData E U F V x y z w ei eo ++ axialBiasedAdjStepsData C S j k l
    let u := PauliChoice.unchanged
    let v := PauliChoice.cosine
    let cross := PauliChoice.sine
    let paths : List PauliPath :=
      [((1, 0, 2), [u, u, v, (cross (2, 2, 1)), u, v, (cross (2, 2, 2)), (cross (2, 2, 1)), u, v, u, v, v, u, v, u, (cross (2,
          2, 2)), (cross (2, 2, 1)), v, u, (cross (3, 2, 0)), (cross (1, 2, 2)), v, (cross (1, 2, 1)), (cross (1, 2, 2)), (cross (1, 2,
          3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, v, (cross (2, 2, 1)), u, v, (cross (2, 2, 2)), (cross (2, 2, 1)), u, v, u, (cross (2, 0, 3)), (cross (2,
          1, 2)), v, (cross (2, 1, 1)), u, (cross (2, 1, 2)), (cross (2, 1, 1)), v, u, (cross (3, 1, 0)), (cross (1, 1, 2)), v, (cross (1, 1, 1)), (cross (1, 1, 2)), (cross (1, 1, 3)), u, v, (cross (1, 0, 2)), u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, v, (cross (2, 2, 1)), u, v, (cross (2, 2, 2)), (cross (2, 2, 1)), u, (cross (2, 2, 2)), v, u, u, v,
          (cross (2, 2, 1)), u, (cross (2, 2, 2)), (cross (2, 2, 1)), v, u, (cross (3, 2, 0)), (cross (1, 2, 2)), v, (cross (1, 2, 1)),
          (cross (1, 2, 2)), (cross (1, 2, 3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 2, 2)), (cross (0, 2, 3)), v, u, u, u, (cross (0, 2, 2)), v, v, u, u, v, v, (cross (0, 2,
          3)), u, u, u, v, (cross (1, 2, 2)), v, v, (cross (1, 2, 1)), (cross (1, 2, 2)), (cross (1, 2, 3)), u, v, u, (cross (1, 0,
          1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 2, 2)), (cross (0, 2, 3)), v, u, u, u, (cross (0, 2, 2)), (cross (0, 2, 1)), u, v, v, u,
          (cross (0, 2, 2)), (cross (0, 2, 3)), u, u, u, v, (cross (1, 2, 2)), v, v, (cross (1, 2, 1)), (cross (1, 2, 2)), (cross (1, 2,
          3)), u, v, u, (cross (1, 0, 1)), u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 2, 2)), (cross (0, 2, 3)), v, u, u, u, (cross (0, 2, 2)), (cross (0, 2, 1)), u, (cross (0, 0,
          3)), v, v, u, (cross (0, 0, 2)), (cross (0, 0, 1)), (cross (0, 0, 2)), v, v, (cross (1, 0, 3)), u, u, u, u, (cross (1, 0,
          2)), v, v, v, u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 2, 2)), (cross (0, 2, 3)), v, u, u, u, (cross (0, 2, 2)), (cross (0, 2, 1)), u, (cross (0, 0,
          3)), v, v, u, (cross (0, 0, 2)), (cross (0, 0, 1)), (cross (0, 0, 2)), v, v, (cross (1, 0, 3)), u, u, u, u, (cross (1, 0,
          2)), (cross (1, 0, 1)), u, u, v, u, v, u, (cross (1, 0, 2))]),
       ((1, 0, 2), [u, u, (cross (1, 2, 2)), (cross (0, 2, 3)), v, u, u, u, (cross (0, 2, 2)), (cross (0, 2, 1)), u, (cross (0, 0,
          3)), (cross (0, 1, 2)), v, v, (cross (0, 1, 3)), u, u, u, v, (cross (1, 1, 2)), v, v, (cross (1, 1, 1)), (cross (1, 1, 2)),
          (cross (1, 1, 3)), u, v, (cross (1, 0, 2)), u, v, (cross (1, 0, 1)), u, (cross (1, 0, 2))])]
    have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 2, 0) = paths := by
      simp only [words, paths, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData, axialBiasedAdjStepsData,
        List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, CartanStep.shape]
      decide
    change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 2, 0)).map
      (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
        (words.reverse.map CartanStep.leanStep))).sum = _
    rw [hPaths]
    norm_num [paths, words, u, v, cross, axialBiasedStepsData, oppositeStepsData, oppositeAdjStepsData, axialBiasedAdjStepsData,
      CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
      stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
    linear_combination
        (-S * V * a * eo) * (
          C * E * j * k ^ 2 * x * z * hFx - C * F * j * l ^ 2 * w * x * hEx +
          C * E * ei * eo * j * k ^ 2 * w * x * hEx + C * E * ei * eo * j * l ^ 2 * y * z * hEx -
          E * ei * eo * k * l ^ 2 * y * z * hEx + F * k * l ^ 2 * w * x * hEx -
          C * ei * eo * j * (k ^ 2 * w * x * y + l ^ 2 * y ^ 2 * z) * hU -
          C * ei * eo * j * (x ^ 2 + y ^ 2) * z * hl - C * ei * eo * j * z * hxy)


open private unitaryConjugate unitaryConjugate_mul conjugate_of_phase
  unit_phase unit_phase_mul unitary_adjoint unit_kron
  RealizedPauliStep RealizedPauliStep.spin RealizedPauliStep.flip RealizedPauliStep.step
  RealizedPauliStep.adjStep RealizedPauliStep.matrix stepProduct stepProduct_cons stepProduct_forward
  stepProduct_backward liftA_rotor liftB_rotor PauliFlip pauliFlip_self_adjoint
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private unit_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private pauliWord_append pauli_axis_z pauli_axis_y pauli_axis_x
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish

private abbrev WholeMatrix := CMatrix (Whole Qubit) (Whole Qubit)

set_option maxHeartbeats 2500000 in
private theorem axial_bias_two_letter_adjoint (a c p q C S E U F V x y z w ei eo j k l : ℂ) :
    pauliCoefficient (3, 0, 0)
      (pauliWordTerms (oppositeAdjSteps E U F V x y z w ei eo ++ axialBiasedSteps C S j k l)
        (axialProbe a c p q)) =
      S * (-E * ei * eo * w * x + F * y * z) := by
  simp only [axialBiasedSteps, oppositeAdjSteps, ← List.map_append]
  rw [axial_readout_paths]
  let words := oppositeAdjStepsData E U F V x y z w ei eo ++ axialBiasedStepsData C S j k l
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let cross := PauliChoice.sine
  let paths : List PauliPath :=
    [((0, 0, 2), [u, u, u, cross (2, 0, 1), cross (0, 0, 3), u, u, u,
        cross (0, 0, 2), v, v, u, v, v, cross (0, 0, 1), u, cross (0, 0, 2)]),
     ((0, 0, 2), [u, u, u, cross (2, 0, 1), cross (0, 0, 3), u, u, u,
        cross (0, 0, 2), cross (0, 0, 1), u, v, u, u, v, u, cross (0, 0, 2)])]
  have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 0, 0) = paths := by
    simp only [words, paths, u, v, cross, axialBiasedStepsData, oppositeAdjStepsData,
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, CartanStep.shape]
    decide
  change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (3, 0, 0)).map
    (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
      (words.reverse.map CartanStep.leanStep))).sum = _
  rw [hPaths]
  norm_num [paths, words, u, v, cross, axialBiasedStepsData, oppositeAdjStepsData,
    CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
    stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
  ring

set_option maxHeartbeats 3500000 in
private theorem axial_iswap_five_letter (a c p q U F V y w ei eo j k l : ℂ) :
    let H := oppositeSteps 0 U F V 0 y 0 w ei eo
    let G := axialBiasedSteps 0 1 j k l
    pauliCoefficient (2, 3, 0)
      (pauliWordTerms (H ++ G ++ oppositeAdjSteps 0 U F V 0 y 0 w ei eo ++
        axialBiasedAdjSteps 0 1 j k l ++ H) (axialProbe a c p q)) =
      F * U ^ 3 * V * a * ei ^ 3 * eo ^ 2 * j ^ 2 * k ^ 2 * l * w * y := by
  dsimp only
  let G : List CartanStep :=
    [CartanStep.quarter (0, 0, 3) 1, CartanStep.flip (0, 0, 3) j,
      CartanStep.quarter (2, 0, 2) 1, CartanStep.quarter (1, 0, 1) 1,
      CartanStep.flip (0, 0, 1) l, CartanStep.flip (0, 0, 3) k, CartanStep.quarter (0, 0, 3) (-1)]
  let G' : List CartanStep :=
    [CartanStep.quarter (0, 0, 3) 1, CartanStep.flip (0, 0, 3) k,
      CartanStep.flip (0, 0, 1) l, CartanStep.quarter (1, 0, 1) (-1),
      CartanStep.quarter (2, 0, 2) (-1), CartanStep.flip (0, 0, 3) j, CartanStep.quarter (0, 0, 3) (-1)]
  let H : List CartanStep :=
    [CartanStep.quarter (0, 0, 3) 1, CartanStep.quarter (0, 0, 1) 1,
      CartanStep.quarter (0, 0, 3) y, CartanStep.flip (0, 0, 1) ei,
      CartanStep.turn (0, 2, 2) F V, CartanStep.quarter (0, 1, 1) U,
      CartanStep.flip (0, 0, 1) eo, CartanStep.quarter (0, 0, 3) (-w),
      CartanStep.quarter (0, 0, 1) (-1), CartanStep.quarter (0, 0, 3) (-1)]
  let H' : List CartanStep :=
    [CartanStep.quarter (0, 0, 3) 1, CartanStep.quarter (0, 0, 1) 1,
      CartanStep.quarter (0, 0, 3) w, CartanStep.flip (0, 0, 1) eo,
      CartanStep.quarter (0, 1, 1) (-U), CartanStep.turn (0, 2, 2) F (-V),
      CartanStep.flip (0, 0, 1) ei, CartanStep.quarter (0, 0, 3) (-y),
      CartanStep.quarter (0, 0, 1) (-1), CartanStep.quarter (0, 0, 3) (-1)]
  change pauliCoefficient _ (pauliWordTerms
    ((H ++ G ++ H' ++ G' ++ H).map CartanStep.leanStep) _) = _
  rw [axial_readout_paths]
  let words := H ++ G ++ H' ++ G' ++ H
  let u := PauliChoice.unchanged
  let v := PauliChoice.cosine
  let cross := PauliChoice.sine
  let paths : List PauliPath :=
    [((1, 0, 2), [u, u, u, u, cross (2, 2, 1), cross (2, 0, 3), v, u,
      cross (2, 0, 2), cross (2, 0, 1), cross (2, 0, 2), v, u, u, v, v, cross (2, 0, 1),
      cross (2, 0, 2), cross (2, 0, 3), u, v, v, cross (2, 1, 2), v, cross (2, 1, 1), u,
      cross (2, 1, 2), cross (2, 1, 1), v, u, cross (3, 1, 0), cross (1, 1, 2), v,
      cross (1, 1, 1), cross (1, 1, 2), cross (1, 1, 3), u, v, cross (1, 0, 2), u, v,
      cross (1, 0, 1), u, cross (1, 0, 2)])]
  have hPaths : cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (2, 3, 0) = paths := by
    simp only [words, paths, u, v, cross, G, G', H, H',
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, CartanStep.shape]
    decide
  change ((cartanPaths axialProbeSupport (words.reverse.map CartanStep.shape) (2, 3, 0)).map
    (pauliPathValue (fun s => pauliCoefficient s (axialProbe a c p q))
      (words.reverse.map CartanStep.leanStep))).sum = _
  rw [hPaths]
  norm_num [paths, words, u, v, cross, G, G', H, H',
    CartanStep.leanStep, pauliPathValue, PauliStep.weight, axialProbe, pauliCoefficient,
    stringPhase, pauliPhase, Fin.reduceFinMk, show (2 : Fin 4) ≠ 0 by decide, Complex.I_mul_I]
  ring

/-- The short words force the three cosines to vanish when the opposite
second-angle cosine is nonzero. The five-letter word then detects it. -/
private theorem axial_iswap_opposite_inconsistent
    (a c p q p' q' E U F V x y z w ei eo j k l : ℂ)
    (ha : a ≠ 0) (hF : F ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hei : ei ≠ 0) (heo : eo ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hxy : x ^ 2 + y ^ 2 = 1) (hzw : z ^ 2 + w ^ 2 = 1)
    (hTwo : let G := axialBiasedSteps 0 1 j k l
      let H := oppositeSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G) (evalPauliTerms (axialProbe a c p q))) = 0)
    (hThree : let G := axialBiasedSteps 0 1 j k l
      let H := oppositeSteps E U F V x y z w ei eo
      let H' := oppositeAdjSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G ++ H') (evalPauliTerms (axialProbe a c p q))) = 0)
    (hAdj : let G := axialBiasedSteps 0 1 j k l
      let H' := oppositeAdjSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H' ++ G) (evalPauliTerms (axialProbe a c p' q'))) = 0)
    (hFive : let G := axialBiasedSteps 0 1 j k l
      let G' := axialBiasedAdjSteps 0 1 j k l
      let H := oppositeSteps E U F V x y z w ei eo
      let H' := oppositeAdjSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G ++ H' ++ G' ++ H)
        (evalPauliTerms (axialProbe a c p q))) = 0) :
    False := by
  dsimp only at hTwo hThree hAdj hFive
  have hCoeff₁ := pauliCoefficient_eq_zero_of_partialTrace 3 0 _ (by
    rw [eval_pauliWordTerms]
    exact hTwo)
  rw [axial_bias_two_letter, one_mul] at hCoeff₁
  have hCoeff₂ := pauliCoefficient_eq_zero_of_partialTrace 2 3 _ (by
    rw [eval_pauliWordTerms]
    exact hThree)
  rw [axial_bias_three_letter] at hCoeff₂
  have hEq₂ := (mul_eq_zero.mp hCoeff₂).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr one_ne_zero) hU) hV) ha) heo) hj) hk)
  have ⟨he, hf⟩ := axial_second_angle_scalar (E * ei * eo * y) (F * x) z w hzw
    (by linear_combination hCoeff₁) (by linear_combination hEq₂)
  have hx := (mul_eq_zero.mp hf).resolve_left hF
  have hy : y ≠ 0 := by
    intro hy
    simp [hx, hy] at hxy
  have hE : E = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hy)).resolve_right heo)).resolve_right hei
  have hCoeff₃ := pauliCoefficient_eq_zero_of_partialTrace 3 0 _ (by
    rw [eval_pauliWordTerms]
    exact hAdj)
  rw [axial_bias_two_letter_adjoint] at hCoeff₃
  simp only [hE, neg_zero, zero_mul, zero_add, one_mul] at hCoeff₃
  have hz := (mul_eq_zero.mp hCoeff₃).resolve_left (mul_ne_zero hF hy)
  rw [hE, hx, hz] at hFive
  have hCoeff₄ := pauliCoefficient_eq_zero_of_partialTrace 2 3 _ (by
    rw [eval_pauliWordTerms]
    exact hFive)
  rw [axial_iswap_five_letter] at hCoeff₄
  have hPower : F * U ^ 3 * V * a * ei ^ 3 * eo ^ 2 * j ^ 2 * k ^ 2 * l ≠ 0 := by
    refine mul_ne_zero ?_ hl
    refine mul_ne_zero ?_ (pow_ne_zero 2 hk)
    refine mul_ne_zero ?_ (pow_ne_zero 2 hj)
    refine mul_ne_zero ?_ (pow_ne_zero 2 heo)
    refine mul_ne_zero ?_ (pow_ne_zero 3 hei)
    refine mul_ne_zero ?_ ha
    exact mul_ne_zero (mul_ne_zero hF (pow_ne_zero 3 hU)) hV
  have hw := (mul_eq_zero.mp ((mul_eq_zero.mp hCoeff₄).resolve_right hy)).resolve_left hPower
  simp [hz, hw] at hzw

/-- The matter basis at a boundary can differ at the two sites. Only
changes on the letter's own site affect its Cartan representation. -/
private def matterFrame (A B : CMatrix Qubit Qubit) : WholeMatrix :=
  (A ⊗ₖ B) ⊗ₖ (1 : CMatrix Qubit Qubit)

private theorem localLiftA_matterFrame (U V B : CMatrix Qubit Qubit)
    (hV : V * Vᴴ = 1) (g : Gate) :
    localLiftA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * g * (V ⊗ₖ (1 : CMatrix Qubit Qubit))) *
        matterFrame Vᴴ B =
      matterFrame U B * localLiftA g := by
  let A := localLiftA (U ⊗ₖ (1 : CMatrix Qubit Qubit))
  let S := localLiftA (V ⊗ₖ (1 : CMatrix Qubit Qubit))
  let T := localLiftA (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))
  let R := ((1 : CMatrix Qubit Qubit) ⊗ₖ B) ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hR (F : CMatrix Qubit Qubit) :
      matterFrame F B = localLiftA (F ⊗ₖ (1 : CMatrix Qubit Qubit)) * R := by
    simp [matterFrame, R, localLiftA_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hR, hR, ← localLiftA_mul, ← localLiftA_mul]
  change (A * localLiftA g * S) * (T * R) = (A * R) * localLiftA g
  have hST : S * T = 1 := by
    simp [S, T, localLiftA_mul, ← Matrix.mul_kronecker_mul, hV, localLiftA_one]
  have hComm : localLiftA g * R = R * localLiftA g := localLiftA_comm_siteB g B
  calc
    _ = A * (localLiftA g * ((S * T) * R)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hST, Matrix.one_mul, hComm, Matrix.mul_assoc]

private theorem localLiftB_matterFrame (A U V : CMatrix Qubit Qubit)
    (hV : V * Vᴴ = 1) (g : Gate) :
    localLiftB ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * g * (V ⊗ₖ (1 : CMatrix Qubit Qubit))) *
        matterFrame A Vᴴ =
      matterFrame A U * localLiftB g := by
  let B := localLiftB (U ⊗ₖ (1 : CMatrix Qubit Qubit))
  let S := localLiftB (V ⊗ₖ (1 : CMatrix Qubit Qubit))
  let T := localLiftB (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))
  let R := (A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hR (F : CMatrix Qubit Qubit) :
      matterFrame A F = localLiftB (F ⊗ₖ (1 : CMatrix Qubit Qubit)) * R := by
    simp [matterFrame, R, localLiftB_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hR, hR, ← localLiftB_mul, ← localLiftB_mul]
  change (B * localLiftB g * S) * (T * R) = (B * R) * localLiftB g
  have hST : S * T = 1 := by
    simp [S, T, localLiftB_mul, ← Matrix.mul_kronecker_mul, hV, localLiftB_one]
  have hComm : localLiftB g * R = R * localLiftB g := (localLiftB_comm_siteA g A).symm
  calc
    _ = B * (localLiftB g * ((S * T) * R)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hST, Matrix.one_mul, hComm, Matrix.mul_assoc]

private theorem pair_intertwine_mul
    {G H G' H' L M R : WholeMatrix} (hg : G * M = L * G') (hh : H * R = M * H') :
    (G * H) * R = L * (G' * H') := by
  rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc G M, hg, Matrix.mul_assoc]

private theorem trace_of_matter_intertwining
    {W W' Ω Ω' : WholeMatrix} {A B VA VB : CMatrix Qubit Qubit}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (hW : W * matterFrame VAᴴ VBᴴ = matterFrame A B * W')
    (hΩ : Ω = unitaryConjugate (matterFrame VAᴴ VBᴴ) Ω')
    (hTr : partialTraceRight (unitaryConjugate W Ω) = 0) :
    partialTraceRight (unitaryConjugate W' Ω') = 0 := by
  rw [hΩ, ← unitaryConjugate_mul, hW, unitaryConjugate_mul] at hTr
  change partialTraceRight (((A ⊗ₖ B) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
    unitaryConjugate W' Ω' * ((A ⊗ₖ B) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) = 0 at hTr
  rw [partialTraceRight_conj_localWhole A B 1 (by simp)] at hTr
  let P := A ⊗ₖ B
  have hp : Pᴴ * P = 1 := by simp [P, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hA, hB]
  let M := partialTraceRight (unitaryConjugate W' Ω')
  have h : P * M * Pᴴ = 0 := hTr
  calc
    M = (Pᴴ * P) * M * (Pᴴ * P) := by rw [hp, Matrix.one_mul, Matrix.mul_one]
    _ = Pᴴ * (P * M * Pᴴ) * P := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- The two shorter words force the two weighted mediator coordinates
to vanish. The length-four word then reads the two output coordinates
separately with nonzero coefficients proportional to the matter bias. -/
private theorem axial_bias_inconsistent
    (a c p q C S E U F V x y z w ei eo j k l : ℂ)
    (ha : a ≠ 0) (hC : C ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hei : ei ≠ 0) (heo : eo ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hzw : z ^ 2 + w ^ 2 = 1)
    (hHt : U ^ 2 + E ^ 2 = 1) (hHl : V ^ 2 + F ^ 2 = 1)
    (hTwo : let G := axialBiasedSteps C S j k l
      let H := oppositeSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G) (evalPauliTerms (axialProbe a c p q))) = 0)
    (hThree : let G := axialBiasedSteps C S j k l
      let H := oppositeSteps E U F V x y z w ei eo
      let H' := oppositeAdjSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G ++ H') (evalPauliTerms (axialProbe a c p q))) = 0)
    (hFour : let G := axialBiasedSteps C S j k l
      let G' := axialBiasedAdjSteps C S j k l
      let H := oppositeSteps E U F V x y z w ei eo
      let H' := oppositeAdjSteps E U F V x y z w ei eo
      partialTraceRight (pauliWord (H ++ G ++ H' ++ G') (evalPauliTerms (axialProbe a c p q))) = 0) :
    False := by
  dsimp only at hTwo hThree hFour
  have hCoeff₁ := pauliCoefficient_eq_zero_of_partialTrace 3 0 _ (by
    rw [eval_pauliWordTerms]
    exact hTwo)
  rw [axial_bias_two_letter] at hCoeff₁
  have hCoeff₂ := pauliCoefficient_eq_zero_of_partialTrace 2 3 _ (by
    rw [eval_pauliWordTerms]
    exact hThree)
  rw [axial_bias_three_letter] at hCoeff₂
  have hEq₁ := (mul_eq_zero.mp hCoeff₁).resolve_left hS
  have hEq₂ := (mul_eq_zero.mp hCoeff₂).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr hS) hU) hV) ha) heo) hj) hk)
  have ⟨hE, hF⟩ := axial_second_angle_scalar (E * ei * eo * y) (F * x) z w hzw
    (by linear_combination hEq₁) (by linear_combination hEq₂)
  have hE' : E * y = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (mul_ne_zero hei heo)
    linear_combination hE
  have ⟨h₁, h₂⟩ := axial_bias_four_letter a c p q C S E U F V x y z w ei eo j k l
    hE' hF hxy hl hHt hHl
  have hW := pauliCoefficient_eq_zero_of_partialTrace 3 1 _ (by
    rw [eval_pauliWordTerms]
    exact hFour)
  have hZ := pauliCoefficient_eq_zero_of_partialTrace 3 2 _ (by
    rw [eval_pauliWordTerms]
    exact hFour)
  rw [h₁] at hW
  rw [h₂] at hZ
  have hw := (mul_eq_zero.mp hW).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hS hU) ha) hei) heo) hC) hj)
  have hz := (mul_eq_zero.mp hZ).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hS hV) ha) hei) (pow_ne_zero 2 heo)) hC) hj)
  simp [hz, hw] at hzw

private theorem normalized_bias_probe
    (a c : ℝ) (e p q : ℝ) (VA VB : CMatrix Qubit Qubit)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVB : VBᴴ * VB = 1 ∧ VB * VBᴴ = 1)
    (hA : VA * pauliZ * VAᴴ = (e : ℂ) • pauliX)
    (hB : VB * pauliZ * VBᴴ = (p : ℂ) • pauliX + (q : ℂ) • pauliY) :
    unitaryConjugate (matterFrame VA VB) ((4 : ℂ) • (omegaDiag a 0 c ⊗ₖ pauliY)) =
      evalPauliTerms (axialProbe ((a : ℂ) * (e : ℂ)) ((c : ℂ) * (e : ℂ)) p q) := by
  simp only [omegaDiag, Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_kronecker,
    Matrix.smul_kronecker, smul_smul]
  norm_num
  simp only [matterFrame, unitaryConjugate, kronecker_conjTranspose, Matrix.conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hVA.2, hVB.2, hA, hB, axialProbe, evalPauliTerms, pauliString,
    pauli4, pauliI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, add_zero,
    Matrix.smul_kronecker, Matrix.kronecker_add, Matrix.add_kronecker, Matrix.kronecker_smul, smul_smul]
  have cast_eq (t : ℝ) : algebraMap ℝ ℂ t = (t : ℂ) := rfl
  match_scalars
  all_goals
    try rw [cast_eq]
    ring

set_option maxHeartbeats 1400000 in
private theorem axial_bias_inconsistent_of_realizations
    (a c e p q p' q' C S E U F V x y z w ei eo j k l : ℝ)
    (ha : a ≠ 0) (he : e ≠ 0) (hAngles : C ≠ 0 ∨ (C = 0 ∧ S = 1 ∧ F ≠ 0)) (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hei : ei ≠ 0) (heo : eo ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hzw : z ^ 2 + w ^ 2 = 1)
    (hHt : U ^ 2 + E ^ 2 = 1) (hHl : V ^ 2 + F ^ 2 = 1)
    (g h g₀ h₀ : Gate) (UA UB VA VB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVB : VBᴴ * VB = 1 ∧ VB * VBᴴ = 1)
    (hg : g = (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * g₀ * (VA ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (hh : h = (UB ⊗ₖ (1 : CMatrix Qubit Qubit)) * h₀ * (VB ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (hA : VA * pauliZ * VAᴴ = (e : ℂ) • pauliX)
    (hB : VB * pauliZ * VBᴴ = (p : ℂ) • pauliX + (q : ℂ) • pauliY)
    (hB' : UBᴴ * pauliZ * UB = (p' : ℂ) • pauliX + (q' : ℂ) • pauliY)
    (Gs Hs : List RealizedPauliStep)
    (hgR : stepProduct Gs = localLiftA g₀) (hhR : stepProduct Hs = localLiftB h₀)
    (hgP : Gs.map RealizedPauliStep.step = axialBiasedSteps C S j k l)
    (hhP : Hs.map RealizedPauliStep.step = oppositeSteps E U F V x y z w ei eo)
    (hgAP : Gs.reverse.map RealizedPauliStep.adjStep = axialBiasedAdjSteps C S j k l)
    (hhAP : Hs.reverse.map RealizedPauliStep.adjStep = oppositeAdjSteps E U F V x y z w ei eo)
    (GA GB : Set Gate) (hgMem : g ∈ GA) (hhMem : h ∈ GB)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    False := by
  let P := evalPauliTerms (axialProbe ((a : ℂ) * (e : ℂ)) ((c : ℂ) * (e : ℂ)) p q)
  let X : WholeMatrix := (4 : ℂ) • (omegaDiag a 0 c ⊗ₖ pauliY)
  have hX : X = unitaryConjugate (matterFrame VAᴴ VBᴴ) P := by
    rw [show P = unitaryConjugate (matterFrame VA VB) X from
      (normalized_bias_probe a c e p q VA VB hVA hVB hA hB).symm,
      ← unitaryConjugate_mul]
    have hEq : matterFrame VAᴴ VBᴴ * matterFrame VA VB = 1 := by
      simp [matterFrame, ← Matrix.mul_kronecker_mul, hVA.1, hVB.1]
    rw [hEq]
    simp [unitaryConjugate]
  have hT {W : WholeMatrix} (hW : GenByLocal GA GB W) :
      partialTraceRight (unitaryConjugate W X) = 0 := by
    simp only [unitaryConjugate, X, Matrix.mul_smul, Matrix.smul_mul,
      partialTraceRight_smul_qubit, hAnn _ hW, smul_zero]
  have hGA (B : CMatrix Qubit Qubit) :
      localLiftA g * matterFrame VAᴴ B = matterFrame UA B * localLiftA g₀ := by
    rw [hg]
    exact localLiftA_matterFrame UA VA B hVA.2 g₀
  have hGB (A : CMatrix Qubit Qubit) :
      localLiftB h * matterFrame A VBᴴ = matterFrame A UB * localLiftB h₀ := by
    rw [hh]
    exact localLiftB_matterFrame A UB VB hVB.2 h₀
  have hGA' (B : CMatrix Qubit Qubit) :
      localLiftA gᴴ * matterFrame UA B = matterFrame VAᴴ B * (localLiftA g₀)ᴴ := by
    rw [hg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, kronecker_conjTranspose,
      kronecker_conjTranspose, Matrix.conjTranspose_one, localLiftA_conjTranspose, ← Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      localLiftA_matterFrame VAᴴ UAᴴ B (by simpa only [Matrix.conjTranspose_conjTranspose] using hUA.1) g₀ᴴ
  have hGB' (A : CMatrix Qubit Qubit) :
      localLiftB hᴴ * matterFrame A UB = matterFrame A VBᴴ * (localLiftB h₀)ᴴ := by
    rw [hh, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, kronecker_conjTranspose,
      kronecker_conjTranspose, Matrix.conjTranspose_one, localLiftB_conjTranspose, ← Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      localLiftB_matterFrame A VBᴴ UBᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hUB.1) h₀ᴴ
  have hW₂ := GenByLocal.mul_siteA hgMem (genByLocal_siteB hhMem)
  have hW₃ := GenByLocal.mul_siteB (hBa _ hhMem) hW₂
  have hW₄ := GenByLocal.mul_siteA (hAa _ hgMem) hW₃
  have h₂ := pair_intertwine_mul (hGA UB) (hGB VAᴴ)
  have h₃ := pair_intertwine_mul (hGB' UA) h₂
  have h₄ := pair_intertwine_mul (hGA' VBᴴ) h₃
  have hgRun (M : WholeMatrix) : unitaryConjugate (localLiftA g₀) M =
      pauliWord (axialBiasedSteps C S j k l) M := by
    rw [← hgR, stepProduct_forward, hgP]
  have hhRun (M : WholeMatrix) : unitaryConjugate (localLiftB h₀) M =
      pauliWord (oppositeSteps E U F V x y z w ei eo) M := by
    rw [← hhR, stepProduct_forward, hhP]
  have hgRun' (M : WholeMatrix) : unitaryConjugate (localLiftA g₀)ᴴ M =
      pauliWord (axialBiasedAdjSteps C S j k l) M := by
    rw [← hgR, stepProduct_backward, hgAP]
  have hhRun' (M : WholeMatrix) : unitaryConjugate (localLiftB h₀)ᴴ M =
      pauliWord (oppositeAdjSteps E U F V x y z w ei eo) M := by
    rw [← hhR, stepProduct_backward, hhAP]
  have hVC := (unitary_adjoint hVB).1
  have hAC := (unitary_adjoint hVA).1
  have hTwo := trace_of_matter_intertwining hUA.1 hUB.1 h₂ hX (hT hW₂)
  have hThree := trace_of_matter_intertwining hUA.1 hVC h₃ hX (hT hW₃)
  have hFour := trace_of_matter_intertwining hAC hVC h₄ hX (hT hW₄)
  simp only [unitaryConjugate_mul, hgRun, hhRun, hgRun', hhRun'] at hTwo hThree hFour
  rcases hAngles with hcG | ⟨hcG, hsG, hfH⟩
  · apply axial_bias_inconsistent ((a : ℂ) * (e : ℂ)) ((c : ℂ) * (e : ℂ)) p q
      C S E U F V x y z w ei eo j k l
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr he))
      (Complex.ofReal_ne_zero.mpr hcG) (Complex.ofReal_ne_zero.mpr hS)
      (Complex.ofReal_ne_zero.mpr hU) (Complex.ofReal_ne_zero.mpr hV)
      (Complex.ofReal_ne_zero.mpr hei) (Complex.ofReal_ne_zero.mpr heo)
      (Complex.ofReal_ne_zero.mpr hj) (Complex.ofReal_ne_zero.mpr hk)
      (by exact_mod_cast hl) (by exact_mod_cast hxy) (by exact_mod_cast hzw)
      (by exact_mod_cast hHt) (by exact_mod_cast hHl)
    · simpa only [pauliWord_append] using hTwo
    · simpa only [pauliWord_append] using hThree
    · simpa only [pauliWord_append] using hFour
  · subst C
    subst S
    have hWadj := GenByLocal.mul_siteA hgMem (genByLocal_siteB (hBa _ hhMem))
    have hadj := pair_intertwine_mul (hGA VBᴴ) (hGB' VAᴴ)
    let P' := evalPauliTerms (axialProbe ((a : ℂ) * (e : ℂ)) ((c : ℂ) * (e : ℂ)) p' q')
    have hX' : X = unitaryConjugate (matterFrame VAᴴ UB) P' := by
      have hb : UBᴴ * pauliZ * UBᴴᴴ = (p' : ℂ) • pauliX + (q' : ℂ) • pauliY := by
        simpa only [Matrix.conjTranspose_conjTranspose] using hB'
      rw [show P' = unitaryConjugate (matterFrame VA UBᴴ) X from
        (normalized_bias_probe a c e p' q' VA UBᴴ hVA (unitary_adjoint hUB) hA hb).symm,
        ← unitaryConjugate_mul]
      have hEq : matterFrame VAᴴ UB * matterFrame VA UBᴴ = 1 := by
        simp [matterFrame, ← Matrix.mul_kronecker_mul, hVA.1, hUB.2]
      rw [hEq]
      simp [unitaryConjugate]
    have hW₅ := GenByLocal.mul_siteB hhMem hW₄
    have h₅ := pair_intertwine_mul (hGB VAᴴ) h₄
    have hAdj := trace_of_matter_intertwining (VA := VA) (VB := UBᴴ) (Ω' := P')
      hUA.1 hVC (by simpa only [Matrix.conjTranspose_conjTranspose] using hadj)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hX') (hT hWadj)
    have hFive := trace_of_matter_intertwining hAC hUB.1 h₅ hX (hT hW₅)
    simp only [unitaryConjugate_mul, hgRun, hhRun, hgRun', hhRun'] at hAdj hFive
    apply axial_iswap_opposite_inconsistent ((a : ℂ) * (e : ℂ)) ((c : ℂ) * (e : ℂ))
      p q p' q' E U F V x y z w ei eo j k l
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr he))
      (Complex.ofReal_ne_zero.mpr hfH) (Complex.ofReal_ne_zero.mpr hU)
      (Complex.ofReal_ne_zero.mpr hV) (Complex.ofReal_ne_zero.mpr hei)
      (Complex.ofReal_ne_zero.mpr heo) (Complex.ofReal_ne_zero.mpr hj)
      (Complex.ofReal_ne_zero.mpr hk) (Complex.ofReal_ne_zero.mpr (by
        intro h
        simp [h] at hl))
      (by exact_mod_cast hxy) (by exact_mod_cast hzw)
    · simpa only [pauliWord_append, Complex.ofReal_zero, Complex.ofReal_one] using hTwo
    · simpa only [pauliWord_append, Complex.ofReal_zero, Complex.ofReal_one] using hThree
    · simpa only [P', pauliWord_append, Complex.ofReal_zero, Complex.ofReal_one] using hAdj
    · simpa only [pauliWord_append, Complex.ofReal_zero, Complex.ofReal_one] using hFive

open private pauliRotor pauliRotor_unitary pauliRotor_adjoint
  qubitFlipX qubitFlipY qubitFlipX_unit qubitFlipX_herm phase_factor_of_Z_sign
  phase_factor_of_XY_signs conjugate_smul conjugate_factor
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

private def qubitFlipZ (s : ℝ) : CMatrix Qubit Qubit := if s = 1 then 1 else pauliZ

private theorem qubitFlipZ_herm (s : ℝ) : (qubitFlipZ s).IsHermitian := by
  by_cases h : s = 1 <;> simp [qubitFlipZ, h, pauliZ_herm, Matrix.isHermitian_one]

private theorem qubitFlipZ_unit (s : ℝ) :
    (qubitFlipZ s)ᴴ * qubitFlipZ s = 1 ∧ qubitFlipZ s * (qubitFlipZ s)ᴴ = 1 := by
  by_cases h : s = 1 <;> simp [qubitFlipZ, h, pauliZ_herm.eq, pauliZ_sq]

private theorem pauli_flip_axes (k l : ℝ) (hk : IsSign k) (hl : IsSign l) :
    unitaryConjugate (qubitFlipX l * qubitFlipZ k) pauliX = (k : ℂ) • pauliX ∧
    unitaryConjugate (qubitFlipX l * qubitFlipZ k) pauliZ = (l : ℂ) • pauliZ := by
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    constructor <;> ext i j <;>
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    norm_num [qubitFlipZ, qubitFlipX, unitaryConjugate, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliX, pauliZ, Matrix.one_apply]

private theorem pauli_frame_eq_up_to_phase (U V : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hX : unitaryConjugate U pauliX = unitaryConjugate V pauliX)
    (hZ : unitaryConjugate U pauliZ = unitaryConjugate V pauliZ) :
    ∃ z : ℂ, star z * z = 1 ∧ U = z • V := by
  let D := Vᴴ * U
  have hD := unit_mul (unitary_adjoint hV) hU
  have hFix (P : CMatrix Qubit Qubit) (h : unitaryConjugate U P = unitaryConjugate V P) :
      unitaryConjugate D P = P := by
    rw [show D = Vᴴ * U from rfl, unitaryConjugate_mul, h, ← unitaryConjugate_mul, hV.1]
    simp [unitaryConjugate]
  have hDX := hFix _ hX
  have hDZ := hFix _ hZ
  have hDY : unitaryConjugate D pauliY = pauliY := by
    have hp : pauliX * pauliZ = -Complex.I • pauliY := pauliX_mul_pauliZ
    have h := conjugate_factor D pauliX pauliZ hD.1
    rw [hDX, hDZ, hp, conjugate_smul] at h
    exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) h
  obtain ⟨z, hz, hzD⟩ := phase_factor_of_XY_signs D hD 1 1 (Or.inl rfl) (Or.inl rfl)
    (by simpa using hDX) (by simpa using hDY)
  refine ⟨z, hz, ?_⟩
  have he : U = V * D := by rw [show D = Vᴴ * U from rfl, ← Matrix.mul_assoc, hV.2, Matrix.one_mul]
  rw [he, hzD]
  simp [qubitFlipX, qubitFlipY]

private def quarterZ : CMatrix Qubit Qubit := pauliRotor (Real.pi / 4) pauliZ
private def quarterX : CMatrix Qubit Qubit := pauliRotor (Real.pi / 4) pauliX
private def cyclicPaulis : CMatrix Qubit Qubit := quarterX * quarterZ

private theorem quarterZ_unit : quarterZᴴ * quarterZ = 1 ∧ quarterZ * quarterZᴴ = 1 :=
  pauliRotor_unitary _ _ pauliZ_herm pauliZ_sq

private theorem quarterX_unit : quarterXᴴ * quarterX = 1 ∧ quarterX * quarterXᴴ = 1 :=
  pauliRotor_unitary _ _ pauliX_herm pauliX_sq

private theorem quarter_axis_actions :
    unitaryConjugate quarterZ pauliY = pauliX ∧
    unitaryConjugate quarterZ pauliZ = pauliZ ∧
    unitaryConjugate cyclicPaulis pauliX = pauliZ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : unitaryConjugate quarterZ pauliY = pauliX := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num [quarterZ, unitaryConjugate, pauliRotor, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, pauliX, pauliY, pauliZ, Complex.I_mul_I]
    all_goals ring_nf
    all_goals norm_num [hsq, Complex.I_mul_I, map_ofNat]
    all_goals ring
  have h2 : unitaryConjugate quarterZ pauliZ = pauliZ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num [quarterZ, unitaryConjugate, pauliRotor, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, pauliZ, Complex.I_mul_I]
    all_goals ring_nf
    all_goals norm_num [hsq, Complex.I_mul_I, map_ofNat]
    all_goals ring
  have h3 : unitaryConjugate quarterZ pauliX = -pauliY := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num [quarterZ, unitaryConjugate, pauliRotor, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, pauliX, pauliY, pauliZ, Complex.I_mul_I]
    all_goals ring_nf
    all_goals norm_num [hsq, Complex.I_mul_I, map_ofNat]
    all_goals ring
  have h4 : unitaryConjugate quarterX pauliY = -pauliZ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num [quarterX, unitaryConjugate, pauliRotor, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, pauliX, pauliY, pauliZ, Complex.I_mul_I]
    all_goals ring_nf
    all_goals norm_num [hsq, Complex.I_mul_I, map_ofNat]
    all_goals ring
  exact ⟨h1, h2, by
    rw [cyclicPaulis, unitaryConjugate_mul, h3, ← neg_one_smul ℂ pauliY, conjugate_smul, h4]
    simp⟩

private theorem cartan_mediator_on_two_axes (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (k l : ℝ) (hk : IsSign k) (hl : IsSign l)
    (hY : unitaryConjugate U pauliY = (k : ℂ) • pauliX)
    (hZ : unitaryConjugate U pauliZ = (l : ℂ) • pauliZ) :
    ∃ t : ℂ, star t * t = 1 ∧ U = t • (qubitFlipX l * qubitFlipZ k * quarterZ) := by
  let V := U * quarterZᴴ
  have hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := unit_mul hU (unitary_adjoint quarterZ_unit)
  have hVx : unitaryConjugate V pauliX = (k : ℂ) • pauliX := by
    nth_rw 1 [← quarter_axis_actions.1]
    rw [← unitaryConjugate_mul]
    change unitaryConjugate (U * quarterZᴴ * quarterZ) pauliY = _
    rwa [Matrix.mul_assoc, quarterZ_unit.1, Matrix.mul_one]
  have hVz : unitaryConjugate V pauliZ = (l : ℂ) • pauliZ := by
    nth_rw 1 [← quarter_axis_actions.2.1]
    rw [← unitaryConjugate_mul]
    change unitaryConjugate (U * quarterZᴴ * quarterZ) pauliZ = _
    rwa [Matrix.mul_assoc, quarterZ_unit.1, Matrix.mul_one]
  obtain ⟨t, ht, hEq⟩ := pauli_frame_eq_up_to_phase V (qubitFlipX l * qubitFlipZ k) hV
    (unit_mul (qubitFlipX_unit l) (qubitFlipZ_unit k))
    (hVx.trans (pauli_flip_axes k l hk hl).1.symm)
    (hVz.trans (pauli_flip_axes k l hk hl).2.symm)
  refine ⟨t, ht, ?_⟩
  calc
    U = V * quarterZ := by simp [V, Matrix.mul_assoc, quarterZ_unit.1]
    _ = _ := by rw [hEq, Matrix.smul_mul]

private theorem cartan_mediator_on_opposite_axis (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (e : ℝ) (he : IsSign e)
    (hX : unitaryConjugate U pauliX = (e : ℂ) • pauliZ) :
    ∃ (t : ℂ) (θ : ℝ), star t * t = 1 ∧
      U = t • (qubitFlipX e * pauliRotor θ pauliZ * cyclicPaulis) := by
  let K := cyclicPaulis
  have hK : Kᴴ * K = 1 ∧ K * Kᴴ = 1 := unit_mul quarterX_unit quarterZ_unit
  let V := qubitFlipX e * U * Kᴴ
  have hV := unit_mul (unit_mul (qubitFlipX_unit e) hU) (unitary_adjoint hK)
  have hZ : unitaryConjugate V pauliZ = pauliZ := by
    nth_rw 1 [← quarter_axis_actions.2.2]
    rw [← unitaryConjugate_mul]
    change unitaryConjugate (qubitFlipX e * U * Kᴴ * K) pauliX = _
    rw [Matrix.mul_assoc (qubitFlipX e * U), hK.1, Matrix.mul_one,
      unitaryConjugate_mul, hX, conjugate_smul]
    have hs : (e : ℂ) * (e : ℂ) = 1 := by rcases he with rfl | rfl <;> norm_num
    have heZ : unitaryConjugate (qubitFlipX e) pauliZ = (e : ℂ) • pauliZ := by
      simpa only [qubitFlipZ, if_true, Matrix.mul_one] using
        (pauli_flip_axes 1 e (Or.inl rfl) he).2
    rw [heZ, smul_smul, hs, one_smul]
  obtain ⟨φ, θ, hEq⟩ := phase_factor_of_Z_sign V hV 1 (Or.inl rfl) (by simpa using hZ)
  refine ⟨Complex.exp (Complex.I * (φ : ℂ)), θ, unit_phase _, ?_⟩
  have hFlip : qubitFlipX e * qubitFlipX e = 1 := by
    simpa only [(qubitFlipX_herm e).eq] using (qubitFlipX_unit e).2
  calc
    U = qubitFlipX e * V * K := by
      simp only [V, Matrix.mul_assoc, hK.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hFlip, Matrix.one_mul]
    _ = _ := by
      rw [hEq]
      simp [qubitFlipX, K]


private theorem lift_mediator_rotor (x : ℝ) (A : CMatrix Qubit Qubit) :
    localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliRotor x A) =
      pauliRotor x ((1 : CMatrix Path Path) ⊗ₖ A) ∧
    localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliRotor x A) =
      pauliRotor x ((1 : CMatrix Path Path) ⊗ₖ A) := by
  constructor
  · rw [show (1 : CMatrix Qubit Qubit) ⊗ₖ pauliRotor x A =
      pauliRotor x ((1 : CMatrix Qubit Qubit) ⊗ₖ A) by
        simp [pauliRotor, Matrix.kronecker_add, Matrix.kronecker_smul],
      liftA_rotor, Matrix.one_kronecker_one]
  · rw [show (1 : CMatrix Qubit Qubit) ⊗ₖ pauliRotor x A =
      pauliRotor x ((1 : CMatrix Qubit Qubit) ⊗ₖ A) by
        simp [pauliRotor, Matrix.kronecker_add, Matrix.kronecker_smul],
      liftB_rotor, Matrix.one_kronecker_one]

private theorem lift_z_flip (j : ℝ) :
    localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ qubitFlipZ j) = PauliFlip (0, 0, 3) j := by
  by_cases hj : j = 1
  · simp [hj, qubitFlipZ, PauliFlip, localLiftA_one]
  · simp [hj, qubitFlipZ, PauliFlip, localLiftA_kronecker, pauliString, pauli4, pauliI]

private theorem lift_x_flip (j : ℝ) :
    localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ qubitFlipX j) = PauliFlip (0, 0, 1) j ∧
    localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ qubitFlipX j) = PauliFlip (0, 0, 1) j := by
  by_cases hj : j = 1
  · simp [hj, qubitFlipX, PauliFlip, localLiftA_one, localLiftB_one]
  · simp [hj, qubitFlipX, PauliFlip, localLiftA_kronecker, localLiftB_kronecker,
      pauliString, pauli4, pauliI]

private theorem core_rotor_two_angles (x y : ℝ) :
    kakCore x y 0 = pauliRotor x (pauliX ⊗ₖ pauliX) * pauliRotor y (pauliY ⊗ₖ pauliY) := by
  simp [kakCore, pauliRotor]

private def biasedBareGate (y j k l : ℝ) : Gate :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ (qubitFlipX l * qubitFlipZ k * quarterZ)ᴴ) *
    kakCore (Real.pi / 4) y 0 * ((1 : CMatrix Qubit Qubit) ⊗ₖ (qubitFlipZ j * quarterZ))

private def oppositeBareGate (x y θ φ ei eo : ℝ) : Gate :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ (qubitFlipX eo * pauliRotor φ pauliZ * cyclicPaulis)ᴴ) *
    kakCore x y 0 * ((1 : CMatrix Qubit Qubit) ⊗ₖ (qubitFlipX ei * pauliRotor θ pauliZ * cyclicPaulis))

private theorem realize_biased_bare_gate (y j k l : ℝ)
    (hj : IsSign j) (hk : IsSign k) (hl : IsSign l) :
    let C := Real.cos (2 * y)
    let S := Real.sin (2 * y)
    ∃ steps : List RealizedPauliStep,
      stepProduct steps = localLiftA (biasedBareGate y j k l) ∧
      steps.map RealizedPauliStep.step = axialBiasedSteps C S j k l ∧
      steps.reverse.map RealizedPauliStep.adjStep = axialBiasedAdjSteps C S j k l := by
  let π₄ := Real.pi / 4
  let steps := [RealizedPauliStep.spin (0, 0, 3) π₄, RealizedPauliStep.flip (0, 0, 3) j hj,
    RealizedPauliStep.spin (2, 0, 2) y, RealizedPauliStep.spin (1, 0, 1) π₄,
    RealizedPauliStep.flip (0, 0, 1) l hl, RealizedPauliStep.flip (0, 0, 3) k hk,
    RealizedPauliStep.spin (0, 0, 3) (-π₄)]
  have hπ : 2 * π₄ = Real.pi / 2 := by dsimp [π₄]; ring
  have hπ' : 2 * -π₄ = -(Real.pi / 2) := by rw [mul_neg, hπ]
  refine ⟨steps, ?_, ?_, ?_⟩
  · have hsplit (X Y : CMatrix Qubit Qubit) :
        (1 : CMatrix Qubit Qubit) ⊗ₖ (X * Y) = (1 ⊗ₖ X) * (1 ⊗ₖ Y) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [steps, stepProduct_cons, RealizedPauliStep.spin, RealizedPauliStep.flip,
      show stepProduct [] = 1 from rfl, Matrix.one_mul, biasedBareGate, core_rotor_two_angles,
      Matrix.conjTranspose_mul, (qubitFlipX_herm _).eq, (qubitFlipZ_herm _).eq,
      quarterZ, pauliRotor_adjoint _ _ pauliZ_herm, hsplit, ← localLiftA_mul,
      lift_z_flip, (lift_x_flip _).1, (lift_mediator_rotor _ _).1, liftA_rotor]
    simp [pauliString, pauli4, pauliI, Matrix.mul_assoc, π₄]
  · simp [steps, RealizedPauliStep.spin, RealizedPauliStep.flip, axialBiasedSteps,
      axialBiasedStepsData, CartanStep.leanStep, hπ, hπ']
  · simp [steps, RealizedPauliStep.spin, RealizedPauliStep.flip, axialBiasedAdjSteps,
      axialBiasedAdjStepsData, CartanStep.leanStep, hπ, hπ']

private theorem realize_opposite_bare_gate (x y θ φ ei eo : ℝ)
    (hi : IsSign ei) (ho : IsSign eo) :
    let E := Real.cos (2 * x)
    let U := Real.sin (2 * x)
    let F := Real.cos (2 * y)
    let V := Real.sin (2 * y)
    let c := Real.cos (2 * θ)
    let s := Real.sin (2 * θ)
    let d := Real.cos (2 * φ)
    let t := Real.sin (2 * φ)
    ∃ steps : List RealizedPauliStep,
      stepProduct steps = localLiftB (oppositeBareGate x y θ φ ei eo) ∧
      steps.map RealizedPauliStep.step = oppositeSteps E U F V c s d t ei eo ∧
      steps.reverse.map RealizedPauliStep.adjStep = oppositeAdjSteps E U F V c s d t ei eo := by
  let π₄ := Real.pi / 4
  let steps := [RealizedPauliStep.spin (0, 0, 3) π₄, RealizedPauliStep.spin (0, 0, 1) π₄,
    RealizedPauliStep.spin (0, 0, 3) θ, RealizedPauliStep.flip (0, 0, 1) ei hi,
    RealizedPauliStep.spin (0, 2, 2) y, RealizedPauliStep.spin (0, 1, 1) x,
    RealizedPauliStep.flip (0, 0, 1) eo ho, RealizedPauliStep.spin (0, 0, 3) (-φ),
    RealizedPauliStep.spin (0, 0, 1) (-π₄), RealizedPauliStep.spin (0, 0, 3) (-π₄)]
  have hπ : 2 * π₄ = Real.pi / 2 := by dsimp [π₄]; ring
  have hπ' : 2 * -π₄ = -(Real.pi / 2) := by rw [mul_neg, hπ]
  refine ⟨steps, ?_, ?_, ?_⟩
  · have hsplit (X Y : CMatrix Qubit Qubit) :
        (1 : CMatrix Qubit Qubit) ⊗ₖ (X * Y) = (1 ⊗ₖ X) * (1 ⊗ₖ Y) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [steps, stepProduct_cons, RealizedPauliStep.spin, RealizedPauliStep.flip,
      show stepProduct [] = 1 from rfl, Matrix.one_mul, oppositeBareGate, core_rotor_two_angles,
      Matrix.conjTranspose_mul, (qubitFlipX_herm _).eq, cyclicPaulis, quarterZ, quarterX,
      pauliRotor_adjoint _ _ pauliZ_herm, pauliRotor_adjoint _ _ pauliX_herm, hsplit, ← localLiftB_mul,
      (lift_x_flip _).2, (lift_mediator_rotor _ _).2, liftB_rotor]
    simp [pauliString, pauli4, pauliI, Matrix.mul_assoc, π₄]
  · simp [steps, RealizedPauliStep.spin, RealizedPauliStep.flip, oppositeSteps, oppositeStepsData,
      CartanStep.leanStep, hπ, hπ', mul_neg, Complex.ofReal_neg]
  · simp [steps, RealizedPauliStep.spin, RealizedPauliStep.flip, oppositeAdjSteps, oppositeAdjStepsData,
      CartanStep.leanStep, hπ, hπ', mul_neg, Complex.ofReal_neg]


open private TwoAngleKak.θ TwoAngleKak.cx TwoAngleKak.UA TwoAngleKak.UM TwoAngleKak.VM
  TwoAngleKak.uA TwoAngleKak.uM TwoAngleKak.vA TwoAngleKak.vM TwoAngleKak.cy_pos
  TwoAngleKak.cy_le TwoAngleKak.cx_le TwoAngleKak.sin_x_pos TwoAngleKak.sin_y_pos
  TwoAngleKak.diagonal_frames_for TwoAngleKak.identity_axis_test
  cartanGate axisX axisX_norm axisZ_norm unit_axes_of_common_perp
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open private inputAxis_norm diagonal_word_trace_tests
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private framed_annihilation framedAlphabet framedAlphabet_adjoint rotation_inverse_vec
  sign_square
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete
open private adj_matter_axis correlationAxis correlation_axis_of_bias_weight sign_of_unit_scaling
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Finish
open private unit_eq_sign_e0 from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem smul_unitary_gate (u : ℂ) (hu : star u * u = 1) (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    (u • U)ᴴ * (u • U) = 1 ∧ (u • U) * (u • U)ᴴ = 1 := by
  have h : u * star u = 1 := (mul_comm _ _).trans hu
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU.1, hU.2,
    smul_smul, hu, h, one_smul, and_self]

private theorem transport_cartan_gate (G : TwoAngleKak) (R IN OUT : CMatrix Qubit Qubit)
    (u v : ℂ) (hu : star u * u = 1) (hv : star v * v = 1)
    (hIN : TwoAngleKak.VM G * Rᴴ = u • IN)
    (hOUT : R * TwoAngleKak.UM G = v • OUT) :
    ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (unitaryConjugate ((1 : CMatrix Qubit Qubit) ⊗ₖ R) (TwoAngleKak.gate G) =
        (U ⊗ₖ (1 : CMatrix Qubit Qubit)) *
          (((1 : CMatrix Qubit Qubit) ⊗ₖ OUT) * kakCore (TwoAngleKak.cx G) (TwoAngleKak.cy G) 0 *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ IN)) *
          (TwoAngleKak.VA G ⊗ₖ (1 : CMatrix Qubit Qubit))) ∧
      unitaryConjugate Uᴴ pauliZ = unitaryConjugate (TwoAngleKak.UA G)ᴴ pauliZ := by
  let ζ := Complex.exp (Complex.I * (TwoAngleKak.θ G : ℂ)) * (v * u)
  have hζScalar : star ζ * ζ = 1 := unit_phase_mul (unit_phase _) (unit_phase_mul hv hu)
  have hζ := smul_unitary_gate ζ hζScalar _
    (TwoAngleKak.uA G)
  refine ⟨ζ • TwoAngleKak.UA G, hζ.1, hζ.2, ?_, ?_⟩
  ·
    simp only [unitaryConjugate, TwoAngleKak.gate, cartanGate, Matrix.mul_smul, Matrix.smul_mul,
      kronecker_conjTranspose, Matrix.conjTranspose_one]
    rw [← Matrix.mul_assoc (1 ⊗ₖ R), ← Matrix.mul_assoc (1 ⊗ₖ R), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_assoc (_ * kakCore _ _ 0), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hIN, hOUT]
    simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show ζ = Complex.exp (Complex.I * (TwoAngleKak.θ G : ℂ)) * (u * v) by
      dsimp only [ζ]; rw [mul_comm v u]]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (TwoAngleKak.UA G ⊗ₖ (1 : CMatrix Qubit Qubit)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  · have h : ζ * star ζ = 1 := (mul_comm _ _).trans hζScalar
    simp only [unitaryConjugate, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_star, h, one_smul]

private theorem mediator_conjugation_of_bloch (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (p q : Fin 3 → ℝ) (s : ℝ)
    (h : (blochRot U).mulVec p = s • q) :
    unitaryConjugate U (pauliVec p) = (s : ℂ) • pauliVec q := by
  rw [unitaryConjugate, conj_pauliVec_eq_blochRot U hU, h, pauliVec_smul]

private theorem cartan_axes_after_rotation (R : CMatrix Qubit Qubit)
    (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1) (u v : Fin 3 → ℝ)
    (hu : (blochRot R).mulVec u = axisZ) (hY : (blochRot R).mulVec axisY = axisY)
    (hn : normSq3 v = 1) (hvY : dot3 axisY v = 0) (hv : dot3 u v = 0) :
    ∃ s : ℝ, IsSign s ∧ (blochRot R).mulVec v = s • axisX := by
  let w := (blochRot R).mulVec v
  have hw : normSq3 w = 1 := (blochRot_dot R hR v v).trans hn
  have hy := (blochRot_dot R hR axisY v).trans hvY
  have hz := (blochRot_dot R hR u v).trans hv
  rw [hY] at hy
  rw [hu] at hz
  have hy' : w 1 = 0 := by simpa [axisY, dot3, fin3_vec_2, w] using hy
  have hz' : w 2 = 0 := by simpa [axisZ, dot3, fin3_vec_2, w] using hz
  obtain ⟨s, hs, eq⟩ := unit_eq_sign_e0 w hw hy' hz'
  refine ⟨s, hs, eq.trans ?_⟩
  ext j
  rcases fin3_cases j with rfl | rfl | rfl <;> norm_num [axisX, fin3_vec_2]

private theorem cartan_adj_axis_map (U R : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1)
    (p q : Fin 3 → ℝ) (s : ℝ) (hs : IsSign s)
    (he : (blochRot R).mulVec ((blochRot Uᴴ).mulVec q) = s • p) :
    (blochRot (U * Rᴴ)).mulVec p = s • q := by
  have h := unit_mul hR (unitary_adjoint hU)
  have he' : (blochRot (R * Uᴴ)).mulVec q = s • p := by
    rw [blochRot_mul _ _ hR (unitary_adjoint hU), ← Matrix.mulVec_mulVec]
    exact he
  have e := congrArg ((blochRot (R * Uᴴ)ᴴ).mulVec) he'
  change (blochRot (R * Uᴴ)ᴴ).mulVec ((blochRot (R * Uᴴ)).mulVec q) = _ at e
  rw [rotation_inverse_vec h, Matrix.mulVec_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at e
  rcases hs with rfl | rfl
  · simpa only [one_smul] using e.symm
  · simpa only [neg_one_smul, neg_neg] using congrArg Neg.neg e.symm

private theorem cartan_opposite_axes_single_bias
    (a c : ℝ) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 axisY (inputAxis G) = 0 ∧
      (outputAxis G = inputAxis G ∨ outputAxis G = -inputAxis G) ∧
      dot3 axisY (inputAxis H) = 0 ∧ dot3 axisY (outputAxis H) = 0 ∧
      dot3 (inputAxis G) (inputAxis H) = 0 ∧ dot3 (inputAxis G) (outputAxis H) = 0 := by
  have hcG : c ≠ a * 0 := by simpa only [mul_zero] using hc
  have hcH : c ≠ 0 * a := by simpa only [zero_mul] using hc
  have hg' : TwoAngleKak.gate (TwoAngleKak.adj G) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hg
  have hh' : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hh
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hiG : dot3 axisY (inputAxis G) = 0 := (dot_axisZ_eq G axisY).trans
    (TwoAngleKak.diagonal_bias_data G a 0 c hcG (hAnn _ (genByLocal_siteA hg))).2.1
  have hoG := TwoAngleKak.output_axis_orth_shadow G a 0 c hcG (hAnn _ (genByLocal_siteA hg'))
  have hiH : dot3 axisY (inputAxis H) = 0 := (dot_axisZ_eq H axisY).trans
    (TwoAngleKak.diagonal_bias_data H 0 a c hcH (hSwap _ (genByLocal_siteA hh))).2.1
  have hoH := TwoAngleKak.output_axis_orth_shadow H 0 a c hcH (hSwap _ (genByLocal_siteA hh'))
  have across (F K : TwoAngleKak) (hf : TwoAngleKak.gate F ∈ GA) (hk : TwoAngleKak.gate K ∈ GB) :
      dot3 (outputAxis F) (inputAxis K) = 0 := by
    apply TwoAngleKak.identity_axis_test K
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
      (diagonal_word_trace_tests a 0 c hcG F K (hAnn _ (genByLocal_siteA hf))
        (hAnn _ (GenByLocal.mul_siteB hk (genByLocal_siteA hf)))).1
  have hi := across (TwoAngleKak.adj G) H hg' hh
  rw [adj_outputAxis] at hi
  have ho := across (TwoAngleKak.adj G) (TwoAngleKak.adj H) hg' hh'
  rw [adj_outputAxis, adj_inputAxis] at ho
  have hAlign := unit_axes_of_common_perp (inputAxis G) (outputAxis G) (inputAxis H)
    (inputAxis_norm G) (outputAxis_norm G) (by rw [inputAxis_norm]; norm_num) hiG hoG hiH
    (by rw [dot3_swap]; exact hi) (by rw [dot3_swap]; exact across G H hg hh)
  exact ⟨hiG, hAlign, hiH, hoH, hi, ho⟩


set_option maxHeartbeats 1400000 in
private theorem axial_cartan_pair_contradiction
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (G H : TwoAngleKak) (hg : TwoAngleKak.gate G ∈ GA) (hh : TwoAngleKak.gate H ∈ GB)
    (hx : TwoAngleKak.cx G = Real.pi / 4)
    (hy : TwoAngleKak.cy G < Real.pi / 4 ∨
      (TwoAngleKak.cy G = Real.pi / 4 ∧ TwoAngleKak.cy H < Real.pi / 4))
    (e j k : ℝ) (he : IsSign e) (hj : IsSign j) (hk : IsSign k)
    (hVA : (blochRot (TwoAngleKak.VA G)).mulVec axisZ = e • axisX)
    (hVM : (blochRot (TwoAngleKak.VM G)).mulVec axisY = j • axisX)
    (hUM : (blochRot (TwoAngleKak.UM G)).mulVec axisX = k • axisY)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    False := by
  obtain ⟨hgY, hAlign, hhIY, hhOY, hhI, hhO⟩ :=
    cartan_opposite_axes_single_bias a c hc GA GB hAa hBa G H hg hh hAnn
  have hnY : inputAxis G 1 = 0 := by simpa [axisY, dot3, fin3_vec_2] using hgY
  obtain ⟨R, hR, _, hnR, hRP⟩ := exists_real_ry_to_z _ (inputAxis_norm G) hnY
  change (blochRot R).mulVec (inputAxis G) = axisZ at hnR
  have hRY : (blochRot R).mulVec axisY = axisY := by
    apply pauliVec_injective
    rw [← conj_pauliVec_eq_blochRot R hR, pauli_axis_y, hRP]
  obtain ⟨l, hl, hGo⟩ : ∃ l : ℝ, IsSign l ∧ (blochRot R).mulVec (outputAxis G) = l • axisZ := by
    rcases hAlign with eq | eq
    · exact ⟨1, Or.inl rfl, by rw [eq, hnR, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [eq, Matrix.mulVec_neg, hnR, neg_one_smul]⟩
  obtain ⟨ei, hei, hHi⟩ := cartan_axes_after_rotation R hR _ _ hnR hRY (inputAxis_norm H) hhIY hhI
  obtain ⟨eo, heo, hHo⟩ := cartan_axes_after_rotation R hR _ _ hnR hRY (outputAxis_norm H) hhOY hhO
  let VG := TwoAngleKak.VM G * Rᴴ
  let UG := (TwoAngleKak.UM G)ᴴ * Rᴴ
  let VH := TwoAngleKak.VM H * Rᴴ
  let UH := (TwoAngleKak.UM H)ᴴ * Rᴴ
  have hVG := unit_mul (TwoAngleKak.vM G) (unitary_adjoint hR)
  have hUG := unit_mul (unitary_adjoint (TwoAngleKak.uM G)) (unitary_adjoint hR)
  have hVH := unit_mul (TwoAngleKak.vM H) (unitary_adjoint hR)
  have hUH := unit_mul (unitary_adjoint (TwoAngleKak.uM H)) (unitary_adjoint hR)
  have hVGZ : unitaryConjugate VG pauliZ = (1 : ℂ) • pauliZ := by
    rw [← pauli_axis_z]
    apply mediator_conjugation_of_bloch VG hVG
    exact cartan_adj_axis_map (TwoAngleKak.VM G) R (TwoAngleKak.vM G) hR _ _ 1
      (Or.inl rfl) (by rw [one_smul]; exact hnR)
  have hVGY : unitaryConjugate VG pauliY = (j : ℂ) • pauliX := by
    rw [← pauli_axis_y, ← pauli_axis_x]
    apply mediator_conjugation_of_bloch VG hVG
    dsimp only [VG]
    rw [blochRot_mul _ _ (TwoAngleKak.vM G) (unitary_adjoint hR), ← Matrix.mulVec_mulVec]
    nth_rw 1 [← hRY]
    rwa [rotation_inverse_vec hR]
  have hUGY : unitaryConjugate UG pauliY = (k : ℂ) • pauliX := by
    rw [← pauli_axis_y, ← pauli_axis_x]
    apply mediator_conjugation_of_bloch UG hUG
    apply cartan_adj_axis_map _ _ (unitary_adjoint (TwoAngleKak.uM G)) hR _ _ _ hk
    rw [Matrix.conjTranspose_conjTranspose, hUM, Matrix.mulVec_smul, hRY]
  have hUGZ : unitaryConjugate UG pauliZ = (l : ℂ) • pauliZ := by
    rw [← pauli_axis_z]
    apply mediator_conjugation_of_bloch UG hUG
    apply cartan_adj_axis_map _ _ (unitary_adjoint (TwoAngleKak.uM G)) hR _ _ _ hl
    simpa only [Matrix.conjTranspose_conjTranspose, outputAxis] using hGo
  have hVHX : unitaryConjugate VH pauliX = (ei : ℂ) • pauliZ := by
    rw [← pauli_axis_x, ← pauli_axis_z]
    apply mediator_conjugation_of_bloch VH hVH
    exact cartan_adj_axis_map _ _ (TwoAngleKak.vM H) hR _ _ _ hei hHi
  have hUHX : unitaryConjugate UH pauliX = (eo : ℂ) • pauliZ := by
    rw [← pauli_axis_x, ← pauli_axis_z]
    apply mediator_conjugation_of_bloch UH hUH
    apply cartan_adj_axis_map _ _ (unitary_adjoint (TwoAngleKak.uM H)) hR _ _ _ heo
    simpa only [Matrix.conjTranspose_conjTranspose, outputAxis] using hHo
  obtain ⟨u, hu, hGin⟩ := cartan_mediator_on_two_axes VG hVG j 1 hj (Or.inl rfl) hVGY hVGZ
  obtain ⟨v, hv, hGout⟩ := cartan_mediator_on_two_axes UG hUG k l hk hl hUGY hUGZ
  obtain ⟨s, θ, hs, hHin⟩ := cartan_mediator_on_opposite_axis VH hVH ei hei hVHX
  obtain ⟨t, φ, ht, hHout⟩ := cartan_mediator_on_opposite_axis UH hUH eo heo hUHX
  have hGin' : VG = u • (qubitFlipZ j * quarterZ) := by simpa [qubitFlipX] using hGin
  have hGout' : R * TwoAngleKak.UM G = star v • (qubitFlipX l * qubitFlipZ k * quarterZ)ᴴ := by
    simpa only [UG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul]
      using congrArg Matrix.conjTranspose hGout
  have hHout' : R * TwoAngleKak.UM H = star t • (qubitFlipX eo * pauliRotor φ pauliZ * cyclicPaulis)ᴴ := by
    simpa only [UH, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul]
      using congrArg Matrix.conjTranspose hHout
  obtain ⟨UA, hUA₁, hUA₂, hG', _⟩ := transport_cartan_gate G R _ _ u (star v) hu
    (by simpa only [star_star, mul_comm v] using hv) hGin' hGout'
  obtain ⟨UB, hUB₁, hUB₂, hH', hUBAdj⟩ := transport_cartan_gate H R _ _ s (star t) hs
    (by simpa only [star_star, mul_comm t] using ht) hHin hHout'
  have hG'': unitaryConjugate ((1 : CMatrix Qubit Qubit) ⊗ₖ R) (TwoAngleKak.gate G) =
      (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * biasedBareGate (TwoAngleKak.cy G) j k l *
        (TwoAngleKak.VA G ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    simpa only [biasedBareGate, hx] using hG'
  let x := TwoAngleKak.cx H
  let y := TwoAngleKak.cy H
  have hH'': unitaryConjugate ((1 : CMatrix Qubit Qubit) ⊗ₖ R) (TwoAngleKak.gate H) =
      (UB ⊗ₖ (1 : CMatrix Qubit Qubit)) * oppositeBareGate x y θ φ ei eo *
        (TwoAngleKak.VA H ⊗ₖ (1 : CMatrix Qubit Qubit)) := hH'
  obtain ⟨Gs, hgR, hgP, hgAP⟩ := realize_biased_bare_gate (TwoAngleKak.cy G) j k l hj hk hl
  obtain ⟨Hs, hhR, hhP, hhAP⟩ := realize_opposite_bare_gate x y θ φ ei eo hei heo
  have haZ : TwoAngleKak.VA G * pauliZ * (TwoAngleKak.VA G)ᴴ = (e : ℂ) • pauliX := by
    simpa only [unitaryConjugate, pauli_axis_z, pauli_axis_x] using
      mediator_conjugation_of_bloch _ (TwoAngleKak.vA G) axisZ axisX e hVA
  let b := (blochRot (TwoAngleKak.VA H)).mulVec axisZ
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  have hbZ : b 2 = 0 := (TwoAngleKak.diagonal_bias_data H 0 a c
    (by simpa only [zero_mul] using hc) (hSwap _ (genByLocal_siteA hh))).1
  have hb : TwoAngleKak.VA H * pauliZ * (TwoAngleKak.VA H)ᴴ =
      (b 0 : ℂ) • pauliX + (b 1 : ℂ) • pauliY := by
    rw [← pauli_axis_z, conj_pauliVec_eq_blochRot _ (TwoAngleKak.vA H)]
    change pauliVec b = _
    simp [pauliVec, hbZ]
  let β := TwoAngleKak.cy G
  let b' := (blochRot (TwoAngleKak.UA H)ᴴ).mulVec axisZ
  have hhAdj : TwoAngleKak.gate (TwoAngleKak.adj H) ∈ GB := by
    rw [TwoAngleKak.adj_gate]
    exact hBa _ hh
  have hbAdj0 := (TwoAngleKak.diagonal_bias_data (TwoAngleKak.adj H) 0 a c
    (by simpa only [zero_mul] using hc) (hSwap _ (genByLocal_siteA hhAdj))).1
  have hbAdjZ : b' 2 = 0 := by
    have h := congrFun (adj_matter_axis H hbAdj0) 2
    simpa only [hbAdj0, Pi.neg_apply, zero_eq_neg] using h
  have hbAdj : UBᴴ * pauliZ * UB = (b' 0 : ℂ) • pauliX + (b' 1 : ℂ) • pauliY := by
    rw [← show unitaryConjugate UBᴴ pauliZ = UBᴴ * pauliZ * UB by
      simp [unitaryConjugate], hUBAdj, ← pauli_axis_z, unitaryConjugate,
      conj_pauliVec_eq_blochRot _ (unitary_adjoint (TwoAngleKak.uA H))]
    change pauliVec b' = _
    simp [pauliVec, hbAdjZ]
  have hAngles : Real.cos (2 * β) ≠ 0 ∨
      (Real.cos (2 * β) = 0 ∧ Real.sin (2 * β) = 1 ∧ Real.cos (2 * y) ≠ 0) := by
    rcases hy with h | ⟨h, hy'⟩
    · exact Or.inl (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [TwoAngleKak.cy_pos G, Real.pi_pos], by linarith⟩).ne'
    · right
      have hπ : 2 * β = Real.pi / 2 := by dsimp only [β]; rw [h]; ring
      exact ⟨by rw [hπ, Real.cos_pi_div_two], by rw [hπ, Real.sin_pi_div_two],
        (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [TwoAngleKak.cy_pos H, Real.pi_pos], by linarith⟩).ne'⟩
  exact axial_bias_inconsistent_of_realizations a c e (b 0) (b 1) (b' 0) (b' 1)
    (Real.cos (2 * β)) (Real.sin (2 * β)) (Real.cos (2 * x)) (Real.sin (2 * x))
    (Real.cos (2 * y)) (Real.sin (2 * y)) (Real.cos (2 * θ)) (Real.sin (2 * θ))
    (Real.cos (2 * φ)) (Real.sin (2 * φ)) ei eo j k l
    ha.ne' he.ne_zero hAngles (TwoAngleKak.sin_y_pos G).ne' (TwoAngleKak.sin_x_pos H).ne'
    (TwoAngleKak.sin_y_pos H).ne' hei.ne_zero heo.ne_zero hj.ne_zero hk.ne_zero (sign_square hl)
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)
    (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
    _ _ _ _ UA UB _ _ ⟨hUA₁, hUA₂⟩ ⟨hUB₁, hUB₂⟩ (TwoAngleKak.vA G) (TwoAngleKak.vA H)
    hG'' hH'' haZ hb hbAdj Gs Hs hgR hhR hgP hhP hgAP hhAP
    (framedAlphabet 1 R GA) (framedAlphabet 1 R GB) ⟨_, hg, rfl⟩ ⟨_, hh, rfl⟩
    (framedAlphabet_adjoint 1 R GA hAa) (framedAlphabet_adjoint 1 R GB hBa)
    (framed_annihilation 1 1 R ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ hR
      (by rw [blochRot_one, Matrix.one_mulVec]) (by rw [blochRot_one, Matrix.one_mulVec])
      hRY a 0 c GA GB hAnn)

open private kIswap_conj_Z_axes from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open private commute_of_conjugate diagonal_of_commutes_Z
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Complete

/-- The iSWAP core exchanges diagonal factors between matter and mediator. -/
private theorem iswap_core_exchanges_diagonal (D : CMatrix Qubit Qubit)
    (hD : Dᴴ * D = 1) (hZ : unitaryConjugate D pauliZ = pauliZ) :
    let K := kakCore (Real.pi / 4) (Real.pi / 4) 0
    let I : CMatrix Qubit Qubit := 1
    K * (I ⊗ₖ D) = (D ⊗ₖ I) * K ∧
    K * (D ⊗ₖ I) = (I ⊗ₖ D) * K := by
  let K := kakCore (Real.pi / 4) (Real.pi / 4) 0
  let I : CMatrix Qubit Qubit := 1
  have hd := diagonal_of_commutes_Z D (commute_of_conjugate hD hZ)
  let u := (D 0 0 + D 1 1) / 2
  let v := (D 0 0 - D 1 1) / 2
  have hDspan : D = u • I + v • pauliZ := by
    ext i j
    have h := congrFun (congrFun hd i) j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [I, u, v, pauliZ] at h ⊢ <;> first | exact h | ring
  have hk := kakCore_unitary (Real.pi / 4) (Real.pi / 4) 0
  have hK₁ : K * (I ⊗ₖ pauliZ) = (pauliZ ⊗ₖ I) * K :=
    commute_of_conjugate hk.1 kIswap_conj_Z_axes.1
  have hK₂ : K * (pauliZ ⊗ₖ I) = (I ⊗ₖ pauliZ) * K :=
    commute_of_conjugate hk.1 kIswap_conj_Z_axes.2.1
  dsimp only
  change K * (I ⊗ₖ D) = (D ⊗ₖ I) * K ∧ K * (D ⊗ₖ I) = (I ⊗ₖ D) * K
  rw [hDspan]
  simp only [Matrix.kronecker_add, Matrix.add_kronecker, Matrix.kronecker_smul,
    Matrix.smul_kronecker, show I ⊗ₖ I = (1 : Gate) by simp [I],
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hK₁, hK₂, and_self]

private theorem adjoint_ratio_preserves_z (U V : CMatrix Qubit Qubit)
    (hV : Vᴴ * V = 1) (h : unitaryConjugate U pauliZ = unitaryConjugate V pauliZ) :
    unitaryConjugate (Vᴴ * U) pauliZ = pauliZ := by
  rw [unitaryConjugate_mul, h, ← unitaryConjugate_mul, hV]
  simp [unitaryConjugate]

private theorem signed_pauli_z_conjugate
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (x : Fin 3 → ℝ) (h : (blochRot U).mulVec axisZ = x) :
    unitaryConjugate U pauliZ = pauliVec x := by
  rw [← pauli_axis_z, unitaryConjugate, conj_pauliVec_eq_blochRot U hU, h]

set_option maxHeartbeats 1000000 in
private theorem reframe_biased_iswap
    (G : TwoAngleKak) (hx : TwoAngleKak.cx G = Real.pi / 4)
    (hy : TwoAngleKak.cy G = Real.pi / 4)
    (hiY : dot3 axisY (inputAxis G) = 0)
    (hAlign : outputAxis G = inputAxis G ∨ outputAxis G = -inputAxis G) :
    ∃ F : TwoAngleKak, TwoAngleKak.gate F = TwoAngleKak.gate G ∧
      TwoAngleKak.cx F = Real.pi / 4 ∧ TwoAngleKak.cy F = Real.pi / 4 ∧
      (blochRot (TwoAngleKak.VM F)).mulVec axisY = axisX ∧
      (blochRot (TwoAngleKak.UM F)).mulVec axisX = axisY := by
  have hnY : inputAxis G 1 = 0 := by simpa [axisY, dot3, fin3_vec_2] using hiY
  obtain ⟨R, hR, _, hnR, hRP⟩ := exists_real_ry_to_z _ (inputAxis_norm G) hnY
  change (blochRot R).mulVec (inputAxis G) = axisZ at hnR
  have hRY : (blochRot R).mulVec axisY = axisY := by
    apply pauliVec_injective
    rw [← conj_pauliVec_eq_blochRot R hR, pauli_axis_y, hRP]
  obtain ⟨l, hl, hGo⟩ : ∃ l : ℝ, IsSign l ∧ (blochRot R).mulVec (outputAxis G) = l • axisZ := by
    rcases hAlign with eq | eq
    · exact ⟨1, Or.inl rfl, by rw [eq, hnR, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [eq, Matrix.mulVec_neg, hnR, neg_one_smul]⟩
  let P := qubitFlipX l
  let L := P * quarterZ
  let UM := Rᴴ * Lᴴ
  let VM := quarterZ * R
  -- Both residual factors are diagonal and can move onto the matter qubit.
  let D := TwoAngleKak.VM G * VMᴴ
  let E := UMᴴ * TwoAngleKak.UM G
  have hP := qubitFlipX_unit l
  have hL : Lᴴ * L = 1 ∧ L * Lᴴ = 1 := unit_mul hP quarterZ_unit
  have hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1 :=
    unit_mul (unitary_adjoint hR) (unitary_adjoint hL)
  have hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1 := unit_mul quarterZ_unit hR
  have hD := unit_mul (TwoAngleKak.vM G) (unitary_adjoint hVM)
  have hE := unit_mul (unitary_adjoint hUM) (TwoAngleKak.uM G)
  have hPX : unitaryConjugate P pauliX = pauliX := by
    simpa only [P, qubitFlipZ, if_true, Matrix.mul_one, Complex.ofReal_one, one_smul]
      using (pauli_flip_axes 1 l (Or.inl rfl) hl).1
  have hPZ : unitaryConjugate P pauliZ = (l : ℂ) • pauliZ := by
    simpa only [P, qubitFlipZ, if_true, Matrix.mul_one]
      using (pauli_flip_axes 1 l (Or.inl rfl) hl).2
  have hLY : unitaryConjugate L pauliY = pauliX := by
    rw [show L = P * quarterZ from rfl, unitaryConjugate_mul, quarter_axis_actions.1, hPX]
  have hLZ : unitaryConjugate Lᴴ pauliZ = (l : ℂ) • pauliZ := by
    have hs : (l : ℂ) * (l : ℂ) = 1 := by rcases hl with rfl | rfl <;> norm_num
    have hz : unitaryConjugate L pauliZ = (l : ℂ) • pauliZ := by
      rw [show L = P * quarterZ from rfl, unitaryConjugate_mul, quarter_axis_actions.2.1, hPZ]
    have hh : unitaryConjugate Lᴴ ((l : ℂ) • pauliZ) = pauliZ := by
      rw [← hz, ← unitaryConjugate_mul, hL.1]
      simp [unitaryConjugate]
    rw [conjugate_smul] at hh
    calc
      _ = ((l : ℂ) * (l : ℂ)) • unitaryConjugate Lᴴ pauliZ := by rw [hs, one_smul]
      _ = _ := by rw [← smul_smul, hh]
  have hRY' : unitaryConjugate R pauliY = pauliY := hRP
  have hVX : (blochRot VM).mulVec axisY = axisX := by
    apply pauliVec_injective
    rw [← conj_pauliVec_eq_blochRot VM hVM, pauli_axis_y, pauli_axis_x]
    change unitaryConjugate VM pauliY = pauliX
    rw [show VM = quarterZ * R from rfl, unitaryConjugate_mul, hRY', quarter_axis_actions.1]
  have hUY : (blochRot UM).mulVec axisX = axisY := by
    apply pauliVec_injective
    rw [← conj_pauliVec_eq_blochRot UM hUM, pauli_axis_x, pauli_axis_y]
    change unitaryConjugate UM pauliX = pauliY
    have h : unitaryConjugate Rᴴ pauliY = pauliY := by
      nth_rw 1 [← hRY']
      rw [← unitaryConjugate_mul, hR.1]
      simp [unitaryConjugate]
    have hL' : unitaryConjugate Lᴴ pauliX = pauliY := by
      rw [← hLY, ← unitaryConjugate_mul, hL.1]
      simp [unitaryConjugate]
    rw [show UM = Rᴴ * Lᴴ from rfl, unitaryConjugate_mul, hL', h]
  have hDZ : unitaryConjugate D pauliZ = pauliZ := by
    have hNew : unitaryConjugate VMᴴ pauliZ = pauliVec (inputAxis G) := by
      rw [show VMᴴ = Rᴴ * quarterZᴴ by simp [VM], unitaryConjugate_mul]
      have hQ : unitaryConjugate quarterZᴴ pauliZ = pauliZ := by
        nth_rw 1 [← quarter_axis_actions.2.1]
        rw [← unitaryConjugate_mul, quarterZ_unit.1]
        simp [unitaryConjugate]
      rw [hQ, ← pauli_axis_z, unitaryConjugate, conj_pauliVec_eq_blochRot Rᴴ (unitary_adjoint hR),
        ← hnR, rotation_inverse_vec hR]
    simpa only [D, Matrix.conjTranspose_conjTranspose] using
      adjoint_ratio_preserves_z VMᴴ (TwoAngleKak.VM G)ᴴ
      (by simpa using (TwoAngleKak.vM G).2)
      (hNew.trans (signed_pauli_z_conjugate _ (unitary_adjoint (TwoAngleKak.vM G)) _ rfl).symm)
  have hEZ : unitaryConjugate E pauliZ = pauliZ := by
    change unitaryConjugate (UMᴴ * TwoAngleKak.UM G) pauliZ = pauliZ
    apply adjoint_ratio_preserves_z (TwoAngleKak.UM G) UM hUM.1
    rw [signed_pauli_z_conjugate _ (TwoAngleKak.uM G) _ (rfl : _ = outputAxis G)]
    rw [show UM = Rᴴ * Lᴴ from rfl, unitaryConjugate_mul, hLZ, conjugate_smul,
      ← pauli_axis_z, unitaryConjugate, conj_pauliVec_eq_blochRot Rᴴ (unitary_adjoint hR),
      ← pauliVec_smul, ← Matrix.mulVec_smul, ← hGo, rotation_inverse_vec hR]
  let K := kakCore (Real.pi / 4) (Real.pi / 4) 0
  have hDmove : K * ((1 : CMatrix Qubit Qubit) ⊗ₖ D) = (D ⊗ₖ (1 : CMatrix Qubit Qubit)) * K :=
    (iswap_core_exchanges_diagonal D hD.1 hDZ).1
  have hEmove : ((1 : CMatrix Qubit Qubit) ⊗ₖ E) * K = K * (E ⊗ₖ (1 : CMatrix Qubit Qubit)) :=
    (iswap_core_exchanges_diagonal E hE.1 hEZ).2.symm
  let F := TwoAngleKak.mk (TwoAngleKak.θ G) (Real.pi / 4) (Real.pi / 4)
    (TwoAngleKak.UA G * D) UM (E * TwoAngleKak.VA G) VM
    (unit_mul (TwoAngleKak.uA G) hD) hUM (unit_mul hE (TwoAngleKak.vA G)) hVM
    (by positivity) le_rfl le_rfl
  refine ⟨F, ?_, rfl, rfl, hVX, hUY⟩
  have hOut : TwoAngleKak.UM G = UM * E := by
    rw [show E = UMᴴ * TwoAngleKak.UM G from rfl, ← Matrix.mul_assoc, hUM.2, Matrix.one_mul]
  have hIn : TwoAngleKak.VM G = D * VM := by
    rw [show D = TwoAngleKak.VM G * VMᴴ from rfl, Matrix.mul_assoc, hVM.1, Matrix.mul_one]
  simp only [F, TwoAngleKak.gate, cartanGate, hx, hy]
  change _ • (((TwoAngleKak.UA G * D) ⊗ₖ UM) * K * ((E * TwoAngleKak.VA G) ⊗ₖ VM)) =
    _ • ((TwoAngleKak.UA G ⊗ₖ TwoAngleKak.UM G) * K * (TwoAngleKak.VA G ⊗ₖ TwoAngleKak.VM G))
  congr 1
  let I : CMatrix Qubit Qubit := 1
  let A := TwoAngleKak.UA G ⊗ₖ UM
  let B := TwoAngleKak.VA G ⊗ₖ VM
  have hSwap : (I ⊗ₖ D) * (E ⊗ₖ I) = (E ⊗ₖ I) * (I ⊗ₖ D) := by
    simp [I, ← Matrix.mul_kronecker_mul]
  have hMiddle : (D ⊗ₖ I) * K * (E ⊗ₖ I) = (I ⊗ₖ E) * K * (I ⊗ₖ D) := by
    change K * (I ⊗ₖ D) = (D ⊗ₖ I) * K at hDmove
    change (I ⊗ₖ E) * K = K * (E ⊗ₖ I) at hEmove
    rw [← hDmove, hEmove, Matrix.mul_assoc K, Matrix.mul_assoc K, hSwap]
  have h₁ : (TwoAngleKak.UA G * D) ⊗ₖ UM = A * (D ⊗ₖ I) := by
    simp [A, I, ← Matrix.mul_kronecker_mul]
  have h₂ : (E * TwoAngleKak.VA G) ⊗ₖ VM = (E ⊗ₖ I) * B := by
    simp [B, I, ← Matrix.mul_kronecker_mul]
  have h₃ : TwoAngleKak.UA G ⊗ₖ TwoAngleKak.UM G = A * (I ⊗ₖ E) := by
    rw [hOut]
    simp [A, I, ← Matrix.mul_kronecker_mul]
  have h₄ : TwoAngleKak.VA G ⊗ₖ TwoAngleKak.VM G = (I ⊗ₖ D) * B := by
    rw [hIn]
    simp [B, I, ← Matrix.mul_kronecker_mul]
  rw [h₁, h₂, h₃, h₄]
  calc
    _ = A * ((D ⊗ₖ I) * K * (E ⊗ₖ I)) * B := by simp only [Matrix.mul_assoc]
    _ = A * ((I ⊗ₖ E) * K * (I ⊗ₖ D)) * B := by rw [hMiddle]
    _ = _ := by simp only [Matrix.mul_assoc]

set_option maxHeartbeats 900000 in
/-- In single-bias Case 2b an opposite Case C gate forces a Case C gate
on the biased arm to be iSWAP. The three tested words have lengths two,
three and four. -/
theorem caseC_case2b_singleBias_iswap_of_opposite_caseC
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0) (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB) (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU g := by
  rcases caseC_case2b_singleBias_iswap_or_axial a c ha hc GA GB hAu hBu hAa hBa
      g h hg hh hgC hhC hAnn with hi | hAxial
  · exact hi
  obtain ⟨θ, y, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hy, hy', hgEq,
    e, k, j, _, he, hk, hj, _, hZ, hyin, _, hyout⟩ := hAxial
  let G := TwoAngleKak.mk θ (Real.pi / 4) y UA UM VA VM hUA hUM hVA hVM hy hy'.le le_rfl
  change g = TwoAngleKak.gate G at hgEq
  subst g
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h (hBu h hh) hhC 0 a c
    (by simpa only [zero_mul] using hc) (hSwap _ (genByLocal_siteA hh))
  exact False.elim (axial_cartan_pair_contradiction a c ha hc GA GB hAa hBa G H hg hh
    rfl (Or.inl hy') e j k he hj hk hZ hyin hyout hAnn)


set_option maxHeartbeats 800000 in
/-- A biased iSWAP opposite an unbiased Case C gate forces that gate to
be iSWAP under all-word single-bias annihilation. -/
theorem caseC_case2b_singleBias_opposite_iswap
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0) (GA GB : Set Gate)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hAa : ∀ g ∈ GA, gᴴ ∈ GA) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : Gate) (hg : g ∈ GA) (hh : h ∈ GB) (hgI : IsIswapU g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    IsIswapU h := by
  obtain ⟨θ, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hgEq⟩ := hgI
  let G := TwoAngleKak.mk θ (Real.pi / 4) (Real.pi / 4) UA UM VA VM hUA hUM hVA hVM
    (by positivity) le_rfl le_rfl
  change g = TwoAngleKak.gate G at hgEq
  subst g
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSwap
  obtain ⟨H, rfl⟩ := TwoAngleKak.diagonal_frames_for h (hBu h hh) hhC 0 a c
    (by simpa only [zero_mul] using hc) (hSwap _ (genByLocal_siteA hh))
  by_cases hMax : TwoAngleKak.cy H = Real.pi / 4
  · have hx : TwoAngleKak.cx H = Real.pi / 4 :=
      le_antisymm (TwoAngleKak.cx_le H) (hMax ▸ TwoAngleKak.cy_le H)
    exact ⟨TwoAngleKak.θ H, TwoAngleKak.UA H, TwoAngleKak.UM H, TwoAngleKak.VA H,
      TwoAngleKak.VM H, TwoAngleKak.uA H, TwoAngleKak.uM H, TwoAngleKak.vA H,
      TwoAngleKak.vM H, by simp only [TwoAngleKak.gate, cartanGate, hx, hMax]⟩
  have hy' := lt_of_le_of_ne ((TwoAngleKak.cy_le H).trans (TwoAngleKak.cx_le H)) hMax
  obtain ⟨hi, hEq, _, _, _, _⟩ := cartan_opposite_axes_single_bias a c hc GA GB hAa hBa G H hg hh hAnn
  obtain ⟨F, hFG, hx, hy, hVMx, hUMy⟩ := reframe_biased_iswap G rfl rfl hi hEq
  have hF : TwoAngleKak.gate F ∈ GA := by rwa [hFG]
  have hFadj : TwoAngleKak.gate (TwoAngleKak.adj F) ∈ GA := by
    rw [TwoAngleKak.adj_gate]
    exact hAa _ hF
  have hc' : c ≠ a * 0 := by simpa only [mul_zero] using hc
  have hFAnn := hAnn _ (genByLocal_siteA hF)
  have hOutY := TwoAngleKak.output_axis_orth_shadow F a 0 c hc' (hAnn _ (genByLocal_siteA hFadj))
  have hCorr := correlation_axis_of_bias_weight a 0 c ha (by simp) hc' F H hOutY GA GB hF hh hAnn
  let t := (blochRot (TwoAngleKak.VA F)).mulVec axisZ
  have ht₂ : t 2 = 0 := (TwoAngleKak.diagonal_bias_data F a 0 c hc' hFAnn).1
  have hπ : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have he : correlationAxis F = (blochRot (TwoAngleKak.UM F)).mulVec t := by
    unfold correlationAxis
    simp only [hx, hy, hπ, Real.sin_pi_div_two, mul_one]
    congr 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [t, ht₂, fin3_vec_2]
  have ht : t = correlationAxis F 1 • axisX := by
    rw [he, ← hUMy, ← Matrix.mulVec_smul] at hCorr
    have h := congrArg ((blochRot (TwoAngleKak.UM F)ᴴ).mulVec) hCorr
    rw [rotation_inverse_vec (TwoAngleKak.uM F), rotation_inverse_vec (TwoAngleKak.uM F)] at h
    simpa only [he] using h
  have htNorm : normSq3 t = 1 := (blochRot_dot _ (TwoAngleKak.vA F) axisZ axisZ).trans axisZ_norm
  have hxNorm : normSq3 axisX = 1 := by simp [normSq3, dot3, axisX, fin3_vec_2]
  have hs := sign_of_unit_scaling axisX t hxNorm htNorm _ ht
  exact False.elim (axial_cartan_pair_contradiction a c ha hc GA GB hAa hBa F H hF hh
    hx (Or.inr ⟨hy, hy'⟩) _ 1 1 hs (Or.inl rfl) (Or.inl rfl) ht
    (by simpa using hVMx) (by simpa using hUMy) hAnn)

/-- Single-bias PPT when the unbiased alphabet has a Case C gate and every
one of its Case C gates is iSWAP. The biased alphabet is unrestricted. -/
theorem caseC_case2b_singleBias_ppt_of_unbiased_iswap_arm
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0)
    (hPSD : (omegaDiag a 0 c).PosSemidef) (hSep : IsPSDProductSum (omegaDiag a 0 c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSome : ∃ h ∈ GB, ¬ IsCaseAB h)
    (hAll : ∀ h ∈ GB, ¬ IsCaseAB h → IsIswapU h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hAB : ∀ g ∈ GA, IsCaseAB g
  · exact caseC_case2b_ppt_of_biased_caseAB_arm a 0 c ha.le le_rfl
      (by simpa only [mul_zero] using hc) hPSD hSep GA GB hAu hAm hAa hBu hBm hBa
      (Or.inl ⟨ha, hAB⟩) hAnn W hW ρ hρ
  · push_neg at hAB
    obtain ⟨g, hg, hgC⟩ := hAB
    obtain ⟨h, hh, hhC⟩ := hSome
    have hAllA (g : Gate) (hg : g ∈ GA) (hgC : ¬ IsCaseAB g) : IsIswapU g :=
      caseC_case2b_singleBias_iswap_of_opposite_caseC a c ha hc GA GB
        hAu hBu hAa hBa g h hg hh hgC hhC hAnn
    exact iswap_pair_forces_real_ppt a 0 c (Or.inl ha.ne') (Or.inl ha.ne') (Or.inr hc)
      hPSD GA GB hAu hBu hAm hAa hBm hBa hAllA hAll g h hg hh (hAllA g hg hgC)
      (hAll h hh hhC) hAnn W hW ρ hρ

/-- An unbiased alphabet containing a Case C gate suffices for all-word
PPT in the single-bias branch, with no Cartan assumptions on the alphabets. -/
theorem caseC_case2b_singleBias_ppt_of_unbiased_caseC
    (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0)
    (hPSD : (omegaDiag a 0 c).PosSemidef) (hSep : IsPSDProductSum (omegaDiag a 0 c))
    (GA GB : Set Gate)
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAm : ∀ g ∈ GA, ∀ k ∈ GA, g * k ∈ GA) (hAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hBm : ∀ h ∈ GB, ∀ k ∈ GB, h * k ∈ GB) (hBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hSome : ∃ h ∈ GB, ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag a 0 c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · exact caseC_case2b_ppt_of_biased_caseAB_arm a 0 c ha.le le_rfl
      (by simpa only [mul_zero] using hc) hPSD hSep GA GB hAu hAm hAa hBu hBm hBa
      (Or.inl ⟨ha, hA⟩) hAnn W hW ρ hρ
  · push_neg at hA
    obtain ⟨g, hg, hgC⟩ := hA
    obtain ⟨h, hh, hhC⟩ := hSome
    have hgI := caseC_case2b_singleBias_iswap_of_opposite_caseC a c ha hc GA GB
      hAu hBu hAa hBa g h hg hh hgC hhC hAnn
    exact caseC_case2b_singleBias_ppt_of_unbiased_iswap_arm a c ha hc hPSD hSep GA GB
      hAu hAm hAa hBu hBm hBa ⟨h, hh, hhC⟩
      (fun k hk hkC => caseC_case2b_singleBias_opposite_iswap a c ha hc GA GB
        hBu hAa hBa g k hg hk hgI hkC hAnn) hAnn W hW ρ hρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Unconditional
