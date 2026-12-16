import SixBirdsQGGR.Continuum.NativeD3SpatialAction

/-!
P5453, original milestone V2.C3.BRACKETS. SOURCE ONLY / UNCOMPILED / UNCREDITED.
The import above is the proposed owning name for frozen P5449; root must supply
that exact frozen source in the scratch import tree. No existing source is edited.

Every bounded measurable geometric multiplier is constructed on each of the
three actual H_M factors of the unchanged completed K_M. Four actual whole-H
isometries give a finite bound 2*C, not the unproved sharp C bound. Their aux
signs cancel on EVERY auxiliary vector. Pure-tensor return plus actual tensor
and completion extensionality gives full-K covariance under P5449's action.
No norm/covariance endpoint is an assumed record field, and no carrier is added.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal TensorProduct InnerProductSpace ComplexConjugate Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3FactorCovariance
open C2GlobalSphere C2GlobalNativeSampling C2D3CompletedFieldReturn
open C3NativeD3SpatialAction

/-! Construct the four scalar phases from the actual bounded geometric a. -/

def unitPhase (r : ℝ) : ℂ := (r : ℂ) + (Real.sqrt (1-r^2) : ℂ) * Complex.I

theorem unitPhase_continuous : Continuous unitPhase :=
  Complex.continuous_ofReal.add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_id.pow 2)).sqrt)).mul
      continuous_const)

theorem unitPhase_norm (r : ℝ) (hr : |r| ≤ 1) : ‖unitPhase r‖ = 1 := by
  have hp : 0 ≤ (1-r)*(1+r) := mul_nonneg
    (by linarith [(abs_le.mp hr).2]) (by linarith [(abs_le.mp hr).1])
  have hs : 0 ≤ 1-r^2 := by nlinarith
  have hn : ‖unitPhase r‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [unitPhase]
    rw [Complex.normSq_add_mul_I, Real.sq_sqrt hs]
    ring
  nlinarith [norm_nonneg (unitPhase r)]

theorem unitPhase_add_star (r : ℝ) : unitPhase r + star (unitPhase r) = 2*(r : ℂ) := by
  apply Complex.ext <;> simp (config := {congrConsts := false}) [unitPhase] <;> ring

def normalizedPart (a : FullTarget → ℂ) (C : ℝ) (imaginary : Bool)
    (x : FullTarget) : ℝ := if imaginary then (a x).im / C else (a x).re / C

theorem normalizedPart_measurable (a : FullTarget → ℂ) (ha : Measurable a)
    (C : ℝ) (imaginary : Bool) : Measurable (normalizedPart a C imaginary) := by
  cases imaginary
  · exact (Complex.continuous_re.measurable.comp ha).div_const C
  · exact (Complex.continuous_im.measurable.comp ha).div_const C

theorem normalizedPart_bound (a : FullTarget → ℂ) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (imaginary : Bool) (x : FullTarget) :
    |normalizedPart a C imaginary x| ≤ 1 := by
  have hre : |(a x).re| ≤ C := (Complex.abs_re_le_norm _).trans (haC x)
  have him : |(a x).im| ≤ C := (Complex.abs_im_le_norm _).trans (haC x)
  cases imaginary
  · simpa (config := {congrConsts := false}) [normalizedPart, abs_div, abs_of_pos hC] using (div_le_one hC).mpr hre
  · simpa (config := {congrConsts := false}) [normalizedPart, abs_div, abs_of_pos hC] using (div_le_one hC).mpr him

def phaseFn (a : FullTarget → ℂ) (C : ℝ) (imaginary negative : Bool)
    (x : FullTarget) : ℂ :=
  if negative then star (unitPhase (normalizedPart a C imaginary x))
  else unitPhase (normalizedPart a C imaginary x)

theorem phaseFn_measurable (a : FullTarget → ℂ) (ha : Measurable a)
    (C : ℝ) (imaginary negative : Bool) : Measurable (phaseFn a C imaginary negative) := by
  have hp := unitPhase_continuous.measurable.comp (normalizedPart_measurable a ha C imaginary)
  cases negative
  · exact hp
  · exact Complex.continuous_conj.measurable.comp hp

theorem phaseFn_norm (a : FullTarget → ℂ) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (imaginary negative : Bool) (x : FullTarget) :
    ‖phaseFn a C imaginary negative x‖ = 1 := by
  have hn := unitPhase_norm _ (normalizedPart_bound a C hC haC imaginary x)
  cases negative <;> simpa (config := {congrConsts := false}) [phaseFn] using hn

def halfBound (C : ℝ) : ℂ := ((C/2 : ℝ) : ℂ)

theorem scalar_phase_decomposition (a : FullTarget → ℂ) (C : ℝ) (hC : 0 < C)
    (x : FullTarget) :
    halfBound C * (phaseFn a C false false x + phaseFn a C false true x) +
      (halfBound C * Complex.I) * (phaseFn a C true false x + phaseFn a C true true x) =
      a x := by
  simp (config := {congrConsts := false}) only [phaseFn, if_false, if_true, unitPhase_add_star, normalizedPart]
  apply Complex.ext <;> simp (config := {congrConsts := false}) [halfBound, unitPhase] <;> field_simp [hC.ne'] <;> ring

/-! Actual bulk and whole-mode isometries. These take only pointwise unit
phases, not a supplied tensor norm or geometric covariance premise. -/

def bulkPhase (M : ℝ) (hM : 0 < M) (u : FullTarget → ℂ)
    (hu : Measurable u) (hu1 : ∀ x, ‖u x‖ = 1) :
    C2NativeLocalizedQuantum.Bulk M hM →ₗᵢ[ℂ] C2NativeLocalizedQuantum.Bulk M hM where
  toLinearMap := (bulkMultiplier M hM u hu 1 (by norm_num) (fun x => (hu1 x).le)).toLinearMap
  norm_map' f := by
    have he : eLpNorm (fun x => bulkMultiplier M hM u hu 1 (by norm_num)
        (fun x => (hu1 x).le) f x) 2 (nativeMeasure M hM) =
        eLpNorm (fun x => f x) 2 (nativeMeasure M hM) := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [bulkMultiplier_ae M hM u hu 1 (by norm_num)
        (fun x => (hu1 x).le) f] with x hx
      exact (congrArg norm hx).trans (by rw [norm_mul, hu1, one_mul])
    exact congrArg ENNReal.toReal he

theorem bulkPhase_ae (M : ℝ) (hM : 0 < M) (u : FullTarget → ℂ)
    (hu : Measurable u) (hu1 : ∀ x, ‖u x‖ = 1)
    (f : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkPhase M hM u hu hu1 f =ᵐ[nativeMeasure M hM] fun x => u x * f x :=
  bulkMultiplier_ae M hM u hu 1 (by norm_num) (fun x => (hu1 x).le) f

/-- The negative phase uses -identity on the ENTIRE old Aux register.
Its positive partner uses identity, so each paired sum kills Aux exactly. -/
def phaseMode (M : ℝ) (hM : 0 < M) (u : FullTarget → ℂ)
    (hu : Measurable u) (hu1 : ∀ x, ‖u x‖ = 1) (negativeAux : Bool) :
    H M hM →ₗᵢ[ℂ] H M hM := by
  let L : H M hM →ₗ[ℂ] H M hM :=
    { toFun f := WithLp.toLp 2
        (bulkPhase M hM u hu hu1 (WithLp.ofLp f).1,
          if negativeAux then -(WithLp.ofLp f).2 else (WithLp.ofLp f).2)
      map_add' := by
        intro f g
        cases negativeAux
        · change WithLp.toLp 2
            (bulkPhase M hM u hu hu1 ((WithLp.ofLp f).1 + (WithLp.ofLp g).1),
              (WithLp.ofLp f).2 + (WithLp.ofLp g).2) =
            WithLp.toLp 2
            (bulkPhase M hM u hu hu1 (WithLp.ofLp f).1 +
              bulkPhase M hM u hu hu1 (WithLp.ofLp g).1,
              (WithLp.ofLp f).2 + (WithLp.ofLp g).2)
          rw [map_add]
        · change WithLp.toLp 2
            (bulkPhase M hM u hu hu1 ((WithLp.ofLp f).1 + (WithLp.ofLp g).1),
              -((WithLp.ofLp f).2 + (WithLp.ofLp g).2)) =
            WithLp.toLp 2
            (bulkPhase M hM u hu hu1 (WithLp.ofLp f).1 +
              bulkPhase M hM u hu hu1 (WithLp.ofLp g).1,
              -(WithLp.ofLp f).2 + -(WithLp.ofLp g).2)
          rw [map_add, neg_add]
      map_smul' := by
        intro c f
        cases negativeAux
        · change WithLp.toLp 2
            (bulkPhase M hM u hu hu1 (c • (WithLp.ofLp f).1), c • (WithLp.ofLp f).2) =
            WithLp.toLp 2 (c • bulkPhase M hM u hu hu1 (WithLp.ofLp f).1,
              c • (WithLp.ofLp f).2)
          rw [map_smul]
        · change WithLp.toLp 2
            (bulkPhase M hM u hu hu1 (c • (WithLp.ofLp f).1), -(c • (WithLp.ofLp f).2)) =
            WithLp.toLp 2 (c • bulkPhase M hM u hu hu1 (WithLp.ofLp f).1,
              c • (-(WithLp.ofLp f).2))
          rw [map_smul, smul_neg] }
  exact L.isometryOfInner (by
    intro f g
    cases negativeAux <;>
      simp (config := {congrConsts := false}) [L, WithLp.prod_inner_apply, (bulkPhase M hM u hu hu1).inner_map_map])

def geometricPhase (M : ℝ) (hM : 0 < M) (a : FullTarget → ℂ) (ha : Measurable a)
    (C : ℝ) (hC : 0 < C) (haC : ∀ x, ‖a x‖ ≤ C) (imaginary negative : Bool) :
    H M hM →ₗᵢ[ℂ] H M hM :=
  phaseMode M hM (phaseFn a C imaginary negative)
    (phaseFn_measurable a ha C imaginary negative)
    (phaseFn_norm a C hC haC imaginary negative) negative

private theorem lp_pair_ae (M : ℝ) (hM : 0 < M)
    (u v : C2NativeLocalizedQuantum.Bulk M hM) (f g : FullTarget → ℂ)
    (hu : u =ᵐ[nativeMeasure M hM] f) (hv : v =ᵐ[nativeMeasure M hM] g) (c : ℂ) :
    c • (u+v) =ᵐ[nativeMeasure M hM] fun x => c * (f x + g x) := by
  exact (Lp.coeFn_smul c (u+v)).trans
    (((Lp.coeFn_add u v).trans (hu.add hv)).const_smul c)

theorem bulk_phase_decomposition (M : ℝ) (hM : 0 < M)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (f : C2NativeLocalizedQuantum.Bulk M hM) :
    halfBound C •
      (bulkPhase M hM (phaseFn a C false false) (phaseFn_measurable a ha C false false)
        (phaseFn_norm a C hC haC false false) f +
       bulkPhase M hM (phaseFn a C false true) (phaseFn_measurable a ha C false true)
        (phaseFn_norm a C hC haC false true) f) +
    (halfBound C * Complex.I) •
      (bulkPhase M hM (phaseFn a C true false) (phaseFn_measurable a ha C true false)
        (phaseFn_norm a C hC haC true false) f +
       bulkPhase M hM (phaseFn a C true true) (phaseFn_measurable a ha C true true)
        (phaseFn_norm a C hC haC true true) f) =
    bulkMultiplier M hM a ha C hC.le haC f := by
  apply Lp.ext
  have h00 := bulkPhase_ae M hM (phaseFn a C false false)
    (phaseFn_measurable a ha C false false) (phaseFn_norm a C hC haC false false) f
  have h01 := bulkPhase_ae M hM (phaseFn a C false true)
    (phaseFn_measurable a ha C false true) (phaseFn_norm a C hC haC false true) f
  have h10 := bulkPhase_ae M hM (phaseFn a C true false)
    (phaseFn_measurable a ha C true false) (phaseFn_norm a C hC haC true false) f
  have h11 := bulkPhase_ae M hM (phaseFn a C true true)
    (phaseFn_measurable a ha C true true) (phaseFn_norm a C hC haC true true) f
  have hR := lp_pair_ae M hM _ _ _ _ h00 h01 (halfBound C)
  have hI := lp_pair_ae M hM _ _ _ _ h10 h11 (halfBound C * Complex.I)
  filter_upwards [(Lp.coeFn_add _ _).trans (hR.add hI),
    bulkMultiplier_ae M hM a ha C hC.le haC f] with x hx hy
  rw [hx, hy]
  simp (config := {congrConsts := false}) only [Pi.add_apply]
  have he := scalar_phase_decomposition a C hC x
  calc
    _ = (halfBound C * (phaseFn a C false false x + phaseFn a C false true x) +
        (halfBound C * Complex.I) * (phaseFn a C true false x + phaseFn a C true true x)) * f x := by ring
    _ = _ := by rw [he]

/-- This is literal equality with P5449's original zero-on-all-Aux multiplier. -/
theorem mode_phase_decomposition (M : ℝ) (hM : 0 < M)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (f : H M hM) :
    halfBound C • (geometricPhase M hM a ha C hC haC false false f +
      geometricPhase M hM a ha C hC haC false true f) +
    (halfBound C * Complex.I) • (geometricPhase M hM a ha C hC haC true false f +
      geometricPhase M hM a ha C hC haC true true f) =
      modeMultiplier M hM a ha C hC.le haC f := by
  change WithLp.toLp 2
    (halfBound C •
      (bulkPhase M hM _ _ _ (WithLp.ofLp f).1 + bulkPhase M hM _ _ _ (WithLp.ofLp f).1) +
      (halfBound C * Complex.I) •
      (bulkPhase M hM _ _ _ (WithLp.ofLp f).1 + bulkPhase M hM _ _ _ (WithLp.ofLp f).1),
      halfBound C • ((WithLp.ofLp f).2 + -(WithLp.ofLp f).2) +
      (halfBound C * Complex.I) • ((WithLp.ofLp f).2 + -(WithLp.ofLp f).2)) = _
  rw [bulk_phase_decomposition M hM a ha C hC haC]
  simp (config := {congrConsts := false}) only [add_neg_cancel, smul_zero, add_zero]
  rfl

/-! Tensor extension and uniqueness on the actual completed carrier. -/

def selectFactor {E : Type*} (j : Fin 3) (b c d : E) : E := ![b,c,d] j

def insertFactor (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : InternalHilbert) (b c d z : H M hM) : K M hM :=
  if j = 0 then C2CompletedHilbertTensor.pure a z c d
  else if j = 1 then C2CompletedHilbertTensor.pure a b z d
  else C2CompletedHilbertTensor.pure a b c z

def insertionLinear (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : InternalHilbert) (b c d : H M hM) : H M hM →ₗ[ℂ] K M hM where
  toFun := insertFactor M hM j a b c d
  map_add' z w := by
    fin_cases j <;>
      simp (config := {congrConsts := false}) [insertFactor, C2CompletedHilbertTensor.pure,
        TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
  map_smul' r z := by
    fin_cases j <;>
      simp (config := {congrConsts := false}) [insertFactor, C2CompletedHilbertTensor.pure,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        UniformSpace.Completion.coe_smul, map_smul]

def factorIsometry (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (V : H M hM →ₗᵢ[ℂ] H M hM) : K M hM →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (if j=0 then V else LinearIsometry.id)
    (if j=1 then V else LinearIsometry.id)
    (if j=2 then V else LinearIsometry.id)

theorem factorIsometry_pure (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (V : H M hM →ₗᵢ[ℂ] H M hM) (a : InternalHilbert) (b c d : H M hM) :
    factorIsometry M hM j V (C2CompletedHilbertTensor.pure a b c d) =
      insertionLinear M hM j a b c d (V (selectFactor j b c d)) := by
  fin_cases j <;> simp (config := {congrConsts := false}) [factorIsometry, insertionLinear, insertFactor, selectFactor,
    C2CompletedHilbertTensor.completedMap_pure]

/-- Bounded-map equality is earned from actual algebraic tensor extensionality
and completion density; no finite-code density premise is used. -/
theorem completed_operator_ext (M : ℝ) (hM : 0 < M)
    (L R : K M hM →L[ℂ] K M hM)
    (hpure : ∀ (a : InternalHilbert) (b c d : H M hM),
      L (C2CompletedHilbertTensor.pure a b c d) =
        R (C2CompletedHilbertTensor.pure a b c d)) : L = R := by
  let J : C2CompletedHilbertTensor.Algebraic InternalHilbert (H M hM) (H M hM) (H M hM)
      →L[ℂ] K M hM := UniformSpace.Completion.toComplL
  have halg : L.toLinearMap.comp J.toLinearMap = R.toLinearMap.comp J.toLinearMap := by
    apply TensorProduct.ext_fourfold
    intro a b c d
    exact hpure a b c d
  ext x
  refine UniformSpace.Completion.induction_on x (isClosed_eq L.continuous R.continuous) ?_
  intro y
  exact congrArg (fun T => T y) halg

/-- An actual full-K operator, defined by four completed isometry lifts. -/
def factorMultiplier (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) : K M hM →L[ℂ] K M hM :=
  halfBound C •
    ((factorIsometry M hM j (geometricPhase M hM a ha C hC haC false false)).toContinuousLinearMap +
     (factorIsometry M hM j (geometricPhase M hM a ha C hC haC false true)).toContinuousLinearMap) +
  (halfBound C * Complex.I) •
    ((factorIsometry M hM j (geometricPhase M hM a ha C hC haC true false)).toContinuousLinearMap +
     (factorIsometry M hM j (geometricPhase M hM a ha C hC haC true true)).toContinuousLinearMap)

theorem factorMultiplier_pure (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (v : InternalHilbert) (b c d : H M hM) :
    factorMultiplier M hM j a ha C hC haC (C2CompletedHilbertTensor.pure v b c d) =
      insertionLinear M hM j v b c d
        (modeMultiplier M hM a ha C hC.le haC (selectFactor j b c d)) := by
  simpa (config := {congrConsts := false}) only [factorMultiplier, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, factorIsometry_pure, map_add, map_smul] using
    congrArg (insertionLinear M hM j v b c d)
      (mode_phase_decomposition M hM a ha C hC haC (selectFactor j b c d))

private theorem four_isometry_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (P Q R S : E →ₗᵢ[ℂ] E) (k l : ℂ) (x : E) :
    ‖(k • (P.toContinuousLinearMap + Q.toContinuousLinearMap) +
      l • (R.toContinuousLinearMap + S.toContinuousLinearMap)) x‖ ≤
      (2*‖k‖+2*‖l‖)*‖x‖ := by
  change ‖k • (P x+Q x)+l • (R x+S x)‖ ≤ _
  calc
    _ ≤ ‖k‖*(‖P x‖+‖Q x‖)+‖l‖*(‖R x‖+‖S x‖) := by
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
        (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)))
    _ = _ := by rw [P.norm_map, Q.norm_map, R.norm_map, S.norm_map]; ring

theorem factorMultiplier_apply_bound (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (x : K M hM) :
    ‖factorMultiplier M hM j a ha C hC haC x‖ ≤ (2*C)*‖x‖ := by
  have hc : ‖halfBound C‖ = C/2 := by
    simp (config := {congrConsts := false}) [halfBound, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC,
      abs_of_pos (half_pos hC)]
  have hci : ‖halfBound C * Complex.I‖ = C/2 := by rw [norm_mul, hc]; simp (config := {congrConsts := false})
  have hb := four_isometry_bound
    (factorIsometry M hM j (geometricPhase M hM a ha C hC haC false false))
    (factorIsometry M hM j (geometricPhase M hM a ha C hC haC false true))
    (factorIsometry M hM j (geometricPhase M hM a ha C hC haC true false))
    (factorIsometry M hM j (geometricPhase M hM a ha C hC haC true true))
    (halfBound C) (halfBound C * Complex.I) x
  have he : 2*‖halfBound C‖+2*‖halfBound C * Complex.I‖ = 2*C := by rw [hc, hci]; ring
  exact hb.trans_eq (congrArg (fun d : ℝ => d*‖x‖) he)

/-- The earned bound is 2*C. No sharp C bound is asserted. -/
theorem factorMultiplier_norm_bound (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) :
    ‖factorMultiplier M hM j a ha C hC haC‖ ≤ 2*C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (factorMultiplier_apply_bound M hM j a ha C hC haC)

theorem factorMultiplier_unique (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (L : K M hM →L[ℂ] K M hM)
    (hL : ∀ (v : InternalHilbert) (b c d : H M hM),
      L (C2CompletedHilbertTensor.pure v b c d) = insertionLinear M hM j v b c d
        (modeMultiplier M hM a ha C hC.le haC (selectFactor j b c d))) :
    L = factorMultiplier M hM j a ha C hC haC := by
  apply completed_operator_ext
  intro v b c d
  rw [hL, factorMultiplier_pure]

private theorem modeMultiplier_bound_independent (M : ℝ) (hM : 0 < M)
    (a : FullTarget → ℂ) (ha : Measurable a) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (haC : ∀ x, ‖a x‖ ≤ C) (haD : ∀ x, ‖a x‖ ≤ D) :
    modeMultiplier M hM a ha C hC.le haC = modeMultiplier M hM a ha D hD.le haD := by
  have hb : bulkMultiplier M hM a ha C hC.le haC = bulkMultiplier M hM a ha D hD.le haD := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (bulkMultiplier_ae M hM a ha C hC.le haC f).trans
      (bulkMultiplier_ae M hM a ha D hD.le haD f).symm
  apply ContinuousLinearMap.ext
  intro f
  change C2NativeLocalizedQuantum.bulkEmbedding M hM
      (bulkMultiplier M hM a ha C hC.le haC (WithLp.ofLp f).1) =
    C2NativeLocalizedQuantum.bulkEmbedding M hM
      (bulkMultiplier M hM a ha D hD.le haD (WithLp.ofLp f).1)
  rw [hb]

/-- The actual operator is independent of the positive bound and therefore
of the phase representation used to construct its bounded extension. -/
theorem factorMultiplier_bound_independent (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (haC : ∀ x, ‖a x‖ ≤ C) (haD : ∀ x, ‖a x‖ ≤ D) :
    factorMultiplier M hM j a ha C hC haC = factorMultiplier M hM j a ha D hD haD := by
  apply completed_operator_ext
  intro v b c d
  exact (factorMultiplier_pure M hM j a ha C hC haC v b c d).trans
    ((congrArg (insertionLinear M hM j v b c d)
      (congrArg (fun T : H M hM →L[ℂ] H M hM => T (selectFactor j b c d))
        (modeMultiplier_bound_independent M hM a ha C D hC hD haC haD))).trans
      (factorMultiplier_pure M hM j a ha D hD haD v b c d).symm)

theorem modeMultiplier_auxiliary_zero (M : ℝ) (hM : 0 < M)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (u : C2NativeLocalizedQuantum.Aux M hM) :
    modeMultiplier M hM a ha C hC.le haC (WithLp.toLp 2 (0,u)) = 0 := by
  change C2NativeLocalizedQuantum.bulkEmbedding M hM (bulkMultiplier M hM a ha C hC.le haC 0) = 0
  rw [map_zero, map_zero]

/-- Every selected auxiliary vector is annihilated, with arbitrary other
factors. This follows from the intended geometric multiplier convention,
not from deleting auxiliary labels or restricting to the finite code. -/
theorem factorMultiplier_auxiliary_zero (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) (v : InternalHilbert) (b c d : H M hM)
    (u : C2NativeLocalizedQuantum.Aux M hM) :
    factorMultiplier M hM j a ha C hC haC
      (insertFactor M hM j v b c d (WithLp.toLp 2 (0,u))) = 0 := by
  fin_cases j
  · change factorMultiplier M hM 0 a ha C hC haC
        (C2CompletedHilbertTensor.pure v (WithLp.toLp 2 (0,u)) c d) = 0
    rw [factorMultiplier_pure M hM 0 a ha C hC haC v (WithLp.toLp 2 (0,u)) c d]
    change C2CompletedHilbertTensor.pure v (modeMultiplier M hM a ha C hC.le haC (WithLp.toLp 2 (0,u))) c d = 0
    rw [modeMultiplier_auxiliary_zero M hM a ha C hC haC u]
    exact (insertionLinear M hM 0 v b c d).map_zero
  · change factorMultiplier M hM 1 a ha C hC haC
        (C2CompletedHilbertTensor.pure v b (WithLp.toLp 2 (0,u)) d) = 0
    rw [factorMultiplier_pure M hM 1 a ha C hC haC v b (WithLp.toLp 2 (0,u)) d]
    change C2CompletedHilbertTensor.pure v b (modeMultiplier M hM a ha C hC.le haC (WithLp.toLp 2 (0,u))) d = 0
    rw [modeMultiplier_auxiliary_zero M hM a ha C hC haC u]
    exact (insertionLinear M hM 1 v b c d).map_zero
  · change factorMultiplier M hM 2 a ha C hC haC
        (C2CompletedHilbertTensor.pure v b c (WithLp.toLp 2 (0,u))) = 0
    rw [factorMultiplier_pure M hM 2 a ha C hC haC v b c (WithLp.toLp 2 (0,u))]
    change C2CompletedHilbertTensor.pure v b c (modeMultiplier M hM a ha C hC.le haC (WithLp.toLp 2 (0,u))) = 0
    rw [modeMultiplier_auxiliary_zero M hM a ha C hC haC u]
    exact (insertionLinear M hM 2 v b c d).map_zero

/-- Each of the three OLD H factors has actual full-completion geometric
covariance under the actual native half-density field action. -/
theorem full_factor_geometric_covariance (M : ℝ) (hM : 0 < M) (s : ℝ) (j : Fin 3)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 < C)
    (haC : ∀ x, ‖a x‖ ≤ C) :
    (fieldAction M hM s).toContinuousLinearMap.comp (factorMultiplier M hM j a ha C hC haC) =
      (factorMultiplier M hM j (a ∘ phi s) (ha.comp (phi_continuous s).measurable)
        C hC (fun x => haC (phi s x))).comp (fieldAction M hM s).toContinuousLinearMap := by
  apply completed_operator_ext
  intro v b c d
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    factorMultiplier_pure, fieldAction_pure]
  fin_cases j <;>
    simp (config := {congrConsts := false}) [insertionLinear, insertFactor, selectFactor, fieldAction_pure, mode_geometric_covariance]

/-! Positive bounds cover every bounded multiplier, including zero. -/

theorem positive_bound_of_nonnegative (a : FullTarget → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (haB : ∀ x, ‖a x‖ ≤ B) :
    0 < B+1 ∧ ∀ x, ‖a x‖ ≤ B+1 :=
  ⟨by linarith, fun x => (haB x).trans (by linarith)⟩

private theorem modeMultiplier_zero_apply (M : ℝ) (hM : 0 < M) (u : H M hM) :
    modeMultiplier M hM (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp (config := {congrConsts := false})) u = 0 := by
  have hb : bulkMultiplier M hM (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp (config := {congrConsts := false})) (WithLp.ofLp u).1 = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [bulkMultiplier_ae M hM (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp (config := {congrConsts := false})) (WithLp.ofLp u).1] with x hx
    exact hx.trans (zero_mul _)
  change C2NativeLocalizedQuantum.bulkEmbedding M hM
    (bulkMultiplier M hM (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp (config := {congrConsts := false})) (WithLp.ofLp u).1) = 0
  exact (congrArg (C2NativeLocalizedQuantum.bulkEmbedding M hM) hb).trans
    (C2NativeLocalizedQuantum.bulkEmbedding M hM).map_zero

/-- The zero geometric multiplier is zero on the WHOLE completion, even
though its four phase lifts are individually nonzero isometries. -/
theorem factorMultiplier_zero (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    factorMultiplier M hM j (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp) = 0 := by
  apply completed_operator_ext
  intro v b c d
  exact (factorMultiplier_pure M hM j (fun _ => 0) measurable_const 1 (by norm_num)
      (fun _ => by simp (config := {congrConsts := false})) v b c d).trans
    ((congrArg (insertionLinear M hM j v b c d)
      (modeMultiplier_zero_apply M hM (selectFactor j b c d))).trans
        (insertionLinear M hM j v b c d).map_zero)

end SixBirdsQGGR.Continuum.C3NativeD3FactorCovariance
end
