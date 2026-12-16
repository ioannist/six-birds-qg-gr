import SixBirdsQGGR.Continuum.ActualNativeFirstJetDerivatives
import SixBirdsQGGR.Continuum.NativePerturbationRegionReturn
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-!
P6535 SOURCE ONLY. ROOT owns compilation/exported axioms and qualification.
Direct ACTUAL transported-volume first derivatives and old whole-cell return.
P6531 remains unqualified until ROOT checks it; importing it is not acceptance.
No target volume derivative, native RN law, integrability or uniform tail is
a record field. No new cutoff/inverse/weighted law/higher-word theory is built.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal NNReal Classical ContDiff

namespace SixBirdsQGGR.Continuum.ActualNativeVolumeFirstDerivative
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2NativeLocalizedQuantum C2NativeDistributedRegionModes
open NativeChartJacobianLift NativeCutoffFourierPerturbation
open NativePerturbationRegionReturn ActualNativeFirstJetDerivatives

section FiniteAlphabet
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

def coefficientDomain (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) : Set (J → ℝ) :=
  {a | (lipschitzBudget c m a : ℝ) < (k : ℝ)}

theorem coefficientDomain_open (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) :
    IsOpen (coefficientDomain c m k) := by
  have hc : Continuous (fun a : J → ℝ => (lipschitzBudget c m a : ℝ)) := by
    simp (config := {congrConsts := false}) only [lipschitzBudget, NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm]
    apply continuous_finset_sum
    intro j hj
    exact (continuous_apply j).norm.mul continuous_const
  exact isOpen_lt hc continuous_const

theorem parameter_lipschitz (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    LipschitzWith k (displacement c m a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((displacement_lipschitz c m a).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right ha.le dist_nonneg)

def nativeFamilyMap (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (pole : Sphere) (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    FullTarget ≃ᵐ FullTarget :=
  nativeMap pole (displacement c m a) hk (parameter_lipschitz c m k a ha)
    (tsupport c.chi) c.support_domain (displacement_zero_off_support c m a)

/-- The literal actual native scalar, defined without proof-dependent maps.
    The selected pole remains a point of the entire carrier and has value1. -/
def scalarJac (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (a : J → ℝ) (x : FullTarget) : ℝ :=
  if x.val.2 = pole then 1 else fourierNativeJacobian M hM c m a (nativeChart pole x).val

def coordinateDerivative (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell)
    (m : J → Mode) (a : J → ℝ) (x : StereoCoordinates) : (J → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (jetJacobian M hM) (firstJet x (fourierJet c m x) a)).comp
    (variationMap (fourierJet c m x))

/-- Actual first coefficient derivative, with parameter-constant pole branch0. -/
def nativeDerivative (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (a : J → ℝ) (x : FullTarget) : (J → ℝ) →L[ℝ] ℝ :=
  if x.val.2 = pole then 0 else coordinateDerivative M hM c m a (nativeChart pole x).val

theorem scalarJac_eq_actual (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    scalarJac M hM pole c m a = nativeJac M hM pole (displacement c m a) hk
      (parameter_lipschitz c m k a ha) := by
  funext x
  delta scalarJac nativeJac NativeChartJacobianLift.nativeJacobian
  simp (config := {congrConsts := false}) only [
    fourierNativeJacobian, coordinateJacobian, NativeCoordinatePerturbation.homeomorph_apply,
    NativeCoordinatePerturbation.derivative]

theorem scalarJac_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    Measurable (scalarJac M hM pole c m a) := by
  rw [scalarJac_eq_actual M hM pole c m k hk a ha]
  exact actual_nativeJac_measurable M hM pole _ hk (parameter_lipschitz c m k a ha)
    (displacement_smooth c m a) (tsupport c.chi) c.support_domain
    (displacement_zero_off_support c m a)

theorem firstJet_in_domain (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0)
    (hk : k < 1) (a : J → ℝ) (ha : a ∈ coefficientDomain c m k)
    (x : StereoCoordinates) (hx : x ∈ coordinateDomain) :
    firstJet x (fourierJet c m x) a ∈ jetDomain := by
  have hv := parameter_lipschitz c m k a ha
  have hy : x+displacement c m a x ∈ coordinateDomain := by
    exact (NativeCoordinatePerturbation.mem_coordinateDomain_iff (displacement c m a)
      hk hv (tsupport c.chi) c.support_domain (displacement_zero_off_support c m a) x).mpr hx
  have hd : ‖fderiv ℝ (displacement c m a) x‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hv).trans_lt (by exact_mod_cast hk)
  change (firstJet x (fourierJet c m x) a).1 ∈ coordinateDomain ∧
    (firstJet x (fourierJet c m x) a).2.1 ∈ coordinateDomain ∧
    dist (firstJet x (fourierJet c m x) a).2.2 (ContinuousLinearMap.id ℝ StereoCoordinates) < 1
  simp (config := {congrConsts := false}) only [firstJet, variationMap, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, Prod.fst_add, Prod.snd_add, fourierJet_actual,
    add_zero, zero_add, dist_eq_norm, add_sub_cancel_left]
  exact ⟨hx,hy,hd⟩

theorem coordinate_hasFDerivAt (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell)
    (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (a : J → ℝ)
    (ha : a ∈ coefficientDomain c m k) (x : StereoCoordinates) (hx : x ∈ coordinateDomain) :
    HasFDerivAt (fun b => fourierNativeJacobian M hM c m b x)
      (coordinateDerivative M hM c m a x) a := by
  rw [fourierNativeJacobian_affine]
  have hj := ((actual_jetJacobian_smooth M hM).contDiffAt
    (jetDomain_open.mem_nhds (firstJet_in_domain c m k hk a ha x hx))).differentiableAt (by simp (config := {congrConsts := false}))
  exact hj.hasFDerivAt.comp a ((variationMap (fourierJet c m x)).hasFDerivAt.const_add
    (x,(x,ContinuousLinearMap.id ℝ StereoCoordinates)))

theorem native_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (a : J → ℝ)
    (ha : a ∈ coefficientDomain c m k) (x : FullTarget) :
    HasFDerivAt (fun b => scalarJac M hM pole c m b x)
      (nativeDerivative M hM pole c m a x) a := by
  by_cases hp : x.val.2 = pole
  · simpa (config := {congrConsts := false}) only [scalarJac, nativeDerivative, if_pos hp] using hasFDerivAt_const (1 : ℝ) a
  · simpa (config := {congrConsts := false}) only [scalarJac, nativeDerivative, if_neg hp] using
      coordinate_hasFDerivAt M hM c m k hk a ha (nativeChart pole x).val (nativeChart pole x).property

theorem coordinateDerivative_zero_off_support (M : ℝ) (hM : 0 < M)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k)
    (x : StereoCoordinates) (hxD : x ∈ coordinateDomain) (hx : x ∉ tsupport c.chi) :
    coordinateDerivative M hM c m a x = 0 := by
  have hd := coordinate_hasFDerivAt M hM c m k hk a ha x hxD
  rw [fourierNativeJacobian_one_off_support M hM c m x hxD hx] at hd
  exact hd.unique (hasFDerivAt_const (1 : ℝ) a)

/-- Continuity of the actual coefficient-to-spatial-first-jet map. -/
theorem fourierJet_continuous (c : Cutoff T0 ell) (m : J → Mode) :
    Continuous (fourierJet c m) := by
  letI : ContinuousAdd ((J → ℝ) →L[ℝ] Variation) :=
    (ContinuousLinearMap.topologicalAddGroup (σ := RingHom.id ℝ)
      (E := J → ℝ) (F := Variation)).toContinuousAdd
  have he (x : StereoCoordinates) : fourierJet c m x =
      ∑ j, ContinuousLinearMap.smulRightL ℝ (J → ℝ) Variation
        (ContinuousLinearMap.proj j) (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x) := by
    apply ContinuousLinearMap.ext
    intro a
    rw [ContinuousLinearMap.sum_apply]
    change (∑ j, a j • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)) = _
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [show fourierJet c m = (fun x => ∑ j, ContinuousLinearMap.smulRightL ℝ (J → ℝ) Variation
    (ContinuousLinearMap.proj j) (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)) from funext he]
  apply continuous_finset_sum
  intro j hj
  exact (ContinuousLinearMap.smulRightL ℝ (J → ℝ) Variation
    (ContinuousLinearMap.proj j)).continuous.comp
      ((modeVector_smooth c (m j)).continuous.prodMk
        ((modeVector_smooth c (m j)).continuous_fderiv (by simp (config := {congrConsts := false}))))

theorem firstJet_continuous (c : Cutoff T0 ell) (m : J → Mode) (a : J → ℝ) :
    Continuous (fun x => firstJet x (fourierJet c m x) a) := by
  have he : (fun x => firstJet x (fourierJet c m x) a) =
      fun x : StereoCoordinates => (x,(x+displacement c m a x,
        ContinuousLinearMap.id ℝ StereoCoordinates+fderiv ℝ (displacement c m a) x)) := by
    funext x
    change (x,(x,ContinuousLinearMap.id ℝ StereoCoordinates)) +
      (0, fourierJet c m x a) = _
    rw [fourierJet_actual]
    change (x+0,(x+displacement c m a x,
      ContinuousLinearMap.id ℝ StereoCoordinates+fderiv ℝ (displacement c m a) x)) = _
    rw [add_zero]

  rw [he]
  exact continuous_id.prodMk ((continuous_id.add (displacement_smooth c m a).continuous).prodMk
    (continuous_const.add ((displacement_smooth c m a).continuous_fderiv (by simp (config := {congrConsts := false})))))

theorem coordinateDerivative_continuousOn (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell)
    (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (a : J → ℝ)
    (ha : a ∈ coefficientDomain c m k) :
    ContinuousOn (coordinateDerivative M hM c m a) coordinateDomain := by
  have hf : ContinuousOn (fderiv ℝ (jetJacobian M hM)) jetDomain := by
    intro q hq
    exact ((actual_jetJacobian_smooth M hM).contDiffAt
      (jetDomain_open.mem_nhds hq)).continuousAt_fderiv (by simp (config := {congrConsts := false})) |>.continuousWithinAt
  have hj := hf.comp (firstJet_continuous c m a).continuousOn
    (fun x hx => firstJet_in_domain c m k hk a ha x hx)
  let I : Variation →L[ℝ] Jet :=
    (0 : Variation →L[ℝ] StereoCoordinates).prod (ContinuousLinearMap.id ℝ Variation)
  have hvar : Continuous (fun x => variationMap (fourierJet c m x)) := by
    have he : (fun x => variationMap (fourierJet c m x)) =
        fun x => I.comp (fourierJet c m x) := by
      funext x
      apply ContinuousLinearMap.ext
      intro b
      rfl
    rw [he]
    exact continuous_const.clm_comp (fourierJet_continuous c m)
  exact hj.clm_comp hvar.continuousOn

theorem nativeDerivative_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    Measurable (nativeDerivative M hM pole c m a) :=
  Measurable.ite (nativePole_measurable pole) measurable_const
    (((coordinateDerivative_continuousOn M hM c m k hk a ha).restrict.measurable).comp
      (nativeChart_measurable pole))

/-- Only this local Bochner domination bound may depend on the finite alphabet.
    The later sampler theorem uses a separate, dimension-free direction budget. -/
theorem coefficient_jet_operator_bound (c : Cutoff T0 ell) (m : J → Mode) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖fourierJet c m x‖ ≤ R := by
  obtain ⟨R,hR⟩ := c.compact.exists_bound_of_continuousOn (f := fourierJet c m) (fourierJet_continuous c m).continuousOn
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport c.chi
  · exact (hR x hx).trans (le_max_left _ _)
  · have he : fourierJet c m x = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      rw [fourierJet_actual, displacement_zero_off_support c m a x hx,
        displacement_fderiv_zero_off_support c m a x hx]
      rfl
    calc
      ‖fourierJet c m x‖ = ‖(0 : (J → ℝ) →L[ℝ] Variation)‖ :=
        congrArg (fun Q : (J → ℝ) →L[ℝ] Variation => ‖Q‖) he
      _ = 0 := ContinuousLinearMap.opNorm_zero
      _ ≤ max R 0 := le_max_right _ _

end FiniteAlphabet

/-- ONE native first-derivative constant, selected before every finite mode
    alphabet and coefficient. The right side retains each ACTUAL native C1 jet. -/
theorem actual_first_derivative_uniform_bound {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell) (k : ℝ≥0) (hk : k < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Type*} [Fintype J] (m : J → Mode) a,
      a ∈ coefficientDomain c m k → ∀ (pole : Sphere) x h,
        ‖nativeDerivative M hM pole c m a x h‖ ≤
          C * ‖fourierJet c m (nativeChart pole x).val h‖ := by
  obtain ⟨C,hC,hbound⟩ := all_fixed_jet_derivative_bounds M hM (tsupport c.chi)
    c.compact c.support_domain (k : ℝ) (by exact_mod_cast hk)
  refine ⟨C 1,hC 1,?_⟩
  intro J _ m a ha pole x h
  by_cases hp : x.val.2 = pole
  · simp (config := {congrConsts := false}) only [nativeDerivative, if_pos hp, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (hC 1) (norm_nonneg _)
  · let z := (nativeChart pole x).val
    have hzD : z ∈ coordinateDomain := (nativeChart pole x).property
    by_cases hzK : z ∈ tsupport c.chi
    · have hv := parameter_lipschitz c m k a ha
      have hy : z+displacement c m a z ∈ tsupport c.chi := by
        exact mapsTo_support (NativeCoordinatePerturbation.homeomorph (displacement c m a) hk hv)
          (tsupport c.chi)
          (fun y hy => NativeCoordinatePerturbation.off_support (displacement c m a) hk hv
            (tsupport c.chi) (displacement_zero_off_support c m a) hy) hzK
      have hq := actual_fourier_firstJet_mem (tsupport c.chi) (k : ℝ) c m z a hzK hy
        (norm_fderiv_le_of_lipschitz ℝ hv)
      have hJ : ‖fderiv ℝ (jetJacobian M hM) (firstJet z (fourierJet c m z) a)‖ ≤ C 1 := by
        rw [← norm_iteratedFDeriv_one]
        exact hbound 1 _ hq
      change ‖(if x.val.2 = pole then 0 else coordinateDerivative M hM c m a z) h‖ ≤ _
      rw [if_neg hp]
      exact ((fderiv ℝ (jetJacobian M hM) (firstJet z (fourierJet c m z) a)).le_opNorm
        (variationMap (fourierJet c m z) h)).trans
          (by rw [variationMap_norm]; exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    · rw [nativeDerivative, if_neg hp,
        coordinateDerivative_zero_off_support M hM c m k hk a ha z hzD hzK,
        ContinuousLinearMap.zero_apply, norm_zero]
      exact mul_nonneg (hC 1) (norm_nonneg _)

section IntegralReturn
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

theorem nativeDerivative_operator_bound (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ coefficientDomain c m k, ∀ x,
      ‖nativeDerivative M hM pole c m a x‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := actual_first_derivative_uniform_bound M hM c k hk
  obtain ⟨R,hR,hjet⟩ := coefficient_jet_operator_bound c m
  refine ⟨C*R,mul_nonneg hC hR,?_⟩
  intro a ha x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hR)
  intro h
  exact (hbound m a ha pole x h).trans (by
    calc
      C*‖fourierJet c m (nativeChart pole x).val h‖ ≤
          C*(R*‖h‖) := mul_le_mul_of_nonneg_left
            (((fourierJet c m (nativeChart pole x).val).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (hjet _) (norm_nonneg _))) hC
      _ = (C*R)*‖h‖ := by ring)

theorem nativeDerivative_integrableOn (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) (S : Set FullTarget)
    (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    IntegrableOn (nativeDerivative M hM pole c m a) S (nativeMeasure M hM) := by
  obtain ⟨B,hB,hbound⟩ := nativeDerivative_operator_bound M hM pole c m k hk
  exact (integrableOn_const hSfin
    (show ‖B‖ₑ ≠ (⊤ : ℝ≥0∞) from enorm_ne_top) : IntegrableOn (fun _ : FullTarget => B) S
    (nativeMeasure M hM)).mono'
      (nativeDerivative_measurable M hM pole c m k hk a ha).aestronglyMeasurable
      (ae_of_all _ (hbound a ha))

/-- Both scalar integrability and ACTUAL real image volume are earned from
    the already-derived native image law. No volume-integral identity is input. -/
theorem scalar_integral_actual_volume (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k)
    (S : Set FullTarget) (hS : MeasurableSet S) (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    IntegrableOn (scalarJac M hM pole c m a) S (nativeMeasure M hM) ∧
      (∫ x in S, scalarJac M hM pole c m a x ∂nativeMeasure M hM) =
        (nativeMeasure M hM).real (nativeFamilyMap c m k hk pole a ha '' S) := by
  have hv := parameter_lipschitz c m k a ha
  obtain ⟨C,hC,hbound⟩ := actual_nativeJac_uniform_bound M hM pole
    (fun _ : Unit => displacement c m a) hk (fun _ => hv)
    (fun _ => displacement_smooth c m a) (tsupport c.chi) c.compact c.support_domain
    (fun _ => displacement_zero_off_support c m a)
  rw [scalarJac_eq_actual M hM pole c m k hk a ha]
  refine ⟨jac_integrableOn M hM _
    (actual_nativeJac_measurable M hM pole _ hk hv (displacement_smooth c m a)
      (tsupport c.chi) c.support_domain (displacement_zero_off_support c m a)) C hC
        (fun x => (hbound () x).1) (fun x => (hbound () x).2) S hSfin, ?_⟩
  exact (actual_image_integral M hM pole _ hk hv (displacement_smooth c m a)
    (tsupport c.chi) c.support_domain (displacement_zero_off_support c m a) C hC
    (fun x => (hbound () x).2) S hS hSfin).2

/-- A total coefficient function permits ordinary Frechet differentiation.
    On the OPEN weighted-Lipschitz domain it is the actual transported volume. -/
def transportedVolume (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (S : Set FullTarget) (a : J → ℝ) : ℝ :=
  if ha : a ∈ coefficientDomain c m k then
    (nativeMeasure M hM).real (nativeFamilyMap c m k hk pole a ha '' S) else 0

def volumeDerivative (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (S : Set FullTarget) (a : J → ℝ) :
    (J → ℝ) →L[ℝ] ℝ :=
  ∫ x in S, nativeDerivative M hM pole c m a x ∂nativeMeasure M hM

/-- Direct dominated differentiation of ACTUAL transported native volume.
    The local neighborhood is coefficientDomain itself; its radius may depend
    on the finite alphabet. The global sampler direction norm never does. -/
theorem actual_volume_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (S : Set FullTarget) (hS : MeasurableSet S) (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞))
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    HasFDerivAt (transportedVolume M hM pole c m k hk S)
      (volumeDerivative M hM pole c m S a) a := by
  obtain ⟨B,hB,hbound⟩ := nativeDerivative_operator_bound M hM pole c m k hk
  have hdom : Integrable (fun _ : FullTarget => B) ((nativeMeasure M hM).restrict S) :=
    integrableOn_const hSfin (show ‖B‖ₑ ≠ (⊤ : ℝ≥0∞) from enorm_ne_top)
  have hIntegral : HasFDerivAt
      (fun b => ∫ x in S, scalarJac M hM pole c m b x ∂nativeMeasure M hM)
      (volumeDerivative M hM pole c m S a) a := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun b x => nativeDerivative M hM pole c m b x) (bound := fun _ => B)
      ((coefficientDomain_open c m k).mem_nhds ha)
    · filter_upwards [(coefficientDomain_open c m k).mem_nhds ha] with b hb
      exact (scalarJac_measurable M hM pole c m k hk b hb).aestronglyMeasurable
    · exact (scalar_integral_actual_volume M hM pole c m k hk a ha S hS hSfin).1
    · exact (nativeDerivative_measurable M hM pole c m k hk a ha).aestronglyMeasurable
    · exact ae_of_all _ (fun x b hb => hbound b hb x)
    · exact hdom
    · exact ae_of_all _ (fun x b hb => native_hasFDerivAt M hM pole c m k hk b hb x)
  apply hIntegral.congr_of_eventuallyEq
  filter_upwards [(coefficientDomain_open c m k).mem_nhds ha] with b hb
  simp (config := {congrConsts := false}) only [transportedVolume, dif_pos hb]
  exact (scalar_integral_actual_volume M hM pole c m k hk b hb S hS hSfin).2.symm

/-- ALL old labels remain; membership is at the old site and each entire old
    cell is transported. The finite source never receives continuum volumes. -/
def sampledVolume (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (n : ℕ) (S : Set FullTarget) (a : J → ℝ) : ℝ :=
  ∑ i : Sample M hM n, if site M hM n i ∈ S then
    transportedVolume M hM pole c m k hk (nativeCell M hM n i) a else 0

def sampledDerivative (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (n : ℕ) (S : Set FullTarget) (a : J → ℝ) :
    (J → ℝ) →L[ℝ] ℝ :=
  ∑ i : Sample M hM n, if site M hM n i ∈ S then
    volumeDerivative M hM pole c m (nativeCell M hM n i) a else 0

theorem actual_sampledVolume_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (n : ℕ) (S : Set FullTarget) (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    HasFDerivAt (sampledVolume M hM pole c m k hk n S)
      (sampledDerivative M hM pole c m n S a) a := by
  apply HasFDerivAt.fun_sum
  intro i hi
  by_cases hmem : site M hM n i ∈ S
  · simp (config := {congrConsts := false}) only [if_pos hmem]
    exact actual_volume_hasFDerivAt M hM pole c m k hk _
      (nativeCell_measurable M hM n i) (nativeCell_lt_top M hM n i).ne a ha
  · simpa (config := {congrConsts := false}) only [if_neg hmem] using hasFDerivAt_const (0 : ℝ) a

theorem derivative_weighted_integral (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (S : Set FullTarget) (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞))
    (a h : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    NativeD3WeightedRegionReturn.weightedMass M hM S
        (fun x => (nativeDerivative M hM pole c m a x h : ℂ)) =
      (volumeDerivative M hM pole c m S a h : ℂ) := by
  delta NativeD3WeightedRegionReturn.weightedMass
  rw [integral_complex_ofReal,
    volumeDerivative, ContinuousLinearMap.integral_apply
      (nativeDerivative_integrableOn M hM pole c m k hk a ha S hSfin)]

theorem derivative_finite_weighted_integral (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (n : ℕ) (S : Set FullTarget) (a h : J → ℝ) (ha : a ∈ coefficientDomain c m k) :
    NativeD3WeightedRegionReturn.finiteWeightedMass M hM n S
        (fun x => (nativeDerivative M hM pole c m a x h : ℂ)) =
      (sampledDerivative M hM pole c m n S a h : ℂ) := by
  unfold NativeD3WeightedRegionReturn.finiteWeightedMass sampledDerivative
  rw [ContinuousLinearMap.sum_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hmem : site M hM n i ∈ S
  · simp (config := {congrConsts := false}) only [if_pos hmem]
    exact derivative_weighted_integral M hM pole c m k hk _
      (nativeCell_lt_top M hM n i).ne a h ha
  · simp (config := {congrConsts := false}) only [if_neg hmem, ContinuousLinearMap.zero_apply, Complex.ofReal_zero]

theorem zero_weight_first_derivative (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (n : ℕ) (i : Sample M hM n)
    (hi : weight M hM n i = 0) (a : J → ℝ) :
    volumeDerivative M hM pole c m (nativeCell M hM n i) a = 0 := by
  have hz : nativeMeasure M hM (nativeCell M hM n i) = 0 := by rw [nativeCell_mass, hi]
  simp (config := {congrConsts := false}) only [volumeDerivative, Measure.restrict_eq_zero.mpr hz, integral_zero_measure]

end IntegralReturn

/-- Primitive coefficients and direction jets, NEVER desired volume derivatives.
    The sigma dimension ranges over every finite Fourier/component alphabet. -/
structure DirectionalParameter {T0 ell : ℝ} (c : Cutoff T0 ell) (k : ℝ≥0) (H : ℝ) where
  dim : ℕ
  modes : Fin dim → Mode
  coefficient : Fin dim → ℝ
  admissible : coefficient ∈ coefficientDomain c modes k
  direction : Fin dim → ℝ
  direction_bound : ∀ x ∈ coordinateDomain, ‖fourierJet c modes x direction‖ ≤ H

/-- Actual first derivatives of old finite transported source volumes converge
    uniformly. ONE sampler tail is chosen BEFORE all finite alphabets,
    coefficients, directions with the declared native C1 jet budget and labels.
    This uses the accepted vanishing L2-based budget; no e² rate is asserted. -/
theorem actual_event_first_derivatives_uniform {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (k : ℝ≥0) (hk : k < 1) (H : ℝ) (hH : 0 ≤ H)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : DirectionalParameter c k H, ∀ i : Fin 2,
      |fderiv ℝ (sampledVolume M hM pole c p.modes k hk n
          (C2D3MovingNativeRegions.eventRegion M hM z hz i)) p.coefficient p.direction -
        fderiv ℝ (transportedVolume M hM pole c p.modes k hk
          (C2D3MovingNativeRegions.eventRegion M hM z hz i)) p.coefficient p.direction| < ε := by
  obtain ⟨C,hC,hbound⟩ := actual_first_derivative_uniform_bound M hM c k hk
  let w : DirectionalParameter c k H → FullTarget → ℂ := fun p x =>
    (nativeDerivative M hM pole c p.modes p.coefficient x p.direction : ℂ)
  have hw : ∀ p, Measurable (w p) := by
    intro p
    exact Complex.continuous_ofReal.measurable.comp
      ((ContinuousLinearMap.measurable_apply p.direction).comp
        (nativeDerivative_measurable M hM pole c p.modes k hk p.coefficient p.admissible))
  have hwC : ∀ p x, ‖w p x‖ ≤ C*H := by
    intro p x
    have hb := (hbound p.modes p.coefficient p.admissible pole x p.direction).trans
      (mul_le_mul_of_nonneg_left
        (p.direction_bound (nativeChart pole x).val (nativeChart pole x).property) hC)
    simpa (config := {congrConsts := false}) only [w, Complex.norm_real] using hb
  intro ε hε
  have hall : ∀ i : Fin 2, ∀ᶠ n in atTop, ∀ p : DirectionalParameter c k H,
      ‖NativeD3WeightedRegionReturn.finiteWeightedMass M hM n
          (C2D3MovingNativeRegions.eventRegion M hM z hz i) (w p) -
        NativeD3WeightedRegionReturn.weightedMass M hM
          (C2D3MovingNativeRegions.eventRegion M hM z hz i) (w p)‖ < ε :=
    fun i => NativeD3WeightedRegionReturn.actual_event_weighted_uniform_family
      M hM z hz i w hw (C*H) (mul_nonneg hC hH) hwC ε hε
  filter_upwards [Filter.eventually_all.mpr hall] with n hn
  intro p i
  let S := C2D3MovingNativeRegions.eventRegion M hM z hz i
  have hS := C2D3MovingNativeRegions.eventRegion_compact M hM z hz i
  have hi := hn i p
  change ‖NativeD3WeightedRegionReturn.finiteWeightedMass M hM n S
      (fun x => (nativeDerivative M hM pole c p.modes p.coefficient x p.direction : ℂ)) -
    NativeD3WeightedRegionReturn.weightedMass M hM S
      (fun x => (nativeDerivative M hM pole c p.modes p.coefficient x p.direction : ℂ))‖ < ε at hi
  rw [derivative_finite_weighted_integral M hM pole c p.modes k hk n S
      p.coefficient p.direction p.admissible,
    derivative_weighted_integral M hM pole c p.modes k hk S hS.measure_lt_top.ne
      p.coefficient p.direction p.admissible,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hi
  rw [(actual_sampledVolume_hasFDerivAt M hM pole c p.modes k hk n S
      p.coefficient p.admissible).fderiv,
    (actual_volume_hasFDerivAt M hM pole c p.modes k hk S hS.measurableSet
      hS.measure_lt_top.ne p.coefficient p.admissible).fderiv]
  exact hi

section ReferenceAndFirstJet
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

theorem sampledVolume_eq_images (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m k) (n : ℕ) (S : Set FullTarget) :
    sampledVolume M hM pole c m k hk n S a =
      finiteImageVolume M hM n S (nativeFamilyMap c m k hk pole a ha) := by
  delta sampledVolume transportedVolume finiteImageVolume
  simp (config := {congrConsts := false}) only [dif_pos ha]

theorem zero_coefficient_admissible (c : Cutoff T0 ell) (m : J → Mode)
    (k : ℝ≥0) (hk0 : 0 < k) : (0 : J → ℝ) ∈ coefficientDomain c m k := by
  change (lipschitzBudget c m (0 : J → ℝ) : ℝ) < (k : ℝ)
  simpa (config := {congrConsts := false}) only [lipschitzBudget, Pi.zero_apply, nnnorm_zero, zero_mul, Finset.sum_const_zero,
    NNReal.coe_zero] using (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk0)

theorem scalarJac_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) : scalarJac M hM pole c m (0 : J → ℝ) = 1 := by
  have hd : displacement c m (0 : J → ℝ) = (fun _ => (0 : StereoCoordinates)) := by
    funext x
    simp (config := {congrConsts := false}) only [displacement, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  funext x
  by_cases hp : x.val.2 = pole
  · simp (config := {congrConsts := false}) only [scalarJac, if_pos hp, Pi.one_apply]
  · simp (config := {congrConsts := false}) only [scalarJac, if_neg hp, fourierNativeJacobian, hd, add_zero,
      fderiv_const_apply, Pi.one_apply]
    change rho M hM (nativeChart pole x).val *
      |LinearMap.det (LinearMap.id : StereoCoordinates →ₗ[ℝ] StereoCoordinates)| /
      rho M hM (nativeChart pole x).val = 1
    rw [LinearMap.det_id, abs_one, mul_one]
    exact div_self (ne_of_gt (rho_positive M hM (nativeChart pole x).property))

theorem transportedVolume_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (hk0 : 0 < k)
    (S : Set FullTarget) (hS : MeasurableSet S) (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    transportedVolume M hM pole c m k hk S (0 : J → ℝ) = (nativeMeasure M hM).real S := by
  have ha := zero_coefficient_admissible c m k hk0
  have he := (scalar_integral_actual_volume M hM pole c m k hk (0 : J → ℝ) ha S hS hSfin).2
  simp (config := {congrConsts := false}) only [transportedVolume, dif_pos ha]
  rw [← he, scalarJac_zero]
  simp (config := {congrConsts := false}) [measureReal_def]

/-- Reference equality uses exactly the old ALL-label weighted membership sum. -/
theorem sampledVolume_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (hk0 : 0 < k)
    (n : ℕ) (S : Set FullTarget) :
    sampledVolume M hM pole c m k hk n S (0 : J → ℝ) =
      C2NativeAEBoundedQuantum.sampledRegionMass M hM n S := by
  unfold sampledVolume C2NativeAEBoundedQuantum.sampledRegionMass
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hmem : site M hM n i ∈ S
  · simp (config := {congrConsts := false}) only [if_pos hmem, mul_one]
    rw [transportedVolume_zero M hM pole c m k hk hk0 _
      (nativeCell_measurable M hM n i) (nativeCell_lt_top M hM n i).ne,
      measureReal_def, nativeCell_mass]
  · simp (config := {congrConsts := false}) only [if_neg hmem, mul_zero]

/-- The original second source coordinate is STILL half the label1 volume. -/
def sampledSourceParameter (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (a : J → ℝ) : D3CountingMatter.Parameter :=
  (sampledVolume M hM pole c m k hk n (C2D3MovingNativeRegions.eventRegion M hM z hz 0) a,
   sampledVolume M hM pole c m k hk n (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a / 2)

theorem actual_finiteRecoveredParameter_at_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (k : ℝ≥0) (hk : k < 1) (hk0 : 0 < k)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    sampledSourceParameter M hM pole c m k hk z hz n (0 : J → ℝ) =
      finiteRecoveredParameter M hM z hz n := by
  simp (config := {congrConsts := false}) only [sampledSourceParameter, finiteRecoveredParameter,
    sampledVolume_zero M hM pole c m k hk hk0]

end ReferenceAndFirstJet

/-- Value AND actual first-derivative convergence in one original-label tail.
    The value half is reused from the earned actual image-volume theorem.
    The derivative half consumes the accepted P6522 vanishing error budget. -/
theorem actual_event_volume_first_jets_uniform {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (k : ℝ≥0) (hk : k < 1) (H : ℝ) (hH : 0 ≤ H)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : DirectionalParameter c k H, ∀ i : Fin 2,
      |sampledVolume M hM pole c p.modes k hk n
          (C2D3MovingNativeRegions.eventRegion M hM z hz i) p.coefficient -
        transportedVolume M hM pole c p.modes k hk
          (C2D3MovingNativeRegions.eventRegion M hM z hz i) p.coefficient| < ε ∧
      |fderiv ℝ (sampledVolume M hM pole c p.modes k hk n
          (C2D3MovingNativeRegions.eventRegion M hM z hz i)) p.coefficient p.direction -
        fderiv ℝ (transportedVolume M hM pole c p.modes k hk
          (C2D3MovingNativeRegions.eventRegion M hM z hz i)) p.coefficient p.direction| < ε := by
  intro ε hε
  have hv : ∀ p : DirectionalParameter c k H, LipschitzWith k (displacement c p.modes p.coefficient) :=
    fun p => parameter_lipschitz c p.modes k p.coefficient p.admissible
  have hval := actual_event_image_volume_uniform M hM pole
    (fun p : DirectionalParameter c k H => displacement c p.modes p.coefficient) hk hv
    (fun p => displacement_smooth c p.modes p.coefficient) (tsupport c.chi) c.compact
    c.support_domain (fun p => displacement_zero_off_support c p.modes p.coefficient) z hz ε hε
  have hder := actual_event_first_derivatives_uniform M hM pole c k hk H hH z hz ε hε
  filter_upwards [hval,hder] with n hn hd
  intro p i
  refine ⟨?_,hd p i⟩
  rw [sampledVolume_eq_images M hM pole c p.modes k hk p.coefficient p.admissible,
    transportedVolume, dif_pos p.admissible]
  exact hn p i

end SixBirdsQGGR.Continuum.ActualNativeVolumeFirstDerivative
end
