import Mathlib.Topology.Metrizable.Urysohn
import SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
import SixBirdsQGGR.Continuum.NativeD3StrongContinuity

/-! P6573 / original V2.C3.BRACKETS. Proposed consumer, UNCOMPILED.
ROOT alone compiles/integrates. Intended imports:
  SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
  SixBirdsQGGR.Continuum.NativeD3StrongContinuity
The family is the ACTUAL old coefficient brick and actual native first jet.
No supplied strong-continuity/compact-admission premise or norm on F. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal CompactlySupported
namespace SixBirdsQGGR.Continuum.ActualNativeStrongFamily

private theorem orbit_fixed_second {P V Z : Type*}
    [TopologicalSpace P] [TopologicalSpace V] [TopologicalSpace Z]
    (F : P × V → Z) (hF : Continuous F) (v : V) :
    Continuous (fun p => F (p,v)) :=
  hF.comp (continuous_id.prodMk continuous_const)

private theorem inverse_joint_of_joint {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : P → V ≃ₗᵢ[ℂ] V)
    (hU : Continuous (fun p : P × V => U p.1 p.2)) :
    Continuous (fun p : P × V => (U p.1).symm p.2) := by
  have ho (v : V) : Continuous (fun a : P => (U a).symm v) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    let w := (U b).symm v
    have hc := orbit_fixed_second _ hU w
    have he (a : P) : ‖(U a).symm v-w‖ = ‖v-U a w‖ := by
      calc
        _ = ‖U a ((U a).symm v-w)‖ := ((U a).norm_map _).symm
        _ = _ := by rw [map_sub,LinearIsometryEquiv.apply_symm_apply]
    have hv : Tendsto (fun _ : P => v) (𝓝 b) (𝓝 v) := tendsto_const_nhds
    have ht : Tendsto (fun a : P => ‖v-U a w‖) (𝓝 b) (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [w,LinearIsometryEquiv.apply_symm_apply,sub_self,norm_zero] using
        (hv.sub (hc.tendsto b)).norm
    have ht' : Tendsto (fun a : P => ‖(U a).symm v-w‖) (𝓝 b) (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [he] using ht
    exact tendsto_iff_dist_tendsto_zero.mpr (by
      simpa (config := {congrConsts := false}) only [dist_eq_norm,w] using ht')
  exact continuous_prod_of_dense_continuous_lipschitzWith' _ 1 dense_univ
    (fun a => (U a).symm.isometry.lipschitz) (fun v _ => ho v)


/- Inherited original native data, shared across this owner; no new carrier or premise. -/
private abbrev nativeBulkGroup (M : ℝ) (hM : 0 < M) :
    NormedAddCommGroup (C2NativeLocalizedQuantum.Bulk M hM) := inferInstance
attribute [local instance] nativeBulkGroup
private abbrev nativeBulkComplex (M : ℝ) (hM : 0 < M) :
    NormedSpace ℂ (C2NativeLocalizedQuantum.Bulk M hM) := inferInstance
attribute [local instance] nativeBulkComplex
private abbrev nativeBulkReal (M : ℝ) (hM : 0 < M) :
    NormedSpace ℝ (C2NativeLocalizedQuantum.Bulk M hM) := NormedSpace.complexToReal
attribute [local instance] nativeBulkReal
private abbrev nativeModeGroup (M : ℝ) (hM : 0 < M) :
    NormedAddCommGroup (C2D3CompletedFieldReturn.H M hM) := inferInstance
attribute [local instance] nativeModeGroup
private abbrev nativeModeComplex (M : ℝ) (hM : 0 < M) :
    NormedSpace ℂ (C2D3CompletedFieldReturn.H M hM) := inferInstance
attribute [local instance] nativeModeComplex
private abbrev nativeModeReal (M : ℝ) (hM : 0 < M) :
    NormedSpace ℝ (C2D3CompletedFieldReturn.H M hM) := NormedSpace.complexToReal
attribute [local instance] nativeModeReal
private abbrev nativeFieldGroup (M : ℝ) (hM : 0 < M) :
    NormedAddCommGroup (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeFieldGroup
private abbrev nativeFieldComplex (M : ℝ) (hM : 0 < M) :
    NormedSpace ℂ (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeFieldComplex
private abbrev nativeFieldReal (M : ℝ) (hM : 0 < M) :
    NormedSpace ℝ (C2D3CompletedFieldReturn.K M hM) := NormedSpace.complexToReal
attribute [local instance] nativeFieldReal

open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SourceChart
open ActualInfiniteNativeReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport NativeChartJacobianLift

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

include hsmall in
/-- Actual first-jet eligibility for this entire original brick, earned from
the constructed map and global half bound. This is not an assumed parameter
neighborhood or a replacement first-jet carrier. -/
theorem actual_profile_admitted (a : Coefficients c modes eps) (v : NativeCompactSupport c) :
    (nativeBaseProfile c v,nativeJacobianJetProfile c (S c modes heps a) v) ∈ actualJacobianLocus := by
  change (v.val,(v.val+(nativeJacobianJetProfile c (S c modes heps a) v).1,
    ContinuousLinearMap.id ℝ StereoCoordinates +
      (nativeJacobianJetProfile c (S c modes heps a) v).2)) ∈
      ActualNativeFirstJetDerivatives.jetDomain
  simp (config := {congrConsts := false}) only [nativeJacobianJetProfile_apply]
  refine ⟨c.support_domain v.property,?_,?_⟩
  · change coordinateMap c heps hsmall a v.val ∈ coordinateDomain
    exact ((coordinate_diffeomorphism c heps hsmall a).2.2.2.1 v.val).mpr
      (c.support_domain v.property)
  · change dist (ContinuousLinearMap.id ℝ StereoCoordinates +
      fderiv ℝ (extendNative c (S c modes heps a)) v.val)
      (ContinuousLinearMap.id ℝ StereoCoordinates) < 1
    have he : (ContinuousLinearMap.id ℝ StereoCoordinates +
        fderiv ℝ (extendNative c (S c modes heps a)) v.val) -
        ContinuousLinearMap.id ℝ StereoCoordinates =
        fderiv ℝ (extendNative c (S c modes heps a)) v.val := by abel
    rw [dist_eq_norm,he]
    exact (norm_fderiv_le_of_lipschitz ℝ (brick_native_lipschitz c heps hsmall a)).trans_lt
      (by norm_num)

def nativeImagePoint (p : Coefficients c modes eps × NativeCompactSupport c) : CoordinateTarget :=
  ⟨p.2.val+(nativeJacobianJetProfile c (S c modes heps p.1) p.2).1,
    (actual_profile_admitted c heps hsmall p.1 p.2).2.1⟩

theorem actual_profile_joint_continuous :
    Continuous (fun p : Coefficients c modes eps × NativeCompactSupport c =>
      nativeJacobianJetProfile c (S c modes heps p.1) p.2) :=
  continuous_eval.comp
    ((((nativeJacobianJetProfile c).continuous.comp (S_continuous c modes heps)).comp
      continuous_fst).prodMk continuous_snd)

theorem nativeImagePoint_continuous : Continuous (nativeImagePoint c heps hsmall) := by
  exact ((continuous_subtype_val.comp continuous_snd).add
    (continuous_fst.comp (actual_profile_joint_continuous c heps))).subtype_mk _

def compactProfile (M : ℝ) (hM : 0 < M) (pole : Sphere) (f : C_c(FullTarget,ℂ))
    (p : Coefficients c modes eps × NativeCompactSupport c) : ℂ :=
  (Real.sqrt (actualJacobianDensity M hM
      (nativeBaseProfile c p.2,nativeJacobianJetProfile c (S c modes heps p.1) p.2)) : ℂ) *
    f (nativeStereo pole (nativeImagePoint c heps hsmall p))

theorem compactProfile_joint_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) : Continuous (compactProfile c heps hsmall M hM pole f) := by
  have hq : Continuous (fun p : Coefficients c modes eps × NativeCompactSupport c =>
      (nativeBaseProfile c p.2,nativeJacobianJetProfile c (S c modes heps p.1) p.2)) :=
    ((nativeBaseProfile c).continuous.comp continuous_snd).prodMk
      (actual_profile_joint_continuous c heps)
  have hj : Continuous (fun p : Coefficients c modes eps × NativeCompactSupport c =>
      actualJacobianDensity M hM
        (nativeBaseProfile c p.2,nativeJacobianJetProfile c (S c modes heps p.1) p.2)) :=
    (actualJacobianDensity_smooth M hM).continuousOn.comp_continuous hq
      (fun p => actual_profile_admitted c heps hsmall p.1 p.2)
  exact (Complex.continuous_ofReal.comp hj.sqrt).mul
    (f.continuous.comp ((nativeStereo_continuous pole).comp
      (nativeImagePoint_continuous c heps hsmall)))

def nativeProfile (M : ℝ) (hM : 0 < M) (pole : Sphere) (f : C_c(FullTarget,ℂ))
    (a : Coefficients c modes eps) : FullTarget → ℂ :=
  NativePerturbationHilbertTransport.profile M hM pole (brickPerturbation c heps hsmall a) f

/-- Exact compact-profile identification, including the actual moving image
point, full Dchi, actual metric density and true native half-density. -/
theorem nativeProfile_on_support (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) (a : Coefficients c modes eps) (v : NativeCompactSupport c) :
    nativeProfile c heps hsmall M hM pole f a
        (nativeStereo pole ⟨v.val,c.support_domain v.property⟩) =
      compactProfile c heps hsmall M hM pole f (a,v) := by
  have hj := native_jacobian_coordinates c heps hsmall M hM pole a v.val
    (c.support_domain v.property)
  simp (config := {congrConsts := false}) only [realCoordinateReadout,dif_pos (c.support_domain v.property)] at hj
  have hj' := hj.trans (coordinateDensity_actual c M hM (S c modes heps a) v).symm
  have hF : transformation pole (brickPerturbation c heps hsmall a)
      (nativeStereo pole ⟨v.val,c.support_domain v.property⟩) =
      nativeStereo pole (nativeImagePoint c heps hsmall (a,v)) := by
    change lift pole (coordinateMap c heps hsmall a) _
      (nativeStereo pole ⟨v.val,c.support_domain v.property⟩) = _
    rw [lift_nativeStereo]
    apply congrArg (nativeStereo pole)
    apply Subtype.ext
    change v.val + extendNative c (S c modes heps a) v.val =
      v.val + (nativeJacobianJetProfile c (S c modes heps a) v).1
    rw [nativeJacobianJetProfile_apply]
  delta nativeProfile NativePerturbationHilbertTransport.profile halfDensity compactProfile
  rw [hj',hF]

theorem jacobian_one_off_support (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (x : FullTarget)
    (hx : x ∉ nativeSupport pole (tsupport c.chi)) :
    jacobian M hM pole (brickPerturbation c heps hsmall a) x = 1 := by
  by_cases hp : x.val.2 = pole
  · delta jacobian NativePerturbationRegionReturn.nativeJac NativeChartJacobianLift.nativeJacobian
    rw [if_pos hp]
  · have hv : (nativeChart pole x).val ∉ tsupport c.chi := by
      intro hv
      exact hx ⟨nativeChart pole x,hv,nativeStereo_nativeChart pole x hp⟩
    have hj := native_jacobian_coordinates c heps hsmall M hM pole a
      (nativeChart pole x).val (nativeChart pole x).property
    simp (config := {congrConsts := false}) only [realCoordinateReadout,dif_pos (nativeChart pole x).property,
      nativeStereo_nativeChart pole x hp] at hj
    exact hj.trans (coordinateDensity_off_support c M hM _ _ (nativeChart pole x).property hv)

theorem nativeProfile_off_support (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) (a : Coefficients c modes eps) (x : FullTarget)
    (hx : x ∉ nativeSupport pole (tsupport c.chi)) :
    nativeProfile c heps hsmall M hM pole f a x = f x := by
  have hF := (native_compact_support c heps hsmall pole a).2.1 x hx
  have hj := jacobian_one_off_support c heps hsmall M hM pole a x hx
  change (Real.sqrt (jacobian M hM pole (brickPerturbation c heps hsmall a) x) : ℂ) *
    f (ActualInfiniteNativeReturn.nativeMap c heps hsmall pole a x) = f x
  rw [hj,hF,Real.sqrt_one,Complex.ofReal_one,one_mul]

theorem nativeProfile_parameter_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) (x : FullTarget) :
    Continuous (fun a : Coefficients c modes eps => nativeProfile c heps hsmall M hM pole f a x) := by
  by_cases hx : x ∈ nativeSupport pole (tsupport c.chi)
  · rcases hx with ⟨v,hv,rfl⟩
    let b : NativeCompactSupport c := ⟨v.val,hv⟩
    have he (a : Coefficients c modes eps) : nativeProfile c heps hsmall M hM pole f a
        (nativeStereo pole v) = compactProfile c heps hsmall M hM pole f (a,b) :=
      nativeProfile_on_support c heps hsmall M hM pole f a b
    simp_rw [he]
    exact (compactProfile_joint_continuous c heps hsmall M hM pole f).comp
      (continuous_id.prodMk continuous_const)
  · have he (a : Coefficients c modes eps) := nativeProfile_off_support c heps hsmall M hM pole f a x hx
    simp_rw [he]
    exact continuous_const

end SixBirdsQGGR.Continuum.ActualNativeStrongFamily
end

/-! P6573, original V2.C3.BRACKETS. UNCOMPILED actual consumer.
Append after CompactNativeProfiles. Native C_c difference support and the
actual uniform Jacobian bound earn dominated L2 continuity. The accepted
native C_c density then extends with constant1 to the ENTIRE original Bulk.
No finite total measure, supplied strong family or coefficient rescaling. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal CompactlySupported
namespace SixBirdsQGGR.Continuum.ActualNativeStrongFamily

attribute [local instance] nativeBulkGroup nativeBulkComplex nativeBulkReal nativeModeGroup nativeModeComplex nativeModeReal nativeFieldGroup nativeFieldComplex nativeFieldReal
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualInfiniteNativeReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport NativeChartJacobianLift
open C2NativeLocalizedQuantum

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

/-- A bound before ALL coefficients and native points, earned from the
already constructed actual Jacobians. This does not assert integrability
of a constant on all spacetime; the difference is supported on one compact. -/
theorem nativeProfile_common_bound (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Coefficients c modes eps) (x : FullTarget),
        ‖nativeProfile c heps hsmall M hM pole f a x‖ ≤ C := by
  obtain ⟨J,hJ,hbound⟩ := brick_jacobian_bound c heps hsmall M hM pole
  refine ⟨Real.sqrt J * ‖f.toBoundedContinuousFunction‖,
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),?_⟩
  intro a x
  change ‖(Real.sqrt (jacobian M hM pole (brickPerturbation c heps hsmall a) x) : ℂ) *
    f (transformation pole (brickPerturbation c heps hsmall a) x)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt (hbound a x).2)
    (f.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem native_profile_square_error_tendsto (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) (a₀ : Coefficients c modes eps) :
    Tendsto (fun a : Coefficients c modes eps =>
      ∫ x, ‖nativeProfile c heps hsmall M hM pole f a x -
        nativeProfile c heps hsmall M hM pole f a₀ x‖^2 ∂nativeMeasure M hM)
      (𝓝 a₀) (𝓝 0) := by
  letI : FirstCountableTopology (Coefficients c modes eps) := by
    letI : SecondCountableTopology (Coefficients c modes eps) :=
      TopologicalSpace.secondCountableTopology_induced _ (ℕ → ℝ) Subtype.val
    infer_instance
  obtain ⟨C,hC,hb⟩ := nativeProfile_common_bound c heps hsmall M hM pole f
  let S := nativeSupport pole (tsupport c.chi)
  let D : FullTarget → ℝ := S.indicator (fun _ => (2*C)^2)
  have hS : IsCompact S := nativeSupport_compact pole _ c.compact c.support_domain
  letI : LocallyCompactSpace FullTarget := C3NativeD3StrongContinuity.native_local_compact
  letI : IsLocallyFiniteMeasure (nativeMeasure M hM) :=
    C3NativeD3StrongContinuity.native_measure_locally_finite M hM
  have hD : Integrable D (nativeMeasure M hM) :=
    (integrable_indicator_iff hS.measurableSet).mpr
      (integrableOn_const hS.measure_lt_top.ne (enorm_ne_top (x := ((2*C)^2 : ℝ))))
  have hbound : ∀ᶠ a : Coefficients c modes eps in 𝓝 a₀, ∀ᵐ x ∂nativeMeasure M hM,
      ‖‖nativeProfile c heps hsmall M hM pole f a x -
        nativeProfile c heps hsmall M hM pole f a₀ x‖^2‖ ≤ D x := by
    apply Eventually.of_forall
    intro a
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · have hn : ‖nativeProfile c heps hsmall M hM pole f a x -
          nativeProfile c heps hsmall M hM pole f a₀ x‖ ≤ 2*C :=
        (norm_sub_le _ _).trans (by simpa (config := {congrConsts := false}) only [two_mul] using add_le_add (hb a x) (hb a₀ x))
      have hp := pow_le_pow_left₀ (norm_nonneg
        (nativeProfile c heps hsmall M hM pole f a x -
          nativeProfile c heps hsmall M hM pole f a₀ x)) hn 2
      simpa (config := {congrConsts := false}) only [D,indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖nativeProfile c heps hsmall M hM pole f a x -
        nativeProfile c heps hsmall M hM pole f a₀ x‖))] using hp
    · have ha := nativeProfile_off_support c heps hsmall M hM pole f a x hx
      have h₀ := nativeProfile_off_support c heps hsmall M hM pole f a₀ x hx
      simp (config := {congrConsts := false}) only [D,indicator_of_notMem hx,ha,h₀,sub_self,norm_zero,pow_two,zero_mul,le_refl]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := nativeMeasure M hM)
    (F := fun a x => ‖nativeProfile c heps hsmall M hM pole f a x -
      nativeProfile c heps hsmall M hM pole f a₀ x‖^2)
    (f := fun _ => (0 : ℝ)) D
    (Eventually.of_forall (fun a =>
      (((profile_measurable M hM pole (brickPerturbation c heps hsmall a) f f.continuous.measurable).sub
        (profile_measurable M hM pole (brickPerturbation c heps hsmall a₀) f f.continuous.measurable)).norm.pow_const 2).aestronglyMeasurable))
    hbound hD (ae_of_all _ (fun x => by
      have hc := nativeProfile_parameter_continuous c heps hsmall M hM pole f x
      simpa (config := {congrConsts := false}) only [sub_self,norm_zero,pow_two,zero_mul] using
        (((hc.tendsto a₀).sub_const (nativeProfile c heps hsmall M hM pole f a₀ x)).norm.pow 2)))
  simpa (config := {congrConsts := false}) only [integral_zero] using hlim

/-- AE identity on the OLD targetVector, using actual nonsingularity to
compose its representative equality with the actual native transformation. -/
theorem bulkUnitary_targetVector_ae (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (f : C_c(FullTarget,ℂ)) :
    bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f) =ᵐ[nativeMeasure M hM]
      nativeProfile c heps hsmall M hM pole f a := by
  filter_upwards [bulkUnitary_ae M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f),
    (forward_nonsingular M hM pole (brickPerturbation c heps hsmall a)).ae
      (targetVector_ae M hM f)] with x hx hf
  simpa (config := {congrConsts := false}) only [NativePerturbationHilbertTransport.profile,nativeProfile,hf] using hx

theorem bulkUnitary_Cc_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (f : C_c(FullTarget,ℂ)) :
    Continuous (fun a : Coefficients c modes eps =>
      bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f)) := by
  apply continuous_iff_continuousAt.mpr
  intro a₀
  have he (a : Coefficients c modes eps) :
      ‖bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f) -
        bulkUnitary M hM pole (brickPerturbation c heps hsmall a₀) (targetVector M hM f)‖^2 =
      ∫ x, ‖nativeProfile c heps hsmall M hM pole f a x -
        nativeProfile c heps hsmall M hM pole f a₀ x‖^2 ∂nativeMeasure M hM := by
    rw [C2NativeLocalizedQuantum.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub
      (bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f))
      (bulkUnitary M hM pole (brickPerturbation c heps hsmall a₀) (targetVector M hM f)),
      bulkUnitary_targetVector_ae c heps hsmall M hM pole a f,
      bulkUnitary_targetVector_ae c heps hsmall M hM pole a₀ f] with x hsub ha h₀
    rw [hsub,Pi.sub_apply,ha,h₀]
  have hsq : Tendsto (fun a : Coefficients c modes eps =>
      ‖bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f) -
        bulkUnitary M hM pole (brickPerturbation c heps hsmall a₀) (targetVector M hM f)‖^2)
      (𝓝 a₀) (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [he] using native_profile_square_error_tendsto c heps hsmall M hM pole f a₀
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn : Tendsto (fun a : Coefficients c modes eps =>
      ‖bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (targetVector M hM f) -
        bulkUnitary M hM pole (brickPerturbation c heps hsmall a₀) (targetVector M hM f)‖)
      (𝓝 a₀) (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hn)

theorem bulkUnitary_joint_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    Continuous (fun p : Coefficients c modes eps × Bulk M hM =>
      bulkUnitary M hM pole (brickPerturbation c heps hsmall p.1) p.2) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith' _ 1
    (C3NativeD3StrongContinuity.native_Cc_dense M hM)
  · intro a
    exact (bulkUnitary M hM pole (brickPerturbation c heps hsmall a)).isometry.lipschitz
  · rintro u ⟨f,rfl⟩
    exact bulkUnitary_Cc_continuous c heps hsmall M hM pole f

theorem bulkUnitary_strong_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere) (u : Bulk M hM) :
    Continuous (fun a : Coefficients c modes eps =>
      bulkUnitary M hM pole (brickPerturbation c heps hsmall a) u) :=
  orbit_fixed_second _ (bulkUnitary_joint_continuous c heps hsmall M hM pole) u

end SixBirdsQGGR.Continuum.ActualNativeStrongFamily
end

/-! P6573 original V2.C3.BRACKETS, UNCOMPILED actual consumer.
Append after BulkStrong. ONE completed-four-isometry-family hinge is exposed
at ROOT's explicit request and immediately applied to the actual native
identity+3mode action. It also permits ROOT's sourceIsometry+3identity action
without duplicate tensor induction or another generic qualification lane. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal TensorProduct
namespace SixBirdsQGGR.Continuum.ActualNativeStrongFamily

attribute [local instance] nativeBulkGroup nativeBulkComplex nativeBulkReal nativeModeGroup nativeModeComplex nativeModeReal nativeFieldGroup nativeFieldComplex nativeFieldReal
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualInfiniteNativeReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport

section FourFactors
variable {P E0 E1 E2 E3 : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E0] [InnerProductSpace ℂ E0]
  [NormedAddCommGroup E1] [InnerProductSpace ℂ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℂ E2]
  [NormedAddCommGroup E3] [InnerProductSpace ℂ E3]

private abbrev completedGroup : NormedAddCommGroup
    (C2CompletedHilbertTensor.Completed (A := E0) (B := E1) (C := E2) (D := E3)) := inferInstance
attribute [local instance] completedGroup
private abbrev completedComplex : NormedSpace ℂ
    (C2CompletedHilbertTensor.Completed (A := E0) (B := E1) (C := E2) (D := E3)) := inferInstance
attribute [local instance] completedComplex

/-- ONE actual tensor/completion extension law, for arbitrary parameter
topology. Its inputs are strong vector orbits of four actual isometries;
neither norm continuity of those operators nor separability is assumed. -/
theorem completed_four_joint_continuous
    (f : P → E0 →ₗᵢ[ℂ] E0) (g : P → E1 →ₗᵢ[ℂ] E1)
    (h : P → E2 →ₗᵢ[ℂ] E2) (k : P → E3 →ₗᵢ[ℂ] E3)
    (hf : ∀ v, Continuous (fun p => f p v))
    (hg : ∀ v, Continuous (fun p => g p v))
    (hh : ∀ v, Continuous (fun p => h p v))
    (hk : ∀ v, Continuous (fun p => k p v)) :
    Continuous (fun q : P × C2CompletedHilbertTensor.Completed
        (A := E0) (B := E1) (C := E2) (D := E3) =>
      C2CompletedHilbertTensor.completedMap (f q.1) (g q.1) (h q.1) (k q.1) q.2) := by
  let J : C2CompletedHilbertTensor.Algebraic E0 E1 E2 E3 →L[ℂ]
      C2CompletedHilbertTensor.Completed (A := E0) (B := E1) (C := E2) (D := E3) :=
    UniformSpace.Completion.toComplL
  let L (p : P) : C2CompletedHilbertTensor.Algebraic E0 E1 E2 E3 →ₗ[ℂ]
      C2CompletedHilbertTensor.Completed (A := E0) (B := E1) (C := E2) (D := E3) :=
    (C2CompletedHilbertTensor.completedMap (f p) (g p) (h p) (k p)).toLinearMap.comp J.toLinearMap
  have hpure (v : E0) (w : E1) (x : E2) (y : E3) :
      Continuous (fun p : P => L p (((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y)) := by
    change Continuous (fun p : P => C2CompletedHilbertTensor.completedMap (f p) (g p) (h p) (k p)
      (C2CompletedHilbertTensor.pure v w x y))
    apply continuous_iff_continuousAt.mpr
    intro p₀
    simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.completedMap_pure]
    exact C2CompletedHilbertTensor.pure_tendsto ((hf v).tendsto p₀) ((hg w).tendsto p₀)
      ((hh x).tendsto p₀) ((hk y).tendsto p₀)
  have halg (u : C2CompletedHilbertTensor.Algebraic E0 E1 E2 E3) :
      Continuous (fun p : P => L p u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [map_zero]; exact continuous_const
    | add u v hu hv => simpa (config := {congrConsts := false}) only [map_add] using hu.add hv
    | tmul a y =>
      induction a using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,map_zero]; exact continuous_const
      | add u v hu hv => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,map_add] using hu.add hv
      | tmul b x =>
        induction b using TensorProduct.induction_on with
        | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,map_zero]; exact continuous_const
        | add u v hu hv => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,map_add] using hu.add hv
        | tmul v w => exact hpure v w x y
  have hd : DenseRange J := UniformSpace.Completion.denseRange_coe
  apply continuous_prod_of_dense_continuous_lipschitzWith' _ 1 hd
  · intro p
    exact (C2CompletedHilbertTensor.completedMap (f p) (g p) (h p) (k p)).isometry.lipschitz
  · rintro u ⟨y,rfl⟩
    exact halg y

end FourFactors

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

/-- All original Aux vectors are retained, continuously, by the identity in
the second WithLp factor. Bulk here is the full original weighted native L2. -/
theorem modeUnitary_strong_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (u : C2D3CompletedFieldReturn.H M hM) :
    Continuous (fun a : Coefficients c modes eps =>
      modeUnitary M hM pole (brickPerturbation c heps hsmall a) u) := by
  change Continuous (fun a : Coefficients c modes eps => WithLp.toLp 2
    (bulkUnitary M hM pole (brickPerturbation c heps hsmall a) (WithLp.ofLp u).1,
      (WithLp.ofLp u).2))
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    ((bulkUnitary_strong_continuous c heps hsmall M hM pole (WithLp.ofLp u).1).prodMk continuous_const)

theorem modeUnitary_joint_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    Continuous (fun p : Coefficients c modes eps × C2D3CompletedFieldReturn.H M hM =>
      modeUnitary M hM pole (brickPerturbation c heps hsmall p.1) p.2) := by
  exact continuous_prod_of_dense_continuous_lipschitzWith' _ 1 dense_univ
    (fun a => (modeUnitary M hM pole (brickPerturbation c heps hsmall a)).isometry.lipschitz)
    (fun u _ => modeUnitary_strong_continuous c heps hsmall M hM pole u)

/-- ROOT's requested exact endpoint: actual joint strong action on the
ENTIRE original completed K, same literal coefficient carrier and epsilon. -/
theorem wholeFieldUnitary_joint_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    Continuous (fun p : Coefficients c modes eps × C2D3CompletedFieldReturn.K M hM =>
      wholeFieldUnitary c heps hsmall M hM pole p.1 p.2) := by
  change Continuous (fun p : Coefficients c modes eps × C2D3CompletedFieldReturn.K M hM =>
    C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
      (modeUnitary M hM pole (brickPerturbation c heps hsmall p.1)).toLinearIsometry
      (modeUnitary M hM pole (brickPerturbation c heps hsmall p.1)).toLinearIsometry
      (modeUnitary M hM pole (brickPerturbation c heps hsmall p.1)).toLinearIsometry p.2)
  exact completed_four_joint_continuous (fun _ : Coefficients c modes eps => LinearIsometry.id)
    (fun a => (modeUnitary M hM pole (brickPerturbation c heps hsmall a)).toLinearIsometry)
    (fun a => (modeUnitary M hM pole (brickPerturbation c heps hsmall a)).toLinearIsometry)
    (fun a => (modeUnitary M hM pole (brickPerturbation c heps hsmall a)).toLinearIsometry)
    (fun _ => continuous_const) (modeUnitary_strong_continuous c heps hsmall M hM pole)
    (modeUnitary_strong_continuous c heps hsmall M hM pole)
    (modeUnitary_strong_continuous c heps hsmall M hM pole)

theorem wholeFieldUnitary_strong_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : C2D3CompletedFieldReturn.K M hM) :
    Continuous (fun a : Coefficients c modes eps => wholeFieldUnitary c heps hsmall M hM pole a v) :=
  orbit_fixed_second _ (wholeFieldUnitary_joint_continuous c heps hsmall M hM pole) v

/-- Inverse strong continuity is earned by the unitary distance identity;
no separate inverse-spatial-family estimate or operator-norm limit. -/
theorem wholeFieldUnitary_inverse_strong_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : C2D3CompletedFieldReturn.K M hM) :
    Continuous (fun a : Coefficients c modes eps => (wholeFieldUnitary c heps hsmall M hM pole a).symm v) :=
  orbit_fixed_second _ (inverse_joint_of_joint
    (wholeFieldUnitary c heps hsmall M hM pole)
    (wholeFieldUnitary_joint_continuous c heps hsmall M hM pole)) v

theorem wholeFieldUnitary_inverse_joint_continuous (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    Continuous (fun p : Coefficients c modes eps × C2D3CompletedFieldReturn.K M hM =>
      (wholeFieldUnitary c heps hsmall M hM pole p.1).symm p.2) :=
  inverse_joint_of_joint (wholeFieldUnitary c heps hsmall M hM pole)
    (wholeFieldUnitary_joint_continuous c heps hsmall M hM pole)

end SixBirdsQGGR.Continuum.ActualNativeStrongFamily
end

/-! ROOT construction for original V2.C3.BRACKETS, UNCOMPILED.
Fused consumer will import ActualInfiniteNativeReturn and ActualNativeStrongFamily.
The original common brick, actual image-source registers, ALL Aux and ENTIRE K
are retained. No continuity/unitarity/W premise is supplied by a record. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.ActualNativeStrongFamily.UnitaryLp
open MeasureTheory Filter
open scoped Topology Classical
variable {P V : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
private instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
private theorem W_section_memLp
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    MemLp (fun a => U a (ψ a)) 2
      (μ) := by
  apply (Lp.memLp ψ).of_le
  · exact (hc).comp_aestronglyMeasurable
      (hid.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable ψ))
  · exact ae_of_all _ (fun a => ((U a).norm_map (ψ a)).le)

private theorem W_inverse_section_memLp
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    MemLp (fun a => (U a).symm (ψ a)) 2
      (μ) := by
  apply (Lp.memLp ψ).of_le
  · exact (hi).comp_aestronglyMeasurable
      (hid.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable ψ))
  · exact ae_of_all _ (fun a => ((U a).symm.norm_map (ψ a)).le)

private def multiplicationValue
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) : Lp V 2 μ :=
  (W_section_memLp μ U hc hi hid ψ).toLp _

private def inverseMultiplicationValue
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) : Lp V 2 μ :=
  (W_inverse_section_memLp μ U hc hi hid ψ).toLp _

private theorem multiplicationValue_ae
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    multiplicationValue μ U hc hi hid ψ =ᵐ[μ]
      (fun a => U a (ψ a)) :=
  (W_section_memLp μ U hc hi hid ψ).coeFn_toLp

private theorem inverseMultiplicationValue_ae
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    inverseMultiplicationValue μ U hc hi hid ψ =ᵐ[μ]
      (fun a => (U a).symm (ψ a)) :=
  (W_inverse_section_memLp μ U hc hi hid ψ).coeFn_toLp

private theorem multiplicationValue_add
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ φ : Lp V 2 μ) :
    multiplicationValue μ U hc hi hid (ψ+φ) =
      multiplicationValue μ U hc hi hid ψ + multiplicationValue μ U hc hi hid φ := by
  apply Lp.ext
  filter_upwards [multiplicationValue_ae μ U hc hi hid (ψ+φ),
    multiplicationValue_ae μ U hc hi hid ψ,
    multiplicationValue_ae μ U hc hi hid φ, Lp.coeFn_add ψ φ,
    Lp.coeFn_add (multiplicationValue μ U hc hi hid ψ)
      (multiplicationValue μ U hc hi hid φ)] with a h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅,Pi.add_apply,h₂,h₃,h₄,Pi.add_apply,map_add]

private theorem multiplicationValue_smul
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (r : ℂ) (ψ : Lp V 2 μ) :
    multiplicationValue μ U hc hi hid (r • ψ) =
      r • multiplicationValue μ U hc hi hid ψ := by
  apply Lp.ext
  filter_upwards [multiplicationValue_ae μ U hc hi hid (r • ψ),
    multiplicationValue_ae μ U hc hi hid ψ, Lp.coeFn_smul r ψ,
    Lp.coeFn_smul r (multiplicationValue μ U hc hi hid ψ)] with a h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.smul_apply,h₂,h₃,Pi.smul_apply,map_smul]

private theorem multiplicationValue_norm
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    ‖multiplicationValue μ U hc hi hid ψ‖ = ‖ψ‖ := by
  change ‖(W_section_memLp μ U hc hi hid ψ).toLp _‖ = ‖ψ‖
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_congr_norm_ae (ae_of_all _ (fun a => (U a).norm_map (ψ a)))]

private def multiplicationIsometry
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) : Lp V 2 μ →ₗᵢ[ℂ] Lp V 2 μ where
  toFun := multiplicationValue μ U hc hi hid
  map_add' := multiplicationValue_add μ U hc hi hid
  map_smul' := multiplicationValue_smul μ U hc hi hid
  norm_map' := multiplicationValue_norm μ U hc hi hid

private theorem multiplicationValue_inverse
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    multiplicationValue μ U hc hi hid
      (inverseMultiplicationValue μ U hc hi hid ψ) = ψ := by
  apply Lp.ext
  filter_upwards [multiplicationValue_ae μ U hc hi hid
      (inverseMultiplicationValue μ U hc hi hid ψ),
    inverseMultiplicationValue_ae μ U hc hi hid ψ] with a h₁ h₂
  rw [h₁,h₂,LinearIsometryEquiv.apply_symm_apply]

/-- An ACTUALLY constructed surjective unitary on the entire original
coefficient L2(K), not a supplied measurable/unitary-family record. -/
private def multiplicationUnitary
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ :=
  LinearIsometryEquiv.ofSurjective (multiplicationIsometry μ U hc hi hid)
    (fun ψ => ⟨inverseMultiplicationValue μ U hc hi hid ψ,
      multiplicationValue_inverse μ U hc hi hid ψ⟩)


/-- Shared computed multiplication law, consumed by the actual original
brick AND the finite-box W_I consumer. Internals remain private. -/
def familyUnitary
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ :=
  multiplicationUnitary μ U hc hi hid

theorem familyUnitary_ae
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    familyUnitary μ U hc hi hid ψ =ᵐ[μ] (fun a => U a (ψ a)) :=
  multiplicationValue_ae μ U hc hi hid ψ

theorem familyUnitary_symm_ae
    (μ : Measure P) (U : P → V ≃ₗᵢ[ℂ] V)
    (hc : Continuous (fun p : P × V => U p.1 p.2))
    (hi : Continuous (fun p : P × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : P → P)) (ψ : Lp V 2 μ) :
    (familyUnitary μ U hc hi hid).symm ψ =ᵐ[μ] (fun a => (U a).symm (ψ a)) := by
  have he : (familyUnitary μ U hc hi hid).symm ψ = inverseMultiplicationValue μ U hc hi hid ψ :=
    (Equiv.symm_apply_eq (familyUnitary μ U hc hi hid).toLinearEquiv.toEquiv).2
      (multiplicationValue_inverse μ U hc hi hid ψ).symm
  rw [he]
  exact inverseMultiplicationValue_ae μ U hc hi hid ψ

end SixBirdsQGGR.Continuum.ActualNativeStrongFamily.UnitaryLp

namespace SixBirdsQGGR.Continuum.ActualNativeStrongFamily.ActualCoupledTransport

attribute [local instance] nativeBulkGroup nativeBulkComplex nativeBulkReal nativeModeGroup nativeModeComplex nativeModeReal nativeFieldGroup nativeFieldComplex nativeFieldReal
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SourceChart
open ActualOriginalSourceFrames
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2D3CompletedFieldReturn

/-- Reversing the ACTUAL source frame is its adjoint. -/
theorem sourceFrame_reverse (z base : D3CountingMatter.Parameter) :
    sourceFrame base z = (sourceFrame z base).adjoint := by
  delta sourceFrame sourceMatrix
  rw [← operatorOfMatrix_star, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem sourceFrame_inverse (z base : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base)
    (v : InternalHilbert) : sourceFrame z base (sourceFrame base z v) = v := by
  rw [sourceFrame_reverse z base]
  exact congrArg (fun A : InternalHilbert →L[ℂ] InternalHilbert => A v)
    (sourceFrame_unitary z base hz hb).2

/-- This is the old completed lift, with the reverse actual source frame
as an explicitly derived inverse on every completed tensor vector. -/
theorem nativeFrame_inverse (M : ℝ) (hM : 0 < M)
    (z base : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base)
    (v : K M hM) :
    nativeFrame M hM z base hz hb (nativeFrame M hM base z hb hz v) = v := by
  have he := C3NativeD3FactorCovariance.completed_operator_ext M hM
    ((nativeFrame M hM z base hz hb).toContinuousLinearMap.comp
      (nativeFrame M hM base z hb hz).toContinuousLinearMap)
    (ContinuousLinearMap.id ℂ (K M hM)) (by
      intro a b c d
      change nativeFrame M hM z base hz hb
        (nativeFrame M hM base z hb hz (C2CompletedHilbertTensor.pure a b c d)) =
          C2CompletedHilbertTensor.pure a b c d
      delta nativeFrame
      rw [C2CompletedHilbertTensor.completedMap_pure,
        C2CompletedHilbertTensor.completedMap_pure]
      change C2CompletedHilbertTensor.pure
        (sourceFrame z base (sourceFrame base z a)) b c d = _
      rw [sourceFrame_inverse z base hz hb])
  exact congrArg (fun A => A v) he

def sourceUnitary (M : ℝ) (hM : 0 < M)
    (z base : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    K M hM ≃ₗᵢ[ℂ] K M hM :=
  LinearIsometryEquiv.ofSurjective (nativeFrame M hM z base hz hb)
    (fun v => ⟨nativeFrame M hM base z hb hz v, nativeFrame_inverse M hM z base hz hb v⟩)

theorem sourceUnitary_reverse_apply (M : ℝ) (hM : 0 < M)
    (z base : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base)
    (v : K M hM) :
    (sourceUnitary M hM z base hz hb).symm v = sourceUnitary M hM base z hb hz v := by
  exact (Equiv.symm_apply_eq (sourceUnitary M hM z base hz hb).toLinearEquiv.toEquiv).2
    (nativeFrame_inverse M hM z base hz hb v).symm

namespace Chosen
open ActualInfiniteNativeReturn.Chosen

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)

abbrev A := Coefficient c M hM pole z hz hT hell

local instance coefficientTopology : TopologicalSpace (A c M hM pole z hz hT hell) :=
  ActualCoefficientBrick.actualCoefficientsTopologicalSpace c modes _
local instance coefficientMeasurable : MeasurableSpace (A c M hM pole z hz hT hell) :=
  ActualCoefficientBrick.actualCoefficientsMeasurableSpace c modes _
local instance coefficientBorel : BorelSpace (A c M hM pole z hz hT hell) :=
  ActualCoefficientBrick.actualCoefficientsBorelSpace c modes _
local instance coefficientSecondCountable : SecondCountableTopology (A c M hM pole z hz hT hell) :=
  TopologicalSpace.secondCountableTopology_induced _ (ℕ → ℝ) Subtype.val
local instance coefficientPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace (A c M hM pole z hz hT hell) := by
  letI : TopologicalSpace.PseudoMetrizableSpace (ℕ → ℝ) := by infer_instance
  exact Topology.IsInducing.pseudoMetrizableSpace
    (X := A c M hM pole z hz hT hell) (Y := ℕ → ℝ) (f := Subtype.val) ⟨rfl⟩

def massParameter (a : A c M hM pole z hz hT hell) : D3CountingMatter.Parameter :=
  sourceMass c M hM pole z hz (S c modes (C.positive c M hM pole z hz hT hell) a)

theorem massParameter_chart (a : A c M hM pole z hz hT hell) :
    D3CountingMatter.chart (massParameter c M hM pole z hz hT hell a) :=
  ActualSmoothConstraintAdmission.Common.chosenBrick_source_chart c M hM pole z hz hT hell a

theorem massParameter_continuous : Continuous (massParameter c M hM pole z hz hT hell) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (sourceMass_continuousAt c M hM pole z hz
    (S c modes (C.positive c M hM pole z hz hT hell) a)
    (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).2.1).comp
      (S_continuous c modes (C.positive c M hM pole z hz hT hell)).continuousAt

theorem massParameter_actual_images (a : A c M hM pole z hz hT hell) :
    massParameter c M hM pole z hz hT hell a =
      ((nativeMeasure M hM).real (ActualInfiniteNativeReturn.Chosen.map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 0),
       (nativeMeasure M hM).real (ActualInfiniteNativeReturn.Chosen.map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2) :=
  ActualInfiniteNativeReturn.sourceMass_image c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) M hM pole z hz a

def frame (a : A c M hM pole z hz hT hell) : K M hM ≃ₗᵢ[ℂ] K M hM :=
  sourceUnitary M hM (massParameter c M hM pole z hz hT hell a) z
    (massParameter_chart c M hM pole z hz hT hell a) hz

theorem sourceOrbit_continuous (v : InternalHilbert) :
    Continuous (fun a : A c M hM pole z hz hT hell =>
      sourceIsometry (massParameter c M hM pole z hz hT hell a) z
        (massParameter_chart c M hM pole z hz hT hell a) hz v) := by
  have hf : Continuous (fun a : A c M hM pole z hz hT hell =>
      frameFunction (massParameter c M hM pole z hz hT hell a,z)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hmem : (massParameter c M hM pole z hz hT hell a,z) ∈ frameDomain :=
      ⟨massParameter_chart c M hM pole z hz hT hell a,hz⟩
    have hframe : ContinuousAt frameFunction (massParameter c M hM pole z hz hT hell a,z) :=
      frameFunction_smooth.continuousOn.continuousAt (frameDomain_open.mem_nhds hmem)
    have hpair : ContinuousAt (fun a' : A c M hM pole z hz hT hell =>
        (massParameter c M hM pole z hz hT hell a',z)) a :=
      (massParameter_continuous c M hM pole z hz hT hell).continuousAt.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun a' : A c M hM pole z hz hT hell =>
      (massParameter c M hM pole z hz hT hell a',z)) (x := a) hframe hpair
  exact hf.clm_apply continuous_const

theorem frame_joint_continuous :
    Continuous (fun p : A c M hM pole z hz hT hell × K M hM =>
      frame c M hM pole z hz hT hell p.1 p.2) := by
  exact ActualNativeStrongFamily.completed_four_joint_continuous
    (fun a : A c M hM pole z hz hT hell =>
      sourceIsometry (massParameter c M hM pole z hz hT hell a) z
        (massParameter_chart c M hM pole z hz hT hell a) hz)
    (fun _ => LinearIsometry.id) (fun _ => LinearIsometry.id) (fun _ => LinearIsometry.id)
    (sourceOrbit_continuous c M hM pole z hz hT hell)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => continuous_const)

/-- The actual coupled pointwise W: native half-density pullback and the
INVERSE actual two-register relative source frame, on the original ENTIRE K.
This W is the P6519 untwister S* tensor P_f*; the physical domain is W*D0. -/
def W (a : A c M hM pole z hz hT hell) : K M hM ≃ₗᵢ[ℂ] K M hM :=
  (ActualInfiniteNativeReturn.Chosen.unitary c M hM pole z hz hT hell a).trans
    (frame c M hM pole z hz hT hell a).symm

theorem W_joint_continuous :
    Continuous (fun p : A c M hM pole z hz hT hell × K M hM =>
      W c M hM pole z hz hT hell p.1 p.2) := by
  have hn := ActualNativeStrongFamily.wholeFieldUnitary_joint_continuous c
    (C.positive c M hM pole z hz hT hell) (C.small c M hM pole z hz hT hell) M hM pole
  exact (inverse_joint_of_joint (frame c M hM pole z hz hT hell)
    (frame_joint_continuous c M hM pole z hz hT hell)).comp
      (continuous_fst.prodMk hn)

theorem W_inverse_orbit_continuous (v : K M hM) :
    Continuous (fun a : A c M hM pole z hz hT hell => (W c M hM pole z hz hT hell a).symm v) :=
  orbit_fixed_second _ (inverse_joint_of_joint (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell)) v

theorem W_inverse_joint_continuous :
    Continuous (fun p : A c M hM pole z hz hT hell × K M hM =>
      (W c M hM pole z hz hT hell p.1).symm p.2) :=
  inverse_joint_of_joint (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell)

def coefficientMeasure : Measure (A c M hM pole z hz hT hell) :=
  ActualCoefficientBrick.actualCoefficientMeasure c modes (C.epsilon c M hM pole z hz hT hell)

abbrev L2 := Lp (K M hM) 2 (coefficientMeasure c M hM pole z hz hT hell)

/-- The second-countable factor is the ORIGINAL coefficient carrier.
The full original K is not assumed separable. -/
theorem W_section_memLp (ψ : L2 c M hM pole z hz hT hell) :
    MemLp (fun a => W c M hM pole z hz hT hell a (ψ a)) 2
      (coefficientMeasure c M hM pole z hz hT hell) :=
  UnitaryLp.W_section_memLp (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

theorem W_inverse_section_memLp (ψ : L2 c M hM pole z hz hT hell) :
    MemLp (fun a => (W c M hM pole z hz hT hell a).symm (ψ a)) 2
      (coefficientMeasure c M hM pole z hz hT hell) :=
  UnitaryLp.W_inverse_section_memLp (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

def multiplicationValue (ψ : L2 c M hM pole z hz hT hell) : L2 c M hM pole z hz hT hell :=
  UnitaryLp.multiplicationValue (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

def inverseMultiplicationValue (ψ : L2 c M hM pole z hz hT hell) : L2 c M hM pole z hz hT hell :=
  UnitaryLp.inverseMultiplicationValue (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

theorem multiplicationValue_ae (ψ : L2 c M hM pole z hz hT hell) :
    multiplicationValue c M hM pole z hz hT hell ψ =ᵐ[coefficientMeasure c M hM pole z hz hT hell]
      (fun a => W c M hM pole z hz hT hell a (ψ a)) :=
  UnitaryLp.multiplicationValue_ae (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

theorem inverseMultiplicationValue_ae (ψ : L2 c M hM pole z hz hT hell) :
    inverseMultiplicationValue c M hM pole z hz hT hell ψ =ᵐ[coefficientMeasure c M hM pole z hz hT hell]
      (fun a => (W c M hM pole z hz hT hell a).symm (ψ a)) :=
  UnitaryLp.inverseMultiplicationValue_ae (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

theorem multiplicationValue_add (ψ φ : L2 c M hM pole z hz hT hell) :
    multiplicationValue c M hM pole z hz hT hell (ψ+φ) =
      multiplicationValue c M hM pole z hz hT hell ψ + multiplicationValue c M hM pole z hz hT hell φ :=
  UnitaryLp.multiplicationValue_add (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ φ

theorem multiplicationValue_smul (r : ℂ) (ψ : L2 c M hM pole z hz hT hell) :
    multiplicationValue c M hM pole z hz hT hell (r • ψ) =
      r • multiplicationValue c M hM pole z hz hT hell ψ :=
  UnitaryLp.multiplicationValue_smul (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id r ψ

theorem multiplicationValue_norm (ψ : L2 c M hM pole z hz hT hell) :
    ‖multiplicationValue c M hM pole z hz hT hell ψ‖ = ‖ψ‖ :=
  UnitaryLp.multiplicationValue_norm (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

def multiplicationIsometry : L2 c M hM pole z hz hT hell →ₗᵢ[ℂ] L2 c M hM pole z hz hT hell :=
  UnitaryLp.multiplicationIsometry (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id

theorem multiplicationValue_inverse (ψ : L2 c M hM pole z hz hT hell) :
    multiplicationValue c M hM pole z hz hT hell
      (inverseMultiplicationValue c M hM pole z hz hT hell ψ) = ψ :=
  UnitaryLp.multiplicationValue_inverse (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id ψ

def multiplicationUnitary : L2 c M hM pole z hz hT hell ≃ₗᵢ[ℂ] L2 c M hM pole z hz hT hell :=
  UnitaryLp.multiplicationUnitary (coefficientMeasure c M hM pole z hz hT hell) (W c M hM pole z hz hT hell)
    (W_joint_continuous c M hM pole z hz hT hell) (W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id

end Chosen
end SixBirdsQGGR.Continuum.ActualNativeStrongFamily.ActualCoupledTransport
end
