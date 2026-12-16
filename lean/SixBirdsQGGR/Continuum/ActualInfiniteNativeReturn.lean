import SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission
import SixBirdsQGGR.Continuum.NativePerturbationHilbertTransport

/-! P6568, original V2.C3.BRACKETS. Proposed source; UNCOMPILED.
ROOT alone compiles/integrates. Imports needed in the eventual owner:
  SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission
  SixBirdsQGGR.Continuum.NativePerturbationHilbertTransport
The chosen original epsilon is not modified. The actual smooth-series
displacement, whole native measure/pole and entire old completed K survive.
No supplied Lipschitz/image-volume/unitary/finite-return field occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal
namespace SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport

/-- Actual evaluation, factored through the existing full-F finite-jet CLM.
The compact carrier is a singleton solely to evaluate an arbitrary source
point; it does not replace the native integration support or source cube. -/
def valueAt (x : ActualSmoothFiniteJetDomain.SmoothTangent.Source) : F →L[ℝ] TX :=
  extractValue.comp ((ContinuousMap.evalCLM ℝ ()).comp
    (jetAlong (ContinuousMap.const Unit x) 1))

@[simp] theorem valueAt_apply (x : ActualSmoothFiniteJetDomain.SmoothTangent.Source) (u : F) : valueAt x u = u.val x := by
  change continuousMultilinearCurryFin0 ℝ ActualSmoothFiniteJetDomain.SmoothTangent.Source TX
    (iteratedFDeriv ℝ 0 u.val x) = u.val x
  simp (config := {congrConsts := false}) only [continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply]

theorem extendNative_at_continuous {T0 ell : ℝ} (c : Cutoff T0 ell)
    (v : StereoCoordinates) : Continuous (fun u : F => extendNative c u v) := by
  have h : Continuous (fun u : F => (c.chi v : ℝ) •
      txToNative (valueAt (spatial ell v) u)) := continuous_const.smul
    (txToNative.continuous.comp (valueAt (spatial ell v)).continuous)
  simpa (config := {congrConsts := false}) only [valueAt_apply,extendNative] using h

theorem extendNative_zero_off_support {T0 ell : ℝ} (c : Cutoff T0 ell)
    (u : F) (v : StereoCoordinates) (hv : v ∉ tsupport c.chi) : extendNative c u v = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hv (extendNative_tsupport c u h))

theorem extendNative_fderiv_zero_off_support {T0 ell : ℝ} (c : Cutoff T0 ell)
    (u : F) (v : StereoCoordinates) (hv : v ∉ tsupport c.chi) :
    fderiv ℝ (extendNative c u) v = 0 := by
  have he : extendNative c u =ᶠ[𝓝 v] (fun _ => (0 : StereoCoordinates)) := by
    filter_upwards [(isClosed_tsupport c.chi).isOpen_compl.mem_nhds hv] with w hw
    exact extendNative_zero_off_support c u w hw
  exact ((hasFDerivAt_const (0 : StereoCoordinates) v).congr_of_eventuallyEq he).fderiv

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

/-- Merely the literal adapter from the already accepted full-F finite sums
to the already accepted original prefix parameter. No new convergence proof
or shell-order premise is introduced. -/
theorem finitePrefix_eq_truncate (N : ℕ) (a : Coefficients c modes eps) :
    finitePrefix c N a = S c modes heps (truncateCoefficient c modes heps N a) := by
  have hs := S_restrict c modes heps (Finset.range N) a
  have ha : restrictCoefficient c modes heps (Finset.range N) a =
      truncateCoefficient c modes heps N a := by
    apply Subtype.ext
    funext j
    simp (config := {congrConsts := false}) only [restrictCoefficient_apply,truncateCoefficient,Finset.mem_range]
  rw [ha] at hs
  exact hs.symm

theorem finitePrefix_native_parameter (N : ℕ) (a : Coefficients c modes eps) :
    extendNative c (finitePrefix c N a) =
      NativePerturbationRegionReturn.fourierDisplacement c (1/2)
        (prefixParameter c modes heps hsmall a N) := by
  rw [finitePrefix_eq_truncate c heps]
  exact S_truncate_original_parameter c modes heps hsmall N a

/-- Actual full-F convergence is RETURNED to pointwise native displacements
by the actual cutoff extension. The native derivative has not been frozen. -/
theorem native_prefix_tendsto (a : Coefficients c modes eps) (v : StereoCoordinates) :
    Tendsto (fun N => extendNative c (finitePrefix c N a) v) atTop
      (𝓝 (extendNative c (S c modes heps a) v)) :=
  ((extendNative_at_continuous c v).tendsto _).comp (finitePrefix_tendsto c heps a)

include hsmall in
/-- Independent closed-inequality limit law applied to actual finite native
prefixes, EACH already admitted by the SAME original k=1/2 constructor.
This earns one bound for the infinite field, without shrinking epsilon. -/
theorem brick_native_lipschitz (a : Coefficients c modes eps) :
    LipschitzWith (1/2) (extendNative c (S c modes heps a)) := by
  have hp (N : ℕ) : LipschitzWith (1/2) (extendNative c (finitePrefix c N a)) := by
    rw [finitePrefix_native_parameter c heps hsmall]
    exact NativePerturbationRegionReturn.fourier_family_lipschitz c (1/2)
      (prefixParameter c modes heps hsmall a N)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  exact le_of_tendsto ((native_prefix_tendsto c heps a v).dist
    (native_prefix_tendsto c heps a w))
      (Eventually.of_forall (fun N => (hp N).dist_le_mul v w))

/-- The actual infinite-field perturbation: every field is constructed from
the accepted smooth carrier, its exact cutoff and the earned fixed bound. -/
def brickPerturbation (a : Coefficients c modes eps) : Perturbation where
  displacement := extendNative c (S c modes heps a)
  bound := 1/2
  small := by norm_num
  lipschitz := brick_native_lipschitz c heps hsmall a
  smooth := extendNative_smooth c (S c modes heps a)
  support := tsupport c.chi
  support_domain := c.support_domain
  off_support := extendNative_zero_off_support c (S c modes heps a)

def coordinateMap (a : Coefficients c modes eps) : StereoCoordinates ≃ₜ StereoCoordinates :=
  NativeCoordinatePerturbation.homeomorph (extendNative c (S c modes heps a))
    (by norm_num : (1/2 : ℝ≥0) < 1) (brick_native_lipschitz c heps hsmall a)

/-- Both directions are smooth, preserve the actual UV<1 domain, and have
the genuine nonsingular Id+Dd derivative. This consumes the constructed
Banach inverse and smooth inverse theorem, not an assumed diffeomorphism. -/
theorem coordinate_diffeomorphism (a : Coefficients c modes eps) :
    (∀ v, coordinateMap c heps hsmall a v = v+extendNative c (S c modes heps a) v) ∧
    ContDiff ℝ ∞ (coordinateMap c heps hsmall a : StereoCoordinates → StereoCoordinates) ∧
    ContDiff ℝ ∞ ((coordinateMap c heps hsmall a).symm : StereoCoordinates → StereoCoordinates) ∧
    (∀ v, coordinateMap c heps hsmall a v ∈ coordinateDomain ↔ v ∈ coordinateDomain) ∧
    (∀ v, (coordinateMap c heps hsmall a).symm v ∈ coordinateDomain ↔ v ∈ coordinateDomain) ∧
    (∀ v, (ContinuousLinearMap.id ℝ StereoCoordinates +
      fderiv ℝ (extendNative c (S c modes heps a)) v).det ≠ 0) := by
  let d := extendNative c (S c modes heps a)
  have hk : (1/2 : ℝ≥0) < 1 := by norm_num
  have hd := brick_native_lipschitz c heps hsmall a
  exact ⟨fun _ => rfl,
    NativeCoordinatePerturbation.smooth_homeomorph d hk hd (extendNative_smooth c _),
    NativeCoordinatePerturbation.smooth_homeomorph_symm d hk hd (extendNative_smooth c _),
    NativeCoordinatePerturbation.mem_coordinateDomain_iff d hk hd (tsupport c.chi)
      c.support_domain (extendNative_zero_off_support c _),
    NativeCoordinatePerturbation.symm_mem_coordinateDomain_iff d hk hd (tsupport c.chi)
      c.support_domain (extendNative_zero_off_support c _),
    NativeCoordinatePerturbation.derivative_det_ne_zero d hk hd⟩

def nativeMap (pole : Sphere) (a : Coefficients c modes eps) : FullTarget ≃ᵐ FullTarget :=
  transformation pole (brickPerturbation c heps hsmall a)

theorem nativeMap_pole (pole : Sphere) (a : Coefficients c modes eps)
    (x : FullTarget) (hx : x.val.2 = pole) : nativeMap c heps hsmall pole a x = x :=
  NativeChartJacobianLift.lift_at_pole pole _ _ x hx

/-- The lift of the smooth coordinate diffeomorphism is the identity off a
compact actual native support, in BOTH directions. This pays the pole-chart
gluing duty instead of inferring smoothness at the pole from pointwise fixing. -/
theorem native_compact_support (pole : Sphere) (a : Coefficients c modes eps) :
    IsCompact (NativeChartJacobianLift.nativeSupport pole (tsupport c.chi)) ∧
      (∀ x ∉ NativeChartJacobianLift.nativeSupport pole (tsupport c.chi),
        nativeMap c heps hsmall pole a x = x) ∧
      (∀ x ∉ NativeChartJacobianLift.nativeSupport pole (tsupport c.chi),
        (nativeMap c heps hsmall pole a).symm x = x) := by
  let d := extendNative c (S c modes heps a)
  have hk : (1/2 : ℝ≥0) < 1 := by norm_num
  have hd := brick_native_lipschitz c heps hsmall a
  have hF := NativeCoordinatePerturbation.mem_coordinateDomain_iff d hk hd (tsupport c.chi)
    c.support_domain (extendNative_zero_off_support c _)
  refine ⟨NativeChartJacobianLift.nativeSupport_compact pole _ c.compact c.support_domain,?_,?_⟩
  · exact NativeChartJacobianLift.lift_eq_self_outside_support pole
      (coordinateMap c heps hsmall a) hF (tsupport c.chi)
      (fun v hv => NativeCoordinatePerturbation.off_support d hk hd (tsupport c.chi)
        (extendNative_zero_off_support c _) hv)
  · exact NativeChartJacobianLift.lift_eq_self_outside_support pole
      (coordinateMap c heps hsmall a).symm (NativeChartJacobianLift.preservesDomain_symm _ hF)
      (tsupport c.chi) (fun v hv => NativeCoordinatePerturbation.symm_off_support d hk hd
        (tsupport c.chi) (extendNative_zero_off_support c _) hv)

theorem nativeMap_identity_near_pole (pole : Sphere) (a : Coefficients c modes eps)
    (x : FullTarget) (hx : x.val.2 = pole) :
    ∃ O : Set FullTarget, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      nativeMap c heps hsmall pole a y = y ∧ (nativeMap c heps hsmall pole a).symm y = y := by
  have hs := native_compact_support c heps hsmall pole a
  have hxK : x ∉ NativeChartJacobianLift.nativeSupport pole (tsupport c.chi) := by
    rintro ⟨v,hv,he⟩
    have hn := NativeChartJacobianLift.nativeStereo_ne_pole pole v
    rw [he] at hn
    exact hn hx
  exact ⟨(NativeChartJacobianLift.nativeSupport pole (tsupport c.chi))ᶜ,
    hs.1.isClosed.isOpen_compl,hxK,fun y hy => ⟨hs.2.1 y hy,hs.2.2 y hy⟩⟩

/-- ENTIRE native set-volume law, including infinite-mass sets. Finiteness is
required only later for the real source volumes, never for the spacetime. -/
theorem native_image_volume (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (R : Set FullTarget) (hR : MeasurableSet R) :
    nativeMeasure M hM (nativeMap c heps hsmall pole a '' R) =
      ∫⁻ x in R, ENNReal.ofReal (jacobian M hM pole (brickPerturbation c heps hsmall a) x)
        ∂nativeMeasure M hM := by
  exact NativeChartJacobianLift.native_image_volume M hM pole
    (coordinateMap c heps hsmall a)
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff _ (by norm_num)
      (brick_native_lipschitz c heps hsmall a) (tsupport c.chi) c.support_domain
      (extendNative_zero_off_support c _))
    (NativeCoordinatePerturbation.derivative (extendNative c (S c modes heps a)))
    (fun v _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph _ (by norm_num)
      (brick_native_lipschitz c heps hsmall a) (extendNative_smooth c _) v) hR

/-- ONE actual Jacobian bound before all coefficients, with the same compact
cutoff and old half-Lipschitz constant. This imports the existing earned
rho/determinant bound, rather than assuming integrability or a volume law. -/
theorem brick_jacobian_bound (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Coefficients c modes eps) (x : FullTarget),
      0 ≤ jacobian M hM pole (brickPerturbation c heps hsmall a) x ∧
      jacobian M hM pole (brickPerturbation c heps hsmall a) x ≤ C :=
  NativePerturbationRegionReturn.actual_nativeJac_uniform_bound M hM pole
    (fun a : Coefficients c modes eps => extendNative c (S c modes heps a))
    (by norm_num) (brick_native_lipschitz c heps hsmall)
    (fun a => extendNative_smooth c _) (tsupport c.chi) c.compact c.support_domain
    (fun a => extendNative_zero_off_support c _)

theorem real_image_integral (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (R : Set FullTarget) (hR : MeasurableSet R)
    (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) :
    IntegrableOn (jacobian M hM pole (brickPerturbation c heps hsmall a)) R
        (nativeMeasure M hM) ∧
      nativeMeasure M hM (nativeMap c heps hsmall pole a '' R) < (⊤ : ENNReal) ∧
      (∫ x in R, jacobian M hM pole (brickPerturbation c heps hsmall a) x
        ∂nativeMeasure M hM) = (nativeMeasure M hM).real (nativeMap c heps hsmall pole a '' R) := by
  obtain ⟨C,hC,hbound⟩ := brick_jacobian_bound c heps hsmall M hM pole
  have hi := NativePerturbationRegionReturn.jac_integrableOn M hM _
    (jacobian_measurable M hM pole (brickPerturbation c heps hsmall a)) C hC
    (fun x => (hbound a x).1) (fun x => (hbound a x).2) R hRfin
  have hv := NativePerturbationRegionReturn.actual_image_integral M hM pole
    (extendNative c (S c modes heps a)) (by norm_num)
    (brick_native_lipschitz c heps hsmall a) (extendNative_smooth c _)
    (tsupport c.chi) c.support_domain (extendNative_zero_off_support c _)
    C hC (fun x => (hbound a x).2) R hR hRfin
  exact ⟨hi,hv⟩

def wholeFieldUnitary (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) :
    C2D3CompletedFieldReturn.K M hM ≃ₗᵢ[ℂ] C2D3CompletedFieldReturn.K M hM :=
  fieldUnitary M hM pole (brickPerturbation c heps hsmall a)

/-- Both source registers and all three entire H=Bulk+Aux factors remain.
This formula extends to all of K by the accepted completed-map construction. -/
theorem wholeFieldUnitary_pure (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (v : C2D3CompletedFieldReturn.InternalHilbert)
    (b d e : C2D3CompletedFieldReturn.H M hM) :
    wholeFieldUnitary c heps hsmall M hM pole a (C2CompletedHilbertTensor.pure v b d e) =
      C2CompletedHilbertTensor.pure v
        (modeUnitary M hM pole (brickPerturbation c heps hsmall a) b)
        (modeUnitary M hM pole (brickPerturbation c heps hsmall a) d)
        (modeUnitary M hM pole (brickPerturbation c heps hsmall a) e) :=
  fieldIsometry_pure M hM pole (brickPerturbation c heps hsmall a) v b d e

theorem all_auxiliary_retained (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (u : C2NativeLocalizedQuantum.Aux M hM) :
    modeUnitary M hM pole (brickPerturbation c heps hsmall a) (WithLp.toLp 2 (0,u)) =
      WithLp.toLp 2 (0,u) :=
  modeUnitary_auxiliary M hM pole (brickPerturbation c heps hsmall a) u

end SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
end


/-! P6568, original V2.C3.BRACKETS. UNCOMPILED proposed source.
Append after InfiniteNative.fragment.lean. The old corrected primitive now
returns to a genuinely constructed infinite-field native diffeomorphism,
not only its finite Fourier restrictions. No finite-total-native-mass premise.
The original rough region weights, complete Dchi and /2 are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal
namespace SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.SourceChart
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport NativeChartJacobianLift

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

/-- Totalized coordinate formula for the actual image Jacobian. Only its
restriction to the original UV<1 domain is used by native/coordinate laws. -/
def coordinateDensity (M : ℝ) (hM : 0 < M) (u : F) (v : StereoCoordinates) : ℝ :=
  rho M hM (v+extendNative c u v) *
    |(ContinuousLinearMap.id ℝ StereoCoordinates + fderiv ℝ (extendNative c u) v).det| /
      rho M hM v

theorem coordinateDensity_actual (M : ℝ) (hM : 0 < M) (u : F)
    (v : NativeCompactSupport c) :
    actualJacobianDensity M hM (nativeBaseProfile c v,nativeJacobianJetProfile c u v) =
      coordinateDensity c M hM u v.val := by
  rw [nativeJacobianJetProfile_apply]
  rfl

theorem coordinateDensity_off_support (M : ℝ) (hM : 0 < M) (u : F)
    (v : StereoCoordinates) (hvD : v ∈ coordinateDomain) (hv : v ∉ tsupport c.chi) :
    coordinateDensity c M hM u v = 1 := by
  rw [coordinateDensity,extendNative_zero_off_support c u v hv,
    extendNative_fderiv_zero_off_support c u v hv]
  simp (config := {congrConsts := false}) only [add_zero]
  change rho M hM v * |LinearMap.det (LinearMap.id : StereoCoordinates →ₗ[ℝ] StereoCoordinates)| /
    rho M hM v = 1
  rw [LinearMap.det_id,abs_one,mul_one]
  exact div_self (ne_of_gt (rho_positive M hM hvD))

/-- Actual native Jacobian and the corrected primitive have the SAME literal
coordinate scalar. This identifies the actual forward map AND full derivative. -/
theorem native_jacobian_coordinates (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (v : StereoCoordinates) (hvD : v ∈ coordinateDomain) :
    realCoordinateReadout pole (jacobian M hM pole (brickPerturbation c heps hsmall a)) v =
      coordinateDensity c M hM (S c modes heps a) v := by
  rw [realCoordinateReadout,dif_pos hvD]
  change NativeChartJacobianLift.nativeJacobian M hM pole
      (coordinateMap c heps hsmall a)
      (NativeCoordinatePerturbation.derivative (extendNative c (S c modes heps a)))
      (nativeStereo pole ⟨v,hvD⟩) = _
  rw [nativeJacobian_stereo]
  rfl

/-- The EXACT corrected actual primitive is the genuine image volume of the
constructed infinite-field native map. Finiteness is earned for the image;
the ambient native measure is unrestricted and may have infinite mass. -/
theorem regionVolume_image (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (a : Coefficients c modes eps) (R : Set FullTarget) (hR : MeasurableSet R)
    (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) :
    regionVolume c M hM pole R hR hRfin (S c modes heps a) =
      (nativeMeasure M hM).real (nativeMap c heps hsmall pole a '' R) := by
  let A := coordinateSet pole R
  let μ := stereoCoordinateMeasure M hM
  let g := coordinateDensity c M hM (S c modes heps a)
  have hA : MeasurableSet A := coordinateSet_measurable pole hR
  have hfin : μ A ≠ (⊤ : ENNReal) := by
    rw [coordinateSet_measure M hM pole R hR]
    exact hRfin
  have hread : EqOn (realCoordinateReadout pole
      (jacobian M hM pole (brickPerturbation c heps hsmall a))) g A :=
    fun v hv => native_jacobian_coordinates c heps hsmall M hM pole a v
      (coordinateSet_subset pole R hv)
  obtain ⟨hni,himagefin,hnvol⟩ := real_image_integral c heps hsmall M hM pole a R hR hRfin
  have hg : IntegrableOn g A μ :=
    ((native_set_integrable_coordinates M hM pole R hR _).mp hni).congr_fun hread hA
  have hgv : (∫ v in A, g v ∂μ) =
      (nativeMeasure M hM).real (nativeMap c heps hsmall pole a '' R) := by
    rw [← setIntegral_congr_fun hA hread,
      ← native_set_integral_coordinates M hM pole R hR,hnvol]
  have heval : (regionAtom c M hM pole R hR hRfin).eval (S c modes heps a) =
      ∫ v in tsupport c.chi, A.indicator g v ∂μ := by
    rw [show (regionAtom c M hM pole R hR hRfin).eval (S c modes heps a) =
      (nativeAtom c M hM (regionWeight c pole R)
        (regionWeight_integrable c M hM pole R hR hRfin)).eval (S c modes heps a) from rfl,
      nativeAtom_eval]
    delta actualNativeJacobianPrimitive Primitive.primitive Primitive.graph
    simp (config := {congrConsts := false}) only [zero_add]
    have hi : (fun v : NativeCompactSupport c => regionWeight c pole R v •
        actualJacobianDensity M hM (nativeBaseProfile c v,
          nativeJacobianJetProfile c (S c modes heps a) v)) =
        (fun v : NativeCompactSupport c => A.indicator g v.val) := by
      funext v
      rw [coordinateDensity_actual,smul_eq_mul]
      change A.indicator (fun _ => (1 : ℝ)) v.val * g v.val = A.indicator g v.val
      by_cases hv : v.val ∈ A
      · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv,one_mul]
      · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hv,zero_mul]
    rw [hi]
    exact integral_subtype_comap c.compact.measurableSet (A.indicator g)
  have hw : (∫ v, regionWeight c pole R v ∂nativeCompactMeasure c M hM) =
      ∫ v in tsupport c.chi, A.indicator (fun _ => (1 : ℝ)) v ∂μ :=
    integral_subtype_comap c.compact.measurableSet _
  have hoff : ∀ v ∈ A \ tsupport c.chi, g v = 1 := by
    intro v hv
    exact coordinateDensity_off_support c M hM _ v (coordinateSet_subset pole R hv.1) hv.2
  have hμ : μ.real A = (nativeMeasure M hM).real R := by
    simp (config := {congrConsts := false}) only [measureReal_def,μ,A,coordinateSet_measure M hM pole R hR]
  delta regionVolume
  rw [hw,heval,← hμ,
    compact_correction μ A (tsupport c.chi) hA c.compact.measurableSet hfin g hg hoff,hgv]

/-- Both original source registers are the actual whole native event image
volumes, with the original second-coordinate division by TWO. -/
theorem sourceMass_image (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (a : Coefficients c modes eps) :
    sourceMass c M hM pole z hz (S c modes heps a) =
      ((nativeMeasure M hM).real (nativeMap c heps hsmall pole a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 0),
       (nativeMeasure M hM).real (nativeMap c heps hsmall pole a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2) := by
  delta sourceMass
  rw [regionVolume_image c heps hsmall M hM pole a,
    regionVolume_image c heps hsmall M hM pole a]

end SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
end


/-! P6568, original V2.C3.BRACKETS, UNCOMPILED proposed source.
Append after SourceImage.fragment.lean. Equal displacement is returned to
equal physical transformations/Jacobians/unitaries; Perturbation records and
their inverse proof presentations need never be equal. No operator-norm
continuity claim occurs: these are exact identities at each parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal
namespace SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport NativeChartJacobianLift
open ActualNativeVolumeFirstDerivative

/-- Representation/bound independence is proved on the actual forward map.
Different Banach inverse witnesses do not introduce a physical distinction. -/
theorem transformation_congr (pole : Sphere) (p q : Perturbation)
    (hd : p.displacement = q.displacement) : transformation pole p = transformation pole q := by
  apply MeasurableEquiv.ext
  funext x
  change lift pole _ _ x = lift pole _ _ x
  by_cases hx : x.val.2 = pole
  · rw [lift_at_pole pole _ _ x hx,lift_at_pole pole _ _ x hx]
  · rw [lift,if_neg hx,lift,if_neg hx]
    apply congrArg (nativeStereo pole)
    apply Subtype.ext
    change (nativeChart pole x).val + p.displacement (nativeChart pole x).val =
      (nativeChart pole x).val + q.displacement (nativeChart pole x).val
    rw [hd]

theorem jacobian_congr (M : ℝ) (hM : 0 < M) (pole : Sphere) (p q : Perturbation)
    (hd : p.displacement = q.displacement) : jacobian M hM pole p = jacobian M hM pole q := by
  funext x
  delta jacobian NativePerturbationRegionReturn.nativeJac NativeChartJacobianLift.nativeJacobian
  by_cases hx : x.val.2 = pole
  · rw [if_pos hx,if_pos hx]
  · rw [if_neg hx,if_neg hx]
    simp (config := {congrConsts := false}) only [coordinateJacobian,NativeCoordinatePerturbation.homeomorph_apply,
      NativeCoordinatePerturbation.derivative]
    rw [hd]

theorem bulkUnitary_congr (M : ℝ) (hM : 0 < M) (pole : Sphere) (p q : Perturbation)
    (hd : p.displacement = q.displacement) : bulkUnitary M hM pole p = bulkUnitary M hM pole q := by
  apply LinearIsometryEquiv.ext
  intro u
  apply Lp.ext
  filter_upwards [bulkUnitary_ae M hM pole p u,bulkUnitary_ae M hM pole q u] with x hp hq
  rw [hp,hq]
  delta profile halfDensity
  rw [transformation_congr pole p q hd,jacobian_congr M hM pole p q hd]

theorem modeUnitary_congr (M : ℝ) (hM : 0 < M) (pole : Sphere) (p q : Perturbation)
    (hd : p.displacement = q.displacement) : modeUnitary M hM pole p = modeUnitary M hM pole q := by
  apply LinearIsometryEquiv.ext
  intro u
  change WithLp.toLp 2 (bulkUnitary M hM pole p (WithLp.ofLp u).1,(WithLp.ofLp u).2) =
    WithLp.toLp 2 (bulkUnitary M hM pole q (WithLp.ofLp u).1,(WithLp.ofLp u).2)
  rw [bulkUnitary_congr M hM pole p q hd]

/-- Equality on the complete original K follows from actual pure tensors and
the accepted completed-operator extension; no finite-K or separability gate. -/
theorem fieldUnitary_congr (M : ℝ) (hM : 0 < M) (pole : Sphere) (p q : Perturbation)
    (hd : p.displacement = q.displacement) : fieldUnitary M hM pole p = fieldUnitary M hM pole q := by
  have he := C3NativeD3FactorCovariance.completed_operator_ext M hM
    (fieldIsometry M hM pole p).toContinuousLinearMap
    (fieldIsometry M hM pole q).toContinuousLinearMap (by
      intro a b d e
      change fieldIsometry M hM pole p (C2CompletedHilbertTensor.pure a b d e) =
        fieldIsometry M hM pole q (C2CompletedHilbertTensor.pure a b d e)
      rw [fieldIsometry_pure,fieldIsometry_pure,modeUnitary_congr M hM pole p q hd])
  apply LinearIsometryEquiv.ext
  intro u
  exact congrArg (fun T => T u) he

/-- Existing arbitrary finite-alphabet primitive model, with its exact
coefficientDomain applicability. This merely instantiates the accepted
nativeFamilyMap/half-density constructor, never supplies a finite return. -/
def ofFinite {T0 ell : ℝ} (c : Cutoff T0 ell) {J : Type*} [Fintype J]
    (m : J → Mode) (b : J → ℝ) (hb : b ∈ coefficientDomain c m (1/2)) : Perturbation where
  displacement := displacement c m b
  bound := 1/2
  small := by norm_num
  lipschitz := parameter_lipschitz c m (1/2) b hb
  smooth := displacement_smooth c m b
  support := tsupport c.chi
  support_domain := c.support_domain
  off_support := displacement_zero_off_support c m b

theorem ofFinite_transformation {T0 ell : ℝ} (c : Cutoff T0 ell) {J : Type*} [Fintype J]
    (m : J → Mode) (b : J → ℝ) (hb : b ∈ coefficientDomain c m (1/2)) (pole : Sphere) :
    transformation pole (ofFinite c m b hb) =
      nativeFamilyMap c m (1/2) (by norm_num) pole b hb := rfl

theorem ofFinite_jacobian {T0 ell : ℝ} (c : Cutoff T0 ell) {J : Type*} [Fintype J]
    (m : J → Mode) (b : J → ℝ) (hb : b ∈ coefficientDomain c m (1/2))
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    jacobian M hM pole (ofFinite c m b hb) = scalarJac M hM pole c m b :=
  (scalarJac_eq_actual M hM pole c m (1/2) (by norm_num) b hb).symm

/-- Explicit finite-label adapter into the pre-existing FourierParameter.
It preserves every mode/coefficient by the displayed finite equivalence;
there is no change of support, shell order or field sector. -/
def finiteParameter {T0 ell : ℝ} (c : Cutoff T0 ell) {J : Type*} [Fintype J]
    (m : J → Mode) (b : J → ℝ) (hb : b ∈ coefficientDomain c m (1/2)) :
    NativePerturbationRegionReturn.FourierParameter c (1/2) := by
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,(fun i => m (e.symm i)),⟨fun i => b (e.symm i),?_⟩⟩
  change (∑ i : Fin (Fintype.card J), ‖b (e.symm i)‖₊ * modeLipschitz c (m (e.symm i))) ≤ (1/2)
  rw [Equiv.sum_comp e.symm (fun j => ‖b j‖₊ * modeLipschitz c (m j))]
  change (lipschitzBudget c m b : ℝ) < (1/2 : ℝ) at hb
  exact_mod_cast hb.le

theorem finiteParameter_displacement {T0 ell : ℝ} (c : Cutoff T0 ell) {J : Type*} [Fintype J]
    (m : J → Mode) (b : J → ℝ) (hb : b ∈ coefficientDomain c m (1/2)) :
    NativePerturbationRegionReturn.fourierDisplacement c (1/2) (finiteParameter c m b hb) =
      displacement c m b := by
  funext v
  change (∑ i : Fin (Fintype.card J), b ((Fintype.equivFin J).symm i) •
    modeVector c (m ((Fintype.equivFin J).symm i)) v) = ∑ j : J, b j • modeVector c (m j) v
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => b j • modeVector c (m j) v)

theorem ofFinite_existing_fourier_unitary {T0 ell : ℝ} (c : Cutoff T0 ell)
    {J : Type*} [Fintype J] (m : J → Mode) (b : J → ℝ)
    (hb : b ∈ coefficientDomain c m (1/2)) (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    fieldUnitary M hM pole (ofFinite c m b hb) =
      fieldUnitary M hM pole (ofFourier c (1/2) (by norm_num) (finiteParameter c m b hb)) :=
  fieldUnitary_congr M hM pole _ _ (finiteParameter_displacement c m b hb).symm

variable {T0 ell eps : ℝ} (c : Cutoff T0 ell) (heps : 0 < eps) (hsmall : eps ≤ 1/8)

/-- This input is an algebraic representation identity in the FULL smooth
carrier, not an image-volume/unitarity/finite-return assumption. For every
original finite restriction it is supplied by S_restrict_finiteDirection. -/
theorem finiteAlphabet_return {J : Type*} [Fintype J]
    (a : Coefficients c modes eps) (m : J → Mode) (b : J → ℝ)
    (hb : b ∈ coefficientDomain c m (1/2)) (hrep : S c modes heps a = finiteDirection m b)
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    nativeMap c heps hsmall pole a = nativeFamilyMap c m (1/2) (by norm_num) pole b hb ∧
      jacobian M hM pole (brickPerturbation c heps hsmall a) = scalarJac M hM pole c m b ∧
      wholeFieldUnitary c heps hsmall M hM pole a =
        fieldUnitary M hM pole (ofFinite c m b hb) := by
  have hd : (brickPerturbation c heps hsmall a).displacement =
      (ofFinite c m b hb).displacement := by
    change extendNative c (S c modes heps a) = displacement c m b
    rw [hrep]
    exact funext (finiteDirection_native c m b)
  refine ⟨?_,?_,fieldUnitary_congr M hM pole _ _ hd⟩
  · exact (transformation_congr pole _ _ hd).trans (ofFinite_transformation c m b hb pole)
  · exact (jacobian_congr M hM pole _ _ hd).trans (ofFinite_jacobian c m b hb M hM pole)

/-- Every finite subset of the original coefficient brick, including empty
and nonprefix subsets, returns to the literal native finite model. Neither
frequencies nor coefficients nor source/Aux sectors are reindexed away. -/
theorem finiteSubset_return (I : Finset ℕ) (a : Coefficients c modes eps)
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    let m := fun j : I => modes j.val
    let b := fun j : I => a.val j.val
    let hb := finiteSubset_coefficientDomain c modes heps hsmall I a
    nativeMap c heps hsmall pole (restrictCoefficient c modes heps I a) =
        nativeFamilyMap c m (1/2) (by norm_num) pole b hb ∧
      jacobian M hM pole (brickPerturbation c heps hsmall (restrictCoefficient c modes heps I a)) =
        scalarJac M hM pole c m b ∧
      wholeFieldUnitary c heps hsmall M hM pole (restrictCoefficient c modes heps I a) =
        fieldUnitary M hM pole (ofFinite c m b hb) :=
  finiteAlphabet_return c heps hsmall (restrictCoefficient c modes heps I a)
    _ _ (finiteSubset_coefficientDomain c modes heps hsmall I a)
      (S_restrict_finiteDirection c modes heps I a) M hM pole

/-- Direct whole-K equality to EXISTING ofFourier for EVERY finite subset,
including nonprefix/empty sets. The finite-label adapter is explicit above. -/
theorem finiteSubset_existing_fourier_unitary (I : Finset ℕ) (a : Coefficients c modes eps)
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    let m := fun j : I => modes j.val
    let b := fun j : I => a.val j.val
    let hb := finiteSubset_coefficientDomain c modes heps hsmall I a
    wholeFieldUnitary c heps hsmall M hM pole (restrictCoefficient c modes heps I a) =
      fieldUnitary M hM pole (ofFourier c (1/2) (by norm_num) (finiteParameter c m b hb)) :=
  (finiteSubset_return c heps hsmall I a M hM pole).2.2.trans
    (ofFinite_existing_fourier_unitary c _ _ _ M hM pole)

/-- Direct return to the PRE-EXISTING ofFourier object for each actual old
prefixParameter, with its original k=1/2. Equality concerns actual physical
outputs, not equality of independently presented Perturbation records. -/
theorem prefix_ofFourier_return (N : ℕ) (a : Coefficients c modes eps)
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    let p := prefixParameter c modes heps hsmall a N
    let b := truncateCoefficient c modes heps N a
    nativeMap c heps hsmall pole b = transformation pole (ofFourier c (1/2) (by norm_num) p) ∧
      jacobian M hM pole (brickPerturbation c heps hsmall b) =
        jacobian M hM pole (ofFourier c (1/2) (by norm_num) p) ∧
      wholeFieldUnitary c heps hsmall M hM pole b =
        fieldUnitary M hM pole (ofFourier c (1/2) (by norm_num) p) := by
  have hd : (brickPerturbation c heps hsmall (truncateCoefficient c modes heps N a)).displacement =
      (ofFourier c (1/2) (by norm_num) (prefixParameter c modes heps hsmall a N)).displacement :=
    S_truncate_original_parameter c modes heps hsmall N a
  exact ⟨transformation_congr pole _ _ hd,jacobian_congr M hM pole _ _ hd,
    fieldUnitary_congr M hM pole _ _ hd⟩

/-- ALL finite Fin n alphabets retain the existing ofFourier unitary whenever
their displacement represents a point of this same brick. Every literal
prefix above supplies this identity without a new premise. -/
theorem fourierParameter_unitary_return (a : Coefficients c modes eps)
    (p : NativePerturbationRegionReturn.FourierParameter c (1/2))
    (hrep : extendNative c (S c modes heps a) =
      NativePerturbationRegionReturn.fourierDisplacement c (1/2) p)
    (M : ℝ) (hM : 0 < M) (pole : Sphere) :
    wholeFieldUnitary c heps hsmall M hM pole a =
      fieldUnitary M hM pole (ofFourier c (1/2) (by norm_num) p) :=
  fieldUnitary_congr M hM pole _ _ hrep

end SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn
end


/-! P6568, original V2.C3.BRACKETS, UNCOMPILED proposed final consumer.
Append after FiniteNativeReturn. The only epsilon used here is the ALREADY
chosen Common.epsilon from accepted P6567. It is never minimized again.
No Lipschitz/image/unitary/finite-return premise is supplied by the user. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical ContDiff BigOperators ENNReal NNReal
namespace SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn.Chosen
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.SourceChart
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativePerturbationHilbertTransport ActualNativeVolumeFirstDerivative
namespace C
abbrev epsilon {T0 ell : ℝ} := ActualSmoothConstraintAdmission.Common.epsilon (T0 := T0) (ell := ell)
abbrev positive {T0 ell : ℝ} := ActualSmoothConstraintAdmission.Common.epsilon_pos (T0 := T0) (ell := ell)
abbrev small {T0 ell : ℝ} := ActualSmoothConstraintAdmission.Common.epsilon_small (T0 := T0) (ell := ell)
end C

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)

abbrev Coefficient := Coefficients c modes (C.epsilon c M hM pole z hz hT hell)

def perturbation (a : Coefficient c M hM pole z hz hT hell) : Perturbation :=
  brickPerturbation c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) a

def map (a : Coefficient c M hM pole z hz hT hell) : FullTarget ≃ᵐ FullTarget :=
  ActualInfiniteNativeReturn.nativeMap c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) pole a

/-- Actual pointwise unitary on the ENTIRE original completed Hilbert K. -/
def unitary (a : Coefficient c M hM pole z hz hT hell) :
    C2D3CompletedFieldReturn.K M hM ≃ₗᵢ[ℂ] C2D3CompletedFieldReturn.K M hM :=
  NativePerturbationHilbertTransport.fieldUnitary M hM pole (perturbation c M hM pole z hz hT hell a)

theorem unitary_all_K (a : Coefficient c M hM pole z hz hT hell)
    (v : C2D3CompletedFieldReturn.K M hM) :
    (unitary c M hM pole z hz hT hell a).symm (unitary c M hM pole z hz hT hell a v) = v ∧
      unitary c M hM pole z hz hT hell a ((unitary c M hM pole z hz hT hell a).symm v) = v ∧
      ‖unitary c M hM pole z hz hT hell a v‖ = ‖v‖ :=
  ⟨(unitary c M hM pole z hz hT hell a).symm_apply_apply v,
    (unitary c M hM pole z hz hT hell a).apply_symm_apply v,
    (unitary c M hM pole z hz hT hell a).norm_map v⟩

/-- Original eligible source-expression readout = genuine native image
volumes, on this EXACT already chosen brick, with the original /2. -/
theorem original_expressions_images (a : Coefficient c M hM pole z hz hT hell) :
    (Eligible.eval c (C.positive c M hM pole z hz hT hell)
        (ActualSmoothConstraintAdmission.Common.commonSourceExpressions c M hM pole z hz hT hell 0)
        (S c modes (C.positive c M hM pole z hz hT hell) a),
      Eligible.eval c (C.positive c M hM pole z hz hT hell)
        (ActualSmoothConstraintAdmission.Common.commonSourceExpressions c M hM pole z hz hT hell 1)
        (S c modes (C.positive c M hM pole z hz hT hell) a)) =
      ((nativeMeasure M hM).real (map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 0),
       (nativeMeasure M hM).real (map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2) :=
  (ActualSmoothConstraintAdmission.Common.commonSourceExpressions_return c M hM pole z hz hT hell _).trans
    (sourceMass_image c (C.positive c M hM pole z hz hT hell)
      (C.small c M hM pole z hz hT hell) M hM pole z hz a)

theorem original_image_source_chart (a : Coefficient c M hM pole z hz hT hell) :
    D3CountingMatter.chart
      ((nativeMeasure M hM).real (map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 0),
       (nativeMeasure M hM).real (map c M hM pole z hz hT hell a ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2) := by
  delta map
  rw [← sourceMass_image c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) M hM pole z hz a]
  exact ActualSmoothConstraintAdmission.Common.chosenBrick_source_chart c M hM pole z hz hT hell a

/-- Actual native image source on EVERY finite restriction is literally the
old original finite source mass, not only an abstract matching scalar. -/
theorem finiteSubset_source_return (I : Finset ℕ)
    (a : Coefficient c M hM pole z hz hT hell) :
    ((nativeMeasure M hM).real (map c M hM pole z hz hT hell
        (restrictCoefficient c modes (C.positive c M hM pole z hz hT hell) I a) ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 0),
      (nativeMeasure M hM).real (map c M hM pole z hz hT hell
        (restrictCoefficient c modes (C.positive c M hM pole z hz hT hell) I a) ''
        C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2) =
      ActualOriginalSourceFrames.ActualNativeSourceFrameReturn.mass M hM pole c
        (fun j : I => modes j.val) z hz (fun j : I => a.val j.val) := by
  delta map
  rw [← sourceMass_image c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) M hM pole z hz,
    S_restrict_finiteDirection c modes (C.positive c M hM pole z hz hT hell)]
  exact sourceMass_finite c M hM pole _ z hz _
    (finiteSubset_coefficientDomain c modes (C.positive c M hM pole z hz hT hell)
      (C.small c M hM pole z hz hT hell) I a)

theorem finiteSubset_unitary_return (I : Finset ℕ)
    (a : Coefficient c M hM pole z hz hT hell) :
    unitary c M hM pole z hz hT hell
      (restrictCoefficient c modes (C.positive c M hM pole z hz hT hell) I a) =
      fieldUnitary M hM pole (ofFinite c (fun j : I => modes j.val) (fun j : I => a.val j.val)
        (finiteSubset_coefficientDomain c modes (C.positive c M hM pole z hz hT hell)
          (C.small c M hM pole z hz hT hell) I a)) :=
  (finiteSubset_return c (C.positive c M hM pole z hz hT hell)
    (C.small c M hM pole z hz hT hell) I a M hM pole).2.2

end SixBirdsQGGR.Continuum.ActualInfiniteNativeReturn.Chosen
end

