import SixBirdsQGGR.Continuum.NativePerturbationRegionReturn
import SixBirdsQGGR.Continuum.NativeD3FactorCovariance
import Lean.Util.CollectAxioms

/-!
Original V2.C3.BRACKETS: actual native half-density unitary on the old field.
Primitive input is the already constructed smooth small displacement, never a
measure identity, unitary, covariance law or constraint theorem. ROOT source;
uncompiled and uncredited until full qualification. No global finite mass.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal Classical ContDiff

namespace SixBirdsQGGR.Continuum.NativePerturbationHilbertTransport
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2NativeLocalizedQuantum C2D3CompletedFieldReturn

/-- Only primitive regularity, smallness and support, with no target fields. -/
structure Perturbation where
  displacement : StereoCoordinates → StereoCoordinates
  bound : ℝ≥0
  small : bound < 1
  lipschitz : LipschitzWith bound displacement
  smooth : ContDiff ℝ ∞ displacement
  support : Set StereoCoordinates
  support_domain : support ⊆ coordinateDomain
  off_support : ∀ x ∉ support, displacement x = 0

def transformation (pole : Sphere) (p : Perturbation) : FullTarget ≃ᵐ FullTarget :=
  NativePerturbationRegionReturn.nativeMap pole p.displacement p.small p.lipschitz
    p.support p.support_domain p.off_support

def jacobian (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) : FullTarget → ℝ :=
  NativePerturbationRegionReturn.nativeJac M hM pole p.displacement p.small p.lipschitz

theorem jacobian_positive (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (p : Perturbation) (x : FullTarget) : 0 < jacobian M hM pole p x := by
  exact NativeChartJacobianLift.nativeJacobian_positive M hM pole _
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff p.displacement p.small
      p.lipschitz p.support p.support_domain p.off_support) _
    (fun z _ => NativeCoordinatePerturbation.derivative_det_ne_zero
      p.displacement p.small p.lipschitz z) x

theorem jacobian_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (p : Perturbation) : Measurable (jacobian M hM pole p) := by
  exact NativePerturbationRegionReturn.actual_nativeJac_measurable M hM pole
    p.displacement p.small p.lipschitz p.smooth p.support p.support_domain p.off_support

/-- The actual image-change law is imported with its constructed hypotheses. -/
theorem actual_weighted_change (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (p : Perturbation) (g : FullTarget → ℝ≥0∞) :
    (∫⁻ y, g y ∂nativeMeasure M hM) =
      ∫⁻ x, ENNReal.ofReal (jacobian M hM pole p x) *
        g (transformation pole p x) ∂nativeMeasure M hM := by
  have h := NativeChartJacobianLift.native_image_lintegral M hM pole
    (NativeCoordinatePerturbation.homeomorph p.displacement p.small p.lipschitz)
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff p.displacement p.small
      p.lipschitz p.support p.support_domain p.off_support)
    (NativeCoordinatePerturbation.derivative p.displacement)
    (fun x _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph
      p.displacement p.small p.lipschitz p.smooth x) MeasurableSet.univ g
  change (∫⁻ y in transformation pole p '' (univ : Set FullTarget), g y ∂nativeMeasure M hM) =
    ∫⁻ x in univ, ENNReal.ofReal (jacobian M hM pole p x) *
      g (transformation pole p x) ∂nativeMeasure M hM at h
  rw [Set.image_univ_of_surjective (transformation pole p).surjective,
    Measure.restrict_univ] at h
  exact h

/-- The FORWARD image Jacobian is the density of map(f inverse,mu). -/
theorem inverse_map_density (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    (nativeMeasure M hM).map (transformation pole p).symm =
      (nativeMeasure M hM).withDensity (fun x => ENNReal.ofReal (jacobian M hM pole p x)) := by
  apply Measure.ext
  intro S hS
  rw [(transformation pole p).symm.map_apply, withDensity_apply _ hS]
  have he : (transformation pole p).symm ⁻¹' S = transformation pole p '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨(transformation pole p).symm x, hx, (transformation pole p).apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change (transformation pole p).symm (transformation pole p y) ∈ S
      rw [(transformation pole p).symm_apply_apply]
      exact hy
  rw [he]
  exact NativeChartJacobianLift.native_image_volume M hM pole
    (NativeCoordinatePerturbation.homeomorph p.displacement p.small p.lipschitz)
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff p.displacement p.small
      p.lipschitz p.support p.support_domain p.off_support)
    (NativeCoordinatePerturbation.derivative p.displacement)
    (fun x _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph
      p.displacement p.small p.lipschitz p.smooth x) hS

theorem inverse_nonsingular (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Measure.QuasiMeasurePreserving (transformation pole p).symm
      (nativeMeasure M hM) (nativeMeasure M hM) := by
  refine ⟨(transformation pole p).symm.measurable, ?_⟩
  rw [inverse_map_density]
  exact withDensity_absolutelyContinuous _ _

theorem forward_nonsingular (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Measure.QuasiMeasurePreserving (transformation pole p)
      (nativeMeasure M hM) (nativeMeasure M hM) := by
  refine ⟨(transformation pole p).measurable, ?_⟩
  have hac : nativeMeasure M hM ≪ (nativeMeasure M hM).map (transformation pole p).symm := by
    rw [inverse_map_density]
    exact withDensity_absolutelyContinuous'
      (jacobian_measurable M hM pole p).ennreal_ofReal.aemeasurable
      (ae_of_all _ (fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (jacobian_positive M hM pole p x))))
  have hmap := hac.map (transformation pole p).measurable
  simpa (config := {congrConsts := false}) only [MeasurableEquiv.map_map_symm] using hmap

def halfDensity (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (x : FullTarget) : ℝ := Real.sqrt (jacobian M hM pole p x)

theorem halfDensity_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Measurable (halfDensity M hM pole p) :=
  (jacobian_measurable M hM pole p).sqrt

theorem halfDensity_positive (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (p : Perturbation) (x : FullTarget) : 0 < halfDensity M hM pole p x :=
  Real.sqrt_pos.mpr (jacobian_positive M hM pole p x)

theorem halfDensity_sq (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (p : Perturbation) (x : FullTarget) :
    halfDensity M hM pole p x ^ 2 = jacobian M hM pole p x :=
  Real.sq_sqrt (jacobian_positive M hM pole p x).le

/-- Pullback U_f=P_f inverse: sqrt(j_f(x))*u(f(x)). -/
def profile (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) (x : FullTarget) : ℂ :=
  (halfDensity M hM pole p x : ℂ) * f (transformation pole p x)

/-- Actual pushforward profile, with reciprocal sqrt at the actual inverse. -/
def inverseProfile (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) (x : FullTarget) : ℂ :=
  (halfDensity M hM pole p ((transformation pole p).symm x) : ℂ)⁻¹ *
    f ((transformation pole p).symm x)

theorem profile_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) (hf : Measurable f) : Measurable (profile M hM pole p f) :=
  (Complex.continuous_ofReal.measurable.comp (halfDensity_measurable M hM pole p)).mul
    (hf.comp (transformation pole p).measurable)

theorem inverseProfile_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) (hf : Measurable f) : Measurable (inverseProfile M hM pole p f) :=
  ((Complex.continuous_ofReal.measurable.comp (halfDensity_measurable M hM pole p)).comp
    (transformation pole p).symm.measurable).inv.mul
      (hf.comp (transformation pole p).symm.measurable)

theorem profile_inverseProfile (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) : profile M hM pole p (inverseProfile M hM pole p f) = f := by
  funext x
  simp (config := {congrConsts := false}) only [profile, inverseProfile,
    MeasurableEquiv.symm_apply_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
    (halfDensity_positive M hM pole p x).ne'), one_mul]

theorem inverseProfile_profile (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) : inverseProfile M hM pole p (profile M hM pole p f) = f := by
  funext x
  simp (config := {congrConsts := false}) only [profile, inverseProfile,
    MeasurableEquiv.apply_symm_apply]
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (halfDensity_positive M hM pole p ((transformation pole p).symm x)).ne'), one_mul]

/-- No integrability premise: the exact nonnegative energy law is global. -/
theorem profile_energy (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖profile M hM pole p f x‖^2) ∂nativeMeasure M hM) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂nativeMeasure M hM := by
  rw [actual_weighted_change M hM pole p (fun x => ENNReal.ofReal (‖f x‖^2))]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (jacobian_positive M hM pole p x).le]
  congr 1
  rw [profile, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (halfDensity_positive M hM pole p x), halfDensity_sq]

theorem inverseProfile_energy (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖inverseProfile M hM pole p f x‖^2) ∂nativeMeasure M hM) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂nativeMeasure M hM := by
  have h := profile_energy M hM pole p (inverseProfile M hM pole p f)
  rw [profile_inverseProfile] at h
  exact h.symm

theorem profile_eLpNorm (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) :
    eLpNorm (profile M hM pole p f) 2 (nativeMeasure M hM) =
      eLpNorm f 2 (nativeMeasure M hM) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp (config := {congrConsts := false}) only [htwo]
  congr 1
  have he (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖^2) := by
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (by norm_num),
      Real.rpow_two]
  simp_rw (config := {congrConsts := false}) [he]
  exact profile_energy M hM pole p f

theorem inverseProfile_eLpNorm (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (f : FullTarget → ℂ) :
    eLpNorm (inverseProfile M hM pole p f) 2 (nativeMeasure M hM) =
      eLpNorm f 2 (nativeMeasure M hM) := by
  have h := profile_eLpNorm M hM pole p (inverseProfile M hM pole p f)
  rw [profile_inverseProfile] at h
  exact h.symm

theorem profile_memLp (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : MemLp (profile M hM pole p u) 2 (nativeMeasure M hM) := by
  refine ⟨(profile_measurable M hM pole p u (Lp.stronglyMeasurable u).measurable).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [profile_eLpNorm]
  exact (Lp.memLp u).2

theorem inverseProfile_memLp (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : MemLp (inverseProfile M hM pole p u) 2 (nativeMeasure M hM) := by
  refine ⟨(inverseProfile_measurable M hM pole p u (Lp.stronglyMeasurable u).measurable).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [inverseProfile_eLpNorm]
  exact (Lp.memLp u).2

def bulkPullback (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : Bulk M hM := (profile_memLp M hM pole p u).toLp _

theorem bulkPullback_ae (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : bulkPullback M hM pole p u =ᵐ[nativeMeasure M hM] profile M hM pole p u :=
  (profile_memLp M hM pole p u).coeFn_toLp

theorem bulkPullback_add (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u v : Bulk M hM) :
    bulkPullback M hM pole p (u+v) = bulkPullback M hM pole p u + bulkPullback M hM pole p v := by
  apply Lp.ext
  filter_upwards [bulkPullback_ae M hM pole p (u+v), bulkPullback_ae M hM pole p u,
    bulkPullback_ae M hM pole p v, Lp.coeFn_add (bulkPullback M hM pole p u) (bulkPullback M hM pole p v),
    (forward_nonsingular M hM pole p).ae (Lp.coeFn_add u v)] with x huv hu hv hadd hbase
  simp (config := {congrConsts := false}) only [Pi.add_apply] at *
  rw [huv, hadd, hu, hv]
  delta profile
  rw [hbase, mul_add]

theorem bulkPullback_smul (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (c : ℂ) (u : Bulk M hM) : bulkPullback M hM pole p (c • u) = c • bulkPullback M hM pole p u := by
  apply Lp.ext
  filter_upwards [bulkPullback_ae M hM pole p (c • u), bulkPullback_ae M hM pole p u,
    Lp.coeFn_smul c (bulkPullback M hM pole p u),
    (forward_nonsingular M hM pole p).ae (Lp.coeFn_smul c u)] with x hcu hu hsm hbase
  simp (config := {congrConsts := false}) only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [hcu, hsm, hu]
  delta profile
  rw [hbase]
  ring

theorem bulkPullback_norm (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : ‖bulkPullback M hM pole p u‖ = ‖u‖ := by
  calc
    _ = (eLpNorm (profile M hM pole p u) 2 (nativeMeasure M hM)).toReal :=
      Lp.norm_toLp _ (profile_memLp M hM pole p u)
    _ = (eLpNorm u 2 (nativeMeasure M hM)).toReal := congrArg ENNReal.toReal (profile_eLpNorm M hM pole p u)
    _ = _ := (Lp.norm_def u).symm

def bulkIsometry (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Bulk M hM →ₗᵢ[ℂ] Bulk M hM where
  toFun := bulkPullback M hM pole p
  map_add' := bulkPullback_add M hM pole p
  map_smul' := bulkPullback_smul M hM pole p
  norm_map' := bulkPullback_norm M hM pole p

theorem bulkIsometry_surjective (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Surjective (bulkIsometry M hM pole p) := by
  intro u
  let v := (inverseProfile_memLp M hM pole p u).toLp _
  refine ⟨v, ?_⟩
  apply Lp.ext
  filter_upwards [bulkPullback_ae M hM pole p v,
    (forward_nonsingular M hM pole p).ae (inverseProfile_memLp M hM pole p u).coeFn_toLp] with x hx hv
  change bulkPullback M hM pole p v x = u x
  rw [hx]
  change (halfDensity M hM pole p x : ℂ) * v (transformation pole p x) = u x
  rw [hv]
  exact congrFun (profile_inverseProfile M hM pole p u) x

/-- A constructed unitary, not a proof-carrying hypothesis record. -/
def bulkUnitary (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Bulk M hM ≃ₗᵢ[ℂ] Bulk M hM :=
  LinearIsometryEquiv.ofSurjective (bulkIsometry M hM pole p) (bulkIsometry_surjective M hM pole p)

theorem bulkUnitary_ae (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : bulkUnitary M hM pole p u =ᵐ[nativeMeasure M hM] profile M hM pole p u :=
  bulkPullback_ae M hM pole p u

theorem bulkUnitary_inverse_ae (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : Bulk M hM) : (bulkUnitary M hM pole p).symm u =ᵐ[nativeMeasure M hM] inverseProfile M hM pole p u := by
  let v := (inverseProfile_memLp M hM pole p u).toLp _
  have hv : bulkUnitary M hM pole p v = u := by
    apply Lp.ext
    filter_upwards [bulkUnitary_ae M hM pole p v,
      (forward_nonsingular M hM pole p).ae (inverseProfile_memLp M hM pole p u).coeFn_toLp] with x hx hh
    rw [hx]
    change (halfDensity M hM pole p x : ℂ) * v (transformation pole p x) = u x
    rw [hh]
    exact congrFun (profile_inverseProfile M hM pole p u) x
  have he : (bulkUnitary M hM pole p).symm u = v := by rw [← hv]; exact (bulkUnitary M hM pole p).symm_apply_apply v
  rw [he]
  exact (inverseProfile_memLp M hM pole p u).coeFn_toLp

/-- Exact covariance for EVERY bounded measurable original native multiplier. -/
theorem bulk_native_covariance (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 ≤ C)
    (haC : ∀ x, ‖a x‖ ≤ C) (u : Bulk M hM) :
    bulkUnitary M hM pole p (C3NativeD3SpatialAction.bulkMultiplier M hM a ha C hC haC u) =
      C3NativeD3SpatialAction.bulkMultiplier M hM (a ∘ transformation pole p)
        (ha.comp (transformation pole p).measurable) C hC (fun x => haC _) (bulkUnitary M hM pole p u) := by
  apply Lp.ext
  filter_upwards [bulkUnitary_ae M hM pole p (C3NativeD3SpatialAction.bulkMultiplier M hM a ha C hC haC u),
    bulkUnitary_ae M hM pole p u,
    C3NativeD3SpatialAction.bulkMultiplier_ae M hM (a ∘ transformation pole p)
      (ha.comp (transformation pole p).measurable) C hC (fun x => haC _) (bulkUnitary M hM pole p u),
    (forward_nonsingular M hM pole p).ae (C3NativeD3SpatialAction.bulkMultiplier_ae M hM a ha C hC haC u)]
    with x hleft hu hright hmult
  rw [hleft, hright]
  delta profile
  rw [hmult, hu]
  dsimp only [profile, Function.comp_apply]
  ring

def modeIsometry (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) : C2D3CompletedFieldReturn.H M hM →ₗᵢ[ℂ] C2D3CompletedFieldReturn.H M hM := by
  let L : C2D3CompletedFieldReturn.H M hM →ₗ[ℂ] C2D3CompletedFieldReturn.H M hM :=
    { toFun u := WithLp.toLp 2 (bulkUnitary M hM pole p (WithLp.ofLp u).1, (WithLp.ofLp u).2)
      map_add' := by
        intro u v
        change WithLp.toLp 2
          (bulkUnitary M hM pole p ((WithLp.ofLp u).1 + (WithLp.ofLp v).1),
            (WithLp.ofLp u).2 + (WithLp.ofLp v).2) =
          WithLp.toLp 2
            (bulkUnitary M hM pole p (WithLp.ofLp u).1 + bulkUnitary M hM pole p (WithLp.ofLp v).1,
              (WithLp.ofLp u).2 + (WithLp.ofLp v).2)
        rw [map_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2
          (bulkUnitary M hM pole p (c • (WithLp.ofLp u).1), c • (WithLp.ofLp u).2) =
          WithLp.toLp 2
            (c • bulkUnitary M hM pole p (WithLp.ofLp u).1, c • (WithLp.ofLp u).2)
        rw [map_smul] }
  exact L.isometryOfInner (by
    intro u v
    simp (config := {congrConsts := false}) only [L, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.prod_inner_apply, (bulkUnitary M hM pole p).inner_map_map])

theorem modeIsometry_surjective (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    Surjective (modeIsometry M hM pole p) := by
  intro u
  refine ⟨WithLp.toLp 2 ((bulkUnitary M hM pole p).symm (WithLp.ofLp u).1, (WithLp.ofLp u).2), ?_⟩
  change WithLp.toLp 2 (bulkUnitary M hM pole p ((bulkUnitary M hM pole p).symm (WithLp.ofLp u).1), (WithLp.ofLp u).2) = u
  rw [(bulkUnitary M hM pole p).apply_symm_apply]

def modeUnitary (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) : C2D3CompletedFieldReturn.H M hM ≃ₗᵢ[ℂ] C2D3CompletedFieldReturn.H M hM :=
  LinearIsometryEquiv.ofSurjective (modeIsometry M hM pole p) (modeIsometry_surjective M hM pole p)

theorem modeUnitary_bulk (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) (u : Bulk M hM) :
    modeUnitary M hM pole p (bulkEmbedding M hM u) = bulkEmbedding M hM (bulkUnitary M hM pole p u) := rfl

/-- Every auxiliary vector, including zero-weight old labels, stays present. -/
theorem modeUnitary_auxiliary (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) (u : Aux M hM) :
    modeUnitary M hM pole p (WithLp.toLp 2 (0,u)) = WithLp.toLp 2 (0,u) := by
  change WithLp.toLp 2 (bulkUnitary M hM pole p 0,u) = _
  rw [map_zero]

def fieldIsometry (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    K M hM →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (modeUnitary M hM pole p).toLinearIsometry (modeUnitary M hM pole p).toLinearIsometry
    (modeUnitary M hM pole p).toLinearIsometry

def fieldInverse (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    K M hM →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (modeUnitary M hM pole p).symm.toLinearIsometry (modeUnitary M hM pole p).symm.toLinearIsometry
    (modeUnitary M hM pole p).symm.toLinearIsometry

theorem fieldIsometry_pure (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (a : InternalHilbert) (b c d : C2D3CompletedFieldReturn.H M hM) :
    fieldIsometry M hM pole p (C2CompletedHilbertTensor.pure a b c d) =
      C2CompletedHilbertTensor.pure a (modeUnitary M hM pole p b)
        (modeUnitary M hM pole p c) (modeUnitary M hM pole p d) :=
  C2CompletedHilbertTensor.completedMap_pure _ _ _ _ _ _ _ _

theorem fieldIsometry_inverse (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (u : K M hM) : fieldIsometry M hM pole p (fieldInverse M hM pole p u) = u := by
  have he := C3NativeD3FactorCovariance.completed_operator_ext M hM
    ((fieldIsometry M hM pole p).toContinuousLinearMap.comp (fieldInverse M hM pole p).toContinuousLinearMap)
    (ContinuousLinearMap.id ℂ (K M hM)) (by
      intro a b c d
      change fieldIsometry M hM pole p (fieldInverse M hM pole p
        (C2CompletedHilbertTensor.pure a b c d)) = C2CompletedHilbertTensor.pure a b c d
      delta fieldInverse
      rw [C2CompletedHilbertTensor.completedMap_pure, fieldIsometry_pure]
      simp (config := {congrConsts := false}) only [LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometry.id_apply])
  exact congrArg (fun T => T u) he

def fieldUnitary (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation) :
    K M hM ≃ₗᵢ[ℂ] K M hM :=
  LinearIsometryEquiv.ofSurjective (fieldIsometry M hM pole p)
    (fun u => ⟨fieldInverse M hM pole p u, fieldIsometry_inverse M hM pole p u⟩)

/-- Fixed-transport native source return uses its ORIGINAL coefficients. -/
theorem actual_source_coefficients (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (r : FiniteSource M hM n) :
    inner ℂ (fieldUnitary M hM pole p (commonCodeBasis M hM n r))
      (fieldUnitary M hM pole p (commonVector M hM z hz n)) = finiteAmplitude M hM z hz n r := by
  rw [(fieldUnitary M hM pole p).inner_map_map]
  exact commonVector_coefficient M hM z hz n r

theorem actual_source_strong_return (M : ℝ) (hM : 0 < M) (pole : Sphere) (p : Perturbation)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    Tendsto (fun n => fieldUnitary M hM pole p (commonVector M hM z hz n)) atTop
      (𝓝 (fieldUnitary M hM pole p (limitVector M hM z hz))) :=
  (fieldUnitary M hM pole p).continuous.continuousAt.tendsto.comp (commonVector_tendsto M hM z hz)

/-- Literal instance for ALL existing finite Fourier/component alphabets. -/
def ofFourier {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (k : ℝ≥0) (hk : k < 1) (a : NativePerturbationRegionReturn.FourierParameter c k) : Perturbation where
  displacement := NativePerturbationRegionReturn.fourierDisplacement c k a
  bound := k
  small := hk
  lipschitz := NativePerturbationRegionReturn.fourier_family_lipschitz c k a
  smooth := NativeCutoffFourierPerturbation.displacement_smooth c a.2.1 a.2.2.val
  support := tsupport c.chi
  support_domain := c.support_domain
  off_support := NativeCutoffFourierPerturbation.displacement_zero_off_support c a.2.1 a.2.2.val

theorem ofFourier_transformation {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (k : ℝ≥0) (hk : k < 1) (a : NativePerturbationRegionReturn.FourierParameter c k)
    (pole : Sphere) :
    transformation pole (ofFourier c k hk a) = NativePerturbationRegionReturn.nativeMap pole
      (NativePerturbationRegionReturn.fourierDisplacement c k a) hk
      (NativePerturbationRegionReturn.fourier_family_lipschitz c k a)
      (tsupport c.chi) c.support_domain
      (NativeCutoffFourierPerturbation.displacement_zero_off_support c a.2.1 a.2.2.val) := rfl

end SixBirdsQGGR.Continuum.NativePerturbationHilbertTransport
end
