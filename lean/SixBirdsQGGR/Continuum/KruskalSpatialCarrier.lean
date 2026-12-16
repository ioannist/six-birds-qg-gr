import SixBirdsQGGR.Continuum.KruskalCausalBridges

/-!
P4907. SOURCE ONLY, UNCOMPILED. Necessary geometric input for V2.C3.BRACKETS.

The carrier is Sigma = real X times the SAME genuine unit sphere as accepted C2.
The embedding is (U,V,p)=(-X,X,p), for every real X and every sphere point.
All statements are uniform in the actual real mass M>0 and all actual tangents.
The comparison is pullback of the existing productPairing, with its existing
future orientation and NativeCausal finite-concatenation protocol. No finite
matrix or rational replacement of this metric occurs here. No momentum,
extrinsic curvature, constraint, operator domain, bracket or anomaly is assumed
or discharged. The finite labelled points below are native geometric points;
they do not replace the accepted D3 quantum/measure/network payload.
-/

set_option autoImplicit false
noncomputable section
open Set Function Module Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C3KruskalSpatial

open C2GlobalSphere

abbrev Sigma := ℝ × Sphere
abbrev SpatialFiber (z : Sigma) := ℝ × Tangent z.2
abbrev SpatialModel := (𝓘(ℝ,ℝ)).prod (𝓡 2)

/-- The actual derivative of X |-> (-X,X), bundled independently of the metric. -/
def radialInclusion : ℝ →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a =>
      ![-(ContinuousLinearMap.id ℝ ℝ), ContinuousLinearMap.id ℝ ℝ] a))

theorem radialInclusion_apply (s : ℝ) : radialInclusion s = angles (-s) s := by
  ext a
  fin_cases a <;> rfl

def iota : Sigma → ProductSpace := Prod.map radialInclusion id

@[simp] theorem iota_U (z : Sigma) : (iota z).1 0 = -z.1 := by
  simp (config := {congrConsts := false}) [iota, radialInclusion_apply, angles]

@[simp] theorem iota_V (z : Sigma) : (iota z).1 1 = z.1 := by
  simp (config := {congrConsts := false}) [iota, radialInclusion_apply, angles]

@[simp] theorem iota_angle (z : Sigma) : (iota z).2 = z.2 := rfl

theorem iota_domain (z : Sigma) : iota z ∈ productDomain := by
  change (iota z).1 0 * (iota z).1 1 < 1
  rw [iota_U, iota_V]
  nlinarith [sq_nonneg z.1]

def iotaTarget (z : Sigma) : FullTarget := ⟨iota z, iota_domain z⟩

theorem iota_injective : Function.Injective iota := by
  intro z w h
  apply Prod.ext
  · have hv := congrArg (fun x : ProductSpace => x.1 1) h
    simpa (config := {congrConsts := false}) using hv
  · exact congrArg (fun x : ProductSpace => x.2) h

theorem iotaTarget_injective : Function.Injective iotaTarget := by
  intro z w h
  exact iota_injective (congrArg Subtype.val h)

theorem iota_smooth : ContMDiff SpatialModel ProductModel ∞ iota := by
  exact radialInclusion.contMDiff.prodMap contMDiff_id

def sliceReadout (x : ProductSpace) : Sigma := (x.1 1, x.2)

theorem sliceReadout_continuous : Continuous sliceReadout :=
  ((angleProj 1).continuous.comp continuous_fst).prodMk continuous_snd

theorem sliceReadout_leftInverse : Function.LeftInverse sliceReadout iota := by
  intro z
  exact Prod.ext (iota_V z) rfl

theorem iota_isEmbedding : Topology.IsEmbedding iota :=
  sliceReadout_leftInverse.isEmbedding sliceReadout_continuous iota_smooth.continuous

theorem iotaTarget_isEmbedding : Topology.IsEmbedding iotaTarget :=
  Topology.IsEmbedding.of_comp (iota_smooth.continuous.subtype_mk iota_domain)
    continuous_subtype_val iota_isEmbedding

/-- Uses the existing genuine manifold tangent of the sphere, not Euler
coordinates or a separately postulated angular plane. -/
def actualSpatialTangentEquiv (z : Sigma) :
    TangentSpace SpatialModel z ≃ₗ[ℝ] SpatialFiber z :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (manifoldTangentEquiv z.2)

theorem spatialFiber_finrank (z : Sigma) : finrank ℝ (SpatialFiber z) = 3 := by
  simp (config := {congrConsts := false}) [SpatialFiber, Module.finrank_prod, tangent_finrank]

theorem actualSpatialTangent_finrank (z : Sigma) :
    finrank ℝ (TangentSpace SpatialModel z) = 3 := by
  rw [(actualSpatialTangentEquiv z).finrank_eq, spatialFiber_finrank]

def spatialTangent (z : Sigma) (v : SpatialFiber z) : Fiber (iota z) :=
  (radialInclusion v.1, v.2)

/-- The proposed tangent map is the actual manifold derivative of iota. -/
theorem spatialTangent_actual (z : Sigma) (v : TangentSpace SpatialModel z) :
    actualProductTangentEquiv (iota z)
      (mfderiv SpatialModel ProductModel iota z v) =
      spatialTangent z (actualSpatialTangentEquiv z v) := by
  unfold iota
  rw [mfderiv_prodMap radialInclusion.mdifferentiableAt mdifferentiableAt_id,
    radialInclusion.mfderiv_eq, mfderiv_id]
  rfl

theorem spatialTangent_injective (z : Sigma) : Function.Injective (spatialTangent z) := by
  intro v w h
  apply Prod.ext
  · have hv := congrArg (fun u : Fiber (iota z) => u.1 1) h
    simpa (config := {congrConsts := false}) [spatialTangent, radialInclusion_apply, angles] using hv
  · exact congrArg (fun u : Fiber (iota z) => u.2) h

theorem angular_tangent_constraint (z : Sigma) (v : SpatialFiber z) :
    inner ℝ (z.2 : E3) (v.2 : E3) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2.property

/-- This is the actual metric pullback; positivity is subsequently proved. -/
def induced (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v w : SpatialFiber z) : ℝ :=
  productPairing M hM (iota z) (spatialTangent z v) (spatialTangent z w)

theorem induced_formula (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v w : SpatialFiber z) :
    induced M hM z v w =
      2 * productC M hM (iota z) * v.1 * w.1 +
        (productRadius M hM (iota z))^2 * C2GlobalSphere.round z.2 v.2 w.2 := by
  simp (config := {congrConsts := false}) [induced, productPairing, spatialTangent, radialInclusion_apply, angles]
  ring

theorem actual_manifold_pullback (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v w : TangentSpace SpatialModel z) :
    productPairing M hM (iota z)
      (actualProductTangentEquiv (iota z) (mfderiv SpatialModel ProductModel iota z v))
      (actualProductTangentEquiv (iota z) (mfderiv SpatialModel ProductModel iota z w)) =
      induced M hM z (actualSpatialTangentEquiv z v) (actualSpatialTangentEquiv z w) := by
  rw [spatialTangent_actual, spatialTangent_actual]
  rfl

theorem induced_symmetric (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v w : SpatialFiber z) : induced M hM z v w = induced M hM z w v := by
  rw [induced_formula, induced_formula, round_symmetric z.2 v.2 w.2]
  ring

theorem induced_add_left (M : ℝ) (hM : 0 < M) (z : Sigma)
    (u v w : SpatialFiber z) :
    induced M hM z (u + v) w = induced M hM z u w + induced M hM z v w := by
  simp (config := {congrConsts := false}) only [induced_formula]
  simp (config := {congrConsts := false}) [C2GlobalSphere.round, inner_add_left]
  ring

theorem induced_smul_left (M : ℝ) (hM : 0 < M) (z : Sigma)
    (c : ℝ) (v w : SpatialFiber z) :
    induced M hM z (c • v) w = c * induced M hM z v w := by
  simp (config := {congrConsts := false}) only [induced_formula]
  simp (config := {congrConsts := false}) [C2GlobalSphere.round, inner_smul_left, smul_eq_mul]
  ring

theorem induced_add_right (M : ℝ) (hM : 0 < M) (z : Sigma)
    (u v w : SpatialFiber z) :
    induced M hM z u (v + w) = induced M hM z u v + induced M hM z u w := by
  rw [induced_symmetric M hM z u (v + w), induced_add_left]
  rw [induced_symmetric M hM z v u, induced_symmetric M hM z w u]

theorem induced_smul_right (M : ℝ) (hM : 0 < M) (z : Sigma)
    (c : ℝ) (v w : SpatialFiber z) :
    induced M hM z v (c • w) = c * induced M hM z v w := by
  rw [induced_symmetric M hM z v (c • w), induced_smul_left,
    induced_symmetric M hM z w v]

/-- A bilinear form assembled from proved laws of the actual pullback. -/
def spatialMetric (M : ℝ) (hM : 0 < M) (z : Sigma) :
    SpatialFiber z →ₗ[ℝ] SpatialFiber z →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := induced M hM z v
      map_add' := induced_add_right M hM z v
      map_smul' := by
        intro c w
        simpa (config := {congrConsts := false}) only [smul_eq_mul] using induced_smul_right M hM z c v w }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    exact induced_add_left M hM z u v w
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro w
    simpa (config := {congrConsts := false}) only [LinearMap.smul_apply, smul_eq_mul] using induced_smul_left M hM z c v w

theorem spatialMetric_return (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v w : SpatialFiber z) : spatialMetric M hM z v w = induced M hM z v w := rfl

theorem induced_diagonal (M : ℝ) (hM : 0 < M) (z : Sigma) (v : SpatialFiber z) :
    induced M hM z v v =
      (2 * productC M hM (iota z)) * v.1^2 +
        (productRadius M hM (iota z))^2 * ‖v.2‖^2 := by
  rw [induced_formula, round_positive]
  ring

theorem induced_nonneg (M : ℝ) (hM : 0 < M) (z : Sigma) (v : SpatialFiber z) :
    0 ≤ induced M hM z v v := by
  have hC := productC_positive M hM (iota_domain z)
  rw [induced_diagonal]
  exact add_nonneg
    (mul_nonneg (by positivity : 0 ≤ 2 * productC M hM (iota z)) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem induced_eq_zero_iff (M : ℝ) (hM : 0 < M) (z : Sigma) (v : SpatialFiber z) :
    induced M hM z v v = 0 ↔ v = 0 := by
  have hC : 0 < 2 * productC M hM (iota z) :=
    mul_pos (by norm_num) (productC_positive M hM (iota_domain z))
  have hr : 0 < (productRadius M hM (iota z))^2 :=
    sq_pos_of_pos (productRadius_positive M hM (iota_domain z))
  constructor
  · intro h
    rw [induced_diagonal] at h
    have hs := mul_nonneg hC.le (sq_nonneg v.1)
    have ha := mul_nonneg hr.le (sq_nonneg ‖v.2‖)
    have hsz : (2 * productC M hM (iota z)) * v.1^2 = 0 := by linarith
    have haz : (productRadius M hM (iota z))^2 * ‖v.2‖^2 = 0 := by linarith
    have hv1 : v.1 = 0 := by
      have hsq := (mul_eq_zero.mp hsz).resolve_left (ne_of_gt hC)
      exact sq_eq_zero_iff.mp hsq
    have hv2 : v.2 = 0 := by
      have hsq := (mul_eq_zero.mp haz).resolve_left (ne_of_gt hr)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Prod.ext hv1 hv2
  · rintro rfl
    simp (config := {congrConsts := false}) [induced_diagonal]

theorem induced_positive (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v : SpatialFiber z) (hv : v ≠ 0) : 0 < induced M hM z v v := by
  have hn := induced_nonneg M hM z v
  have hz : induced M hM z v v ≠ 0 := by
    intro he
    exact hv ((induced_eq_zero_iff M hM z v).mp he)
  exact lt_of_le_of_ne hn hz.symm

theorem induced_nondegenerate (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v : SpatialFiber z) (hv : ∀ w, induced M hM z v w = 0) : v = 0 :=
  (induced_eq_zero_iff M hM z v).mp (hv v)

theorem actual_manifold_pullback_positive (M : ℝ) (hM : 0 < M) (z : Sigma)
    (v : TangentSpace SpatialModel z) (hv : v ≠ 0) :
    0 < productPairing M hM (iota z)
      (actualProductTangentEquiv (iota z) (mfderiv SpatialModel ProductModel iota z v))
      (actualProductTangentEquiv (iota z) (mfderiv SpatialModel ProductModel iota z v)) := by
  rw [actual_manifold_pullback]
  apply induced_positive
  intro h
  apply hv
  apply (actualSpatialTangentEquiv z).injective
  simpa (config := {congrConsts := false}) using h

/-- The lapse for the coordinate time T=(U+V)/2 on this slice. -/
def lapse (M : ℝ) (hM : 0 < M) (z : Sigma) : ℝ :=
  Real.sqrt (2 * productC M hM (iota z))

theorem lapse_positive (M : ℝ) (hM : 0 < M) (z : Sigma) : 0 < lapse M hM z := by
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (productC_positive M hM (iota_domain z)))

theorem lapse_sq (M : ℝ) (hM : 0 < M) (z : Sigma) :
    (lapse M hM z)^2 = 2 * productC M hM (iota z) := by
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (productC_positive M hM (iota_domain z)).le)

/-- Actual unit normal candidate, in the accepted original null coordinates. -/
def normal (M : ℝ) (hM : 0 < M) (z : Sigma) : Fiber (iota z) :=
  (angles (1 / lapse M hM z) (1 / lapse M hM z), 0)

theorem normal_unit (M : ℝ) (hM : 0 < M) (z : Sigma) :
    productPairing M hM (iota z) (normal M hM z) (normal M hM z) = -1 := by
  have hC : 2 * productC M hM (iota z) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (productC_positive M hM (iota_domain z)))
  calc
    _ = -(2 * productC M hM (iota z) / (lapse M hM z)^2) := by
      simp (config := {congrConsts := false}) [productPairing, normal, angles, C2GlobalSphere.round]
      ring
    _ = -1 := by rw [lapse_sq, div_self hC]

theorem normal_pairing (M : ℝ) (hM : 0 < M) (z : Sigma) (u : Fiber (iota z)) :
    productPairing M hM (iota z) u (normal M hM z) =
      -(productC M hM (iota z) / lapse M hM z) * (u.1 0 + u.1 1) := by
  simp (config := {congrConsts := false}) [productPairing, normal, angles, C2GlobalSphere.round]
  ring

theorem normal_orthogonal (M : ℝ) (hM : 0 < M) (z : Sigma) (v : SpatialFiber z) :
    productPairing M hM (iota z) (spatialTangent z v) (normal M hM z) = 0 := by
  rw [normal_pairing]
  simp (config := {congrConsts := false}) [spatialTangent, radialInclusion_apply, angles]

theorem normal_future (M : ℝ) (hM : 0 < M) (z : Sigma) :
    ProductFuture M hM (iota z) (normal M hM z) := by
  have hL := lapse_positive M hM z
  have hC := productC_positive M hM (iota_domain z)
  constructor
  · rw [normal_unit]
    norm_num
  · rw [productPairing_orientation M hM (iota z) (iota_domain z)]
    change -(1 / lapse M hM z / 2 + productC M hM (iota z) * (1 / lapse M hM z)) ≤ 0
    exact neg_nonpos.mpr (add_nonneg (by positivity) (by positivity))

/-- The orthogonal hyperplane is EXACTLY the image of the actual slice derivative. -/
theorem normal_orthogonal_iff (M : ℝ) (hM : 0 < M) (z : Sigma) (u : Fiber (iota z)) :
    productPairing M hM (iota z) u (normal M hM z) = 0 ↔
      ∃ v : SpatialFiber z, spatialTangent z v = u := by
  constructor
  · intro h
    rw [normal_pairing] at h
    have hC : productC M hM (iota z) / lapse M hM z ≠ 0 :=
      ne_of_gt (div_pos (productC_positive M hM (iota_domain z)) (lapse_positive M hM z))
    have hsum : u.1 0 + u.1 1 = 0 :=
      (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hC)
    refine ⟨(u.1 1, u.2), ?_⟩
    apply Prod.ext
    · ext a
      fin_cases a
      · change (radialInclusion (u.1 1)) 0 = u.1 0
        rw [radialInclusion_apply]
        change -u.1 1 = u.1 0
        linarith
      · change (radialInclusion (u.1 1)) 1 = u.1 1
        rw [radialInclusion_apply]
        rfl
    · rfl
  · rintro ⟨v, rfl⟩
    exact normal_orthogonal M hM z v

/-- The actual coordinate-time velocity: increasing T with fixed X and p. -/
def timeVelocity (z : Sigma) : Fiber (iota z) := (angles 1 1, 0)

def timeLine (z : Sigma) (t : ℝ) : ProductSpace :=
  (angles (t - z.1) (t + z.1), z.2)

theorem timeLine_zero (z : Sigma) : timeLine z 0 = iota z := by
  change (angles (0 - z.1) (0 + z.1), z.2) = (radialInclusion z.1, z.2)
  rw [radialInclusion_apply]
  simp (config := {congrConsts := false})

/-- The radial part of timeLine is an actual affine curve; its ambient
derivative is (1,1), while the angular part is literally constant. -/
theorem timeLine_radial_hasDerivAt (z : Sigma) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (timeLine z s).1) (timeVelocity z).1 t := by
  let toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have hfun : HasDerivAt (fun s : ℝ => ![s - z.1, s + z.1])
      (![1, 1] : Fin 2 → ℝ) t := by
    apply hasDerivAt_pi.mpr
    intro a
    fin_cases a
    · simpa (config := {congrConsts := false}) using (hasDerivAt_id t).sub_const z.1
    · simpa (config := {congrConsts := false}) using (hasDerivAt_id t).add_const z.1
  simpa (config := {congrConsts := false}) [timeLine, timeVelocity, angles, toE2] using
    toE2.hasFDerivAt.comp_hasDerivAt t hfun

theorem timeLine_actual_velocity (z : Sigma) :
    actualProductTangentEquiv (timeLine z 0)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (timeLine z) 0 1) = timeVelocity z := by
  have hd : HasMFDerivAt 𝓘(ℝ,ℝ) ProductModel (timeLine z) 0
      ((ContinuousLinearMap.toSpanSingleton ℝ (timeVelocity z).1).prod
        (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) z.2)) :=
    ((timeLine_radial_hasDerivAt z 0).hasFDerivAt.hasMFDerivAt).prodMk
      (hasMFDerivAt_const z.2 (0 : ℝ))
  rw [hd.mfderiv]
  apply Prod.ext
  · change (ContinuousLinearMap.toSpanSingleton ℝ (timeVelocity z).1) 1 = (timeVelocity z).1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  · change manifoldTangentEquiv z.2 0 = 0
    exact map_zero _

theorem timeLine_domain_eventually (z : Sigma) :
    ∀ᶠ t in 𝓝 (0 : ℝ), timeLine z t ∈ productDomain := by
  have hc : ContinuousAt (timeLine z) 0 :=
    (timeLine_radial_hasDerivAt z 0).continuousAt.prodMk continuousAt_const
  have hz : timeLine z 0 ∈ productDomain := by
    rw [timeLine_zero]
    exact iota_domain z
  exact hc.eventually (productDomain_open.mem_nhds hz)

theorem lapse_timeVelocity (M : ℝ) (hM : 0 < M) (z : Sigma) :
    lapse M hM z • normal M hM z = timeVelocity z := by
  have hL := ne_of_gt (lapse_positive M hM z)
  apply Prod.ext
  · ext a
    fin_cases a <;> simp (config := {congrConsts := false}) [normal, timeVelocity, angles, smul_eq_mul, hL]
  · simp (config := {congrConsts := false}) [normal, timeVelocity]

theorem timeVelocity_timelike (M : ℝ) (hM : 0 < M) (z : Sigma) :
    productPairing M hM (iota z) (timeVelocity z) (timeVelocity z) < 0 := by
  have hC := productC_positive M hM (iota_domain z)
  simp (config := {congrConsts := false}) [productPairing, timeVelocity, angles, C2GlobalSphere.round]
  linarith

/-- A discriminating causal control on the SAME metric and point: a genuine
nonzero spacelike slice tangent versus the actual unit future timelike normal. -/
theorem spacelike_timelike_control (M : ℝ) (hM : 0 < M) (z : Sigma) :
    0 < productPairing M hM (iota z)
      (spatialTangent z (1, 0)) (spatialTangent z (1, 0)) ∧
    productPairing M hM (iota z) (normal M hM z) (normal M hM z) = -1 ∧
    ProductFuture M hM (iota z) (normal M hM z) ∧
    ¬ProductFuture M hM (iota z) (spatialTangent z (1, 0)) := by
  have hp : 0 < induced M hM z (1, 0) (1, 0) :=
    induced_positive M hM z (1, 0) (by intro h; have := congrArg Prod.fst h; norm_num at this)
  refine ⟨hp, normal_unit M hM z, normal_future M hM z, ?_⟩
  intro h
  exact (not_le_of_gt hp) h.1

/-- Every same-slice causal comparison is equality. This uses the accepted
invariant of ALL admitted future arcs, not only paths staying in this slice. -/
theorem nativeCausal_iotaTarget_iff (M : ℝ) (hM : 0 < M) (z w : Sigma) :
    NativeCausal M hM (iotaTarget z) (iotaTarget w) ↔ z = w := by
  constructor
  · intro h
    have hi := nativeCausal_invariant h
    have hU : -z.1 ≤ -w.1 := by simpa (config := {congrConsts := false}) [iotaTarget] using hi.1
    have hV : z.1 ≤ w.1 := by simpa (config := {congrConsts := false}) [iotaTarget] using hi.2.1
    have hX : z.1 = w.1 := by linarith
    apply iotaTarget_injective
    exact hi.2.2 (by simpa (config := {congrConsts := false}) [iotaTarget, hX]) (by simpa (config := {congrConsts := false}) [iotaTarget, hX])
  · rintro rfl
    exact nativeCausal_refl M hM (iotaTarget z)

theorem distinct_slice_points_incomparable (M : ℝ) (hM : 0 < M)
    (z w : Sigma) (hne : z ≠ w) :
    ¬NativeCausal M hM (iotaTarget z) (iotaTarget w) ∧
      ¬NativeCausal M hM (iotaTarget w) (iotaTarget z) := by
  exact ⟨fun h => hne ((nativeCausal_iotaTarget_iff M hM z w).mp h),
    fun h => hne ((nativeCausal_iotaTarget_iff M hM w z).mp h).symm⟩

/-- Arbitrary finite injective labels of points on this slice inherit exactly
the equality relation. This is a native fact, not a new definition of D3. -/
theorem injective_labels_native_antichain (M : ℝ) (hM : 0 < M)
    {A : Type*} (points : A → Sigma) (hinj : Function.Injective points) (a b : A) :
    NativeCausal M hM (iotaTarget (points a)) (iotaTarget (points b)) ↔ a = b := by
  rw [nativeCausal_iotaTarget_iff]
  exact hinj.eq_iff

/-- Explicit two labels, at both genuine sphere poles and at X=0. -/
def polePair (X : ℝ) (a : Fin 2) : Sigma := (X, ![north, south] a)

theorem polePair_injective (X : ℝ) : Function.Injective (polePair X) := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim (north_ne_south (congrArg Prod.snd h))
  · exact False.elim (north_ne_south (congrArg Prod.snd h).symm)
  · rfl

theorem polePair_native_antichain (M : ℝ) (hM : 0 < M) (X : ℝ) (a b : Fin 2) :
    NativeCausal M hM (iotaTarget (polePair X a)) (iotaTarget (polePair X b)) ↔ a = b :=
  injective_labels_native_antichain M hM (polePair X) (polePair_injective X) a b

theorem bifurcation_slice_return (p : Sphere) :
    iotaTarget (0, p) = fullTargetBifurcation p := by
  apply Subtype.ext
  simp (config := {congrConsts := false}) [iotaTarget, iota, radialInclusion_apply, fullTargetBifurcation, bifurcationSphere]

theorem bifurcation_radius_return (M : ℝ) (hM : 0 < M) (p : Sphere) :
    productRadius M hM (iota (0, p)) = 2 * M := by
  simp (config := {congrConsts := false}) [productRadius]

end SixBirdsQGGR.Continuum.C3KruskalSpatial

end
