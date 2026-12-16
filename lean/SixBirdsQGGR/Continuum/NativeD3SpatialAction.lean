import SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
import SixBirdsQGGR.Continuum.KruskalSpatialCarrier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Jacobian

/-!
P5449 / original milestone V2.C3.BRACKETS.
SOURCE ONLY / UNCOMPILED / UNCREDITED. No compiler or axiom check was run.

An actual continuous spatial shear on the OLD FullTarget, with native weighted
measure transport and original geometric readout return. There is no added
coordinate, replacement Hilbert carrier, or assumed covariance/action record.
The half-density acts on the existing native Lp factor, with identity on the
existing zero-weight auxiliary register and completed tensor extension below.
All compiler/axiom acceptance remains reserved to the root lane.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal ContDiff Manifold Matrix InnerProductSpace ComplexConjugate Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3SpatialAction
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling

/- The cutoff is constructed from numerical radii, not supplied as data. -/
def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem cutoff_smooth : ContDiff ℝ ∞ (fun t : ℝ => cutoff t) := cutoff.contDiff

@[simp] theorem cutoff_zero : cutoff 0 = 1 := by
  exact cutoff.one_of_mem_closedBall (by simp (config := {congrConsts := false}) [cutoff])

theorem cutoff_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : cutoff t = 0 := by
  exact cutoff.zero_of_le_dist (by simpa (config := {congrConsts := false}) [cutoff, Real.dist_eq] using ht)

theorem cutoff_support {t : ℝ} (ht : cutoff t ≠ 0) : |t| < 1 / 2 := by
  by_contra hn
  exact ht (cutoff_eq_zero (le_of_not_gt hn))

def timeL : E2 →L[ℝ] ℝ := (1 / 2 : ℝ) • (angleProj 0 + angleProj 1)
def spaceL : E2 →L[ℝ] ℝ := (1 / 2 : ℝ) • (angleProj 1 - angleProj 0)

@[simp] theorem timeL_apply (uv : E2) : timeL uv = (uv 0 + uv 1) / 2 := by
  simp (config := {congrConsts := false}) [timeL, angleProj]; ring

@[simp] theorem spaceL_apply (uv : E2) : spaceL uv = (uv 1 - uv 0) / 2 := by
  simp (config := {congrConsts := false}) [spaceL, angleProj]; ring

theorem uv_identity (uv : E2) : uv 0 * uv 1 = (timeL uv)^2 - (spaceL uv)^2 := by
  rw [timeL_apply, spaceL_apply]; ring

/-- Spatial X translation, smoothly switched off outside |T|<1/2. -/
def shear (s : ℝ) (uv : E2) : E2 := uv + cutoff (timeL uv) • angles (-s) s

@[simp] theorem shear_U (s : ℝ) (uv : E2) :
    shear s uv 0 = uv 0 - s * cutoff (timeL uv) := by
  simp (config := {congrConsts := false}) [shear, angles]; ring

@[simp] theorem shear_V (s : ℝ) (uv : E2) :
    shear s uv 1 = uv 1 + s * cutoff (timeL uv) := by
  simp (config := {congrConsts := false}) [shear, angles]; ring

@[simp] theorem shear_time (s : ℝ) (uv : E2) : timeL (shear s uv) = timeL uv := by
  rw [timeL_apply, shear_U, shear_V, timeL_apply]; ring

@[simp] theorem shear_space (s : ℝ) (uv : E2) :
    spaceL (shear s uv) = spaceL uv + s * cutoff (timeL uv) := by
  rw [spaceL_apply, shear_U, shear_V, spaceL_apply]; ring

@[simp] theorem shear_zero (uv : E2) : shear 0 uv = uv := by
  ext i; fin_cases i <;> simp (config := {congrConsts := false})

theorem shear_add (s t : ℝ) (uv : E2) : shear s (shear t uv) = shear (s+t) uv := by
  ext i; fin_cases i <;> simp (config := {congrConsts := false}) <;> ring

@[simp] theorem shear_neg (s : ℝ) (uv : E2) : shear (-s) (shear s uv) = uv := by
  rw [shear_add]; simp (config := {congrConsts := false})

theorem shear_domain (s : ℝ) (uv : E2) (huv : uv ∈ uvDomain) :
    shear s uv ∈ uvDomain := by
  by_cases hc : cutoff (timeL uv) = 0
  · have he : shear s uv=uv := by simp (config := {congrConsts := false}) only [shear,hc,zero_smul,add_zero]
    rw [he]
    exact huv
  · have ht := cutoff_support hc
    have ht0 := (abs_lt.mp ht).1
    have ht1 := (abs_lt.mp ht).2
    change shear s uv 0 * shear s uv 1 < 1
    rw [uv_identity, shear_time]
    nlinarith [sq_nonneg (spaceL (shear s uv))]

theorem shear_domain_iff (s : ℝ) (uv : E2) :
    shear s uv ∈ uvDomain ↔ uv ∈ uvDomain := by
  constructor
  · intro h
    simpa (config := {congrConsts := false}) using shear_domain (-s) (shear s uv) h
  · exact shear_domain s uv

theorem shear_smooth (s : ℝ) : ContDiff ℝ ∞ (shear s) :=
  contDiff_id.add ((cutoff_smooth.comp timeL.contDiff).smul contDiff_const)

theorem shear_joint_continuous : Continuous (fun q : ℝ × E2 => shear q.1 q.2) := by
  have he : (fun q : ℝ × E2 => shear q.1 q.2) =
      fun q : ℝ × E2 => q.2 + (q.1 * cutoff (timeL q.2)) • angles (-1) 1 := by
    funext q
    ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [shear, angles] <;> ring
  rw [he]
  exact continuous_snd.add ((continuous_fst.mul
    (cutoff_smooth.continuous.comp (timeL.continuous.comp continuous_snd))).smul continuous_const)

/-- Actual parameter derivative on the old UV coordinates. At T=0 this is
the whole-slice X-translation direction (-1,1), not a fiber generator. -/
theorem shear_parameter_hasDerivAt (s : ℝ) (uv : E2) :
    HasDerivAt (fun t : ℝ => shear t uv)
      (cutoff (timeL uv) • angles (-1) 1) s := by
  have he : (fun t : ℝ => shear t uv) =
      fun t : ℝ => uv + t • (cutoff (timeL uv) • angles (-1) 1) := by
    funext t
    ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [shear, angles] <;> ring
  rw [he]
  simpa (config := {congrConsts := false}) only [Pi.add_def,id_eq,zero_add,one_smul] using (hasDerivAt_const s uv).add
    ((hasDerivAt_id s).smul_const (cutoff (timeL uv) • angles (-1) 1))

theorem smooth_profile_spatial_derivative (uv : E2) (a : E2 → ℂ)
    (a' : E2 →L[ℝ] ℂ) (ha : HasFDerivAt a a' uv) :
    HasDerivAt (fun s : ℝ => a (shear s uv))
      (a' (cutoff (timeL uv) • angles (-1) 1)) 0 := by
  have he : HasFDerivAt a a' (shear 0 uv) := by simpa (config := {congrConsts := false}) using ha
  exact he.comp_hasDerivAt 0 (shear_parameter_hasDerivAt 0 uv)

/-- Literal original-UV derivative, including the transition strip. -/
def shearDerivative (s : ℝ) (uv : E2) : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.id ℝ E2 +
    (deriv cutoff (timeL uv) • timeL).smulRight (angles (-s) s)

theorem shear_hasFDerivAt (s : ℝ) (uv : E2) :
    HasFDerivAt (shear s) (shearDerivative s uv) uv := by
  have hc : HasDerivAt cutoff (deriv cutoff (timeL uv)) (timeL uv) :=
    (cutoff_smooth.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasDerivAt
  exact (hasFDerivAt_id uv).add
    ((hc.comp_hasFDerivAt uv timeL.hasFDerivAt).smul_const (angles (-s) s))

/-- This is the actual determinant, not an input measure-preserving field. -/
theorem shear_det (s : ℝ) (uv : E2) : (shearDerivative s uv).det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.det (shearDerivative s uv).toLinearMap=1
  rw [← LinearMap.det_toMatrix b (shearDerivative s uv).toLinearMap]
  have hm : LinearMap.toMatrix b b (shearDerivative s uv).toLinearMap =
      !![1-s*deriv cutoff (timeL uv)/2, -s*deriv cutoff (timeL uv)/2;
         s*deriv cutoff (timeL uv)/2, 1+s*deriv cutoff (timeL uv)/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false}) [LinearMap.toMatrix_apply, b, shearDerivative, timeL, angleProj, angles,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single_apply] <;> ring
  rw [hm, Matrix.det_fin_two_of]
  ring

/-- Planar Lebesgue preservation is DERIVED from the actual Jacobian. -/
theorem shear_volume_preserving (s : ℝ) :
    MeasurePreserving (shear s) (volume : Measure E2) volume := by
  refine ⟨(shear_smooth s).continuous.measurable, ?_⟩
  have hd := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E2)
    (s := univ) (f := shear s) (f' := shearDerivative s)
    MeasurableSet.univ.nullMeasurableSet
    (fun uv _ => (shear_hasFDerivAt s uv).hasFDerivWithinAt)
    (Function.LeftInverse.injective (shear_neg s)).injOn
  have hrange : shear s '' univ = univ := by
    ext uv
    simp (config := {congrConsts := false}) only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨shear (-s) uv, by simpa (config := {congrConsts := false}) using shear_neg (-s) uv⟩
  simpa (config := {congrConsts := false}) [shear_det, hrange, Measure.restrict_univ, withDensity_one] using hd

def ambientPhi (s : ℝ) : ProductSpace → ProductSpace := Prod.map (shear s) id

theorem ambientPhi_continuous (s : ℝ) : Continuous (ambientPhi s) :=
  (shear_smooth s).continuous.prodMap continuous_id

theorem ambientPhi_smooth (s : ℝ) :
    ContMDiff ProductModel ProductModel ∞ (ambientPhi s) :=
  (shear_smooth s).contMDiff.prodMap contMDiff_id

@[simp] theorem ambientPhi_add (s t : ℝ) (x : ProductSpace) :
    ambientPhi s (ambientPhi t x) = ambientPhi (s+t) x := by
  exact Prod.ext (shear_add s t x.1) rfl

@[simp] theorem ambientPhi_neg (s : ℝ) (x : ProductSpace) :
    ambientPhi (-s) (ambientPhi s x) = x := by
  exact Prod.ext (shear_neg s x.1) rfl

theorem ambientPhi_domain (s : ℝ) (x : ProductSpace) :
    ambientPhi s x ∈ productDomain ↔ x ∈ productDomain :=
  shear_domain_iff s x.1

def phi (s : ℝ) (x : FullTarget) : FullTarget :=
  ⟨ambientPhi s x.val, (ambientPhi_domain s x.val).mpr x.property⟩

theorem phi_continuous (s : ℝ) : Continuous (phi s) :=
  ((ambientPhi_continuous s).comp continuous_subtype_val).subtype_mk _

@[simp] theorem phi_add (s t : ℝ) (x : FullTarget) :
    phi s (phi t x) = phi (s+t) x := Subtype.ext (ambientPhi_add s t x.val)

@[simp] theorem phi_zero (x : FullTarget) : phi 0 x = x := by
  apply Subtype.ext
  exact Prod.ext (shear_zero x.val.1) rfl

@[simp] theorem phi_neg (s : ℝ) (x : FullTarget) : phi (-s) (phi s x) = x := by
  rw [phi_add]; simp (config := {congrConsts := false})

def phiHomeomorph (s : ℝ) : FullTarget ≃ₜ FullTarget where
  toFun := phi s
  invFun := phi (-s)
  left_inv := phi_neg s
  right_inv := by intro x; simpa (config := {congrConsts := false}) using phi_neg (-s) x
  continuous_toFun := phi_continuous s
  continuous_invFun := phi_continuous (-s)

/-- The action returns literally to the EXISTING whole-X/full-sphere slice. -/
theorem actual_spatial_slice_return (s : ℝ) (z : C3KruskalSpatial.Sigma) :
    phi s (C3KruskalSpatial.iotaTarget z) =
      C3KruskalSpatial.iotaTarget (z.1+s,z.2) := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    fin_cases i <;>
      simp (config := {congrConsts := false}) [phi, ambientPhi, shear_U, shear_V, C3KruskalSpatial.iotaTarget,
        C3KruskalSpatial.iota_U, C3KruskalSpatial.iota_V, timeL_apply] <;> ring
  · rfl

theorem native_action_nontrivial (s : ℝ) (hs : s ≠ 0) (p : Sphere) :
    phi s (C3KruskalSpatial.iotaTarget (0,p)) ≠
      C3KruskalSpatial.iotaTarget (0,p) := by
  rw [actual_spatial_slice_return]
  intro h
  have he := C3KruskalSpatial.iotaTarget_injective h
  exact hs (by simpa (config := {congrConsts := false}) using congrArg Prod.fst he)

/-- Explicit bounded native geometric probe, not an internal projector. -/
def positionReadout (x : FullTarget) : ℝ := Real.arctan (spaceL x.val.1)

theorem positionReadout_continuous : Continuous positionReadout :=
  Real.continuous_arctan.comp (spaceL.continuous.comp
    (continuous_fst.comp continuous_subtype_val))

theorem positionReadout_bound (x : FullTarget) : |positionReadout x| ≤ Real.pi / 2 :=
  (abs_lt.mpr (Real.arctan_mem_Ioo _)).le

theorem positionReadout_slice (s X : ℝ) (p : Sphere) :
    positionReadout (phi s (C3KruskalSpatial.iotaTarget (X,p))) = Real.arctan (X+s) := by
  rw [actual_spatial_slice_return]
  simp (config := {congrConsts := false}) [positionReadout, spaceL_apply, C3KruskalSpatial.iotaTarget,
    C3KruskalSpatial.iota_U, C3KruskalSpatial.iota_V] <;> ring

theorem positionReadout_changes (s : ℝ) (hs : s ≠ 0) (p : Sphere) :
    positionReadout (phi s (C3KruskalSpatial.iotaTarget (0,p))) ≠
      positionReadout (C3KruskalSpatial.iotaTarget (0,p)) := by
  rw [positionReadout_slice]
  have hz := positionReadout_slice 0 0 p
  simp (config := {congrConsts := false}) only [phi_zero, zero_add, Real.arctan_zero] at hz
  rw [hz]
  intro he
  apply hs
  apply Real.arctan_injective
  simpa (config := {congrConsts := false}) only [zero_add,Real.arctan_zero] using he

/-- Every old sphere point, including BOTH poles, is untouched. -/
@[simp] theorem phi_angle (s : ℝ) (x : FullTarget) : (phi s x).val.2 = x.val.2 := rfl

/-! Native measure. The base is a proof device on THE SAME FullTarget;
it is not a replacement state carrier. The metric weight remains actual. -/
def ambientBase : Measure ProductSpace := (volume : Measure E2).prod surface
def nativeBase : Measure FullTarget := ambientBase.comap Subtype.val
def nativeWeight (M : ℝ) (hM : 0 < M) (x : FullTarget) : ℝ≥0∞ :=
  bulkWeight M hM x.val.1

theorem nativeWeight_measurable (M : ℝ) (hM : 0 < M) : Measurable (nativeWeight M hM) :=
  (bulkWeight_measurable M hM).comp (measurable_fst.comp measurable_subtype_coe)

theorem nativeWeight_pos (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    0 < nativeWeight M hM x := by
  have hr := radiusUV_pos M hM x.property
  have hc : 0 < cUV M hM x.val.1 := by
    dsimp [cUV]; positivity
  have hx : x.val.1∈C2GlobalSphereVolume.uvDomain := x.property
  dsimp only [nativeWeight,bulkWeight]
  rw [if_pos hx,ENNReal.ofReal_pos]
  exact mul_pos hc (sq_pos_of_pos hr)

theorem nativeWeight_ne_top (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    nativeWeight M hM x ≠ (⊤ : ℝ≥0∞) := by
  dsimp only [nativeWeight,bulkWeight]
  split_ifs <;> simp (config := {congrConsts := false})

private theorem subtype_withDensity {A : Type*} [MeasurableSpace A]
    (D : Set A) (hD : MeasurableSet D) (μ : Measure A)
    (w : A → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity w).comap (Subtype.val : D → A) =
      (μ.comap (Subtype.val : D → A)).withDensity (w ∘ Subtype.val) := by
  apply (MeasurableEmbedding.subtype_coe hD).map_injective
  rw [map_comap_subtype_coe hD]
  rw [map_weight measurable_subtype_coe (map_comap_subtype_coe hD μ) hw]
  exact restrict_withDensity hD w

/-- Exact identification with the previously accepted nativeMeasure. -/
theorem nativeMeasure_weight_return (M : ℝ) (hM : 0 < M) :
    nativeMeasure M hM = nativeBase.withDensity (nativeWeight M hM) := by
  exact subtype_withDensity productDomain productDomain_open.measurableSet ambientBase
    (fun x => bulkWeight M hM x.1) ((bulkWeight_measurable M hM).comp measurable_fst)

theorem ambientBase_preserving (s : ℝ) :
    MeasurePreserving (ambientPhi s) ambientBase ambientBase :=
  (shear_volume_preserving s).prod (MeasurePreserving.id surface)

private theorem subtype_image_preimage (s : ℝ) (S : Set FullTarget) :
    Subtype.val '' (phi s ⁻¹' S) = ambientPhi s ⁻¹' (Subtype.val '' S) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨phi s y, hy, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hx : x ∈ productDomain :=
      (ambientPhi_domain s x).mp (he ▸ y.property)
    refine ⟨⟨x,hx⟩, ?_, rfl⟩
    have hp : phi s ⟨x,hx⟩ = y := Subtype.ext he.symm
    simpa (config := {congrConsts := false}) [hp] using hy

/-- Base preservation is earned on the entire OLD FullTarget. It is NOT
metric-volume preservation: the metric weight below really changes. -/
theorem nativeBase_preserving (s : ℝ) :
    MeasurePreserving (phi s) nativeBase nativeBase := by
  refine ⟨(phi_continuous s).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (phi_continuous s).measurable hS]
  calc
    _ = ambientBase (Subtype.val '' (phi s ⁻¹' S)) :=
      comap_subtype_coe_apply productDomain_open.measurableSet ambientBase (phi s ⁻¹' S)
    _ = ambientBase (ambientPhi s ⁻¹' (Subtype.val '' S)) :=
      congrArg ambientBase (subtype_image_preimage s S)
    _ = ambientBase (Subtype.val '' S) :=
      (ambientBase_preserving s).measure_preimage
        (((MeasurableEmbedding.subtype_coe productDomain_open.measurableSet).measurableSet_image'
          hS).nullMeasurableSet)
    _ = nativeBase S :=
      (comap_subtype_coe_apply productDomain_open.measurableSet ambientBase S).symm

/-- Actual native metric-volume pushforward. Its density is the old weight
at the inverse-transformed point, not the old weight at the point. -/
theorem nativeMeasure_pushforward (M : ℝ) (hM : 0 < M) (s : ℝ) :
    (nativeMeasure M hM).map (phi s) =
      nativeBase.withDensity (fun x => nativeWeight M hM (phi (-s) x)) := by
  rw [nativeMeasure_weight_return]
  have hw : Measurable (fun x => nativeWeight M hM (phi (-s) x)) :=
    (nativeWeight_measurable M hM).comp (phi_continuous (-s)).measurable
  have he : (fun x => nativeWeight M hM (phi (-s) x)) ∘ phi s = nativeWeight M hM := by
    funext x; simp (config := {congrConsts := false})
  have hmap := map_weight (phi_continuous s).measurable (nativeBase_preserving s).map_eq hw
  rw [he] at hmap
  exact hmap

/-- Radon--Nikodym density, specified pointwise by actual native weights. -/
def rnDensity (M : ℝ) (hM : 0 < M) (s : ℝ) (x : FullTarget) : ℝ≥0∞ :=
  nativeWeight M hM (phi (-s) x) / nativeWeight M hM x

theorem rnDensity_measurable (M : ℝ) (hM : 0 < M) (s : ℝ) :
    Measurable (rnDensity M hM s) :=
  ((nativeWeight_measurable M hM).comp (phi_continuous (-s)).measurable).div
    (nativeWeight_measurable M hM)

theorem nativeMeasure_RN (M : ℝ) (hM : 0 < M) (s : ℝ) :
    (nativeMeasure M hM).map (phi s) =
      (nativeMeasure M hM).withDensity (rnDensity M hM s) := by
  rw [nativeMeasure_pushforward, nativeMeasure_weight_return, ← withDensity_mul
    nativeBase (nativeWeight_measurable M hM) (rnDensity_measurable M hM s)]
  congr 1
  funext x
  dsimp [rnDensity]
  exact (ENNReal.mul_div_cancel (ne_of_gt (nativeWeight_pos M hM x))
    (nativeWeight_ne_top M hM x)).symm

/-- EVERY nonnegative measurable geometric readout, on the native carrier.
Multiplying F by any measurable state density gives the weighted Born return.
This equality needs no finite-total-mass or integrability assumption. -/
theorem geometric_readout_transport (M : ℝ) (hM : 0 < M) (s : ℝ)
    (F : FullTarget → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (phi s x) ∂nativeMeasure M hM) =
      ∫⁻ x, F x * rnDensity M hM s x ∂nativeMeasure M hM := by
  rw [← lintegral_map hF (phi_continuous s).measurable, nativeMeasure_RN]
  simpa (config := {congrConsts := false}) only [Pi.mul_apply, mul_comm] using
    lintegral_withDensity_eq_lintegral_mul (nativeMeasure M hM)
      (rnDensity_measurable M hM s) hF

/-- A readout AND an arbitrary nonnegative state profile transform together.
All original compact moving regions are admissible indicator profiles here;
no point evaluations of Lp equivalence classes occur in this theorem. -/
theorem geometric_profile_readout_transport (M : ℝ) (hM : 0 < M) (s : ℝ)
    (a q : FullTarget → ℝ≥0∞) (ha : Measurable a) (hq : Measurable q) :
    (∫⁻ x, a (phi s x) * q (phi s x) ∂nativeMeasure M hM) =
      ∫⁻ x, a x * q x * rnDensity M hM s x ∂nativeMeasure M hM :=
  geometric_readout_transport M hM s (fun x => a x * q x) (ha.mul hq)

/- Pointwise half-density, followed by quotient descent on the old Lp space. -/
def realWeight (M : ℝ) (hM : 0 < M) (x : FullTarget) : ℝ :=
  cUV M hM x.val.1 * (radiusUV M hM x.val.1)^2

theorem realWeight_pos (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    0 < realWeight M hM x := by
  have hr := radiusUV_pos M hM x.property
  dsimp [realWeight, cUV]; positivity

theorem realWeight_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (realWeight M hM) := by
  have hc : Continuous (fun x : FullTarget => cUV M hM x.val.1) :=
    (cUV_continuousOn M hM).comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun x => x.property)
  have hr : Continuous (fun x : FullTarget => radiusUV M hM x.val.1) :=
    (radiusUV_continuousOn M hM).comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun x => x.property)
  exact hc.mul (hr.pow 2)

theorem nativeWeight_real (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    nativeWeight M hM x = ENNReal.ofReal (realWeight M hM x) := by
  dsimp only [nativeWeight,bulkWeight,realWeight]
  rw [if_pos (show x.val.1∈C2GlobalSphereVolume.uvDomain from x.property)]

def halfDensity (M : ℝ) (hM : 0 < M) (s : ℝ) (x : FullTarget) : ℝ :=
  Real.sqrt (realWeight M hM (phi s x) / realWeight M hM x)

theorem halfDensity_continuous (M : ℝ) (hM : 0 < M) (s : ℝ) :
    Continuous (halfDensity M hM s) :=
  (((realWeight_continuous M hM).comp (phi_continuous s)).div
    (realWeight_continuous M hM) (fun x => ne_of_gt (realWeight_pos M hM x))).sqrt

theorem halfDensity_nonneg (M : ℝ) (hM : 0 < M) (s : ℝ) (x : FullTarget) :
    0 ≤ halfDensity M hM s x := Real.sqrt_nonneg _

theorem halfDensity_sq (M : ℝ) (hM : 0 < M) (s : ℝ) (x : FullTarget) :
    halfDensity M hM s x ^ 2 = realWeight M hM (phi s x) / realWeight M hM x := by
  exact Real.sq_sqrt (div_pos (realWeight_pos M hM _) (realWeight_pos M hM _)).le

@[simp] theorem halfDensity_zero (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    halfDensity M hM 0 x = 1 := by
  simp (config := {congrConsts := false}) [halfDensity, ne_of_gt (realWeight_pos M hM x)]

theorem halfDensity_cocycle (M : ℝ) (hM : 0 < M) (s t : ℝ) (x : FullTarget) :
    halfDensity M hM s x * halfDensity M hM t (phi s x) =
      halfDensity M hM (s+t) x := by
  dsimp [halfDensity]
  rw [← Real.sqrt_mul (div_pos (realWeight_pos M hM _) (realWeight_pos M hM _)).le]
  congr 1
  rw [phi_add]
  have hw := ne_of_gt (realWeight_pos M hM (phi s x))
  have hx := ne_of_gt (realWeight_pos M hM x)
  rw [add_comm t s]
  field_simp [hw, hx] <;> ring

def profileAction (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : FullTarget → ℂ) (x : FullTarget) : ℂ :=
  (halfDensity M hM s x : ℂ) * f (phi s x)

theorem profileAction_measurable (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : FullTarget → ℂ) (hf : Measurable f) :
    Measurable (profileAction M hM s f) :=
  (Complex.continuous_ofReal.comp (halfDensity_continuous M hM s)).measurable.mul
    (hf.comp (phi_continuous s).measurable)

@[simp] theorem profileAction_zero (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) :
    profileAction M hM 0 f = f := by
  funext x; simp (config := {congrConsts := false}) [profileAction]

theorem profileAction_add (M : ℝ) (hM : 0 < M) (s t : ℝ)
    (f : FullTarget → ℂ) :
    profileAction M hM s (profileAction M hM t f) =
      profileAction M hM (s+t) f := by
  funext x
  dsimp [profileAction]
  rw [← mul_assoc, ← Complex.ofReal_mul, halfDensity_cocycle, phi_add, add_comm t s]

/-- Exact pointwise native weighted energy, including the transition strip. -/
theorem profileAction_weighted_sq (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : FullTarget → ℂ) (x : FullTarget) :
    ‖profileAction M hM s f x‖^2 * realWeight M hM x =
      ‖f (phi s x)‖^2 * realWeight M hM (phi s x) := by
  rw [profileAction, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (halfDensity_nonneg M hM s x), halfDensity_sq]
  field_simp [ne_of_gt (realWeight_pos M hM x)] <;> ring

/-- Energy conservation is derived on the OLD native metric measure. -/
theorem profileAction_energy (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : FullTarget → ℂ) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (‖profileAction M hM s f x‖^2) ∂nativeMeasure M hM) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂nativeMeasure M hM := by
  have hq : Measurable (fun x => ENNReal.ofReal (‖f x‖^2)) := hf.norm.pow_const 2 |>.ennreal_ofReal
  have hp : Measurable (fun x => ENNReal.ofReal (‖profileAction M hM s f x‖^2)) :=
    (profileAction_measurable M hM s f hf).norm.pow_const 2 |>.ennreal_ofReal
  rw [nativeMeasure_weight_return,
    lintegral_withDensity_eq_lintegral_mul nativeBase (nativeWeight_measurable M hM) hp,
    lintegral_withDensity_eq_lintegral_mul nativeBase (nativeWeight_measurable M hM) hq]
  have he : (fun x => nativeWeight M hM x * ENNReal.ofReal (‖profileAction M hM s f x‖^2)) =
      (fun x => nativeWeight M hM x * ENNReal.ofReal (‖f x‖^2)) ∘ phi s := by
    funext x
    change nativeWeight M hM x * ENNReal.ofReal (‖profileAction M hM s f x‖^2)=
      nativeWeight M hM (phi s x) * ENNReal.ofReal (‖f (phi s x)‖^2)
    rw [nativeWeight_real, nativeWeight_real,
      ← ENNReal.ofReal_mul (realWeight_pos M hM x).le,
      ← ENNReal.ofReal_mul (realWeight_pos M hM (phi s x)).le]
    congr 1
    simpa (config := {congrConsts := false}) [mul_comm] using profileAction_weighted_sq M hM s f x
  change (∫⁻ x, nativeWeight M hM x * ENNReal.ofReal (‖profileAction M hM s f x‖^2) ∂nativeBase)=
    ∫⁻ x, nativeWeight M hM x * ENNReal.ofReal (‖f x‖^2) ∂nativeBase
  calc
    _ = ∫⁻ x, nativeWeight M hM (phi s x) * ENNReal.ofReal (‖f (phi s x)‖^2) ∂nativeBase := by
      apply lintegral_congr
      intro x
      exact congrFun he x
    _ = _ := (nativeBase_preserving s).lintegral_comp ((nativeWeight_measurable M hM).mul hq)

theorem profileAction_eLpNorm (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : FullTarget → ℂ) (hf : Measurable f) :
    eLpNorm (profileAction M hM s f) 2 (nativeMeasure M hM) =
      eLpNorm f 2 (nativeMeasure M hM) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have htwo : (2 : ℝ≥0∞).toReal=(2 : ℝ) := by norm_num
  simp (config := {congrConsts := false}) only [htwo]
  congr 1
  have hp (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ)=ENNReal.ofReal (‖z‖^2) := by
    rw [← ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (by norm_num),Real.rpow_two]
  simp_rw (config := {congrConsts := false}) [hp]
  exact profileAction_energy M hM s f hf

theorem phi_quasiMeasurePreserving (M : ℝ) (hM : 0 < M) (s : ℝ) :
    Measure.QuasiMeasurePreserving (phi s) (nativeMeasure M hM) (nativeMeasure M hM) := by
  refine ⟨(phi_continuous s).measurable, ?_⟩
  rw [nativeMeasure_RN]
  exact withDensity_absolutelyContinuous _ _

theorem profileAction_memLp (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    MemLp (profileAction M hM s u) 2 (nativeMeasure M hM) := by
  refine ⟨(profileAction_measurable M hM s u (Lp.stronglyMeasurable u).measurable).stronglyMeasurable
    |>.aestronglyMeasurable, ?_⟩
  rw [profileAction_eLpNorm M hM s u (Lp.stronglyMeasurable u).measurable]
  exact (Lp.memLp u).2

private def bulkTransport (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) : C2NativeLocalizedQuantum.Bulk M hM :=
  (profileAction_memLp M hM s u).toLp (profileAction M hM s u)

private theorem bulkTransport_add (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u v : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkTransport M hM s (u+v)=bulkTransport M hM s u+bulkTransport M hM s v := by
  unfold bulkTransport
  apply Lp.ext
  filter_upwards [(profileAction_memLp M hM s (u+v)).coeFn_toLp,
    (profileAction_memLp M hM s u).coeFn_toLp,
    (profileAction_memLp M hM s v).coeFn_toLp,
    Lp.coeFn_add ((profileAction_memLp M hM s u).toLp _)
      ((profileAction_memLp M hM s v).toLp _),
    (phi_quasiMeasurePreserving M hM s).ae (Lp.coeFn_add u v)] with x hsum hu hv hadd hp
  simp (config := {congrConsts := false}) only [Pi.add_apply] at *
  rw [hsum, hadd, hu, hv]
  change (halfDensity M hM s x : ℂ) * (u+v) (phi s x)=
    (halfDensity M hM s x : ℂ) * u (phi s x)+(halfDensity M hM s x : ℂ) * v (phi s x)
  rw [hp]
  ring

private theorem bulkTransport_smul (M : ℝ) (hM : 0 < M) (s : ℝ) (c : ℂ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkTransport M hM s (c • u)=c • bulkTransport M hM s u := by
  unfold bulkTransport
  apply Lp.ext
  filter_upwards [(profileAction_memLp M hM s (c • u)).coeFn_toLp,
    (profileAction_memLp M hM s u).coeFn_toLp,
    Lp.coeFn_smul c ((profileAction_memLp M hM s u).toLp _),
    (phi_quasiMeasurePreserving M hM s).ae (Lp.coeFn_smul c u)] with x hcu hu hsm hp
  simp (config := {congrConsts := false}) only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [hcu, hsm, hu]
  dsimp [profileAction]
  rw [hp]
  ring

private theorem bulkTransport_norm (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) : ‖bulkTransport M hM s u‖=‖u‖ := by
  calc
    _ = ENNReal.toReal (eLpNorm (profileAction M hM s u) 2 (nativeMeasure M hM)) :=
      Lp.norm_toLp (profileAction M hM s u) (profileAction_memLp M hM s u)
    _ = ENNReal.toReal (eLpNorm u 2 (nativeMeasure M hM)) :=
      congrArg ENNReal.toReal (profileAction_eLpNorm M hM s u (Lp.stronglyMeasurable u).measurable)
    _ = ‖u‖ := (Lp.norm_def u).symm

/-- The actual half-density action on the EXISTING native bulk L2 space. -/
def bulkAction (M : ℝ) (hM : 0 < M) (s : ℝ) :
    C2NativeLocalizedQuantum.Bulk M hM →ₗᵢ[ℂ] C2NativeLocalizedQuantum.Bulk M hM where
  toFun := bulkTransport M hM s
  map_add' := bulkTransport_add M hM s
  map_smul' := bulkTransport_smul M hM s
  norm_map' := bulkTransport_norm M hM s

theorem bulkAction_ae (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkAction M hM s u =ᵐ[nativeMeasure M hM] profileAction M hM s u :=
  (profileAction_memLp M hM s u).coeFn_toLp

@[simp] theorem bulkAction_zero (M : ℝ) (hM : 0 < M)
    (u : C2NativeLocalizedQuantum.Bulk M hM) : bulkAction M hM 0 u = u := by
  apply Lp.ext
  simpa (config := {congrConsts := false}) using bulkAction_ae M hM 0 u

theorem bulkAction_add (M : ℝ) (hM : 0 < M) (s t : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkAction M hM s (bulkAction M hM t u) = bulkAction M hM (s+t) u := by
  apply Lp.ext
  filter_upwards [bulkAction_ae M hM s (bulkAction M hM t u),
    bulkAction_ae M hM (s+t) u,
    (phi_quasiMeasurePreserving M hM s).ae (bulkAction_ae M hM t u)] with x hs hst ht
  rw [hs, hst]
  have he := congrFun (profileAction_add M hM s t u) x
  simpa (config := {congrConsts := false}) only [profileAction, ht] using he

/-- Correct conjugation direction at the pointwise level:
U_s M_a = M_(a composed Phi_s) U_s. No covariance premise is used. -/
theorem profile_multiplier_covariance (M : ℝ) (hM : 0 < M) (s : ℝ)
    (a f : FullTarget → ℂ) :
    profileAction M hM s (fun x => a x * f x) =
      fun x => a (phi s x) * profileAction M hM s f x := by
  funext x
  dsimp [profileAction]
  ring

section
variable (M : ℝ) (hM : 0 < M) (a : FullTarget → ℂ) (ha : Measurable a)
  (C : ℝ) (hC : 0 ≤ C) (haC : ∀ x, ‖a x‖ ≤ C)

include ha C hC haC

private theorem multiplier_memLp (u : C2NativeLocalizedQuantum.Bulk M hM) :
    MemLp (fun x => a x * u x) 2 (nativeMeasure M hM) := by
  apply (Lp.memLp u).of_le_mul (c := C)
    ((ha.stronglyMeasurable.mul (Lp.stronglyMeasurable u)).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by
    change ‖a x * u x‖≤C*‖u x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (haC x) (norm_nonneg _))

/-- Every original bounded measurable complex geometric multiplier, acting
on the entire native bulk space, including every accepted regional mode. -/
def bulkMultiplier : C2NativeLocalizedQuantum.Bulk M hM →L[ℂ]
    C2NativeLocalizedQuantum.Bulk M hM := by
  let L : C2NativeLocalizedQuantum.Bulk M hM →ₗ[ℂ]
      C2NativeLocalizedQuantum.Bulk M hM :=
    { toFun u := (multiplier_memLp M hM a ha C hC haC u).toLp (fun x => a x * u x)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(multiplier_memLp M hM a ha C hC haC (u+v)).coeFn_toLp,
          (multiplier_memLp M hM a ha C hC haC u).coeFn_toLp,
          (multiplier_memLp M hM a ha C hC haC v).coeFn_toLp,
          Lp.coeFn_add ((multiplier_memLp M hM a ha C hC haC u).toLp _)
            ((multiplier_memLp M hM a ha C hC haC v).toLp _), Lp.coeFn_add u v]
          with x huv hu hv hadd hp
        simp (config := {congrConsts := false}) only [Pi.add_apply] at *
        rw [huv, hadd, hu, hv, hp]
        ring
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(multiplier_memLp M hM a ha C hC haC (c • u)).coeFn_toLp,
          (multiplier_memLp M hM a ha C hC haC u).coeFn_toLp,
          Lp.coeFn_smul c ((multiplier_memLp M hM a ha C hC haC u).toLp _),
          Lp.coeFn_smul c u] with x hcu hu hsm hp
        simp (config := {congrConsts := false}) only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul] at *
        rw [hcu, hsm, hu, hp]
        ring }
  exact L.mkContinuous C (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(multiplier_memLp M hM a ha C hC haC u).coeFn_toLp] with x hx
    rw [show L u x = a x * u x from hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (haC x) (norm_nonneg _))

theorem bulkMultiplier_ae (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkMultiplier M hM a ha C hC haC u =ᵐ[nativeMeasure M hM] fun x => a x * u x :=
  (multiplier_memLp M hM a ha C hC haC u).coeFn_toLp

theorem bulk_geometric_covariance (s : ℝ) (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkAction M hM s (bulkMultiplier M hM a ha C hC haC u) =
      bulkMultiplier M hM (a ∘ phi s) (ha.comp (phi_continuous s).measurable)
        C hC (fun x => haC (phi s x)) (bulkAction M hM s u) := by
  apply Lp.ext
  filter_upwards [bulkAction_ae M hM s (bulkMultiplier M hM a ha C hC haC u),
    bulkMultiplier_ae M hM (a ∘ phi s) (ha.comp (phi_continuous s).measurable)
      C hC (fun x => haC (phi s x)) (bulkAction M hM s u),
    bulkAction_ae M hM s u,
    (phi_quasiMeasurePreserving M hM s).ae (bulkMultiplier_ae M hM a ha C hC haC u)]
    with x hleft hright hu hm
  rw [hleft, hright]
  dsimp [profileAction, Function.comp_def] at *
  rw [hm, hu]
  ring

end

/-! Preserve the entire original auxiliary and internal carriers. -/
open C2D3CompletedFieldReturn

/-- The accepted D3 raw region modes acquire the actual transformed region
profile and the actual metric half-density. They remain the old native modes;
the theorem does not replace them by another state family. -/
theorem actual_D3_raw_mode_action (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2) :
    bulkAction M hM s (limitRaw M hM z hz i) =ᵐ[nativeMeasure M hM]
      fun x => (halfDensity M hM s x : ℂ) *
        (C2D3DistributedField.actualRegion M hM z hz i).indicator
          (fun _ => (1 : ℂ)) (phi s x) := by
  have hraw : limitRaw M hM z hz i =ᵐ[nativeMeasure M hM]
      (C2D3DistributedField.actualRegion M hM z hz i).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn (p := 2)
      (hs := (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measurableSet)
      (hμs := (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measure_lt_top.ne)
      (c := (1 : ℂ))
  filter_upwards [bulkAction_ae M hM s (limitRaw M hM z hz i),
    (phi_quasiMeasurePreserving M hM s).ae hraw] with x hx hr
  simpa (config := {congrConsts := false}) [profileAction, hr] using hx

def modeAction (M : ℝ) (hM : 0 < M) (s : ℝ) : H M hM →ₗᵢ[ℂ] H M hM := by
  let L : H M hM →ₗ[ℂ] H M hM :=
    { toFun u := WithLp.toLp 2
        (bulkAction M hM s (WithLp.ofLp u).1, (WithLp.ofLp u).2)
      map_add' := by
        intro u v
        change WithLp.toLp 2
          (bulkAction M hM s ((WithLp.ofLp u).1 + (WithLp.ofLp v).1),
            (WithLp.ofLp u).2 + (WithLp.ofLp v).2) =
          WithLp.toLp 2
          (bulkAction M hM s (WithLp.ofLp u).1 + bulkAction M hM s (WithLp.ofLp v).1,
            (WithLp.ofLp u).2 + (WithLp.ofLp v).2)
        rw [map_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (bulkAction M hM s (c • (WithLp.ofLp u).1),
            c • (WithLp.ofLp u).2) =
          WithLp.toLp 2 (c • bulkAction M hM s (WithLp.ofLp u).1,
            c • (WithLp.ofLp u).2)
        rw [map_smul] }
  exact L.isometryOfInner (by
    intro u v
    simp (config := {congrConsts := false}) [L, WithLp.prod_inner_apply, (bulkAction M hM s).inner_map_map])

theorem modeAction_bulk (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    modeAction M hM s (C2NativeLocalizedQuantum.bulkEmbedding M hM u) =
      C2NativeLocalizedQuantum.bulkEmbedding M hM (bulkAction M hM s u) := rfl

/-- Identity on EVERY auxiliary vector, not merely finitely many labels. -/
theorem modeAction_auxiliary (M : ℝ) (hM : 0 < M) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Aux M hM) :
    modeAction M hM s (WithLp.toLp 2 (0,u)) = WithLp.toLp 2 (0,u) := by
  change WithLp.toLp 2 (bulkAction M hM s 0,u) = _
  rw [map_zero]

theorem modeAction_add (M : ℝ) (hM : 0 < M) (s t : ℝ) (u : H M hM) :
    modeAction M hM s (modeAction M hM t u) = modeAction M hM (s+t) u := by
  change WithLp.toLp 2 (bulkAction M hM s (bulkAction M hM t (WithLp.ofLp u).1),
    (WithLp.ofLp u).2) = _
  rw [bulkAction_add] <;> rfl

@[simp] theorem modeAction_zero (M : ℝ) (hM : 0 < M) (u : H M hM) :
    modeAction M hM 0 u = u := by
  change WithLp.toLp 2 (bulkAction M hM 0 (WithLp.ofLp u).1, (WithLp.ofLp u).2) = u
  rw [bulkAction_zero] <;> rfl

/-- Geometry acts on the bulk; zero-weight labels have no native position
and the geometric multiplier is explicitly zero there. All those labels are
nevertheless retained, with identity action as proved above. -/
def modeMultiplier (M : ℝ) (hM : 0 < M) (a : FullTarget → ℂ) (ha : Measurable a)
    (C : ℝ) (hC : 0 ≤ C) (haC : ∀ x, ‖a x‖ ≤ C) : H M hM →L[ℂ] H M hM :=
  (C2NativeLocalizedQuantum.bulkEmbedding M hM).toContinuousLinearMap.comp
    ((bulkMultiplier M hM a ha C hC haC).comp (WithLp.fstL 2 ℂ _ _))

theorem mode_geometric_covariance (M : ℝ) (hM : 0 < M) (s : ℝ)
    (a : FullTarget → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0 ≤ C)
    (haC : ∀ x, ‖a x‖ ≤ C) (u : H M hM) :
    modeAction M hM s (modeMultiplier M hM a ha C hC haC u) =
      modeMultiplier M hM (a ∘ phi s) (ha.comp (phi_continuous s).measurable)
        C hC (fun x => haC (phi s x)) (modeAction M hM s u) := by
  change modeAction M hM s (C2NativeLocalizedQuantum.bulkEmbedding M hM
    (bulkMultiplier M hM a ha C hC haC (WithLp.ofLp u).1)) = _
  rw [modeAction_bulk, bulk_geometric_covariance]
  rfl

/-- The constructed bounded action is on the ENTIRE unchanged completed K_M.
Both original internal registers are fixed; all three old modes move. -/
def fieldAction (M : ℝ) (hM : 0 < M) (s : ℝ) : K M hM →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (modeAction M hM s) (modeAction M hM s) (modeAction M hM s)

theorem fieldAction_pure (M : ℝ) (hM : 0 < M) (s : ℝ)
    (v : InternalHilbert) (u₁ u₂ u₃ : H M hM) :
    fieldAction M hM s (C2CompletedHilbertTensor.pure v u₁ u₂ u₃) =
      C2CompletedHilbertTensor.pure v (modeAction M hM s u₁)
        (modeAction M hM s u₂) (modeAction M hM s u₃) :=
  C2CompletedHilbertTensor.completedMap_pure _ _ _ _ _ _ _ _

/-- Original finite source coefficients survive simultaneous actual geometric
state/basis transport, including off-diagonal phases and zero-weight labels. -/
theorem transformed_full_finite_coefficient (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (r : FiniteSource M hM n) :
    inner ℂ (fieldAction M hM s (commonCodeBasis M hM n r))
      (fieldAction M hM s (commonVector M hM z hz n)) = finiteAmplitude M hM z hz n r := by
  rw [(fieldAction M hM s).inner_map_map]
  exact commonVector_coefficient M hM z hz n r

theorem transformed_sourceDensityKernel_return (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) (r t : FiniteSource M hM n) :
    C2D3DistributedField.sourceDensityKernel
      (C2D3DistributedField.actualFieldState M hM z hz n hg).matrix r t =
      inner ℂ (fieldAction M hM s (commonCodeBasis M hM n r))
        (fieldAction M hM s (commonVector M hM z hz n)) *
      star (inner ℂ (fieldAction M hM s (commonCodeBasis M hM n t))
        (fieldAction M hM s (commonVector M hM z hz n))) := by
  simp (config := {congrConsts := false}) only [(fieldAction M hM s).inner_map_map]
  exact actual_sourceDensityKernel_coefficient_return M hM z hz n hg r t

/-- The SAME finite site ket returns from the transported coefficients. -/
theorem transformed_siteKet_return (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    siteKet M hM z hz n = C2D3DistributedField.siteEncoder *ᵥ (fun r =>
      inner ℂ (fieldAction M hM s (commonCodeBasis M hM n r))
        (fieldAction M hM s (commonVector M hM z hz n))) := by
  simp (config := {congrConsts := false}) only [(fieldAction M hM s).inner_map_map]
  exact siteKet_from_commonVector M hM z hz n

/-- Fixed-s strong return on the full original D3 completed field. -/
theorem transformed_field_strong_limit (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    Tendsto (fun n => fieldAction M hM s (commonVector M hM z hz n)) atTop
      (𝓝 (fieldAction M hM s (limitVector M hM z hz))) :=
  (fieldAction M hM s).continuous.tendsto _ |>.comp (commonVector_tendsto M hM z hz)

theorem transformed_field_bounded_readout_limit (M : ℝ) (hM : 0 < M) (s : ℝ)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (A : K M hM →L[ℂ] K M hM) :
    Tendsto (fun n => inner ℂ (fieldAction M hM s (commonVector M hM z hz n))
      (A (fieldAction M hM s (commonVector M hM z hz n)))) atTop
      (𝓝 (inner ℂ (fieldAction M hM s (limitVector M hM z hz))
        (A (fieldAction M hM s (limitVector M hM z hz))))) := by
  have h := transformed_field_strong_limit M hM s z hz
  exact h.inner (A.continuous.tendsto _ |>.comp h)

end SixBirdsQGGR.Continuum.C3NativeD3SpatialAction
end
