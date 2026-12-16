import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import Mathlib.MeasureTheory.Function.Jacobian

/-!
P6525: actual whole-native chart lift and Jacobian applicability.
SOURCE CANDIDATE; ROOT alone owns compiler/axiom qualification.
The coordinate homeomorphism and its actual derivative are primitive inputs;
no native volume, RN, integral, or Jacobian law is a premise.
The selected pole is FIXED and remains in the carrier FullTarget.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal Classical

namespace SixBirdsQGGR.Continuum.NativeChartJacobianLift
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling

abbrev E := StereoCoordinates
abbrev CoordinateTarget := ↥coordinateDomain

/-- The actual chart map, with its actual UV-domain membership retained. -/
def nativeChart (p : Sphere) (x : FullTarget) : CoordinateTarget :=
  ⟨spacetimeChart p x.val, x.property⟩

/-- The actual inverse stereographic map, into the whole native carrier. -/
def nativeStereo (p : Sphere) (z : CoordinateTarget) : FullTarget :=
  ⟨spacetimeStereo p z.val, z.property⟩

theorem nativeChart_measurable (p : Sphere) : Measurable (nativeChart p) :=
  ((measurable_id.prodMap (chart_measurable p)).comp measurable_subtype_coe).subtype_mk

theorem nativeStereo_continuous (p : Sphere) : Continuous (nativeStereo p) :=
  ((continuous_fst.prodMk ((stereo_continuous p).comp continuous_snd)).comp
    continuous_subtype_val).subtype_mk _

@[simp] theorem nativeChart_nativeStereo (p : Sphere) (z : CoordinateTarget) :
    nativeChart p (nativeStereo p z) = z := by
  apply Subtype.ext
  exact congrFun (spacetimeChart_stereo p) z.val

theorem nativeStereo_ne_pole (p : Sphere) (z : CoordinateTarget) :
    (nativeStereo p z).val.2 ≠ p := stereo_ne_pole p z.val.2

theorem nativeStereo_nativeChart (p : Sphere) (x : FullTarget)
    (hx : x.val.2 ≠ p) : nativeStereo p (nativeChart p x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (chart p).left_inv (by simpa (config := {congrConsts := false}) only [chart_source, mem_compl_iff,
      mem_singleton_iff] using hx)

theorem nativePole_measurable (p : Sphere) : MeasurableSet {x : FullTarget | x.val.2 = p} :=
  (measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton p)

theorem nativeStereo_range (p : Sphere) :
    range (nativeStereo p) = {x : FullTarget | x.val.2 ≠ p} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact nativeStereo_ne_pole p z
  · intro hx
    exact ⟨nativeChart p x, nativeStereo_nativeChart p x hx⟩

theorem nativeStereo_measurableEmbedding (p : Sphere) :
    MeasurableEmbedding (nativeStereo p) := by
  apply MeasurableEmbedding.of_measurable_inverse
    (nativeStereo_continuous p).measurable
  · rw [nativeStereo_range]
    exact (nativePole_measurable p).compl
  · exact nativeChart_measurable p
  · exact nativeChart_nativeStereo p

/-- Domain preservation is an elementary coordinate hypothesis, not a native
    Jacobian field. It is earned independently for id+v in P6524. -/
def PreservesDomain (F : E ≃ₜ E) : Prop :=
  ∀ z, F z ∈ coordinateDomain ↔ z ∈ coordinateDomain

theorem preservesDomain_symm (F : E ≃ₜ E) (hF : PreservesDomain F) :
    PreservesDomain F.symm := by
  intro z
  simpa (config := {congrConsts := false}) only [F.apply_symm_apply] using (hF (F.symm z)).symm

def coordinateEquiv (F : E ≃ₜ E) (hF : PreservesDomain F) :
    CoordinateTarget ≃ᵐ CoordinateTarget where
  toFun z := ⟨F z.val, (hF z.val).mpr z.property⟩
  invFun z := ⟨F.symm z.val, (preservesDomain_symm F hF z.val).mpr z.property⟩
  left_inv z := Subtype.ext (F.symm_apply_apply z.val)
  right_inv z := Subtype.ext (F.apply_symm_apply z.val)
  measurable_toFun := (F.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (F.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

/-- Off the selected pole this is the actual conjugation stereo ∘ F ∘ chart;
    on the pole it is literally identity. No point is removed. -/
def lift (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F)
    (x : FullTarget) : FullTarget :=
  if x.val.2 = p then x else nativeStereo p (coordinateEquiv F hF (nativeChart p x))

theorem lift_measurable (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F) :
    Measurable (lift p F hF) :=
  Measurable.ite (nativePole_measurable p) measurable_id
    ((nativeStereo_continuous p).measurable.comp
      ((coordinateEquiv F hF).measurable.comp (nativeChart_measurable p)))

@[simp] theorem lift_nativeStereo (p : Sphere) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (z : CoordinateTarget) :
    lift p F hF (nativeStereo p z) = nativeStereo p (coordinateEquiv F hF z) := by
  simp (config := {congrConsts := false}) only [lift, if_neg (nativeStereo_ne_pole p z), nativeChart_nativeStereo]

@[simp] theorem lift_at_pole (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F)
    (x : FullTarget) (hx : x.val.2 = p) : lift p F hF x = x := by
  simp (config := {congrConsts := false}) only [lift, if_pos hx]

theorem lift_inverse (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F)
    (x : FullTarget) :
    lift p F.symm (preservesDomain_symm F hF) (lift p F hF x) = x := by
  by_cases hx : x.val.2 = p
  · simp (config := {congrConsts := false}) only [lift_at_pole p F hF x hx,
      lift_at_pole p F.symm (preservesDomain_symm F hF) x hx]
  · rw [show lift p F hF x = nativeStereo p (coordinateEquiv F hF (nativeChart p x)) from if_neg hx, lift_nativeStereo]
    have hc : coordinateEquiv F.symm (preservesDomain_symm F hF)
        (coordinateEquiv F hF (nativeChart p x)) = nativeChart p x := by
      apply Subtype.ext
      exact F.symm_apply_apply _
    rw [hc]
    exact nativeStereo_nativeChart p x hx

/-- An actual measurable equivalence of ENTIRE FullTarget. Its inverse is
    the stereographic lift of the actual coordinate inverse F.symm. -/
def nativeEquiv (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F) :
    FullTarget ≃ᵐ FullTarget where
  toFun := lift p F hF
  invFun := lift p F.symm (preservesDomain_symm F hF)
  left_inv := lift_inverse p F hF
  right_inv x := by
    simpa (config := {congrConsts := false}) only [Homeomorph.symm_symm] using
      lift_inverse p F.symm (preservesDomain_symm F hF) x
  measurable_toFun := lift_measurable p F hF
  measurable_invFun := lift_measurable p F.symm (preservesDomain_symm F hF)

/-- Compact coordinate support gives a compact subset of ENTIRE FullTarget. -/
def nativeSupport (p : Sphere) (K : Set E) : Set FullTarget :=
  nativeStereo p '' ((Subtype.val : CoordinateTarget → E) ⁻¹' K)

theorem nativeSupport_compact (p : Sphere) (K : Set E) (hK : IsCompact K)
    (hKD : K ⊆ coordinateDomain) : IsCompact (nativeSupport p K) := by
  have hi : IsCompact ((Subtype.val : CoordinateTarget → E) ⁻¹' K) := by
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa (config := {congrConsts := false}) only [Subtype.range_coe] using hKD)
  exact hi.image (nativeStereo_continuous p)

theorem lift_eq_self_outside_support (p : Sphere) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (K : Set E) (hFK : ∀ z ∉ K, F z = z)
    (x : FullTarget) (hx : x ∉ nativeSupport p K) : lift p F hF x = x := by
  by_cases hp : x.val.2 = p
  · exact lift_at_pole p F hF x hp
  · have hnot : (nativeChart p x).val ∉ K := by
      intro hk
      exact hx ⟨nativeChart p x, hk, nativeStereo_nativeChart p x hp⟩
    rw [lift, if_neg hp]
    have hc : coordinateEquiv F hF (nativeChart p x) = nativeChart p x :=
      Subtype.ext (hFK _ hnot)
    rw [hc]
    exact nativeStereo_nativeChart p x hp

/-- Literal old Kruskal/sphere density, not an arbitrary supplied measure. -/
def rho (M : ℝ) (hM : 0 < M) (z : E) : ℝ :=
  cUV M hM z.1 * (radiusUV M hM z.1)^2 * lambda z.2

def rhoE (M : ℝ) (hM : 0 < M) (z : E) : ℝ≥0∞ :=
  bulkWeight M hM z.1 * lambdaE z.2

theorem rho_positive (M : ℝ) (hM : 0 < M) {z : E} (hz : z ∈ coordinateDomain) :
    0 < rho M hM z :=
  mul_pos (mul_pos (coordinateC_positive M hM hz)
    (sq_pos_of_pos (coordinateRadius_positive M hM hz))) (lambda_pos _)

theorem rho_continuousOn (M : ℝ) (hM : 0 < M) :
    ContinuousOn (rho M hM) coordinateDomain := by
  change ContinuousOn (fun z : E => coordinateC M hM z *
    (coordinateRadius M hM z)^2 * lambda z.2) coordinateDomain
  exact (((coordinateC_smooth M hM).continuousOn).mul
    ((coordinateRadius_smooth M hM).continuousOn.pow 2)).mul
      (lambda_continuous.comp continuous_snd).continuousOn

theorem rhoE_measurable (M : ℝ) (hM : 0 < M) : Measurable (rhoE M hM) :=
  ((bulkWeight_measurable M hM).comp measurable_fst).mul
    (lambdaE_measurable.comp measurable_snd)

theorem rhoE_formula (M : ℝ) (hM : 0 < M) (z : E) :
    rhoE M hM z = if z ∈ coordinateDomain then ENNReal.ofReal (rho M hM z) else 0 := by
  by_cases hz : z ∈ coordinateDomain
  · have huv : z.1 ∈ uvDomain := hz
    simp (config := {congrConsts := false}) only [rhoE, bulkWeight, if_pos huv, if_pos hz, lambdaE, rho]
    exact (ENNReal.ofReal_mul (show 0 ≤ cUV M hM z.1 * (radiusUV M hM z.1)^2 from
      mul_nonneg (coordinateC_positive M hM hz).le (sq_nonneg _))).symm
  · have huv : z.1 ∉ uvDomain := hz
    simp (config := {congrConsts := false}) only [rhoE, bulkWeight, if_neg huv, if_neg hz, zero_mul]

theorem rhoE_lt_top (M : ℝ) (hM : 0 < M) (z : E) : rhoE M hM z < ∞ := by
  rw [rhoE_formula]
  split_ifs <;> simp (config := {congrConsts := false})

theorem coordinateMeasure_actual_density (M : ℝ) (hM : 0 < M) :
    stereoCoordinateMeasure M hM = (volume : Measure E).withDensity (rhoE M hM) := rfl

theorem coordinateMeasure_outside (M : ℝ) (hM : 0 < M) :
    stereoCoordinateMeasure M hM coordinateDomainᶜ = 0 := by
  rw [coordinateMeasure_actual_density, withDensity_apply _ coordinateDomain_open.measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem coordinateDomain_open.measurableSet.compl] with z hz
  rw [rhoE_formula, if_neg hz]
  rfl

theorem coordinateMeasure_restrict (M : ℝ) (hM : 0 < M) :
    (stereoCoordinateMeasure M hM).restrict coordinateDomain = stereoCoordinateMeasure M hM :=
  Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    exact coordinateMeasure_outside M hM)

def coordinateNativeMeasure (M : ℝ) (hM : 0 < M) : Measure CoordinateTarget :=
  (stereoCoordinateMeasure M hM).comap Subtype.val

/-- The actual chart measure pushes to the actual full native measure.
    The proof passes through the old ambient measure and its earned support. -/
theorem nativeStereo_measurePreserving (M : ℝ) (hM : 0 < M) (p : Sphere) :
    MeasurePreserving (nativeStereo p) (coordinateNativeMeasure M hM) (nativeMeasure M hM) := by
  refine ⟨(nativeStereo_continuous p).measurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet).map_injective
  have hmap := Measure.map_map (μ := coordinateNativeMeasure M hM)
    (g := (Subtype.val : FullTarget → ProductSpace)) (f := nativeStereo p)
    measurable_subtype_coe (nativeStereo_continuous p).measurable
  erw [hmap]
  change Measure.map (spacetimeStereo p ∘ (Subtype.val : CoordinateTarget → E))
    ((stereoCoordinateMeasure M hM).comap Subtype.val) =
    Measure.map Subtype.val (nativeMeasure M hM)
  erw [← Measure.map_map (measurable_id.prodMap (stereo_continuous p).measurable)
    measurable_subtype_coe, map_comap_subtype_coe coordinateDomain_open.measurableSet,
    coordinateMeasure_restrict, (spacetimeStereo_measurePreserving M hM p).map_eq,
    nativeMeasure_ambient_return]
  symm
  exact Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    exact spacetimeMeasure_outside M hM)

theorem native_pole_null (M : ℝ) (hM : 0 < M) (p : Sphere) :
    nativeMeasure M hM {x | x.val.2 = p} = 0 := by
  rw [← (nativeStereo_measurePreserving M hM p).map_eq,
    Measure.map_apply (nativeStereo_continuous p).measurable (nativePole_measurable p)]
  have he : nativeStereo p ⁻¹' {x : FullTarget | x.val.2 = p} = ∅ := by
    ext z
    simp (config := {congrConsts := false}) only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
    exact nativeStereo_ne_pole p z
  rw [he, measure_empty]

def coordinateSet (p : Sphere) (S : Set FullTarget) : Set E :=
  (Subtype.val : CoordinateTarget → E) '' (nativeStereo p ⁻¹' S)

theorem coordinateSet_subset (p : Sphere) (S : Set FullTarget) :
    coordinateSet p S ⊆ coordinateDomain := by
  rintro z ⟨w,hw,rfl⟩
  exact w.property

theorem coordinateSet_measurable (p : Sphere) {S : Set FullTarget}
    (hS : MeasurableSet S) : MeasurableSet (coordinateSet p S) :=
  (MeasurableEmbedding.subtype_coe coordinateDomain_open.measurableSet).measurableSet_image.mpr
    ((nativeStereo_continuous p).measurable hS)

def coordinateReadout (p : Sphere) (g : FullTarget → ℝ≥0∞) (z : E) : ℝ≥0∞ :=
  if hz : z ∈ coordinateDomain then g (nativeStereo p ⟨z,hz⟩) else 0

@[simp] theorem coordinateReadout_on (p : Sphere) (g : FullTarget → ℝ≥0∞)
    (z : CoordinateTarget) : coordinateReadout p g z.val = g (nativeStereo p z) := by
  simp (config := {congrConsts := false}) only [coordinateReadout, dif_pos z.property]

/-- ALL measurable native sets, arbitrary nonnegative readouts. No global
    finiteness or normalization and no deletion of pole-containing sets. -/
theorem native_set_lintegral_coordinates (M : ℝ) (hM : 0 < M) (p : Sphere)
    {S : Set FullTarget} (hS : MeasurableSet S) (g : FullTarget → ℝ≥0∞) :
    (∫⁻ x in S, g x ∂nativeMeasure M hM) =
      ∫⁻ z in coordinateSet p S, coordinateReadout p g z ∂stereoCoordinateMeasure M hM := by
  rw [← (nativeStereo_measurePreserving M hM p).map_eq,
    (nativeStereo_measurableEmbedding p).restrict_map,
    (nativeStereo_measurableEmbedding p).lintegral_map]
  have he : (fun z : CoordinateTarget => g (nativeStereo p z)) =
      fun z : CoordinateTarget => coordinateReadout p g z.val := by
    funext z
    exact (coordinateReadout_on p g z).symm
  rw [he]
  exact setLIntegral_subtype coordinateDomain_open.measurableSet _ _

def coordinateJacobian (M : ℝ) (hM : 0 < M) (F : E ≃ₜ E)
    (Fprime : E → E →L[ℝ] E) (z : E) : ℝ :=
  rho M hM (F z) * |(Fprime z).det| / rho M hM z

theorem coordinateJacobian_nonneg (M : ℝ) (hM : 0 < M) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    {z : E} (hz : z ∈ coordinateDomain) : 0 ≤ coordinateJacobian M hM F Fprime z :=
  div_nonneg (mul_nonneg (rho_positive M hM ((hF z).mpr hz)).le (abs_nonneg _))
    (rho_positive M hM hz).le

theorem coordinateJacobian_positive (M : ℝ) (hM : 0 < M) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    {z : E} (hz : z ∈ coordinateDomain) (hdet : (Fprime z).det ≠ 0) :
    0 < coordinateJacobian M hM F Fprime z :=
  div_pos (mul_pos (rho_positive M hM ((hF z).mpr hz)) (abs_pos.mpr hdet))
    (rho_positive M hM hz)

theorem density_jacobian_cancel (M : ℝ) (hM : 0 < M) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    {z : E} (hz : z ∈ coordinateDomain) :
    rhoE M hM z * ENNReal.ofReal (coordinateJacobian M hM F Fprime z) =
      ENNReal.ofReal |(Fprime z).det| * rhoE M hM (F z) := by
  rw [rhoE_formula, if_pos hz, rhoE_formula, if_pos ((hF z).mpr hz),
    ← ENNReal.ofReal_mul (rho_positive M hM hz).le,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  unfold coordinateJacobian
  field_simp [ne_of_gt (rho_positive M hM hz)] <;> ring

private theorem coordinate_set_lintegral_density (M : ℝ) (hM : 0 < M)
    {A : Set E} (hA : MeasurableSet A) (g : E → ℝ≥0∞) :
    (∫⁻ z in A, g z ∂stereoCoordinateMeasure M hM) =
      ∫⁻ z in A, rhoE M hM z * g z ∂volume := by
  rw [coordinateMeasure_actual_density]
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (rhoE_measurable M hM) g hA (ae_of_all _ (rhoE_lt_top M hM))

/-- The genuine finite-dimensional Jacobian theorem applied to the ACTUAL
    native density. The only derivative premise is HasFDerivAt of F itself. -/
theorem coordinate_weighted_jacobian (M : ℝ) (hM : 0 < M) (F : E ≃ₜ E)
    (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hderiv : ∀ z ∈ coordinateDomain, HasFDerivAt F (Fprime z) z)
    {A : Set E} (hA : MeasurableSet A) (hAD : A ⊆ coordinateDomain)
    (g : E → ℝ≥0∞) :
    (∫⁻ z in F '' A, g z ∂stereoCoordinateMeasure M hM) =
      ∫⁻ z in A, ENNReal.ofReal (coordinateJacobian M hM F Fprime z) * g (F z)
        ∂stereoCoordinateMeasure M hM := by
  have hFA : MeasurableSet (F '' A) := F.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hA
  rw [coordinate_set_lintegral_density M hM hFA g,
    coordinate_set_lintegral_density M hM hA]
  erw [lintegral_image_eq_lintegral_abs_det_fderiv_mul ((volume : Measure E2).prod (volume : Measure E2)) hA
      (fun z hz => (hderiv z (hAD hz)).hasFDerivWithinAt) F.injective.injOn]
  apply setLIntegral_congr_fun hA
  intro z hz
  change ENNReal.ofReal |(Fprime z).det| * (rhoE M hM (F z) * g (F z)) =
    rhoE M hM z * (ENNReal.ofReal (coordinateJacobian M hM F Fprime z) * g (F z))
  rw [← mul_assoc, ← mul_assoc, density_jacobian_cancel M hM F hF Fprime (hAD hz)]

theorem coordinateSet_lift_image (p : Sphere) (F : E ≃ₜ E) (hF : PreservesDomain F)
    (S : Set FullTarget) :
    coordinateSet p (nativeEquiv p F hF '' S) = F '' coordinateSet p S := by
  ext z
  constructor
  · rintro ⟨w,⟨x,hx,hxw⟩,rfl⟩
    let v : CoordinateTarget := (coordinateEquiv F hF).symm w
    have he : nativeEquiv p F hF (nativeStereo p v) = nativeStereo p w := by
      change lift p F hF (nativeStereo p v) = _
      rw [lift_nativeStereo]
      exact congrArg (nativeStereo p) ((coordinateEquiv F hF).apply_symm_apply w)
    have hvx : nativeStereo p v = x := (nativeEquiv p F hF).injective (he.trans hxw.symm)
    refine ⟨v.val, ⟨v, by simpa (config := {congrConsts := false}) only [mem_preimage, hvx] using hx, rfl⟩, ?_⟩
    exact F.apply_symm_apply w.val
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    refine ⟨coordinateEquiv F hF w, ?_, rfl⟩
    exact ⟨nativeStereo p w, hw, lift_nativeStereo p F hF w⟩

/-- Real forward IMAGE Jacobian: the literal density ratio off the pole and
    1 ON it. Thus μ(f '' S)=∫_S j dμ. Its RN orientation is map f.symm μ;
    it is not the density of map f μ. -/
def nativeJacobian (M : ℝ) (hM : 0 < M) (p : Sphere) (F : E ≃ₜ E)
    (Fprime : E → E →L[ℝ] E) (x : FullTarget) : ℝ :=
  if x.val.2 = p then 1 else coordinateJacobian M hM F Fprime (nativeChart p x).val

@[simp] theorem nativeJacobian_stereo (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (Fprime : E → E →L[ℝ] E) (z : CoordinateTarget) :
    nativeJacobian M hM p F Fprime (nativeStereo p z) = coordinateJacobian M hM F Fprime z.val := by
  simp (config := {congrConsts := false}) only [nativeJacobian, if_neg (nativeStereo_ne_pole p z), nativeChart_nativeStereo]

theorem nativeJacobian_nonneg (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (x : FullTarget) : 0 ≤ nativeJacobian M hM p F Fprime x := by
  unfold nativeJacobian
  split_ifs
  · exact zero_le_one
  · exact coordinateJacobian_nonneg M hM F hF Fprime (nativeChart p x).property

theorem nativeJacobian_positive (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hdet : ∀ z ∈ coordinateDomain, (Fprime z).det ≠ 0) (x : FullTarget) :
    0 < nativeJacobian M hM p F Fprime x := by
  unfold nativeJacobian
  split_ifs
  · exact zero_lt_one
  · exact coordinateJacobian_positive M hM F hF Fprime (nativeChart p x).property
      (hdet _ (nativeChart p x).property)

/-- C1 coordinate input earns measurability of the literal native ratio.
    Continuity of Fprime is independent of every native measure identity. -/
theorem nativeJacobian_measurable (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hFp : Continuous Fprime) : Measurable (nativeJacobian M hM p F Fprime) := by
  have hr : Measurable (fun z : CoordinateTarget => rho M hM z.val) :=
    (rho_continuousOn M hM).restrict.measurable
  have hd : Measurable (fun z : CoordinateTarget => |(Fprime z.val).det|) :=
    ((ContinuousLinearMap.continuous_det.comp hFp).abs.measurable).comp measurable_subtype_coe
  have hj : Measurable (fun z : CoordinateTarget => coordinateJacobian M hM F Fprime z.val) :=
    ((hr.comp (coordinateEquiv F hF).measurable).mul hd).div hr
  exact Measurable.ite (nativePole_measurable p) measurable_const
    (hj.comp (nativeChart_measurable p))

theorem derivative_eq_id_outside (F : E ≃ₜ E) (Fprime : E → E →L[ℝ] E)
    (hderiv : ∀ z ∈ coordinateDomain, HasFDerivAt F (Fprime z) z)
    (K : Set E) (hK : IsClosed K) (hFK : ∀ z ∉ K, F z = z)
    {z : E} (hz : z ∈ coordinateDomain) (hzK : z ∉ K) :
    Fprime z = ContinuousLinearMap.id ℝ E := by
  have he : (F : E → E) =ᶠ[𝓝 z] id := by
    filter_upwards [hK.isOpen_compl.mem_nhds hzK] with w hw
    exact hFK w hw
  exact (hderiv z hz).unique ((hasFDerivAt_id z).congr_of_eventuallyEq he)

/-- The real native density is exactly 1 outside the actual native compact
    support; this includes every selected-pole point. -/
theorem nativeJacobian_one_outside_support (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hderiv : ∀ z ∈ coordinateDomain, HasFDerivAt F (Fprime z) z)
    (K : Set E) (hK : IsClosed K) (hFK : ∀ z ∉ K, F z = z)
    (x : FullTarget) (hx : x ∉ nativeSupport p K) :
    nativeJacobian M hM p F Fprime x = 1 := by
  by_cases hp : x.val.2 = p
  · simp (config := {congrConsts := false}) only [nativeJacobian, if_pos hp]
  · have hnot : (nativeChart p x).val ∉ K := by
      intro hk
      exact hx ⟨nativeChart p x, hk, nativeStereo_nativeChart p x hp⟩
    rw [nativeJacobian, if_neg hp, coordinateJacobian, hFK _ hnot,
      derivative_eq_id_outside F Fprime hderiv K hK hFK (nativeChart p x).property hnot]
    change rho M hM (nativeChart p x).val * |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| / rho M hM (nativeChart p x).val = 1
    rw [LinearMap.det_id, abs_one, mul_one]
    exact div_self (ne_of_gt (rho_positive M hM (nativeChart p x).property))

/-- Actual native transported-set integral return for EVERY measurable S.
    Every actual old cell/union is included. Pole points are retained and fixed.
    This is DERIVED from chart transport and the genuine E2×E2 Jacobian law. -/
theorem native_image_lintegral (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hderiv : ∀ z ∈ coordinateDomain, HasFDerivAt F (Fprime z) z)
    {S : Set FullTarget} (hS : MeasurableSet S) (g : FullTarget → ℝ≥0∞) :
    (∫⁻ y in nativeEquiv p F hF '' S, g y ∂nativeMeasure M hM) =
      ∫⁻ x in S, ENNReal.ofReal (nativeJacobian M hM p F Fprime x) *
        g (nativeEquiv p F hF x) ∂nativeMeasure M hM := by
  rw [native_set_lintegral_coordinates M hM p
      ((nativeEquiv p F hF).measurableEmbedding.measurableSet_image.mpr hS),
    coordinateSet_lift_image,
    coordinate_weighted_jacobian M hM F hF Fprime hderiv
      (coordinateSet_measurable p hS) (coordinateSet_subset p S),
    native_set_lintegral_coordinates M hM p hS]
  apply setLIntegral_congr_fun (coordinateSet_measurable p hS)
  intro z hz
  have hzD := coordinateSet_subset p S hz
  let w : CoordinateTarget := ⟨z,hzD⟩
  have hFzD := (hF z).mpr hzD
  simp (config := {congrConsts := false}) only [coordinateReadout, dif_pos hzD, dif_pos hFzD, nativeJacobian_stereo]
  have he : nativeStereo p ⟨F z,hFzD⟩ =
      nativeEquiv p F hF (nativeStereo p ⟨z,hzD⟩) :=
    (lift_nativeStereo p F hF w).symm
  rw [he]

/-- Native set-volume law, with no finite-total-measure premise. -/
theorem native_image_volume (M : ℝ) (hM : 0 < M) (p : Sphere)
    (F : E ≃ₜ E) (hF : PreservesDomain F) (Fprime : E → E →L[ℝ] E)
    (hderiv : ∀ z ∈ coordinateDomain, HasFDerivAt F (Fprime z) z)
    {S : Set FullTarget} (hS : MeasurableSet S) :
    nativeMeasure M hM (nativeEquiv p F hF '' S) =
      ∫⁻ x in S, ENNReal.ofReal (nativeJacobian M hM p F Fprime x)
        ∂nativeMeasure M hM := by
  simpa (config := {congrConsts := false}) only [setLIntegral_one, mul_one] using
    native_image_lintegral M hM p F hF Fprime hderiv hS (fun _ => 1)

end SixBirdsQGGR.Continuum.NativeChartJacobianLift
end
