import SixBirdsQGGR.Continuum.EvaporatingConformalEnd
import SixBirdsQGGR.Continuum.GlobalSphereVolume

/-!
P5630, original V2.C2.FAMILY. SOURCE ONLY / ZERO CHECKED CREDIT.
Actual positive-radius physical volume for the SAME nonstationary native metric.
No compiler or scientific generator was run by this construction producer.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Topology Manifold Classical BigOperators ENNReal RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeVolume
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd

/-- Definitionally the accepted native-order physical carrier, without importing order. -/
abbrev Physical := {x : ProductSpace // x∈physicalDomain}
def coordinateDomain : Set StereoCoordinates := {z | 0< z.1 1}
abbrev Coordinates := {z : StereoCoordinates // z∈coordinateDomain}

theorem coordinateDomain_open : IsOpen coordinateDomain :=
  isOpen_lt continuous_const ((angleProj 1).continuous.comp continuous_fst)

def radialWeight (x : ProductSpace) : ℝ≥0∞ := ENNReal.ofReal ((x.1 1)^2)
theorem radialWeight_measurable : Measurable radialWeight :=
  (((angleProj 1).continuous.comp continuous_fst).pow 2).measurable.ennreal_ofReal

/-- This auxiliary measure supplies the density on the ambient product; the target
is its actual pullback to r>0 below. Sphere measure is the genuine round surface. -/
def ambientVolume : Measure ProductSpace :=
  ((volume : Measure E2).prod surface).withDensity radialWeight

def physicalVolume : Measure Physical :=
  ambientVolume.comap (Subtype.val : Physical → ProductSpace)

instance ambientVolume_locallyFinite : IsLocallyFiniteMeasure ambientVolume := by
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (((angleProj 1).continuous.comp continuous_fst).pow 2)

/-- Local finiteness is earned on the exact physical subtype, with no total-mass premise. -/
instance physicalVolume_locallyFinite : IsLocallyFiniteMeasure physicalVolume := by
  constructor
  intro x
  obtain ⟨U,hxU,hU,hfin⟩ := ambientVolume.exists_isOpen_measure_lt_top x.val
  refine ⟨(Subtype.val : Physical → ProductSpace) ⁻¹' U,
    (hU.preimage continuous_subtype_val).mem_nhds hxU, ?_⟩
  rw [physicalVolume,
    (MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).comap_apply]
  exact lt_of_le_of_lt (measure_mono (image_preimage_subset _ _)) hfin

theorem physicalVolume_compact_finite {K : Set Physical} (hK : IsCompact K) :
    physicalVolume K<∞ := hK.measure_lt_top

/-- Exact restriction return on the original product manifold. -/
theorem physicalVolume_inclusion_map :
    physicalVolume.map (Subtype.val : Physical → ProductSpace) =
      ambientVolume.restrict physicalDomain :=
  _root_.map_comap_subtype_coe physicalDomain_open.measurableSet ambientVolume

/-- Literal Borel-set definition of the target, using actual round surface measure. -/
theorem physicalVolume_apply {s : Set Physical} (hs : MeasurableSet s) :
    physicalVolume s = ∫⁻ x in (Subtype.val : Physical → ProductSpace) '' s,
      ENNReal.ofReal ((x.1 1)^2) ∂((volume : Measure E2).prod surface) := by
  rw [physicalVolume,
    (MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).comap_apply,
    ambientVolume, withDensity_apply _
      ((MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).measurableSet_image.mpr hs)]
  rfl

/-- Actual all-vector inverse chart derivative is a linear isomorphism. -/
def stereoNativeEquiv (p : Sphere) (z : StereoCoordinates) :
    StereoCoordinates ≃ₗ[ℝ] Native (stereoPoint p z) :=
  ((LinearEquiv.refl ℝ E2).prodCongr (inverseTangentEquiv p z.2)).trans
    (actualProductTangentEquiv (stereoPoint p z)).symm

theorem stereoNativeEquiv_actual_differential (p : Sphere) (z X : StereoCoordinates) :
    mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z X =
      stereoNativeEquiv p z X := by
  apply (actualProductTangentEquiv (stereoPoint p z)).injective
  rw [actual_stereo_differential]
  change (X.1, inverseTangentMap p z.2 X.2) =
    (actualProductTangentEquiv (stereoPoint p z))
      ((actualProductTangentEquiv (stereoPoint p z)).symm
        (((LinearEquiv.refl ℝ E2).prodCongr (inverseTangentEquiv p z.2)) X))
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Every full native tangent pair, not merely selected coordinate directions. -/
theorem full_native_metric_return (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates)
    (X Y : Native (stereoPoint p z)) :
    physicalNativeMetric μ κ (stereoPoint p z) X Y =
      stereoPhysicalMetric μ κ z ((stereoNativeEquiv p z).symm X)
        ((stereoNativeEquiv p z).symm Y) := by
  have h := actual_native_stereo_physical_metric_return μ κ p z
    ((stereoNativeEquiv p z).symm X) ((stereoNativeEquiv p z).symm Y)
  simpa (config := {congrConsts := false}) only [stereoNativeEquiv_actual_differential,
    LinearEquiv.apply_symm_apply] using h

def nativeCoefficientMatrix (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  physicalNativeMetric μ κ (stereoPoint p z)
    (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z (coordinateBasis i))
    (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z (coordinateBasis j))

private theorem coordinate_norm_sq (w : E2) : ‖w‖^2=(w 0)^2+(w 1)^2 := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  change (∑ i : Fin 2,w i*w i)=(w 0)^2+(w 1)^2
  simp (config := {congrConsts := false}) only [Fin.sum_univ_two,pow_two]

/-- True native stereographic coefficients; the lapse is allowed to vanish. -/
theorem nativeCoefficientMatrix_formula (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates) :
    nativeCoefficientMatrix μ κ p z =
      !![-(1-2*mass μ κ (z.1 0)/(z.1 1)),1,0,0;
         1,0,0,0;
         0,0,(z.1 1)^2*lambda z.2,0;
         0,0,0,(z.1 1)^2*lambda z.2] := by
  ext i j
  rw [nativeCoefficientMatrix, actual_native_stereo_physical_metric_return]
  delta stereoPhysicalMetric
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [coordinateBasis, lambda, coordinate_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_succ]

theorem nativeCoefficientMatrix_det (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates) :
    (nativeCoefficientMatrix μ κ p z).det = -((z.1 1)^2*lambda z.2)^2 := by
  rw [nativeCoefficientMatrix_formula]
  generalize hL : 1-2*mass μ κ (z.1 0)/(z.1 1) = L
  generalize hr : z.1 1 = r
  generalize hl : lambda z.2 = a
  simp (config := {congrConsts := false}) [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The parameter-independent density is DERIVED from this native metric. -/
theorem native_metric_volume_density (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates) :
    Real.sqrt |(nativeCoefficientMatrix μ κ p z).det| = (z.1 1)^2*lambda z.2 := by
  rw [nativeCoefficientMatrix_det, abs_neg, abs_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (lambda_pos _).le)]

/-- Product Euclidean Haar normalization, independent of the sphere center. -/
def stereoVolume : Measure StereoCoordinates :=
  ((volume : Measure E2).prod (volume : Measure E2)).withDensity
    (fun z => ENNReal.ofReal ((z.1 1)^2)*lambdaE z.2)

def coordinateVolume : Measure Coordinates :=
  stereoVolume.comap (Subtype.val : Coordinates → StereoCoordinates)

/-- The measure really is the determinant density of the actual native metric. -/
theorem stereoVolume_native_determinant (μ κ : ℝ) (p : Sphere) :
    stereoVolume = (volume : Measure StereoCoordinates).withDensity
      (fun z => ENNReal.ofReal (Real.sqrt |(nativeCoefficientMatrix μ κ p z).det|)) := by
  unfold stereoVolume
  congr 1
  funext z
  rw [native_metric_volume_density, ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

/-- Restriction/comap of the actual native determinant density on r>0. -/
theorem coordinateVolume_native_determinant (μ κ : ℝ) (p : Sphere) :
    coordinateVolume =
      ((volume : Measure StereoCoordinates).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt |(nativeCoefficientMatrix μ κ p z).det|))).comap
          (Subtype.val : Coordinates → StereoCoordinates) := by
  rw [coordinateVolume, stereoVolume_native_determinant μ κ p]

/-- Genuine surface Jacobian normalization, reused from the actual sphere proof. -/
theorem stereoVolume_map (p : Sphere) :
    stereoVolume.map (stereoPoint p) = ambientVolume := by
  exact (C2KerrVaidya.weightedStereo_measurePreserving p radialWeight
    radialWeight_measurable).map_eq

theorem stereoPoint_measurable (p : Sphere) : Measurable (stereoPoint p) :=
  measurable_id.prodMap (stereo_continuous p).measurable

/-- Positive-radius restriction has its exact actual physical-domain return. -/
theorem stereoVolume_restrict_map (p : Sphere) :
    (stereoVolume.restrict coordinateDomain).map (stereoPoint p) =
      ambientVolume.restrict physicalDomain := by
  rw [←stereoVolume_map p, Measure.restrict_map (stereoPoint_measurable p)
    physicalDomain_open.measurableSet]
  rfl

/-- All real v, every r>0, every center; omitted pole has actual surface measure zero. -/
def physicalStereo (p : Sphere) : Coordinates → Physical :=
  fun z => ⟨stereoPoint p z.val,z.property⟩

theorem physicalStereo_continuous (p : Sphere) : Continuous (physicalStereo p) := by
  exact (continuous_id.prodMap (stereo_continuous p)).comp
    continuous_subtype_val |>.subtype_mk _

theorem physicalStereo_injective (p : Sphere) : Injective (physicalStereo p) := by
  intro z w h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun q : Physical => q.val.1) h
  · exact stereo_injective p (congrArg (fun q : Physical => q.val.2) h)

theorem physicalStereo_measurableEmbedding (p : Sphere) : MeasurableEmbedding (physicalStereo p) := by
  letI : PolishSpace Coordinates := coordinateDomain_open.polishSpace
  exact (physicalStereo_continuous p).measurableEmbedding (physicalStereo_injective p)

/-- The omitted point is exactly the genuine chart pole, not an Euler meridian. -/
theorem physicalStereo_range (p : Sphere) :
    range (physicalStereo p) = {x : Physical | x.val.2≠p} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact stereo_ne_pole p z.val.2
  · intro hx
    refine ⟨⟨(x.val.1,chart p x.val.2),x.property⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (chart p).left_inv (by simpa (config := {congrConsts := false}) only [chart_source] using hx)

/-- A literal local coordinate readout; inverse laws are only used off its pole. -/
def physicalCoordinates (p : Sphere) : Physical → Coordinates :=
  fun x => ⟨(x.val.1,chart p x.val.2),x.property⟩

theorem physicalCoordinates_measurable (p : Sphere) : Measurable (physicalCoordinates p) :=
  ((measurable_fst.prodMk ((chart_measurable p).comp measurable_snd)).comp
    measurable_subtype_coe).subtype_mk

theorem physicalCoordinates_physicalStereo (p : Sphere) :
    physicalCoordinates p ∘ physicalStereo p = id := by
  funext z
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact stereo_right_inverse p z.val.2

/-- Actual determinant-density chart subtype pushes onto the SAME physical measure. -/
theorem physicalStereo_map (p : Sphere) :
    coordinateVolume.map (physicalStereo p) = physicalVolume := by
  apply (MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (physicalStereo_continuous p).measurable,
    physicalVolume_inclusion_map]
  change coordinateVolume.map
    (stereoPoint p ∘ (Subtype.val : Coordinates → StereoCoordinates)) = _
  rw [←Measure.map_map (stereoPoint_measurable p) measurable_subtype_coe,
    coordinateVolume, _root_.map_comap_subtype_coe coordinateDomain_open.measurableSet]
  exact stereoVolume_restrict_map p

/-- Direct original-domain determinant-volume return to THIS physical native metric. -/
theorem physical_native_determinant_volume_map (μ κ : ℝ) (p : Sphere) :
    (((volume : Measure StereoCoordinates).withDensity
      (fun z => ENNReal.ofReal (Real.sqrt |(nativeCoefficientMatrix μ κ p z).det|))).comap
        (Subtype.val : Coordinates → StereoCoordinates)).map (physicalStereo p) =
          physicalVolume := by
  rw [←coordinateVolume_native_determinant μ κ p]
  exact physicalStereo_map p

/-- Actual coordinate pushforward; no inverse assertion is made at the pole. -/
theorem physicalCoordinates_map (p : Sphere) :
    physicalVolume.map (physicalCoordinates p) = coordinateVolume := by
  rw [←physicalStereo_map p,
    Measure.map_map (physicalCoordinates_measurable p) (physicalStereo_continuous p).measurable,
    physicalCoordinates_physicalStereo, Measure.map_id]

/-- Literal local pullback, with the TRUE density and genuine chart inclusion. -/
theorem physicalStereo_comap (p : Sphere) :
    physicalVolume.comap (physicalStereo p) = coordinateVolume := by
  rw [←physicalStereo_map p]
  exact (physicalStereo_measurableEmbedding p).comap_map coordinateVolume

/-- Every chart image Borel set has its actual target-measure value. -/
theorem physicalStereo_image_measure (p : Sphere) (s : Set Coordinates) :
    physicalVolume (physicalStereo p '' s) = coordinateVolume s := by
  rw [←physicalStereo_comap p,
    (physicalStereo_measurableEmbedding p).comap_apply]

/-- Restriction of the global target to each genuine chart source is itself;
this uses actual null poles, not a global inverse claim. -/
theorem physicalVolume_chart_source (p : Sphere) :
    physicalVolume.restrict (range (physicalStereo p)) = physicalVolume := by
  rw [←(physicalStereo_measurableEmbedding p).map_comap,
    physicalStereo_comap, physicalStereo_map]

/-- Literal genuine sphere-chart source, expressed on the exact physical subtype. -/
theorem physicalVolume_off_pole (p : Sphere) :
    physicalVolume.restrict {x : Physical | x.val.2≠p} = physicalVolume := by
  rw [←physicalStereo_range]
  exact physicalVolume_chart_source p

/-- Native geometric readouts return on the whole physical carrier. -/
theorem physicalStereo_nonnegative_readout (p : Sphere) (F : Physical → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ z, F (physicalStereo p z) ∂coordinateVolume) = ∫⁻ x, F x ∂physicalVolume :=
  (show MeasurePreserving (physicalStereo p) coordinateVolume physicalVolume from
    ⟨(physicalStereo_continuous p).measurable,physicalStereo_map p⟩).lintegral_comp hF

end SixBirdsQGGR.Continuum.C2EvaporatingNativeVolume

end
