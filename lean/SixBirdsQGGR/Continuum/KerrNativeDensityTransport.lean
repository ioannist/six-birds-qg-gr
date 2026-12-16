import SixBirdsQGGR.Continuum.KerrAllChartLocalConnection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Real.Sqrt

/-!
P5571, original V2.C2.FAMILY. ACTUAL PROOF SOURCE / UNCOMPILED.
Stable module: SixBirdsQGGR.Continuum.KerrNativeDensityTransport.
All charts are the accepted actual all-piece/sphere charts on Attached P.
The coordinate normalization is the accepted splitEquiv, with literal native
coefficient and coordinateVector basis returns. No geometric endpoint field.
Parent owns compiler/import/axiom qualification; zero checked credit here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeDensityTransport
open C2GlobalSphere C2GlobalSphereVolume C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrNativeEulerCoordinates (coordinateVector CoordinateModel)
open C2KerrAllChartLocalConnection

abbrev Coord := C2KerrNativeMusicalChristoffel.E4
variable (P : C2KerrCornerAttachment.Parameters)

/-- The EXISTING native metric matrix, in its genuine E4-normalized chart. -/
def coefficientMatrix (a : Piece) (p : Sphere) (u : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ := entry P a p u

theorem coefficientMatrix_nativeEntry (a : Piece) (p : Sphere) (u : Coord) :
    coefficientMatrix P a p u = nativeEntry P a p (splitEquiv u) := rfl

private theorem single_eq_coordinateVector (i : Fin 4) :
    Pi.single i (1 : ℝ) = coordinateVector i := by
  ext j
  simp (config := {congrConsts := false}) [coordinateVector, Pi.single_apply, eq_comm]

/-- The accepted metric lowering map has precisely this actual matrix. -/
theorem coefficientMatrix_lowering (a : Piece) (p : Sphere) (u : Coord) :
    coefficientMatrix P a p u =
      LinearMap.toMatrix' (lowering P a p u).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply, single_eq_coordinateVector]
  change entry P a p u i j = lowering P a p u (coordinateVector j) i
  rw [lowering_apply]
  simp (config := {congrConsts := false}) [coordinateVector, mul_ite]

/-- Invertibility here is earned by actual native derivative bijectivity and
global metric nondegeneracy in the accepted lowering_isInvertible proof. -/
theorem coefficientMatrix_det_ne_zero (a : Piece) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P a p).target) :
    (coefficientMatrix P a p u).det ≠ 0 := by
  rw [coefficientMatrix_lowering, LinearMap.det_toMatrix']
  obtain ⟨e, he⟩ := lowering_isInvertible P a p u hu
  rw [← he]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

def density (a : Piece) (p : Sphere) (u : Coord) : ℝ :=
  Real.sqrt |(coefficientMatrix P a p u).det|

theorem density_pos (a : Piece) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P a p).target) : 0 < density P a p u :=
  Real.sqrt_pos.mpr (abs_pos.mpr (coefficientMatrix_det_ne_zero P a p u hu))

theorem density_continuousAt (a : Piece) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P a p).target) : ContinuousAt (density P a p) u := by
  have hG : ContinuousAt (coefficientMatrix P a p) u := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (entry_analyticAt P a p u hu i j).continuousAt
  have hdet : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) :=
    continuous_id.matrix_det
  exact Real.continuous_sqrt.continuousAt.comp
    (continuous_abs.continuousAt.comp (hdet.continuousAt.comp hG))

/-- True coordinate transition, as an actual open partial homeomorphism. -/
def transition (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) :
    OpenPartialHomeomorph Coord Coord :=
  (allChart P a p).symm.trans (allChart P b q)

theorem transition_apply (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) (u : Coord) :
    transition P a p b q u = allChart P b q (allParameter P a p u) := rfl

theorem transition_source_data (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    u ∈ (allChart P a p).target ∧
      allParameter P a p u ∈ (allChart P b q).source := by
  change u ∈ (allChart P a p).target ∧
    (allChart P a p).symm u ∈ (allChart P b q).source at hu
  simpa (config := {congrConsts := false}) only [allChart_inverse] using hu

theorem transition_mem_right (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    transition P a p b q u ∈ (allChart P b q).target := by
  rw [transition_apply]
  exact (allChart P b q).map_source (transition_source_data P a p b q u hu).2

theorem transition_point (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    allParameter P b q (transition P a p b q u) = allParameter P a p u := by
  rw [← allChart_inverse P b q, transition_apply]
  exact (allChart P b q).left_inv (transition_source_data P a p b q u hu).2

theorem transition_analyticAt (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    ContDiffAt ℝ ω (transition P a p b q) u := by
  have hd := transition_source_data P a p b q u hu
  have h : ContMDiffAt CoordinateModel CoordinateModel ω
      ((allChart P b q) ∘ allParameter P a p) u :=
    (allChart_analyticAt P b q _ hd.2).comp u
      (allParameter_analyticAt P a p u hd.1)
  change ContDiffAt ℝ ω ((allChart P b q) ∘ allParameter P a p) u
  exact h.contDiffAt

theorem transition_hasFDerivAt (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    HasFDerivAt (transition P a p b q)
      (fderiv ℝ (transition P a p b q) u) u :=
  ((transition_analyticAt P a p b q u hu).differentiableAt (by simp)).hasFDerivAt

/-- Actual chain rule on the native tangent fiber, using the local inverse
identity on an open neighborhood, rather than a covariance hypothesis. -/
theorem parameter_chain (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) (v : Coord) :
    mfderiv CoordinateModel ProductModel (allParameter P b q)
      (transition P a p b q u) (fderiv ℝ (transition P a p b q) u v) =
    mfderiv CoordinateModel ProductModel (allParameter P a p) u v := by
  have hb := transition_mem_right P a p b q u hu
  have hB := (allParameter_analyticAt P b q _ hb).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt CoordinateModel CoordinateModel
      (transition P a p b q) u :=
    ((transition_analyticAt P a p b q u hu).differentiableAt (by simp)).mdifferentiableAt
  have he : allParameter P b q ∘ transition P a p b q =ᶠ[𝓝 u] allParameter P a p := by
    filter_upwards [(transition P a p b q).open_source.mem_nhds hu] with z hz
    exact transition_point P a p b q z hz
  have hc := mfderiv_comp_apply u hB hT v
  rw [he.mfderiv_eq (I := CoordinateModel) (I' := ProductModel), mfderiv_eq_fderiv] at hc
  exact hc.symm

/-- Matrix of the TRUE fderiv in the actual coordinateVector/Pi basis. -/
def jacobian (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) (u : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (transition P a p b q) u).toLinearMap

theorem jacobian_apply (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (i j : Fin 4) :
    jacobian P a p b q u i j =
      fderiv ℝ (transition P a p b q) u (coordinateVector j) i := by
  rw [jacobian, LinearMap.toMatrix'_apply, single_eq_coordinateVector]
  rfl

theorem jacobian_det (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) (u : Coord) :
    (jacobian P a p b q u).det =
      LinearMap.det (fderiv ℝ (transition P a p b q) u).toLinearMap :=
  LinearMap.det_toMatrix' _

/-- All sixteen actual entries transform under the actual chart Jacobian. -/
theorem coefficient_covariance (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    coefficientMatrix P a p u =
      (jacobian P a p b q u).transpose *
        coefficientMatrix P b q (transition P a p b q u) * jacobian P a p b q u := by
  have ha := (transition_source_data P a p b q u hu).1
  have hb := transition_mem_right P a p b q u hu
  ext i j
  have hc := actual_metric_return P b q _ hb
    (fderiv ℝ (transition P a p b q) u (coordinateVector i))
    (fderiv ℝ (transition P a p b q) u (coordinateVector j))
  rw [allDerivativeEquiv_apply, allDerivativeEquiv_apply,
    parameter_chain P a p b q u hu (coordinateVector i),
    parameter_chain P a p b q u hu (coordinateVector j),
    transition_point P a p b q u hu] at hc
  have hl := actual_entry_return P a p u ha i j
  rw [allDerivativeEquiv_apply, allDerivativeEquiv_apply] at hl
  rw [hl] at hc
  calc
    coefficientMatrix P a p u i j =
        ∑ r, ∑ s, entry P b q (transition P a p b q u) r s *
          (fderiv ℝ (transition P a p b q) u (coordinateVector i)) r *
          (fderiv ℝ (transition P a p b q) u (coordinateVector j)) s := hc
    _ = ((jacobian P a p b q u).transpose *
        coefficientMatrix P b q (transition P a p b q u) * jacobian P a p b q u) i j := by
      simp (config := {congrConsts := false}) only
        [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
         coefficientMatrix, jacobian_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      ring

theorem coefficient_det_covariance (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    (coefficientMatrix P a p u).det = (jacobian P a p b q u).det ^ 2 *
      (coefficientMatrix P b q (transition P a p b q u)).det := by
  rw [coefficient_covariance P a p b q u hu,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The true fderiv determinant supplies the density Jacobian factor. -/
theorem density_covariance (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    density P a p u =
      |LinearMap.det (fderiv ℝ (transition P a p b q) u).toLinearMap| *
        density P b q (transition P a p b q u) := by
  unfold density
  rw [coefficient_det_covariance P a p b q u hu, abs_mul, abs_sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, jacobian_det]

theorem transition_det_ne_zero (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (u : Coord) (hu : u ∈ (transition P a p b q).source) :
    LinearMap.det (fderiv ℝ (transition P a p b q) u).toLinearMap ≠ 0 := by
  intro hz
  have h := density_covariance P a p b q u hu
  rw [hz, abs_zero, zero_mul] at h
  exact (ne_of_gt (density_pos P a p u
    (transition_source_data P a p b q u hu).1)) h

/-- Borel image of an arbitrary Borel comparison set within the overlap.
Only locality on that set is used, never global measurability of a partial
map's arbitrary total extension. -/
theorem transition_image_measurable (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (S : Set Coord) (hS : MeasurableSet S)
    (hsub : S ⊆ (transition P a p b q).source) :
    MeasurableSet (transition P a p b q '' S) :=
  measurable_image_of_fderivWithin hS
    (fun u hu => (transition_hasFDerivAt P a p b q u (hsub hu)).hasFDerivWithinAt)
    ((transition P a p b q).injOn.mono hsub)

theorem transition_restrict_measurableEmbedding
    (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (S : Set Coord) (hS : MeasurableSet S)
    (hsub : S ⊆ (transition P a p b q).source) :
    MeasurableEmbedding (S.restrict (transition P a p b q)) :=
  measurableEmbedding_of_fderivWithin hS
    (fun u hu => (transition_hasFDerivAt P a p b q u (hsub hu)).hasFDerivWithinAt)
    ((transition P a p b q).injOn.mono hsub)

/-- Actual Jacobian transport for all Borel comparison sets on the overlap
and all nonnegative readouts. No finite-mass or integrability premise. -/
theorem lintegral_density_transport
    (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (S : Set Coord) (hS : MeasurableSet S)
    (hsub : S ⊆ (transition P a p b q).source) (g : Coord → ℝ≥0∞) :
    (∫⁻ v in transition P a p b q '' S,
      ENNReal.ofReal (density P b q v) * g v ∂volume) =
    ∫⁻ u in S, ENNReal.ofReal (density P a p u) *
      g (transition P a p b q u) ∂volume := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Coord) hS
    (fun u hu => (transition_hasFDerivAt P a p b q u (hsub hu)).hasFDerivWithinAt)
    ((transition P a p b q).injOn.mono hsub)
    (fun v => ENNReal.ofReal (density P b q v) * g v)]
  apply setLIntegral_congr_fun hS
  intro u hu
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← density_covariance P a p b q u (hsub hu)]

/-- A Borel zero extension of the actual chart density, explicitly defined. -/
def densityWeight (a : Piece) (p : Sphere) : Coord → ℝ≥0∞ :=
  (allChart P a p).target.piecewise (fun u => ENNReal.ofReal (density P a p u)) 0

theorem densityWeight_of_mem (a : Piece) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P a p).target) :
    densityWeight P a p u = ENNReal.ofReal (density P a p u) := by
  simp (config := {congrConsts := false}) [densityWeight, hu]

theorem densityWeight_measurable (a : Piece) (p : Sphere) :
    Measurable (densityWeight P a p) := by
  have hc : ContinuousOn (fun u => ENNReal.ofReal (density P a p u))
      (allChart P a p).target := by
    intro u hu
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (density_continuousAt P a p u hu)).continuousWithinAt
  exact hc.measurable_piecewise continuous_zero.continuousOn
    (allChart P a p).open_target.measurableSet

def coordinateMeasure (a : Piece) (p : Sphere) : Measure Coord :=
  volume.withDensity (densityWeight P a p)

/-- Pairwise compatibility of the ACTUAL weighted coordinate measures.
Together with actual chart pushforwards this supplies the local overlap
comparison needed by countable local-measure descent. -/
theorem coordinateMeasure_transition_image
    (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (S : Set Coord) (hS : MeasurableSet S)
    (hsub : S ⊆ (transition P a p b q).source) :
    coordinateMeasure P b q (transition P a p b q '' S) =
      coordinateMeasure P a p S := by
  have himage := transition_image_measurable P a p b q S hS hsub
  calc
    coordinateMeasure P b q (transition P a p b q '' S) =
        ∫⁻ v in transition P a p b q '' S, densityWeight P b q v ∂volume :=
      withDensity_apply _ himage
    _ = ∫⁻ v in transition P a p b q '' S,
        ENNReal.ofReal (density P b q v) ∂volume := by
      apply setLIntegral_congr_fun himage
      intro v hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact densityWeight_of_mem P b q _ (transition_mem_right P a p b q u (hsub hu))
    _ = ∫⁻ u in S, ENNReal.ofReal (density P a p u) ∂volume := by
      simpa (config := {congrConsts := false}) using
        lintegral_density_transport P a p b q S hS hsub (fun _ => 1)
    _ = ∫⁻ u in S, densityWeight P a p u ∂volume := by
      apply setLIntegral_congr_fun hS
      intro u hu
      exact (densityWeight_of_mem P a p u
        (transition_source_data P a p b q u (hsub hu)).1).symm
    _ = coordinateMeasure P a p S := (withDensity_apply _ hS).symm

end SixBirdsQGGR.Continuum.C2KerrNativeDensityTransport
end
