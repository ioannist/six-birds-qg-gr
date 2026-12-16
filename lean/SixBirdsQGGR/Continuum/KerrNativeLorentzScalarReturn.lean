import SixBirdsQGGR.Continuum.KerrLorentzConnectionReturn
import SixBirdsQGGR.Continuum.LorentzScalarTransport
import SixBirdsQGGR.Continuum.KerrGlobalNativeScalar

/-!
P5301 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

Literal physical return of the accepted actual global/native Kerr curvature
tensor and scalar to the SAME generic Lorentz construction, on EVERY actual
allChart target, including corners and poles. P5294 physical coefficient
return and P5295 generic scalar remain SOURCE-ONLY/pending qualification.
P5293 generic actual Riemann/formula and the physical native parents are
ACCEPTED; their evidence is carried forward unchanged.

Open-target Gamma equality earns a genuine neighborhood germ and actual
fderiv equality BEFORE any coordinate Riemann return. Actual native metric,
differential, sharp and finite-basis returns then earn full native/scalar
readout. No equatorial value or desired scalar-match field is an input.
Actual ambient isometry-to-chart hypotheses and full original C2 remain unpaid.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Module IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrNativeLorentzScalarReturn
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor C2KerrGlobalNativeScalar
open C2KerrNativeCurvatureTensoriality (curvatureValue)
open C2KerrNativeScalarInvariance (contractionInBasis)
open C2GeodesicMetricConservation
open C2LorentzScalarTransport (sharp loweredTensor scalar standardBasis fullContraction)

-- Reducible caches of the existing standard operator norms only.
private abbrev metricNormedGroup : NormedAddCommGroup C2AmbientLorentzChartConnection.Metric :=
  inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ C2AmbientLorentzChartConnection.Metric :=
  inferInstance
attribute [local instance] metricNormedSpace
private abbrev connectionNormedGroup : NormedAddCommGroup C2AmbientLorentzChartConnection.Connection :=
  inferInstance
attribute [local instance] connectionNormedGroup
private abbrev connectionNormedSpace : NormedSpace ℝ C2AmbientLorentzChartConnection.Connection :=
  inferInstance
attribute [local instance] connectionNormedSpace

variable (P : C2KerrCornerAttachment.Parameters)

private theorem Gamma_chartMetric_eventuallyEq (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    C2AmbientLorentzChartConnection.Gamma (chartMetric P a p) =ᶠ[𝓝 u] chartGamma P a p := by
  filter_upwards [(allChart P a p).open_target.mem_nhds hu] with v hv
  exact C2KerrLorentzConnectionReturn.Gamma_chartMetric_eq_chartGamma P a p v hv

private theorem Gamma_chartMetric_fderiv (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    fderiv ℝ (C2AmbientLorentzChartConnection.Gamma (chartMetric P a p)) u =
      fderiv ℝ (chartGamma P a p) u :=
  (Gamma_chartMetric_eventuallyEq P a p u hu).fderiv_eq

private theorem curvatureValue_chartMetric_eq (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v w z : E4) :
    curvatureValue (C2AmbientLorentzChartConnection.Gamma (chartMetric P a p)) u v w z =
      curvatureValue (chartGamma P a p) u v w z := by
  have hD := Gamma_chartMetric_fderiv P a p u hu
  have hG := (Gamma_chartMetric_eventuallyEq P a p u hu).self_of_nhds
  simp (config := {congrConsts := false}) only [curvatureValue, hD, hG]

private theorem riemann_chartMetric_eq (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v w z : E4) :
    C2LorentzRiemannTransport.riemann (chartMetric P a p) u v w z =
      curvatureValue (chartGamma P a p) u v w z := by
  calc
    _ = curvatureValue (C2AmbientLorentzChartConnection.Gamma (chartMetric P a p)) u v w z :=
      C2LorentzRiemannTransport.riemann_eq_coordinate (chartMetric P a p)
        (allChart P a p).open_target (C2KerrLorentzConnectionReturn.chartMetric_contDiffOn P a p)
        (fun x hx v hv => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p x hx v hv)
        u hu v w z
    _ = _ := curvatureValue_chartMetric_eq P a p u hu v w z

/-- Literal full-native-vector curvature return. Every arbitrary native
triple is retained; the actual parameter differential supplies the coordinates. -/
theorem globalTensor_lorentz_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target)
    (X Y Z : GlobalNative P (allParameter P a p u)) :
    globalTensor P (allParameter P a p u) ![X,Y,Z] =
      allDerivativeEquiv P a p u hu
        (C2LorentzRiemannTransport.riemann (chartMetric P a p) u
          ((allDerivativeEquiv P a p u hu).symm X)
          ((allDerivativeEquiv P a p u hu).symm Y)
          ((allDerivativeEquiv P a p u hu).symm Z)) := by
  rw [←chartTensor_eq_globalTensor P a p u hu, chartTensor_apply]
  change allDerivativeEquiv P a p u hu
      (curvatureValue (chartGamma P a p) u
        ((allDerivativeEquiv P a p u hu).symm X)
        ((allDerivativeEquiv P a p u hu).symm Y)
        ((allDerivativeEquiv P a p u hu).symm Z)) = _
  rw [riemann_chartMetric_eq P a p u hu]

/-- Actual complete lowered four-form return, with the SAME physical slot
convention and every independent full coordinate/native tangent direction. -/
theorem globalLoweredTensor_lorentz_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v : Fin 4 → E4) :
    globalLoweredTensor P (allParameter P a p u)
      (fun k => allDerivativeEquiv P a p u hu (v k)) = loweredTensor (chartMetric P a p) u v := by
  rw [globalLoweredTensor_chart_return P a p u hu v]
  change (∑ i, ∑ j, entry P a p u i j *
      curvatureValue (chartGamma P a p) u (v 2) (v 3) (v 1) i * v 0 j) =
    chartMetric P a p u
      (curvatureValue (C2AmbientLorentzChartConnection.Gamma (chartMetric P a p)) u
        (v 2) (v 3) (v 1)) (v 0)
  rw [←chartMetric_apply P a p u
    (curvatureValue (chartGamma P a p) u (v 2) (v 3) (v 1)) (v 0)]
  rw [curvatureValue_chartMetric_eq P a p u hu]

private theorem standardBasis_coord (i : Fin 4) (v : E4) : standardBasis.coord i v = v i := by
  change (Pi.basisFun ℝ (Fin 4)).repr v i = v i
  exact Pi.basisFun_repr (R := ℝ) (η := Fin 4) v i

private theorem standardBasis_eq_coordinateVector (i : Fin 4) : standardBasis i = coordinateVector i := by
  change Pi.basisFun ℝ (Fin 4) i = coordinateVector i
  rw [Pi.basisFun_apply]
  ext j
  by_cases hj : j = i <;>
    simp (config := {congrConsts := false}) [Pi.single_apply, coordinateVector, hj]

private theorem chartMetric_sharp_pairing (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (omega : Module.Dual ℝ E4) (v : E4) :
    chartMetric P a p u (sharp (chartMetric P a p) u omega) v = omega v := by
  have hi := C2AmbientLorentzChartConnection.lowering_isInvertible (chartMetric P a p)
    (fun x hx w hw => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p x hx w hw) u hu
  have h := hi.self_apply_inverse (LinearMap.toContinuousLinearMap omega)
  exact congrArg (fun c : C2AmbientLorentzChartConnection.Covector => c v) h

private theorem nativeSharp_lorentz_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (omega : Module.Dual ℝ E4) :
    nativeSharp P (allParameter P a p u)
      (omega.comp (allDerivativeEquiv P a p u hu).symm.toLinearEquiv.toLinearMap) =
      allDerivativeEquiv P a p u hu (sharp (chartMetric P a p) u omega) := by
  symm
  apply nativeSharp_unique P (allParameter P a p u)
  intro Y
  obtain ⟨v, rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Y
  rw [←chartMetric_native_return P a p u hu, chartMetric_sharp_pairing P a p u hu omega v]
  change omega v = omega ((allDerivativeEquiv P a p u hu).symm (allDerivativeEquiv P a p u hu v))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The ACTUAL accepted global native scalar is the SAME generic Lorentz
scalar on every actual chart target. Actual inverse and complete tensor
returns precede the finite-basis comparison; no scalar-match input occurs. -/
theorem globalScalar_lorentz_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    globalScalar P (allParameter P a p u) = scalar (chartMetric P a p) u := by
  rw [globalScalar_eq_contractionInBasis P (allParameter P a p u)
    (globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu))]
  unfold scalar contractionInBasis
  apply Finset.sum_congr rfl
  intro q hq
  have hc (i : Fin 4) :
      (globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu)).coord i =
        (standardBasis.coord i).comp (allDerivativeEquiv P a p u hu).symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro Y
    rw [globalFrameBasis_coord]
    change (allDerivativeEquiv P a p u hu).symm Y i =
      standardBasis.coord i ((allDerivativeEquiv P a p u hu).symm Y)
    exact (standardBasis_coord i _).symm
  have hleft :
      (fun k : Fin 4 => globalFrameBasis P (allParameter P a p u)
        (allDerivativeEquiv P a p u hu) (q k)) =
      (fun k => allDerivativeEquiv P a p u hu (standardBasis (q k))) := by
    funext k
    rw [globalFrameBasis_apply, standardBasis_eq_coordinateVector]
  have hright :
      (fun k : Fin 4 => (nativeSharp P (allParameter P a p u)).toLinearMap
        ((globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu)).coord (q k))) =
      (fun k => allDerivativeEquiv P a p u hu (sharp (chartMetric P a p) u (standardBasis.coord (q k)))) := by
    funext k
    change nativeSharp P (allParameter P a p u)
        ((globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu)).coord (q k)) = _
    rw [hc (q k), nativeSharp_lorentz_return P a p u hu]
  rw [hleft, hright,
    globalLoweredTensor_lorentz_return P a p u hu (fun k => standardBasis (q k)),
    globalLoweredTensor_lorentz_return P a p u hu
      (fun k => sharp (chartMetric P a p) u (standardBasis.coord (q k)))]

/-- Physical full eight-independent-index readout BEFORE any equatorial
numerical formula. This is the same accepted native scalar, not a surrogate. -/
theorem globalScalar_full_contraction_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    globalScalar P (allParameter P a p u) = fullContraction (chartMetric P a p) u :=
  (globalScalar_lorentz_return P a p u hu).trans
    (C2LorentzScalarTransport.scalar_eq_full_contraction (chartMetric P a p) u)

end SixBirdsQGGR.Continuum.C2KerrNativeLorentzScalarReturn
end
