import SixBirdsQGGR.Continuum.KerrNativeSampleConeRecognition
import SixBirdsQGGR.Continuum.ConeVolumeMetricRigidity

/-! Original V2.C2.FAMILY/JOINT. The quadratic-cone comparison is constructed
from the ORIGINAL finite-data oriented secant-limit readout at v or -v.
It then pays the all-vector cone hypothesis of the accepted native metric
identification law. The pointwise actual density hypothesis remains explicit;
its original selected-mass construction and full joint return are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter
open scoped Classical Topology Manifold

namespace SixBirdsQGGR.Continuum.C2KerrNativeObservedMetricCone
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrAttachedMetric C2KerrNativeLocalOrders
open C2KerrNativeTimelikeSampling C2KerrNativeSampleConeRecognition

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- Both orientations of the ORIGINAL finite-data limiting direction readout.
No metric or quadratic-cone predicate is part of this definition. -/
def observedQuadraticCone (v : Coord) : Prop :=
  sampledSecantLimit P a p u0 v ∨ sampledSecantLimit P a p u0 (-v)

/-- Quadratic cone membership is recognized by the two original directed
sample readouts. Zero and both null boundaries are retained. -/
theorem observedQuadraticCone_iff
    (hu0 : u0 ∈ (allChart P a p).target) (v : Coord) :
    observedQuadraticCone P a p u0 v ↔ coordinateNorm P a p u0 v ≤ 0 := by
  have hn : coordinateNorm P a p u0 (-v) = coordinateNorm P a p u0 v := by
    simpa (config := {congrConsts := false}) using C2KerrNativeCausalSpeed.coordinateNorm_smul P a p u0 v (-1)
  have ho : coordinateOrientation P a p u0 (-v) = -coordinateOrientation P a p u0 v := by
    simpa (config := {congrConsts := false}) using C2KerrNativeCausalSpeed.coordinateOrientation_smul P a p u0 v (-1)
  constructor
  · intro h
    rcases h with h | h
    · exact ((sampledSecantLimit_iff_closed_cone P a p u0 hu0 v).mp h).1
    · have hneg := ((sampledSecantLimit_iff_closed_cone P a p u0 hu0 (-v)).mp h).1
      rwa [hn] at hneg
  · intro h
    rcases le_total (coordinateOrientation P a p u0 v) 0 with hfuture | hpast
    · exact Or.inl ((sampledSecantLimit_iff_closed_cone P a p u0 hu0 v).mpr ⟨h,hfuture⟩)
    · apply Or.inr
      apply (sampledSecantLimit_iff_closed_cone P a p u0 hu0 (-v)).mpr
      exact ⟨by rwa [hn],by rw [ho]; linarith⟩

/-- Literal actual native quadratic-cone return through the TRUE derivative. -/
theorem observedQuadraticCone_iff_native
    (hu0 : u0 ∈ (allChart P a p).target) (v : Coord) :
    observedQuadraticCone P a p u0 v ↔
      metric P (allParameter P a p u0) (allDerivativeEquiv P a p u0 hu0 v)
        (allDerivativeEquiv P a p u0 hu0 v) ≤ 0 := by
  rw [coordinateNorm_return P a p u0 v hu0]
  exact observedQuadraticCone_iff P a p u0 hu0 v

/-- A candidate whose cone matches the ORIGINAL sampled comparison and whose
TRUE-chart density matches the actual pointwise volume density is the FULL
native metric. The cone-to-target bridge is earned here, not assumed. -/
theorem original_sampled_cone_density_identifies_metric
    (hu0 : u0 ∈ (allChart P a p).target)
    (H : LinearMap.BilinForm ℝ (GlobalNative P (allParameter P a p u0)))
    (hsym : ∀ X Y, H X Y = H Y X)
    (hcone : ∀ X, H X X ≤ 0 ↔ observedQuadraticCone P a p u0
      ((allDerivativeEquiv P a p u0 hu0).symm X))
    (hvol : Real.sqrt |(C2ConeVolumeMetricRigidity.nativeCoefficientMatrix P a p u0 hu0 H).det| =
      C2KerrNativeDensityTransport.density P a p u0) :
    H = metricBilin P (allParameter P a p u0) := by
  apply C2ConeVolumeMetricRigidity.native_closed_cone_and_actual_density_identify
    P a p u0 hu0 H hsym _ hvol
  intro X
  apply (hcone X).trans
  rw [observedQuadraticCone_iff_native P a p u0 hu0]
  rw [(allDerivativeEquiv P a p u0 hu0).apply_symm_apply X]

end SixBirdsQGGR.Continuum.C2KerrNativeObservedMetricCone
end
