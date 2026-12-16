import SixBirdsQGGR.Continuum.KerrNativeLorentzScalarReturn
import SixBirdsQGGR.Continuum.AmbientLorentzScalarApplicability

/-!
P5311 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.
Actual Kerr native-metric isometry earns the actual ambient coordinate
metric equation and full scalar return. Every native tangent vector and
every actual allChart target, including corners and sphere poles, is retained.
The restriction, triple derivative and inverse-chart cancellation are earned.
No chart metric/scalar equality or inverse/transport endpoint is an input.
P5301 and P5306 are SOURCE-ONLY parents pending root qualification.
The accepted generic/physical parents are carried forward unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrAmbientIsometryBridge
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrAllChartLocalConnection
open C2AmbientLorentzScalarApplicability
  (AmbientModel NativeMetric parameterDerivativeEquiv ambientScalar)

variable (P : C2KerrCornerAttachment.Parameters)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

-- These are the existing model norms on the tangent type synonyms, used
-- only for Mathlib's calculus. They are independent of the physical metric.
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

/-- The actual open coordinate restriction required by the fixed ambient chart. -/
def coordinateDomain (f : Attached P → M) (a : Piece) (p : Sphere) (c : M) : Set E4 :=
  (allChart P a p).target ∩ (f ∘ allParameter P a p) ⁻¹' (chartAt E4 c).source

/-- The literal actual triple composite, defined independently of membership proofs. -/
def coordinateTransition (f : Attached P → M) (a : Piece) (p : Sphere) (c : M) : E4 → E4 :=
  (chartAt E4 c) ∘ f ∘ allParameter P a p

private theorem ambient_chart_analytic (c x : M) (hx : x ∈ (chartAt E4 c).source) :
    ContMDiffAt AmbientModel AmbientModel ω (chartAt E4 c) x :=
  contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hx

private theorem ambient_parameter_analytic (c : M) (u : E4)
    (hu : u ∈ (chartAt E4 c).target) :
    ContMDiffAt AmbientModel AmbientModel ω (chartAt E4 c).symm u :=
  contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hu

private theorem ambient_chart_mdifferentiable (c : M) :
    (chartAt E4 c).MDifferentiable AmbientModel AmbientModel := by
  constructor
  · intro x hx
    exact ((ambient_chart_analytic c x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro u hu
    exact ((ambient_parameter_analytic c u hu).mdifferentiableAt (by simp)).mdifferentiableWithinAt

private theorem coordinateDomain_open (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f) (a : Piece) (p : Sphere) (c : M) :
    IsOpen (coordinateDomain P f a p c) := by
  have ho := (allChart P a p).symm.isOpen_inter_preimage
    ((chartAt E4 c).open_source.preimage hf.continuous)
  simpa (config := {congrConsts := false}) only [coordinateDomain, allChart_inverse, Set.preimage_preimage] using ho

private theorem coordinateTransition_analytic (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f) (a : Piece) (p : Sphere) (c : M)
    (u : E4) (hu : u ∈ coordinateDomain P f a p c) :
    ContDiffAt ℝ ω (coordinateTransition P f a p c) u := by
  exact ((ambient_chart_analytic c (f (allParameter P a p u)) hu.2).comp u
    ((hf (allParameter P a p u)).comp u (allParameter_analyticAt P a p u hu.1))).contDiffAt

/-- Actual open restriction, target retention and analytic coefficient map. -/
theorem coordinateTransition_data (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f) (a : Piece) (p : Sphere) (c : M) :
    IsOpen (coordinateDomain P f a p c) ∧
      MapsTo (coordinateTransition P f a p c) (coordinateDomain P f a p c)
        (chartAt E4 c).target ∧
      ContDiffOn ℝ ω (coordinateTransition P f a p c) (coordinateDomain P f a p c) := by
  refine ⟨coordinateDomain_open P f hf a p c, ?_, ?_⟩
  · intro u hu
    exact (chartAt E4 c).map_source hu.2
  · intro u hu
    exact (coordinateTransition_analytic P f hf a p c u hu).contDiffWithinAt

/-- The actual ordinary derivative of the triple composite, on every vector. -/
theorem coordinateTransition_fderiv (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f) (a : Piece) (p : Sphere) (c : M)
    (u : E4) (hu : u ∈ coordinateDomain P f a p c) (v : E4) :
    fderiv ℝ (coordinateTransition P f a p c) u v =
      mfderiv AmbientModel AmbientModel (chartAt E4 c) (f (allParameter P a p u))
        (mfderiv ProductModel AmbientModel f (allParameter P a p u)
          (allDerivativeEquiv P a p u hu.1 v)) := by
  have hP := (allParameter_analyticAt P a p u hu.1).mdifferentiableAt (by simp)
  have hF := (hf (allParameter P a p u)).mdifferentiableAt (by simp)
  have hC := (ambient_chart_analytic c (f (allParameter P a p u)) hu.2).mdifferentiableAt
    (by simp)
  have ho := mfderiv_comp_apply u hC (hF.comp u hP) v
  change mfderiv CoordinateModel AmbientModel (coordinateTransition P f a p c) u v = _ at ho
  rw [mfderiv_eq_fderiv, mfderiv_comp_apply u hF hP v] at ho
  exact ho

private theorem ambient_inverse_derivative (c y : M)
    (hy : y ∈ (chartAt E4 c).source) (V : TangentSpace AmbientModel y) :
    mfderiv AmbientModel AmbientModel (chartAt E4 c).symm (chartAt E4 c y)
      (mfderiv AmbientModel AmbientModel (chartAt E4 c) y V) = V := by
  have hi := congrArg
    (fun L : TangentSpace AmbientModel y →L[ℝ] TangentSpace AmbientModel y => L V)
    ((ambient_chart_mdifferentiable c).symm_comp_deriv hy)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hi

private theorem coordinate_inverse_derivative (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f) (a : Piece) (p : Sphere) (c : M)
    (u : E4) (hu : u ∈ coordinateDomain P f a p c) (v : E4) :
    mfderiv AmbientModel AmbientModel (chartAt E4 c).symm (coordinateTransition P f a p c u)
      (fderiv ℝ (coordinateTransition P f a p c) u v) =
        mfderiv ProductModel AmbientModel f (allParameter P a p u)
          (allDerivativeEquiv P a p u hu.1 v) := by
  rw [coordinateTransition_fderiv P f hf a p c u hu v]
  exact ambient_inverse_derivative c (f (allParameter P a p u)) hu.2 _

/-- The full chart metric equation is EARNED from native metric isometry,
the actual triple chain rule and the actual inverse-chart derivative law. -/
theorem coordinateMetric_isometry (G : NativeMetric M) (f : Attached P → M)
    (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P, ∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X)
        (mfderiv ProductModel AmbientModel f z Y) = metric P z X Y)
    (a : Piece) (p : Sphere) (c : M) (u : E4)
    (hu : u ∈ coordinateDomain P f a p c) (v w : E4) :
    C2GeodesicMetricConservation.chartMetric P a p u v w =
      C2AmbientLorentzScalarApplicability.chartMetric G c (coordinateTransition P f a p c u)
        (fderiv ℝ (coordinateTransition P f a p c) u v)
        (fderiv ℝ (coordinateTransition P f a p c) u w) := by
  rw [C2GeodesicMetricConservation.chartMetric_native_return P a p u hu.1 v w]
  symm
  change G ((chartAt E4 c).symm (coordinateTransition P f a p c u))
      (mfderiv AmbientModel AmbientModel (chartAt E4 c).symm
        (coordinateTransition P f a p c u) (fderiv ℝ (coordinateTransition P f a p c) u v))
      (mfderiv AmbientModel AmbientModel (chartAt E4 c).symm
        (coordinateTransition P f a p c u) (fderiv ℝ (coordinateTransition P f a p c) u w)) = _
  have hpoint : (chartAt E4 c).symm (coordinateTransition P f a p c u) =
      f (allParameter P a p u) := (chartAt E4 c).left_inv hu.2
  have hv := coordinate_inverse_derivative P f hf a p c u hu v
  have hw := coordinate_inverse_derivative P f hf a p c u hu w
  have hslots := congrArg₂
    (fun X Y : E4 => G ((chartAt E4 c).symm (coordinateTransition P f a p c u)) X Y)
    hv hw
  have hmove := congrArg
    (fun y : M => G y
      (mfderiv ProductModel AmbientModel f (allParameter P a p u)
        (allDerivativeEquiv P a p u hu.1 v))
      (mfderiv ProductModel AmbientModel f (allParameter P a p u)
        (allDerivativeEquiv P a p u hu.1 w))) hpoint
  exact (hslots.trans hmove).trans (hiso (allParameter P a p u) _ _)

private theorem ambient_chart_nondegenerate (G : NativeMetric M)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) (v : E4)
    (hv : ∀ w : E4, C2AmbientLorentzScalarApplicability.chartMetric G c u v w = 0) :
    v = 0 := by
  let L := parameterDerivativeEquiv c u hu
  apply L.injective
  rw [map_zero]
  apply hn (C2AmbientLorentzScalarApplicability.parameter c u) (L v)
  intro W
  obtain ⟨w, rfl⟩ := L.surjective W
  exact hv w

section
variable (G : NativeMetric M)
  (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
  (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
    (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
  (hA : ∀ c : M, ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c)
    (chartAt E4 c).target)
  (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
  (hiso : ∀ z : Attached P, ∀ X Y : GlobalNative P z,
    G (f z) (mfderiv ProductModel AmbientModel f z X)
      (mfderiv ProductModel AmbientModel f z Y) = metric P z X Y)
include hs hn hA hf hiso

/-- The actual native global scalar returns through EVERY containing fixed
ambient chart on its genuine open restriction. All transport inputs are earned. -/
theorem nativeScalar_in_chart (a : Piece) (p : Sphere) (c : M) (u : E4)
    (hu : u ∈ coordinateDomain P f a p c) :
    C2KerrGlobalNativeScalar.globalScalar P (allParameter P a p u) =
      ambientScalar G (f (allParameter P a p u)) := by
  obtain ⟨hU, hmap, hT⟩ := coordinateTransition_data P f hf a p c
  have he := C2LorentzScalarTransport.scalar_transport
    (C2GeodesicMetricConservation.chartMetric P a p)
    (C2AmbientLorentzScalarApplicability.chartMetric G c) (coordinateTransition P f a p c)
    hU (chartAt E4 c).open_target
    ((C2KerrLorentzConnectionReturn.chartMetric_contDiffOn P a p).mono
      (show coordinateDomain P f a p c ⊆ (allChart P a p).target from fun _ hy => hy.1))
    (hA c) hT
    (fun y hy v w => C2KerrLorentzConnectionReturn.chartMetric_symmetric P a p y hy.1 v w)
    (fun y _ v w => hs (C2AmbientLorentzScalarApplicability.parameter c y) _ _)
    (fun y hy v hv => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p y hy.1 v hv)
    (fun y hy v hv => ambient_chart_nondegenerate G hn c y hy v hv)
    hmap (fun y hy v w => coordinateMetric_isometry P G f hf hiso a p c y hy v w) u hu
  exact (C2KerrNativeLorentzScalarReturn.globalScalar_lorentz_return P a p u hu.1).trans
    (he.trans (C2AmbientLorentzScalarApplicability.ambientScalar_chart_return
      G hs hn hA c (f (allParameter P a p u)) hu.2).symm)

/-- All-point native/ambient scalar transport. The actual Kerr chart cover
includes all pieces, corners and poles. No global embedding is required. -/
theorem nativeScalar_transport (z : Attached P) :
    C2KerrGlobalNativeScalar.globalScalar P z = ambientScalar G (f z) := by
  obtain ⟨a, p, u, hu, hz⟩ := all_point_parameter_cover P z
  have hc : f (allParameter P a p u) ∈ (chartAt E4 (f z)).source := by
    rw [hz]
    exact mem_chart_source E4 (f z)
  have he := nativeScalar_in_chart P G hs hn hA f hf hiso a p (f z) u ⟨hu, hc⟩
  simpa (config := {congrConsts := false}) only [hz] using he

/-- A genuine fixed-source AND fixed-ambient chart neighborhood return.
Neither varying chosen charts nor a center-only equality are differentiated. -/
theorem nativeScalar_eventuallyEq_fixed_charts (a : Piece) (p : Sphere) (c : M)
    (z : Attached P) (hz : z ∈ (allChart P a p).source)
    (hc : f z ∈ (chartAt E4 c).source) :
    C2KerrGlobalNativeScalar.globalScalar P =ᶠ[𝓝 z]
      (fun y => C2LorentzScalarTransport.scalar
        (C2AmbientLorentzScalarApplicability.chartMetric G c)
        (coordinateTransition P f a p c (allChart P a p y))) := by
  have hamb := C2AmbientLorentzScalarApplicability.ambientScalar_eventuallyEq_chart
    G hs hn hA c (f z) hc
  have hpull := (hf z).continuousAt.tendsto.eventually hamb
  filter_upwards [(allChart P a p).open_source.mem_nhds hz, hpull] with y hy hey
  have hparam : allParameter P a p (allChart P a p y) = y := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hy
  calc
    C2KerrGlobalNativeScalar.globalScalar P y = ambientScalar G (f y) :=
      nativeScalar_transport P G hs hn hA f hf hiso y
    _ = C2LorentzScalarTransport.scalar (C2AmbientLorentzScalarApplicability.chartMetric G c)
        (chartAt E4 c (f y)) := hey
    _ = _ := by simp (config := {congrConsts := false}) only [coordinateTransition, Function.comp_apply, hparam]

end
end SixBirdsQGGR.Continuum.C2KerrAmbientIsometryBridge
end
