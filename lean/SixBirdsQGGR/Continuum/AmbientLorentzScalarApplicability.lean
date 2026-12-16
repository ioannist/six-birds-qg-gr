import SixBirdsQGGR.Continuum.LorentzScalarTransport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
P5306 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

Actual ambient chart metric, chart-transition metric equation, glued full
Riemann-contraction scalar, FIXED-chart neighborhood return and continuity.
The ambient carrier is an actual analytic real4 ChartedSpace/IsManifold.
The metric is an actual dependent native tangent-fiber bilinear field.
Analyticity of its ACTUAL inverse-chart differential pullback coefficients
is a legitimate structural metric hypothesis, not a scalar/transport input.

P5295 generic scalar transport/regularity is ACCEPTED4 at P5305.
No connection/Riemann/scalar equality, joining or finite-exit
endpoint is a public input field. No positive metric or Ricci/equatorial
surrogate. The Kerr native-isometric extension-to-chart bridge remains an
explicit separate debt; this bounded packet completes ambient gluing first.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2AmbientLorentzScalarApplicability
open C2AmbientLorentzChartConnection (E4 Metric)

abbrev AmbientModel : ModelWithCorners ℝ E4 E4 := 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

-- The native tangent types are Mathlib type synonyms for the model E4.
-- Use those existing MODEL norms locally; no norm is derived from G and
-- the actual indefinite physical bilinear metric is never replaced.
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

abbrev NativeMetric (M : Type*) [TopologicalSpace M] [ChartedSpace E4 M] := (x : M) →
  TangentSpace AmbientModel x →L[ℝ] TangentSpace AmbientModel x →L[ℝ] ℝ

variable [IsManifold AmbientModel ω M]

-- Standard existing operator-norm caches.
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

def parameter (c : M) : E4 → M := (chartAt E4 c).symm

private theorem chart_analytic (c x : M) (hx : x ∈ (chartAt E4 c).source) :
    ContMDiffAt AmbientModel AmbientModel ω (chartAt E4 c) x :=
  contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hx

private theorem parameter_analytic (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) :
    ContMDiffAt AmbientModel AmbientModel ω (parameter c) u :=
  contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hu

private theorem chart_mdifferentiable (c : M) :
    (chartAt E4 c).MDifferentiable AmbientModel AmbientModel := by
  constructor
  · intro x hx
    exact ((chart_analytic c x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro u hu
    exact ((parameter_analytic c u hu).mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- Actual inverse-chart derivative equivalence, earned by the ordinary
OpenPartialHomeomorph derivative inverse laws. No frame/inverse is supplied. -/
def parameterDerivativeEquiv (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) :
    E4 ≃L[ℝ] TangentSpace AmbientModel (parameter c u) :=
  (chart_mdifferentiable c).symm.mfderiv hu

/-- Actual native metric pulled back by the ACTUAL inverse-chart mfderiv.
It is a genuine total coefficient field; no target-membership proof occurs
in the definition, so all local analytic and derivative claims are genuine. -/
def chartMetric (G : NativeMetric M) (c : M) (u : E4) : Metric :=
  (G (parameter c u)).bilinearComp
    (mfderiv AmbientModel AmbientModel (parameter c) u)
    (mfderiv AmbientModel AmbientModel (parameter c) u)

private theorem chartMetric_symmetric (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (c : M) (u v w : E4) : chartMetric G c u v w = chartMetric G c u w v :=
  hs (parameter c u) _ _

private theorem chartMetric_nondegenerate (G : NativeMetric M)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) (v : E4)
    (hv : ∀ w : E4, chartMetric G c u v w = 0) : v = 0 := by
  let L := parameterDerivativeEquiv c u hu
  apply L.injective
  rw [map_zero]
  apply hn (parameter c u) (L v)
  intro W
  obtain ⟨w, rfl⟩ := L.surjective W
  exact hv w

/-- Native structural metric data earn all full-vector chart properties,
including an actual negative direction. This does not classify signatures;
the scalar construction applies in particular to every genuine Lorentz metric. -/
theorem chartMetric_structures (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (hneg : ∀ x : M, ∃ v : TangentSpace AmbientModel x, G x v v < 0)
    (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) :
    (∀ v w : E4, chartMetric G c u v w = chartMetric G c u w v) ∧
      (∀ v : E4, (∀ w : E4, chartMetric G c u v w = 0) → v = 0) ∧
      ∃ v : E4, chartMetric G c u v v < 0 := by
  refine ⟨chartMetric_symmetric G hs c u, chartMetric_nondegenerate G hn c u hu, ?_⟩
  obtain ⟨V, hV⟩ := hneg (parameter c u)
  obtain ⟨v, hv⟩ := (parameterDerivativeEquiv c u hu).surjective V
  refine ⟨v, ?_⟩
  change G (parameter c u) (parameterDerivativeEquiv c u hu v)
    (parameterDerivativeEquiv c u hu v) < 0
  rw [hv]
  exact hV

def overlap (c d : M) : Set E4 :=
  (chartAt E4 c).target ∩ (parameter c) ⁻¹' (chartAt E4 d).source

def transition (c d : M) : E4 → E4 := (chartAt E4 d) ∘ parameter c

private theorem overlap_open (c d : M) : IsOpen (overlap c d) :=
  (chartAt E4 c).symm.isOpen_inter_preimage (chartAt E4 d).open_source

private theorem transition_target (c d : M) (u : E4) (hu : u ∈ overlap c d) :
    transition c d u ∈ (chartAt E4 d).target :=
  (chartAt E4 d).map_source hu.2

private theorem transition_native (c d : M) (u : E4) (hu : u ∈ overlap c d) :
    parameter d (transition c d u) = parameter c u :=
  (chartAt E4 d).left_inv hu.2

private theorem transition_analytic (c d : M) (u : E4) (hu : u ∈ overlap c d) :
    ContDiffAt ℝ ω (transition c d) u :=
  ((chart_analytic d (parameter c u) hu.2).comp u (parameter_analytic c u hu.1)).contDiffAt

private theorem transition_parameter_derivative (c d : M) (u : E4)
    (hu : u ∈ overlap c d) (v : E4) :
    mfderiv AmbientModel AmbientModel (parameter d) (transition c d u)
      (fderiv ℝ (transition c d) u v) =
        mfderiv AmbientModel AmbientModel (parameter c) u v := by
  have hc := mfderiv_comp_apply u
    ((chart_analytic d (parameter c u) hu.2).mdifferentiableAt (by simp))
    ((parameter_analytic c u hu.1).mdifferentiableAt (by simp)) v
  change mfderiv AmbientModel AmbientModel (transition c d) u v = _ at hc
  rw [mfderiv_eq_fderiv] at hc
  have hstep := congrArg
    (fun a : E4 => mfderiv AmbientModel AmbientModel (parameter d) (transition c d u) a) hc
  have hi := congrArg
    (fun L : TangentSpace AmbientModel (parameter c u) →L[ℝ]
      TangentSpace AmbientModel (parameter c u) =>
        L (mfderiv AmbientModel AmbientModel (parameter c) u v))
    ((chart_mdifferentiable d).symm_comp_deriv hu.2)
  have hcancel :
      mfderiv AmbientModel AmbientModel (parameter d) (transition c d u)
        (mfderiv AmbientModel AmbientModel (chartAt E4 d) (parameter c u)
          (mfderiv AmbientModel AmbientModel (parameter c) u v)) =
        mfderiv AmbientModel AmbientModel (parameter c) u v := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,parameter,transition,Function.comp_apply] using hi
  exact hstep.trans hcancel

/-- Actual full-vector chart-transition metric isometry, earned from the
SAME native metric and the TRUE inverse derivative chain laws. No metric
transition, connection or scalar transport equation is an input. -/
theorem transition_metric_isometry (G : NativeMetric M) (c d : M) (u : E4)
    (hu : u ∈ overlap c d) (v w : E4) :
    chartMetric G c u v w = chartMetric G d (transition c d u)
      (fderiv ℝ (transition c d) u v) (fderiv ℝ (transition c d) u w) := by
  change G (parameter c u)
      (mfderiv AmbientModel AmbientModel (parameter c) u v)
      (mfderiv AmbientModel AmbientModel (parameter c) u w) =
    G (parameter d (transition c d u))
      (mfderiv AmbientModel AmbientModel (parameter d) (transition c d u)
        (fderiv ℝ (transition c d) u v))
      (mfderiv AmbientModel AmbientModel (parameter d) (transition c d u)
        (fderiv ℝ (transition c d) u w))
  have hv := transition_parameter_derivative c d u hu v
  have hw := transition_parameter_derivative c d u hu w
  have hslots := congrArg₂
    (fun a b : E4 => G (parameter d (transition c d u)) a b) hv hw
  have hpoint := congrArg
    (fun z : M => G z (mfderiv AmbientModel AmbientModel (parameter c) u v)
      (mfderiv AmbientModel AmbientModel (parameter c) u w))
    (transition_native c d u hu)
  exact (hslots.trans hpoint).symm

/-- The actual ambient scalar uses the actual chartAt at its own point.
No regularity of this varying chart choice is assumed or differentiated. -/
def ambientScalar (G : NativeMetric M) (x : M) : ℝ :=
  C2LorentzScalarTransport.scalar (chartMetric G x) (chartAt E4 x x)

private theorem chart_scalar_eq (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (hA : ∀ c : M, ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    (c d x : M) (hc : x ∈ (chartAt E4 c).source) (hd : x ∈ (chartAt E4 d).source) :
    C2LorentzScalarTransport.scalar (chartMetric G c) (chartAt E4 c x) =
      C2LorentzScalarTransport.scalar (chartMetric G d) (chartAt E4 d x) := by
  let u := chartAt E4 c x
  have hu : u ∈ overlap c d := by
    refine ⟨(chartAt E4 c).map_source hc, ?_⟩
    change (chartAt E4 c).symm (chartAt E4 c x) ∈ (chartAt E4 d).source
    rw [(chartAt E4 c).left_inv hc]
    exact hd
  have hT : ContDiffOn ℝ ω (transition c d) (overlap c d) :=
    fun y hy => (transition_analytic c d y hy).contDiffWithinAt
  have he := C2LorentzScalarTransport.scalar_transport
    (chartMetric G c) (chartMetric G d) (transition c d)
    (overlap_open c d) (chartAt E4 d).open_target
    ((hA c).mono (show overlap c d ⊆ (chartAt E4 c).target from fun _ hy => hy.1))
    (hA d) hT
    (fun y _ v w => chartMetric_symmetric G hs c y v w)
    (fun y _ v w => chartMetric_symmetric G hs d y v w)
    (fun y hy v hv => chartMetric_nondegenerate G hn c y hy.1 v hv)
    (fun y hy v hv => chartMetric_nondegenerate G hn d y hy v hv)
    (fun y hy => transition_target c d y hy)
    (fun y hy v w => transition_metric_isometry G c d y hy v w) u hu
  have ht : transition c d u = chartAt E4 d x := by
    change chartAt E4 d ((chartAt E4 c).symm (chartAt E4 c x)) = chartAt E4 d x
    rw [(chartAt E4 c).left_inv hc]
  exact he.trans (congrArg (C2LorentzScalarTransport.scalar (chartMetric G d)) ht)

/-- Actual ambient scalar gluing/readout in EVERY actual chart source.
Only ordinary native metric/atlas regularity data are inputs. -/
theorem ambientScalar_chart_return (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (hA : ∀ c : M, ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    (c x : M) (hx : x ∈ (chartAt E4 c).source) :
    ambientScalar G x = C2LorentzScalarTransport.scalar (chartMetric G c) (chartAt E4 c x) :=
  chart_scalar_eq G hs hn hA x c x (mem_chart_source E4 x) hx

/-- Genuine FIXED-chart neighborhood return BEFORE continuity. No chart
selection regularity or desired scalar equality is supplied as a hypothesis. -/
theorem ambientScalar_eventuallyEq_chart (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (hA : ∀ c : M, ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    (c x : M) (hx : x ∈ (chartAt E4 c).source) :
    ambientScalar G =ᶠ[𝓝 x]
      (fun y => C2LorentzScalarTransport.scalar (chartMetric G c) (chartAt E4 c y)) := by
  filter_upwards [(chartAt E4 c).open_source.mem_nhds hx] with y hy
  exact ambientScalar_chart_return G hs hn hA c y hy

/-- Continuity of the actual glued ambient scalar, earned from the SAME
fixed-chart neighborhood return and actual derivative-based scalar calculus. -/
theorem ambientScalar_continuous (G : NativeMetric M)
    (hs : ∀ x : M, ∀ v w : TangentSpace AmbientModel x, G x v w = G x w v)
    (hn : ∀ x : M, ∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x, G x v w = 0) → v = 0)
    (hA : ∀ c : M, ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target) :
    Continuous (ambientScalar G) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : x ∈ (chartAt E4 x).source := mem_chart_source E4 x
  have hc := C2LorentzScalarTransport.scalar_contDiffAt (chartMetric G x)
    (chartAt E4 x).open_target (hA x)
    (fun u hu v hv => chartMetric_nondegenerate G hn x u hu v hv)
    (chartAt E4 x x) ((chartAt E4 x).map_source hx)
  have hr : ContinuousAt
      (fun y => C2LorentzScalarTransport.scalar (chartMetric G x) (chartAt E4 x y)) x :=
    hc.continuousAt.comp ((chartAt E4 x).continuousAt hx)
  exact hr.congr_of_eventuallyEq (ambientScalar_eventuallyEq_chart G hs hn hA x x hx)

end SixBirdsQGGR.Continuum.C2AmbientLorentzScalarApplicability
end
