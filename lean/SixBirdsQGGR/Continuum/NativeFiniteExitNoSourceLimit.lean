import SixBirdsQGGR.Continuum.KerrAmbientGeodesicPullback
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
P5343 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
The SAME actual finite-exit source lift has NO source-point limit as real
time approaches the actual positive exit time from below. The exact filter
is nhdsWithin tau (Iio tau), with its actual real NeBot instance. Actual
forward point equality on the eventually-positive pre-exit times, actual
ambient endpoint continuity and T2 uniqueness give the contradiction.
The concrete theorem INTERNALLY constructs the actual finite pullback from
ordinary analytic native metric-isometry/open-embedding/properness data.
P5321 remains SOURCE/PENDING until root acceptance. Root owns all compilation
and axiom qualification. No Carter, velocity limit or maximality claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2NativeFiniteExitNoSourceLimit
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeAmbientFiniteExit (nativeCurve)
open C2NativeIsometryInverseLift (liftCurve)
open C2KerrAmbientGeodesicPullback (FiniteExitKerrPullback)

variable (P : C2KerrCornerAttachment.Parameters)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

-- Existing MODEL norms for the native tangent type synonym, independent of G.
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

/-- Topological endpoint exclusion for an explicitly constructed actual
finite pullback. Only ambient T2 is used for uniqueness; no source T2,
velocity endpoint, source-geodesic completeness or continuation premise.
Every actual source point z, including corners and poles, is quantified. -/
theorem finite_exit_no_source_limit [T2Space M] (G : NativeMetric M)
    (f : Attached P → M) (ho : Topology.IsOpenEmbedding f) (hf : Continuous f)
    (E : FiniteExitKerrPullback P G f ho) (z : Attached P) :
    ¬Tendsto (liftCurve P f ho (nativeCurve G E.ambient.data.segment))
      (𝓝[<] E.ambient.data.exitTime) (𝓝 z) := by
  let γ := nativeCurve G E.ambient.data.segment
  let δ := liftCurve P f ho γ
  let τ := E.ambient.data.exitTime
  -- This is the genuine nontrivial real strict-left neighborhood filter.
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  change ¬Tendsto δ (𝓝[<] τ) (𝓝 z)
  intro hδ
  have hforward : (f ∘ δ) =ᶠ[𝓝[<] τ] γ := by
    filter_upwards [Ioo_mem_nhdsLT E.ambient.data.exitTime_pos] with t ht
    exact E.lifted.point_return t (E.before_exit_retained t ⟨ht.1.le,ht.2⟩)
  have hγAt : ContinuousAt γ τ :=
    E.ambient.native_C2.continuousOn.continuousAt
      (E.ambient.data.segment.piece.time_open.mem_nhds E.ambient.data.exitTime_in_domain)
  have hγLimit : Tendsto γ (𝓝[<] τ) (𝓝 (γ τ)) :=
    hγAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfLimit : Tendsto (f ∘ δ) (𝓝[<] τ) (𝓝 (f z)) :=
    (hf.tendsto z).comp hδ
  have heq : f z = γ τ := tendsto_nhds_unique_of_eventuallyEq hfLimit hγLimit hforward
  have hmem : γ τ ∈ range f := ⟨z,heq⟩
  exact E.ambient.data.exit_outside hmem

/-- Concrete construction, with NO supplied curve/exit/nonlimit record.
The SAME actual finite-exit Kerr affine pullback is constructed internally
from ordinary native analytic Lorentz data, actual analytic metric isometry,
ordinary open embedding and genuine properness. Its actual source position
cannot converge to ANY source point along real time tau from below.
All inherited same-curve/timelike/affine/pre-exit properties are retained. -/
theorem actual_finite_exit_without_source_limit [ConnectedSpace M] [T2Space M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w = G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x,G x v w = 0) → v = 0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v < 0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c)
      (chartAt E4 c).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P,∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X)
        (mfderiv ProductModel AmbientModel f z Y) = metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) (hproper : range f ≠ univ) :
    ∃ E : FiniteExitKerrPullback P G f ho,
      ∀ z : Attached P,
        ¬Tendsto (liftCurve P f ho (nativeCurve G E.ambient.data.segment))
          (𝓝[<] E.ambient.data.exitTime) (𝓝 z) := by
  obtain ⟨E⟩ := C2KerrAmbientGeodesicPullback.actual_finite_exit_kerr_pullback
    P G hs hn hneg hA f hf hiso ho hproper
  exact ⟨E,fun z => finite_exit_no_source_limit P G f ho hf.continuous E z⟩

end SixBirdsQGGR.Continuum.C2NativeFiniteExitNoSourceLimit
end
