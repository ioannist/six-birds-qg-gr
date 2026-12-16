import SixBirdsQGGR.Continuum.KerrAmbientIsometryBridge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
P5320 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Construct the ACTUAL inverse on OPEN range f from an ordinary IsOpenEmbedding.
Earn its analytic native regularity from actual metric isometry, source
nondegeneracy, equal coordinate ranks and actual analytic inverse calculus.
Return exact native derivative inverses and lift the SAME retained actual
ambient C2 curve, including actual velocity and native metric pairing.
No inverse, inverse regularity, differential/connection transport or exit
certificate is an input. Full native vectors and all Kerr points are retained.
P5311 is SOURCE-ONLY/pending. No affine-geodesic recognition is claimed here:
that remaining transport of the actual second-order chart equation is explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2NativeIsometryInverseLift
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrAllChartLocalConnection
open C2KerrAmbientIsometryBridge (coordinateDomain coordinateTransition)
open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)

variable (P : C2KerrCornerAttachment.Parameters)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

-- Existing model norms only. The actual physical bilinear metric is independent.
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

private def imageHomeomorph (f : Attached P → M) (ho : Topology.IsOpenEmbedding f) :
    OpenPartialHomeomorph (Attached P) M := ho.toOpenPartialHomeomorph f

/-- Actual inverse, canonical only on the genuine OPEN range f. Its values
outside that range have no geometric assertion attached to them. -/
def nativeInverse (f : Attached P → M) (ho : Topology.IsOpenEmbedding f) : M → Attached P :=
  (imageHomeomorph P f ho).symm

/-- The literal inverse applied to the SAME ambient curve, without reparameterization. -/
def liftCurve (f : Attached P → M) (ho : Topology.IsOpenEmbedding f) (γ : ℝ → M) :
    ℝ → Attached P := nativeInverse P f ho ∘ γ

/-- The actual time restriction on which the ambient curve remains in the image. -/
def retainedTimeRegion (f : Attached P → M) (γ : ℝ → M) (J : Set ℝ) : Set ℝ :=
  J ∩ γ ⁻¹' range f

/-- The topological inverse is constructed, with both literal inverse laws. -/
theorem nativeInverse_data (f : Attached P → M) (ho : Topology.IsOpenEmbedding f) :
    IsOpen (range f) ∧
      (∀ z : Attached P, nativeInverse P f ho (f z) = z) ∧
      (∀ y ∈ range f, f (nativeInverse P f ho y) = y) ∧
      ContinuousOn (nativeInverse P f ho) (range f) := by
  refine ⟨ho.isOpen_range, ?_, ?_, ?_⟩
  · intro z
    exact ho.toOpenPartialHomeomorph_left_inv f
  · intro y hy
    exact ho.toOpenPartialHomeomorph_right_inv f hy
  · simpa (config := {congrConsts := false}) only [nativeInverse, imageHomeomorph,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (imageHomeomorph P f ho).continuousOn_symm

private theorem inverse_continuousAt (f : Attached P → M) (ho : Topology.IsOpenEmbedding f)
    (y : M) (hy : y ∈ range f) : ContinuousAt (nativeInverse P f ho) y := by
  apply (imageHomeomorph P f ho).continuousAt_symm
  simpa (config := {congrConsts := false}) only [imageHomeomorph, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy

private def coordinateHomeomorph (f : Attached P → M) (ho : Topology.IsOpenEmbedding f)
    (a : Piece) (p : Sphere) (c : M) : OpenPartialHomeomorph E4 E4 :=
  ((allChart P a p).symm.trans (imageHomeomorph P f ho)).trans (chartAt E4 c)

private theorem coordinateHomeomorph_source (f : Attached P → M)
    (ho : Topology.IsOpenEmbedding f) (a : Piece) (p : Sphere) (c : M) :
    (coordinateHomeomorph P f ho a p c).source = coordinateDomain P f a p c := by
  ext u
  change ((u ∈ (allChart P a p).target ∧
    allParameter P a p u ∈ (univ : Set (Attached P))) ∧
      f (allParameter P a p u) ∈ (chartAt E4 c).source) ↔
        (u ∈ (allChart P a p).target ∧ f (allParameter P a p u) ∈ (chartAt E4 c).source)
  simp (config := {congrConsts := false}) only [mem_univ, and_true]

section
variable (G : NativeMetric M) (f : Attached P → M)
  (hf : ContMDiff ProductModel AmbientModel ω f)
  (hiso : ∀ z : Attached P, ∀ X Y : GlobalNative P z,
    G (f z) (mfderiv ProductModel AmbientModel f z X)
      (mfderiv ProductModel AmbientModel f z Y) = metric P z X Y)
  (ho : Topology.IsOpenEmbedding f)
include hf hiso

private theorem coordinate_inverse_analytic (a : Piece) (p : Sphere) (c : M) (u : E4)
    (hu : u ∈ coordinateDomain P f a p c) :
    ContDiffAt ℝ ω (coordinateHomeomorph P f ho a p c).symm
      (coordinateTransition P f a p c u) := by
  let C := coordinateHomeomorph P f ho a p c
  let T := coordinateTransition P f a p c
  have hsource : u ∈ C.source := by
    rw [coordinateHomeomorph_source]
    exact hu
  obtain ⟨hU, hmap, hT⟩ := C2KerrAmbientIsometryBridge.coordinateTransition_data P f hf a p c
  have hTa : ContDiffAt ℝ ω T u := (hT u hu).contDiffAt (hU.mem_nhds hu)
  obtain ⟨L, hL⟩ := C2LorentzIsometryConnection.isometry_derivative_isInvertible
    (C2GeodesicMetricConservation.chartMetric P a p)
    (C2AmbientLorentzScalarApplicability.chartMetric G c) T
    (U := coordinateDomain P f a p c)
    (fun y hy v hv => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p y hy.1 v hv)
    (fun y hy v w => C2KerrAmbientIsometryBridge.coordinateMetric_isometry
      P G f hf hiso a p c y hy v w) u hu
  have hD : HasFDerivAt C (L : E4 →L[ℝ] E4) u := by
    change HasFDerivAt T (L : E4 →L[ℝ] E4) u
    rw [hL]
    exact (hTa.differentiableAt (by simp)).hasFDerivAt
  change ContDiffAt ℝ ω C.symm (C u)
  apply C.contDiffAt_symm (C.map_source hsource)
  · rw [C.left_inv hsource]
    exact hD
  · rw [C.left_inv hsource]
    exact hTa

/-- Actual native analytic inverse at EVERY point of the OPEN image. Only
analytic f and its native metric-isometry equation supply differential data.
The analytic inverse theorem is applied to the actual chart-conjugated OPH. -/
theorem nativeInverse_analytic (y : M) (hy : y ∈ range f) :
    ContMDiffAt AmbientModel ProductModel ω (nativeInverse P f ho) y := by
  let z := nativeInverse P f ho y
  obtain ⟨a, p, u, hu, hq⟩ := all_point_parameter_cover P z
  let C := coordinateHomeomorph P f ho a p y
  have hfy : f z = y := (nativeInverse_data P f ho).2.2.1 y hy
  have hdomain : u ∈ coordinateDomain P f a p y := by
    refine ⟨hu, ?_⟩
    change f (allParameter P a p u) ∈ (chartAt E4 y).source
    rw [hq, hfy]
    exact mem_chart_source E4 y
  have hCu : C u = chartAt E4 y y := by
    change chartAt E4 y (f (allParameter P a p u)) = chartAt E4 y y
    rw [hq, hfy]
  have huC : u ∈ C.source := by
    rw [coordinateHomeomorph_source]
    exact hdomain
  have hInv : ContDiffAt ℝ ω C.symm (chartAt E4 y y) := by
    rw [←hCu]
    exact coordinate_inverse_analytic P G f hf hiso ho a p y u hdomain
  have hInvPoint : C.symm (chartAt E4 y y) = u := by
    rw [←hCu, C.left_inv huC]
  have hchart : ContMDiffAt AmbientModel AmbientModel ω (chartAt E4 y) y :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) (mem_chart_source E4 y)
  have hqA : ContMDiffAt CoordinateModel ProductModel ω (allParameter P a p)
      (C.symm (chartAt E4 y y)) := by
    rw [hInvPoint]
    exact allParameter_analyticAt P a p u hu
  have hlocal := hqA.comp y (hInv.contMDiffAt.comp y hchart)
  have hzs : z ∈ (allChart P a p).source := by
    rw [←hq]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hnear : ∀ᶠ b in 𝓝 y, nativeInverse P f ho b ∈ (allChart P a p).source :=
    (inverse_continuousAt P f ho y hy).tendsto.eventually
      ((allChart P a p).open_source.mem_nhds hzs)
  have he : nativeInverse P f ho =ᶠ[𝓝 y]
      (allParameter P a p ∘ C.symm ∘ (chartAt E4 y)) := by
    filter_upwards [(chartAt E4 y).open_source.mem_nhds (mem_chart_source E4 y), hnear]
      with b hb hs
    change nativeInverse P f ho b = allParameter P a p
      (allChart P a p (nativeInverse P f ho ((chartAt E4 y).symm (chartAt E4 y b))))
    rw [(chartAt E4 y).left_inv hb]
    symm
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hs
  exact hlocal.congr_of_eventuallyEq he

private theorem image_mdifferentiable :
    (imageHomeomorph P f ho).MDifferentiable ProductModel AmbientModel := by
  constructor
  · intro z hz
    exact ((hf z).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro y hy
    have hyr : y ∈ range f := by
      simpa (config := {congrConsts := false}) only [imageHomeomorph, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
    exact ((nativeInverse_analytic P G f hf hiso ho y hyr).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt

/-- Actual full-native derivative equivalence and literal inverse derivative.
Both derivative inverse laws follow from actual OPH inverse germs. -/
theorem nativeInverse_derivative_return (z : Attached P) :
    ∃ L : GlobalNative P z ≃L[ℝ] TangentSpace AmbientModel (f z),
      (L : GlobalNative P z →L[ℝ] TangentSpace AmbientModel (f z)) =
        mfderiv ProductModel AmbientModel f z ∧
      (∀ X : GlobalNative P z,
        mfderiv AmbientModel ProductModel (nativeInverse P f ho) (f z)
          (mfderiv ProductModel AmbientModel f z X) = X) ∧
      (∀ Y : TangentSpace AmbientModel (f z),
        mfderiv ProductModel AmbientModel f z
          (mfderiv AmbientModel ProductModel (nativeInverse P f ho) (f z) Y) = Y) := by
  have hz : z ∈ (imageHomeomorph P f ho).source := mem_univ z
  let L := (image_mdifferentiable P G f hf hiso ho).mfderiv hz
  refine ⟨L, rfl, ?_, ?_⟩
  · intro X
    have hi := congrArg (fun A => A X)
      ((image_mdifferentiable P G f hf hiso ho).symm_comp_deriv hz)
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hi
  · intro Y
    have hi := congrArg (fun A => A Y)
      ((image_mdifferentiable P G f hf hiso ho).comp_symm_deriv
        ((imageHomeomorph P f ho).map_source hz))
    have hi' : mfderiv ProductModel AmbientModel f (nativeInverse P f ho (f z))
        (mfderiv AmbientModel ProductModel (nativeInverse P f ho) (f z) Y) = Y := by
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hi
    rw [(nativeInverse_data P f ho).2.1 z] at hi'
    exact hi'

/-- Lift applicability on ANY genuine open retained time region. This returns
native C2, exact point/velocity lift and actual physical norm equality. Thus
the SAME ambient timelike curve lifts timelike. Affine-geodesic recognition
is the separate remaining second-order transport step, not an input. -/
theorem retained_curve_lift (γ : ℝ → M) {J : Set ℝ} (hJ : IsOpen J)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) AmbientModel 2 γ J) :
    IsOpen (retainedTimeRegion P f γ J) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 (liftCurve P f ho γ)
        (retainedTimeRegion P f γ J) ∧
      ∀ t ∈ retainedTimeRegion P f γ J, f (liftCurve P f ho γ t) = γ t ∧
        mfderiv ProductModel AmbientModel f (liftCurve P f ho γ t)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1) =
            mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1 ∧
        metric P (liftCurve P f ho γ t)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1) =
        G (γ t) (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1)
          (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1) := by
  have hret : MapsTo γ (retainedTimeRegion P f γ J) (range f) := fun _ ht => ht.2
  have hK : IsOpen (retainedTimeRegion P f γ J) :=
    hγ.continuousOn.isOpen_inter_preimage hJ ho.isOpen_range
  refine ⟨hK, ?_, ?_⟩
  · have hInv2 : ContMDiffOn AmbientModel ProductModel 2 (nativeInverse P f ho) (range f) :=
      fun y hy => ((nativeInverse_analytic P G f hf hiso ho y hy).of_le le_top).contMDiffWithinAt
    exact hInv2.comp (hγ.mono inter_subset_left) hret
  · intro t ht
    have hp : f (liftCurve P f ho γ t) = γ t :=
      (nativeInverse_data P f ho).2.2.1 (γ t) (hret ht)
    have hγD := (hγ t ht.1).contMDiffAt (hJ.mem_nhds ht.1)
    have hInvD := (nativeInverse_analytic P G f hf hiso ho (γ t) (hret ht)).mdifferentiableAt
      (by simp)
    have hchain := mfderiv_comp_apply t hInvD (hγD.mdifferentiableAt (by norm_num)) (1 : ℝ)
    have hvel : mfderiv ProductModel AmbientModel f (liftCurve P f ho γ t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1) =
          mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1 := by
      change mfderiv ProductModel AmbientModel f (nativeInverse P f ho (γ t))
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeInverse P f ho ∘ γ) t 1) = _
      rw [hchain]
      have htarget : γ t ∈ (imageHomeomorph P f ho).target := by
        simpa (config := {congrConsts := false}) only [imageHomeomorph, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          using hret ht
      have hi := congrArg (fun A => A (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1))
        ((image_mdifferentiable P G f hf hiso ho).comp_symm_deriv
          htarget)
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hi
    refine ⟨hp, hvel, ?_⟩
    have hm := hiso (liftCurve P f ho γ t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1)
    have hslots := congrArg₂
      (fun X Y : E4 => G (f (liftCurve P f ho γ t)) X Y) hvel hvel
    have hpoint := congrArg
      (fun y : M => G y (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1)
        (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1)) hp
    exact (hm.symm.trans hslots).trans hpoint

end
end SixBirdsQGGR.Continuum.C2NativeIsometryInverseLift
end
