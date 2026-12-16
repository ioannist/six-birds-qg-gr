import SixBirdsQGGR.Continuum.NativeFiniteAffineLatitudeLimit
import SixBirdsQGGR.Continuum.NonrootNativeEndpoint
import SixBirdsQGGR.Continuum.NoncriticalHorizonEndpoint
import SixBirdsQGGR.Continuum.CriticalHorizonEndpoint
import SixBirdsQGGR.Continuum.NativeRingEquatorialCurvature
import SixBirdsQGGR.Continuum.KerrAmbientIsometryBridge
import SixBirdsQGGR.Continuum.NativeFiniteExitNoSourceLimit
import Mathlib.Topology.Order.OrderClosed

/-!
P5420, ORIGINAL V2.C2.FAMILY. SOURCE ASSEMBLY ONLY / UNCOMPILED / UNCOUNTED.
Two intended actual proof bodies: finite timelike endpoint alternative;
physical no-proper-connected-T2-analytic-extension of unchanged Attached P.
P5403/P5410/P5407 are frozen pending sources. P5411's final critical source
POSITION theorem is an explicit ACTIVE/PENDING forward reference, with the
public signature communicated by its owner. It is NOT yet an earned import.
No local declaration/axiom or supplied endpoint/classification/maximality
record stands in for that missing dependency. Root must qualify all parents
and adapt that one public call to the owner's eventual frozen declaration.
Root alone owns compiler/import/TYPE+VALUE axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2ActualKerrPhysicalMaximality
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2NativeNoetherConstants (massSquared energy axialMomentum)
open C2GlobalNativeRadialBounds (latitude)

variable (P : C2KerrCornerAttachment.Parameters)

/- A branch adapter, excluded from progress. The critical line is the ONLY
active forward reference; it names the actual owner's intended public
theorem, not an invented axiom or a target-bearing premise. -/
private theorem physical_horizon_endpoint
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau zStar : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hr : Tendsto (attachedRadius P ∘ δ) (𝓝[<] tau) (𝓝 (rootRadius P inner)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 zStar))
    (hμ : 0< massSquared P δ base) :
    ∃ z : Attached P,Tendsto δ (𝓝[<] tau) (𝓝 z) := by
  by_cases hcrit : energy P δ base-C2KerrAttachedTimeFlow.rootOmega P inner*axialMomentum P δ base=0
  · -- ACTIVE P5411 FORWARD REFERENCE: full POSITION body not yet frozen.
    exact C2CriticalHorizonEndpoint.actual_native_critical_horizon_endpoint
      P inner δ J hJ hδ haff base tau hbt hpre zStar hr hz hμ hcrit
  · have hOmega : C2KerrAttachedTimeFlow.rootOmega P inner=
        P.a/((rootRadius P inner)^2+P.a^2) := by cases inner <;> rfl
    rw [hOmega] at hcrit
    exact C2NoncriticalHorizonEndpoint.actual_native_noncritical_horizon_endpoint
      P inner δ J hJ hδ haff base tau zStar hbt hpre hr hz hcrit

/-- Public target 1. Every ordinary native C2/every-containing-allChart
affine TIMELIKE curve at finite affine time has either an ACTUAL source
POSITION limit in unchanged Attached P or ACTUAL global squared-curvature
scalar divergence to atTop on the SAME true strict-left time filter.
Scalar limits and all case applicability are earned; no endpoint/ring/tag/
retention/speed/classification or supplied scalar-equality certificate.
All real radius signs, regular zero radius, poles, both root families and
all integer labels remain. Dependencies include explicit pending sources. -/
theorem actual_finite_affine_timelike_endpoint_alternative
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hμ : 0< massSquared P δ base) :
    (∃ z : Attached P,Tendsto δ (𝓝[<] tau) (𝓝 z)) ∨
      Tendsto (fun t => C2KerrGlobalNativeScalar.globalScalar P (δ t)) (𝓝[<] tau) atTop := by
  obtain ⟨rStar,zStar,hr,hz,hjoint⟩ :=
    C2NativeFiniteAffineLatitudeLimit.actual_native_affine_joint_scalar_limits
      P δ J hJ hδ haff base tau hbt hpre
  by_cases hzero : rStar^2+P.a^2*zStar^2=0
  · have hr0sq : rStar^2=0 := by
      nlinarith [sq_nonneg rStar,mul_nonneg (sq_nonneg P.a) (sq_nonneg zStar)]
    have hr0 : rStar=0 := sq_eq_zero_iff.mp hr0sq
    have hzprod : P.a^2*zStar^2=0 := by nlinarith
    have hz0sq : zStar^2=0 :=
      (mul_eq_zero.mp hzprod).resolve_left (pow_ne_zero 2 P.ha)
    have hz0 : zStar=0 := sq_eq_zero_iff.mp hz0sq
    rw [hr0] at hr
    rw [hz0] at hz
    exact Or.inr (C2NativeRingEquatorialCurvature.actual_ring_global_curvature_atTop
      P δ J hJ hδ haff base tau hbt hpre hr hz hμ)
  · have hSigma : 0<rStar^2+P.a^2*zStar^2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    by_cases hp : rStar=rp P.M P.a
    · apply Or.inl
      apply physical_horizon_endpoint P false δ J hJ hδ haff base tau zStar hbt hpre
        (by change Tendsto (attachedRadius P ∘ δ) (𝓝[<] tau) (𝓝 (rp P.M P.a))
            rw [hp] at hr
            exact hr) hz hμ
    · by_cases hm : rStar=rm P.M P.a
      · apply Or.inl
        apply physical_horizon_endpoint P true δ J hJ hδ haff base tau zStar hbt hpre
          (by change Tendsto (attachedRadius P ∘ δ) (𝓝[<] tau) (𝓝 (rm P.M P.a))
              rw [hm] at hr
              exact hr) hz hμ
      · exact Or.inl (C2NonrootNativeEndpoint.actual_native_nonroot_nonring_endpoint
          P δ J hJ hδ haff base tau rStar zStar hbt hpre hr hz hSigma hp hm)

open C2AmbientLorentzChartConnection (E4)
open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric ambientScalar)
open C2NativeAmbientFiniteExit (nativeCurve)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

/-- Public target 2. Physical no-proper-CONNECTED-T2-real-analytic-Lorentz
isometric-open-extension: every ordinary analytic native metric-isometric
open embedding of unchanged physical Attached P into such an ambient real4
manifold is onto. The ambient negative-direction condition is the accepted
weaker structural hypothesis permitted by the finite timelike-exit theorem.
The SAME finite timelike pullback is constructed internally; all source
affinity/timelikeness/retention/no-source-limit and ambient scalar inputs
are earned. This is physical extension maximality, not maximalAtlas/C0 or
full geodesic completeness. Explicit pending endpoint parents remain. -/
theorem actual_kerr_physical_maximality [ConnectedSpace M] [T2Space M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w=G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,(∀ w : TangentSpace AmbientModel x,G x v w=0) → v=0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v<0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c)
      (chartAt E4 c).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P,∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X)
        (mfderiv ProductModel AmbientModel f z Y)=metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) : Set.range f=Set.univ := by
  by_contra hproper
  obtain ⟨F,hno⟩ := C2NativeFiniteExitNoSourceLimit.actual_finite_exit_without_source_limit
    P G hs hn hneg hA f hf hiso ho hproper
  let γ := nativeCurve G F.ambient.data.segment
  let δ := liftCurve P f ho γ
  let tau := F.ambient.data.exitTime
  let J := retainedTimeRegion P f γ F.ambient.data.segment.piece.timeDomain
  have htau : 0<tau := F.ambient.data.exitTime_pos
  have hpre : Ico 0 tau⊆J := fun t ht => F.before_exit_retained t ht
  have haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t := by
    intro a p t ht hc
    exact (F.lifted.source_affine a p t ⟨ht,hc⟩).2
  have hμ : 0< massSquared P δ 0 := by
    change 0< -metric P (δ 0) (mfderiv 𝓘(ℝ,ℝ) ProductModel δ 0 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel δ 0 1)
    exact neg_pos.mpr (F.lifted.native_timelike 0 (hpre ⟨le_rfl,htau⟩))
  rcases actual_finite_affine_timelike_endpoint_alternative P δ J F.lifted.time_open
      F.lifted.native_C2 haff 0 tau htau hpre hμ with hsource | hcurvature
  · obtain ⟨z,hz⟩ := hsource
    exact hno z hz
  · haveI : NeBot (𝓝[<] tau) := nhdsLT_neBot tau
    have hγAt : ContinuousAt γ tau := F.ambient.native_C2.continuousOn.continuousAt
      (F.ambient.data.segment.piece.time_open.mem_nhds F.ambient.data.exitTime_in_domain)
    have hγLimit : Tendsto γ (𝓝[<] tau) (𝓝 (γ tau)) :=
      hγAt.tendsto.mono_left nhdsWithin_le_nhds
    have hambLimit : Tendsto (fun t => ambientScalar G (γ t)) (𝓝[<] tau)
        (𝓝 (ambientScalar G (γ tau))) :=
      (C2AmbientLorentzScalarApplicability.ambientScalar_continuous G hs hn hA).continuousAt.tendsto.comp hγLimit
    have hsame : (fun t => C2KerrGlobalNativeScalar.globalScalar P (δ t))=ᶠ[𝓝[<] tau]
        (fun t => ambientScalar G (γ t)) := by
      filter_upwards [Ico_mem_nhdsLT htau] with t ht
      calc
        C2KerrGlobalNativeScalar.globalScalar P (δ t)=ambientScalar G (f (δ t)) :=
          C2KerrAmbientIsometryBridge.nativeScalar_transport P G hs hn hA f hf hiso (δ t)
        _ = ambientScalar G (γ t) :=
          congrArg (ambientScalar G) (F.lifted.point_return t (F.before_exit_retained t ht))
    have hfinite : Tendsto (fun t => C2KerrGlobalNativeScalar.globalScalar P (δ t)) (𝓝[<] tau)
        (𝓝 (ambientScalar G (γ tau))) := hambLimit.congr' hsame.symm
    exact not_tendsto_atTop_of_tendsto_nhds hfinite hcurvature

end SixBirdsQGGR.Continuum.C2ActualKerrPhysicalMaximality
end
