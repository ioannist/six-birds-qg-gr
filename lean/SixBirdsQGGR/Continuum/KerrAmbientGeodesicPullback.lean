import SixBirdsQGGR.Continuum.NativeIsometryInverseLift
import SixBirdsQGGR.Continuum.NativeAmbientFiniteExit
import SixBirdsQGGR.Continuum.LorentzIsometryConnection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
P5321 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Return the SAME actual ambient affine curve through the actual analytic
native metric-isometry inverse, on the EXACT open retained time region.
Actual first-derivative neighborhood germs precede second derivatives;
actual Hessian cancellation and earned DT injectivity return the literal
actual Kerr chartGamma equation, retaining all corners/poles/fullvectors.
Pending parents remain source-only until root qualification. No source
inverse/geodesic/transport certificate is a public input. No Carter,
continuation, maximality, source endpoint at exit or future-order claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrAmbientGeodesicPullback
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrAmbientIsometryBridge (coordinateDomain coordinateTransition)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)
open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeAmbientFiniteExit (chartReadout NativeFiniteBoundaryExit nativeCurve)
open C2AmbientLorentzChartConnection (Gamma)

variable (P : C2KerrCornerAttachment.Parameters)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

/-- Literal actual source coordinate curve of the SAME native inverse lift. -/
def sourceReadout (f : Attached P → M) (ho : Topology.IsOpenEmbedding f)
    (γ : ℝ → M) (a : Piece) (p : Sphere) : ℝ → E4 :=
  (allChart P a p) ∘ liftCurve P f ho γ

def sourceTimeRegion (f : Attached P → M) (ho : Topology.IsOpenEmbedding f)
    (γ : ℝ → M) (J : Set ℝ) (a : Piece) (p : Sphere) : Set ℝ :=
  retainedTimeRegion P f γ J ∩ (liftCurve P f ho γ) ⁻¹' (allChart P a p).source

def pairedTimeRegion (f : Attached P → M) (ho : Topology.IsOpenEmbedding f)
    (γ : ℝ → M) (J : Set ℝ) (a : Piece) (p : Sphere) (c : M) : Set ℝ :=
  sourceTimeRegion P f ho γ J a p ∩ γ ⁻¹' (chartAt E4 c).source

section
variable (G : NativeMetric M)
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
include hs hn hneg hA hf hiso

/-- The ACTUAL coordinate isometry earns BOTH DT injectivity and the full
literal chartGamma transport law. Actual native isometry is the only metric
comparison input; all chart hypotheses/whole-domain metric equality are earned. -/
theorem actual_connection_data (a : Piece) (p : Sphere) (c : M) (u : E4)
    (hu : u ∈ coordinateDomain P f a p c) :
    (fderiv ℝ (coordinateTransition P f a p c) u).IsInvertible ∧
      ∀ v w : E4,
        fderiv ℝ (coordinateTransition P f a p c) u (chartGamma P a p u v w) =
          fderiv ℝ (fderiv ℝ (coordinateTransition P f a p c)) u v w +
            Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c)
              (coordinateTransition P f a p c u)
              (fderiv ℝ (coordinateTransition P f a p c) u v)
              (fderiv ℝ (coordinateTransition P f a p c) u w) := by
  obtain ⟨hU,hmap,hT⟩ := C2KerrAmbientIsometryBridge.coordinateTransition_data P f hf a p c
  have hmetric := fun y hy v w =>
    C2KerrAmbientIsometryBridge.coordinateMetric_isometry P G f hf hiso a p c y hy v w
  have hnd : ∀ y ∈ coordinateDomain P f a p c,∀ v : E4,
      (∀ w : E4,C2GeodesicMetricConservation.chartMetric P a p y v w = 0) → v = 0 :=
    fun y hy v hv => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p y hy.1 v hv
  refine ⟨C2LorentzIsometryConnection.isometry_derivative_isInvertible
    (C2GeodesicMetricConservation.chartMetric P a p)
    (C2AmbientLorentzScalarApplicability.chartMetric G c)
    (coordinateTransition P f a p c) hnd hmetric u hu,?_⟩
  intro v w
  have hΓ := C2LorentzIsometryConnection.Gamma_transport
    (C2GeodesicMetricConservation.chartMetric P a p)
    (C2AmbientLorentzScalarApplicability.chartMetric G c)
    (coordinateTransition P f a p c) hU (chartAt E4 c).open_target
    ((C2KerrLorentzConnectionReturn.chartMetric_contDiffOn P a p).mono
      (show coordinateDomain P f a p c ⊆ (allChart P a p).target from fun _ hy => hy.1))
    (hA c) hT
    (fun y hy v w => C2KerrLorentzConnectionReturn.chartMetric_symmetric P a p y hy.1 v w)
    (fun y hy v w => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c y hy).1 v w) hnd
    (fun y hy v hv => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c y hy).2.1 v hv) hmap hmetric u hu v w
  rw [C2KerrLorentzConnectionReturn.Gamma_chartMetric_eq_chartGamma P a p u hu.1] at hΓ
  exact hΓ

/-- Actual second-order pullback on an EARNED genuine open time region.
This private calculus helper receives actual curves/equalities already
derived below; it assumes no desired source affine equation or inverse. -/
private theorem coordinate_pullback_affine_at (a : Piece) (p : Sphere) (c : M)
    (r b : ℝ → E4) (W : Set ℝ) (hW : IsOpen W) (hr : ContDiffOn ℝ 2 r W)
    (hdom : ∀ s ∈ W,r s ∈ coordinateDomain P f a p c)
    (heq : ∀ s ∈ W,coordinateTransition P f a p c (r s) = b s)
    (t : ℝ) (ht : t ∈ W)
    (hb : HasDerivAt (deriv b)
      (-Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c) (b t)
        (deriv b t) (deriv b t)) t) :
    HasDerivAt (deriv r) (-chartGamma P a p (r t) (deriv r t) (deriv r t)) t := by
  let T := coordinateTransition P f a p c
  let V : ℝ → E4 := fun s => fderiv ℝ T (r s) (deriv r s)
  obtain ⟨hU,hmap,hT⟩ := C2KerrAmbientIsometryBridge.coordinateTransition_data P f hf a p c
  have hrAt := hr.contDiffAt (hW.mem_nhds ht)
  have hr1 : HasDerivAt r (deriv r t) t :=
    (hrAt.differentiableAt (by norm_num)).hasDerivAt
  have hrd : ContDiffOn ℝ 1 (deriv r) W := hr.deriv_of_isOpen hW (by norm_num)
  have hr2 : HasDerivAt (deriv r) (deriv (deriv r) t) t :=
    ((hrd.contDiffAt (hW.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have he0 : (T ∘ r) =ᶠ[𝓝 t] b := by
    filter_upwards [hW.mem_nhds ht] with s hsW
    exact heq s hsW
  have heChain : deriv (T ∘ r) =ᶠ[𝓝 t] V := by
    filter_upwards [hW.mem_nhds ht] with s hsW
    have hTa := hT.contDiffAt (hU.mem_nhds (hdom s hsW))
    have hTs := (hTa.differentiableAt (by simp)).hasFDerivAt
    have hrs : HasDerivAt r (deriv r s) s :=
      ((hr.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by norm_num)).hasDerivAt
    exact (hTs.comp_hasDerivAt s hrs).deriv
  -- Earn the ACTUAL first-derivative neighborhood identity BEFORE second derivatives.
  have he1 : deriv b =ᶠ[𝓝 t] V := he0.deriv.symm.trans heChain
  have hTa : ContDiffAt ℝ ω T (r t) := hT.contDiffAt (hU.mem_nhds (hdom t ht))
  have hDT : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) (r t)) (r t) :=
    ((hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hV := (hDT.comp_hasDerivAt t hr1).clm_apply hr2
  have hbV : HasDerivAt V
      (-Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c) (T (r t)) (V t) (V t)) t := by
    have hh := hb.congr_of_eventuallyEq he1.symm
    have hp : b t = T (r t) := he0.eq_of_nhds.symm
    have hv : deriv b t = V t := he1.eq_of_nhds
    rw [hp,hv] at hh
    exact hh
  have hSecond := hV.unique hbV
  dsimp only [Function.comp_apply] at hSecond
  obtain ⟨hInv,hΓ⟩ := actual_connection_data P G hs hn hneg hA f hf hiso a p c (r t) (hdom t ht)
  have hsum : fderiv ℝ T (r t)
      (deriv (deriv r) t + chartGamma P a p (r t) (deriv r t) (deriv r t)) = 0 := by
    rw [map_add,hΓ (deriv r t) (deriv r t)]
    calc
      _ = (fderiv ℝ (fderiv ℝ T) (r t) (deriv r t) (deriv r t) +
          fderiv ℝ T (r t) (deriv (deriv r) t)) +
          Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c) (T (r t)) (V t) (V t) := by
        dsimp only [V]
        abel
      _ = -Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c)
          (T (r t)) (V t) (V t) +
          Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c)
            (T (r t)) (V t) (V t) := by rw [hSecond]
      _ = 0 := neg_add_cancel _
  have hz : deriv (deriv r) t + chartGamma P a p (r t) (deriv r t) (deriv r t) = 0 :=
    hInv.injective (hsum.trans (map_zero (fderiv ℝ T (r t))).symm)
  have hvalue : deriv (deriv r) t = -chartGamma P a p (r t) (deriv r t) (deriv r t) := by
    have hh := congrArg
      (fun z : E4 => z - chartGamma P a p (r t) (deriv r t) (deriv r t)) hz
    simpa (config := {congrConsts := false}) only [add_sub_cancel_right,zero_sub] using hh
  exact hr2.congr_deriv hvalue
end

/-- Constructed OUTPUT for the SAME total inverse lift, with all assertions
restricted to EXACT K=J∩γ⁻¹(range f). No source endpoint at ∂range f is asserted. -/
structure KerrAffineGeodesicLift (G : NativeMetric M) (f : Attached P → M)
    (ho : Topology.IsOpenEmbedding f) (γ : ℝ → M) (J : Set ℝ) where
  time_open : IsOpen (retainedTimeRegion P f γ J)
  native_C2 : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 (liftCurve P f ho γ)
    (retainedTimeRegion P f γ J)
  point_return : ∀ t ∈ retainedTimeRegion P f γ J,f (liftCurve P f ho γ t) = γ t
  velocity_return : ∀ t ∈ retainedTimeRegion P f γ J,
    mfderiv ProductModel AmbientModel f (liftCurve P f ho γ t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1) =
        mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1
  native_timelike : ∀ t ∈ retainedTimeRegion P f γ J,
    metric P (liftCurve P f ho γ t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (liftCurve P f ho γ) t 1) < 0
  source_chart_C2 : ∀ a : Piece,∀ p : Sphere,
    IsOpen (sourceTimeRegion P f ho γ J a p) ∧
      ContDiffOn ℝ 2 (sourceReadout P f ho γ a p) (sourceTimeRegion P f ho γ J a p)
  paired_chart_data : ∀ a : Piece,∀ p : Sphere,∀ c : M,
    IsOpen (pairedTimeRegion P f ho γ J a p c) ∧
      ∀ t ∈ pairedTimeRegion P f ho γ J a p c,
        sourceReadout P f ho γ a p t ∈ coordinateDomain P f a p c ∧
        coordinateTransition P f a p c (sourceReadout P f ho γ a p t) = chartReadout c γ t
  source_affine : ∀ a : Piece,∀ p : Sphere,∀ t ∈ sourceTimeRegion P f ho γ J a p,
    HasDerivAt (sourceReadout P f ho γ a p) (deriv (sourceReadout P f ho γ a p) t) t ∧
    HasDerivAt (deriv (sourceReadout P f ho γ a p))
      (-chartGamma P a p (sourceReadout P f ho γ a p t)
        (deriv (sourceReadout P f ho γ a p) t) (deriv (sourceReadout P f ho γ a p) t)) t

/-- Actual ambient C2/timelike/affine curves lift to actual native Kerr C2,
timelike, affine curves on their EARNED exact open image-retained time set.
All source chart representations/corners/poles are retained. Only ordinary
analytic native metric-isometry/open-embedding data and the ACTUAL ambient
curve/equation/norm are inputs; no desired source inverse/geodesic record. -/
theorem actual_kerr_affine_geodesic_lift (G : NativeMetric M)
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
    (ho : Topology.IsOpenEmbedding f) (γ : ℝ → M) (J : Set ℝ) (hJ : IsOpen J)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) AmbientModel 2 γ J)
    (hγtimelike : ∀ t ∈ J,G (γ t) (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1)
      (mfderiv 𝓘(ℝ,ℝ) AmbientModel γ t 1) < 0)
    (hγaffine : ∀ c : M,∀ t ∈ J,γ t ∈ (chartAt E4 c).source →
      HasDerivAt (deriv (chartReadout c γ))
        (-Gamma (C2AmbientLorentzScalarApplicability.chartMetric G c) (chartReadout c γ t)
          (deriv (chartReadout c γ) t) (deriv (chartReadout c γ) t)) t) :
    Nonempty (KerrAffineGeodesicLift P G f ho γ J) := by
  obtain ⟨hK,hL,hlift⟩ := C2NativeIsometryInverseLift.retained_curve_lift
    P G f hf hiso ho γ hJ hγ
  have hR (a : Piece) (p : Sphere) :
      IsOpen (sourceTimeRegion P f ho γ J a p) ∧
      ContDiffOn ℝ 2 (sourceReadout P f ho γ a p) (sourceTimeRegion P f ho γ J a p) := by
    have hRo : IsOpen (sourceTimeRegion P f ho γ J a p) :=
      hL.continuousOn.isOpen_inter_preimage hK (allChart P a p).open_source
    refine ⟨hRo,?_⟩
    have hchart2 : ContMDiffOn ProductModel CoordinateModel 2 (allChart P a p)
        (allChart P a p).source := fun z hz =>
      ((allChart_analyticAt P a p z hz).of_le le_top).contMDiffWithinAt
    exact (hchart2.comp (hL.mono inter_subset_left) inter_subset_right).contDiffOn
  have hPair (a : Piece) (p : Sphere) (c : M) :
      IsOpen (pairedTimeRegion P f ho γ J a p c) ∧
      ∀ t ∈ pairedTimeRegion P f ho γ J a p c,
        sourceReadout P f ho γ a p t ∈ coordinateDomain P f a p c ∧
        coordinateTransition P f a p c (sourceReadout P f ho γ a p t) = chartReadout c γ t := by
    have hγR : ContinuousOn γ (sourceTimeRegion P f ho γ J a p) :=
      hγ.continuousOn.mono (fun _ ht => ht.1.1)
    refine ⟨hγR.isOpen_inter_preimage (hR a p).1 (chartAt E4 c).open_source,?_⟩
    intro t ht
    have hparam : allParameter P a p (sourceReadout P f ho γ a p t) = liftCurve P f ho γ t := by
      simpa (config := {congrConsts := false}) only [sourceReadout,Function.comp_apply,allChart_inverse] using
        (allChart P a p).left_inv ht.1.2
    have hfr : f (allParameter P a p (sourceReadout P f ho γ a p t)) = γ t := by
      rw [hparam,(hlift t ht.1.1).1]
    refine ⟨⟨(allChart P a p).map_source ht.1.2,?_⟩,?_⟩
    · change f (allParameter P a p (sourceReadout P f ho γ a p t)) ∈ (chartAt E4 c).source
      rw [hfr]
      exact ht.2
    · change chartAt E4 c (f (allParameter P a p (sourceReadout P f ho γ a p t))) = chartAt E4 c (γ t)
      rw [hfr]
  refine ⟨{ time_open := hK
            native_C2 := hL
            point_return := fun t ht => (hlift t ht).1
            velocity_return := fun t ht => (hlift t ht).2.1
            native_timelike := ?_
            source_chart_C2 := hR
            paired_chart_data := hPair
            source_affine := ?_ }⟩
  · intro t ht
    rw [(hlift t ht).2.2]
    exact hγtimelike t ht.1
  · intro a p t ht
    let c := γ t
    have htW : t ∈ pairedTimeRegion P f ho γ J a p c := ⟨ht,mem_chart_source E4 (γ t)⟩
    obtain ⟨hW,hdata⟩ := hPair a p c
    have hr1 : HasDerivAt (sourceReadout P f ho γ a p)
        (deriv (sourceReadout P f ho γ a p) t) t :=
      (((hR a p).2.contDiffAt ((hR a p).1.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    refine ⟨hr1,?_⟩
    exact coordinate_pullback_affine_at P G hs hn hneg hA f hf hiso a p c
      (sourceReadout P f ho γ a p) (chartReadout c γ)
      (pairedTimeRegion P f ho γ J a p c) hW ((hR a p).2.mono inter_subset_left)
      (fun s hsW => (hdata s hsW).1) (fun s hsW => (hdata s hsW).2) t htW
      (hγaffine c t ht.1.1 (mem_chart_source E4 (γ t)))

/-- Constructed finite-exit application. The ambient exit is earned, not
supplied. The source lift/affinity applies at EVERY 0≤t<τ; τ itself is outside
the exact retained domain, so no source endpoint or continuation is asserted. -/
structure FiniteExitKerrPullback (G : NativeMetric M) (f : Attached P → M)
    (ho : Topology.IsOpenEmbedding f) where
  ambient : NativeFiniteBoundaryExit G (range f)
  lifted : KerrAffineGeodesicLift P G f ho (nativeCurve G ambient.data.segment)
    ambient.data.segment.piece.timeDomain
  before_exit_retained : ∀ t ∈ Ico 0 ambient.data.exitTime,
    t ∈ retainedTimeRegion P f (nativeCurve G ambient.data.segment) ambient.data.segment.piece.timeDomain
  exit_not_retained : ambient.data.exitTime ∉
    retainedTimeRegion P f (nativeCurve G ambient.data.segment) ambient.data.segment.piece.timeDomain

theorem actual_finite_exit_kerr_pullback [ConnectedSpace M] (G : NativeMetric M)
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
    Nonempty (FiniteExitKerrPullback P G f ho) := by
  let z₀ : Attached P := Sum.inr ((false,0),north)
  have hne : (range f).Nonempty := ⟨f z₀,⟨z₀,rfl⟩⟩
  obtain ⟨E⟩ := C2NativeAmbientFiniteExit.actual_native_finite_causal_boundary_exit
    G hs hn hneg hA (range f) ho.isOpen_range hne hproper
  obtain ⟨L⟩ := actual_kerr_affine_geodesic_lift P G hs hn hneg hA f hf hiso ho
    (nativeCurve G E.data.segment) E.data.segment.piece.timeDomain E.data.segment.piece.time_open
    E.native_C2 E.native_timelike (fun c t ht hc => (E.every_chart c t ht hc).2.1)
  refine ⟨{ ambient := E,lifted := L,before_exit_retained := ?_,exit_not_retained := ?_ }⟩
  · intro t ht
    exact ⟨E.data.segment.piece.closed_subset ⟨ht.1,ht.2.le.trans E.data.exitTime_le⟩,
      E.data.before_exit t ht⟩
  · intro ht
    exact E.data.exit_outside ht.2

end SixBirdsQGGR.Continuum.C2KerrAmbientGeodesicPullback
end
