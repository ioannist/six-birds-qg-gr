import SixBirdsQGGR.Continuum.FiniteCausalBoundaryExit
import SixBirdsQGGR.Continuum.AmbientLorentzScalarApplicability
import SixBirdsQGGR.Continuum.LorentzIsometryConnection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Abel

/-!
P5315 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
The SAME finite-exit curve is returned to actual native C2, actual mfderiv
and actual native metric norm. Every containing preferred actual chartAt
recognizes its affine equation, with actual coordinate derivatives, through
a genuine open-time overlap germ and the earned actual Gamma transport law.
FiniteCausalBoundaryExit and AmbientLorentzScalarApplicability remain
SOURCE/PENDING parents at handoff. Root owns compilation/axiom qualification.
No intrinsic global connection framework, source-isometry inverse, Carter
continuation or global future causal ordering is supplied or claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2NativeAmbientFiniteExit
open C2AmbientLorentzChartConnection (E4 Metric Gamma)
open C2AmbientLorentzScalarApplicability
  (AmbientModel NativeMetric parameter chartMetric parameterDerivativeEquiv overlap transition)
open C2FiniteCausalBoundaryExit (AtlasTimelikeSegment FiniteBoundaryExit)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

-- Existing MODEL norms on Mathlib's native TangentSpace type synonym.
-- The actual indefinite physical metric remains the independent G.
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

variable [IsManifold AmbientModel ω M]

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

private theorem chart_analytic (c x : M) (hx : x ∈ (chartAt E4 c).source) :
    ContMDiffAt AmbientModel AmbientModel ω (chartAt E4 c) x :=
  contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hx

private theorem parameter_analytic (c : M) (u : E4) (hu : u ∈ (chartAt E4 c).target) :
    ContMDiffAt AmbientModel AmbientModel ω (parameter c) u :=
  contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hu

private theorem overlap_open (c d : M) : IsOpen (overlap c d) :=
  (chartAt E4 c).symm.isOpen_inter_preimage (chartAt E4 d).open_source

private theorem transition_analytic (c d : M) (u : E4) (hu : u ∈ overlap c d) :
    ContDiffAt ℝ ω (transition c d) u :=
  ((chart_analytic d (parameter c u) hu.2).comp u
    (parameter_analytic c u hu.1)).contDiffAt

/-- Actual full-vector connection recognition between EVERY pair of actual
preferred charts. Native metric structure earns chart hypotheses; the SAME
native metric earns the actual transition isometry. Generic Gamma_transport
then earns the coefficient law, without supplied connection transport. -/
theorem actual_chart_connection_transport (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w = G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x,G x v w = 0) → v = 0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v < 0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    (c d : M) (u : E4) (hu : u ∈ overlap c d) (v w : E4) :
    fderiv ℝ (transition c d) u (Gamma (chartMetric G c) u v w) =
      fderiv ℝ (fderiv ℝ (transition c d)) u v w +
        Gamma (chartMetric G d) (transition c d u)
          (fderiv ℝ (transition c d) u v) (fderiv ℝ (transition c d) u w) := by
  exact C2LorentzIsometryConnection.Gamma_transport
    (chartMetric G c) (chartMetric G d) (transition c d)
    (overlap_open c d) (chartAt E4 d).open_target
    ((hA c).mono (show overlap c d ⊆ (chartAt E4 c).target from fun _ hy => hy.1))
    (hA d) (fun y hy => (transition_analytic c d y hy).contDiffWithinAt)
    (fun y hy a b => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c y hy.1).1 a b)
    (fun y hy a b => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg d y hy).1 a b)
    (fun y hy a ha => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c y hy.1).2.1 a ha)
    (fun y hy a ha => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg d y hy).2.1 a ha)
    (fun y hy => (chartAt E4 d).map_source hy.2)
    (fun y hy a b => C2AmbientLorentzScalarApplicability.transition_metric_isometry
      G c d y hy a b) u hu v w

/-- Literally the SAME ambient curve already constructed by the finite
kernel, now with chartMetric G fixed by the actual native metric. -/
def nativeCurve (G : NativeMetric M) {x y : M}
    (S : AtlasTimelikeSegment (chartAt E4) (chartMetric G) x y) : ℝ → M :=
  C2FiniteCausalBoundaryExit.ambientCurve (chartAt E4) (chartMetric G) S

def chartReadout (d : M) (γ : ℝ → M) : ℝ → E4 := (chartAt E4 d) ∘ γ

/-- This private adapter takes ONLY an already-earned coordinate piece.
It derives the actual affine equation of the literal readout in every other
containing chart. Equality of actual derivatives is earned on a genuine
time neighborhood BEFORE differentiating it, including segment endpoints. -/
private theorem other_chart_affine (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w = G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x,G x v w = 0) → v = 0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v < 0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    {x y : M} (S : AtlasTimelikeSegment (chartAt E4) (chartMetric G) x y)
    (d : M) (t : ℝ) (ht : t ∈ S.piece.timeDomain)
    (hd : nativeCurve G S t ∈ (chartAt E4 d).source) :
    HasDerivAt (chartReadout d (nativeCurve G S))
      (deriv (chartReadout d (nativeCurve G S)) t) t ∧
    HasDerivAt (deriv (chartReadout d (nativeCurve G S)))
      (-Gamma (chartMetric G d) (chartReadout d (nativeCurve G S) t)
        (deriv (chartReadout d (nativeCurve G S)) t)
        (deriv (chartReadout d (nativeCurve G S)) t)) t ∧
    chartMetric G d (chartReadout d (nativeCurve G S) t)
      (deriv (chartReadout d (nativeCurve G S)) t)
      (deriv (chartReadout d (nativeCurve G S)) t) < 0 := by
  let c := S.index
  let q := S.piece.curve
  let T := transition c d
  let V : ℝ → E4 := fun s => fderiv ℝ T (q s) (deriv q s)
  have hqt : q t ∈ overlap c d := ⟨S.piece.in_domain t ht,hd⟩
  have hTa : ContDiffAt ℝ ω T (q t) := transition_analytic c d (q t) hqt
  have hT : HasFDerivAt T (fderiv ℝ T (q t)) (q t) :=
    (hTa.differentiableAt (by simp)).hasFDerivAt
  have hDT : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) (q t)) (q t) :=
    ((hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hq : HasDerivAt q (deriv q t) t := S.piece.derivative t ht
  have hv : HasDerivAt (deriv q)
      (-Gamma (chartMetric G c) (q t) (deriv q t) (deriv q t)) t :=
    S.piece.acceleration t ht
  have hcoord : HasDerivAt (T ∘ q) (V t) t := hT.comp_hasDerivAt t hq
  have hvel := (hDT.comp_hasDerivAt t hq).clm_apply hv
  have hlaw := actual_chart_connection_transport G hs hn hneg hA c d (q t) hqt
    (deriv q t) (deriv q t)
  have hacc :
      fderiv ℝ (fderiv ℝ T) (q t) (deriv q t) (deriv q t) +
        fderiv ℝ T (q t) (-Gamma (chartMetric G c) (q t) (deriv q t) (deriv q t)) =
      -Gamma (chartMetric G d) (T (q t)) (V t) (V t) := by
    rw [map_neg,hlaw]
    dsimp only [V]
    abel
  have hactual : deriv (T ∘ q) =ᶠ[𝓝 t] V := by
    have hnear : ∀ᶠ s in 𝓝 t,q s ∈ overlap c d :=
      hq.continuousAt.tendsto.eventually ((overlap_open c d).mem_nhds hqt)
    filter_upwards [S.piece.time_open.mem_nhds ht,hnear] with s hsJ hsOverlap
    have hTs : HasFDerivAt T (fderiv ℝ T (q s)) (q s) :=
      ((transition_analytic c d (q s) hsOverlap).differentiableAt (by simp)).hasFDerivAt
    exact (hTs.comp_hasDerivAt s (S.piece.derivative s hsJ)).deriv
  have hvelActual : HasDerivAt (deriv (T ∘ q))
      (-Gamma (chartMetric G d) (T (q t)) (V t) (V t)) t :=
    (hvel.congr_deriv hacc).congr_of_eventuallyEq hactual
  have hnegative : chartMetric G d (T (q t)) (V t) (V t) < 0 := by
    rw [←C2AmbientLorentzScalarApplicability.transition_metric_isometry
      G c d (q t) hqt (deriv q t) (deriv q t)]
    exact S.piece.timelike t ht
  change HasDerivAt (T ∘ q) (deriv (T ∘ q) t) t ∧
    HasDerivAt (deriv (T ∘ q))
      (-Gamma (chartMetric G d) (T (q t)) (deriv (T ∘ q) t) (deriv (T ∘ q) t)) t ∧
    chartMetric G d (T (q t)) (deriv (T ∘ q) t) (deriv (T ∘ q) t) < 0
  rw [hcoord.deriv]
  exact ⟨hcoord,hvelActual,hnegative⟩

/-- Constructed OUTPUT containing the original finite exit and SAME actual
native curve. All native and every-chart properties below are derived in
the final theorem; no such record is an input. -/
structure NativeFiniteBoundaryExit (G : NativeMetric M) (A : Set M) where
  data : FiniteBoundaryExit (chartAt E4) (chartMetric G) A
  native_C2 : ContMDiffOn 𝓘(ℝ,ℝ) AmbientModel 2
    (nativeCurve G data.segment) data.segment.piece.timeDomain
  native_derivative : ∀ t ∈ data.segment.piece.timeDomain,
    mfderiv 𝓘(ℝ,ℝ) AmbientModel (nativeCurve G data.segment) t 1 =
      mfderiv AmbientModel AmbientModel (parameter data.segment.index)
        (data.segment.piece.curve t) (deriv data.segment.piece.curve t)
  native_timelike : ∀ t ∈ data.segment.piece.timeDomain,
    G (nativeCurve G data.segment t)
      (mfderiv 𝓘(ℝ,ℝ) AmbientModel (nativeCurve G data.segment) t 1)
      (mfderiv 𝓘(ℝ,ℝ) AmbientModel (nativeCurve G data.segment) t 1) < 0
  every_chart : ∀ d : M,∀ t ∈ data.segment.piece.timeDomain,
    nativeCurve G data.segment t ∈ (chartAt E4 d).source →
      HasDerivAt (chartReadout d (nativeCurve G data.segment))
        (deriv (chartReadout d (nativeCurve G data.segment)) t) t ∧
      HasDerivAt (deriv (chartReadout d (nativeCurve G data.segment)))
        (-Gamma (chartMetric G d) (chartReadout d (nativeCurve G data.segment) t)
          (deriv (chartReadout d (nativeCurve G data.segment)) t)
          (deriv (chartReadout d (nativeCurve G data.segment)) t)) t ∧
      chartMetric G d (chartReadout d (nativeCurve G data.segment) t)
        (deriv (chartReadout d (nativeCurve G data.segment)) t)
        (deriv (chartReadout d (nativeCurve G data.segment)) t) < 0

/-- Every connected actual analytic ambient manifold with actual native
metric G and ordinary structural Lorentz metric data has a genuine native
C2 timelike finite affine exit from ANY nonempty proper open A. All local
joining, finite chain, first-exit and native/every-chart recognition data
are constructed. The exit piece is recognized in EVERY containing actual
preferred chartAt, using actual deriv and actual metric-derived Gamma.
OPEN time contains CLOSED[0,h], so 0<τ≤h and native negativity/affinity hold
at τ. No source-native Kerr inverse, Carter or global future direction. -/
theorem actual_native_finite_causal_boundary_exit [ConnectedSpace M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w = G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x,G x v w = 0) → v = 0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v < 0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (chartMetric G c) (chartAt E4 c).target)
    (A : Set M) (hopen : IsOpen A) (hne : A.Nonempty) (hproper : A ≠ univ) :
    Nonempty (NativeFiniteBoundaryExit G A) := by
  obtain ⟨E⟩ := C2FiniteCausalBoundaryExit.actual_finite_causal_boundary_exit
    (chartAt E4) (chartMetric G)
    (fun x => ⟨x,mem_chart_source E4 x⟩) hA
    (fun c u hu v w => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c u hu).1 v w)
    (fun c u hu v hv => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c u hu).2.1 v hv)
    (fun c u hu => (C2AmbientLorentzScalarApplicability.chartMetric_structures
      G hs hn hneg c u hu).2.2) A hopen hne hproper
  let S := E.segment
  have hD (t : ℝ) (ht : t ∈ S.piece.timeDomain) :
      mfderiv 𝓘(ℝ,ℝ) AmbientModel (nativeCurve G S) t 1 =
        mfderiv AmbientModel AmbientModel (parameter S.index)
          (S.piece.curve t) (deriv S.piece.curve t) := by
    have hc := mfderiv_comp_apply t
      ((parameter_analytic S.index (S.piece.curve t) (S.piece.in_domain t ht)).mdifferentiableAt
        (by simp)) (S.piece.derivative t ht).differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv,(S.piece.derivative t ht).hasFDerivAt.fderiv] at hc
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (deriv S.piece.curve t)) (1 : ℝ) =
        deriv S.piece.curve t := by
      simp (config := {congrConsts := false}) only
        [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    exact hc.trans (congrArg
      (fun v : E4 => mfderiv AmbientModel AmbientModel (parameter S.index)
        (S.piece.curve t) v) he)
  refine ⟨{
    data := E
    native_C2 := ?_
    native_derivative := hD
    native_timelike := ?_
    every_chart := ?_ }⟩
  · have hp2 : ContMDiffOn AmbientModel AmbientModel 2 (parameter S.index)
        (chartAt E4 S.index).target := fun u hu =>
      ((parameter_analytic S.index u hu).of_le le_top).contMDiffWithinAt
    exact hp2.comp S.piece.regularity.contMDiffOn S.piece.in_domain
  · intro t ht
    rw [hD t ht]
    change chartMetric G S.index (S.piece.curve t)
      (deriv S.piece.curve t) (deriv S.piece.curve t) < 0
    exact S.piece.timelike t ht
  · exact other_chart_affine G hs hn hneg hA S

end SixBirdsQGGR.Continuum.C2NativeAmbientFiniteExit
end
