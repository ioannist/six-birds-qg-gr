import SixBirdsQGGR.Continuum.KerrCyclicFirstIntegrals
import SixBirdsQGGR.Continuum.KerrAmbientGeodesicPullback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
P5342 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Earn the omitted SAME-native-curve to actual Euler Gamma affinity bridge,
then actual cyclic first integrals on closed intervals inside an EARNED
open regular nonpolar Euler neighborhood. No inverse analyticity, retention,
metric/connection transport, Euler affinity or conservation endpoint is input.
P5330 cyclic6 and P5321 source-geodesic3 remain SOURCE-ONLY parents.
No poles/global constants/Q/separation/endpoint/maximality/full C2 claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold ChartedSpace
open scoped BigOperators Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2NativeEulerGeodesicFirstIntegrals
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrAllChartLocalConnection C2KerrGlobalConnectionGluing C2KerrGlobalCurvatureTensor
open C2CarterRegularEF.Patches (Chart)
open C2AmbientLorentzChartConnection (Metric Gamma)
open C2KerrCyclicFirstIntegrals (kerrMetric regularDomain energy angularMomentum)

variable (P : C2KerrCornerAttachment.Parameters)

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

def eulerDomain : Set E4 := eulerRegularSet P ∩ {u | Real.sin (u 2) ≠ 0}
def eulerChartDomain (c : Chart) (a : Piece) (p : Sphere) : Set E4 :=
  eulerDomain P ∩ (attachedEuler P c) ⁻¹' (allChart P a p).source
def eulerChartTransition (c : Chart) (a : Piece) (p : Sphere) : E4 → E4 :=
  allChart P a p ∘ attachedEuler P c

private theorem eulerDomain_open : IsOpen (eulerDomain P) :=
  (eulerRegularSet_open P).inter (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const)

private theorem eulerDomain_regular (u : E4) (hu : u ∈ eulerDomain P) :
    u ∈ regularDomain P.a :=
  ⟨ne_of_gt ((eulerRegularSet_formula P u).mp hu.1), hu.2⟩

private theorem eulerChartDomain_open (c : Chart) (a : Piece) (p : Sphere) :
    IsOpen (eulerChartDomain P c a p) := by
  have hE : ContinuousOn (attachedEuler P c) (eulerDomain P) := fun u hu =>
    (attachedEuler_analyticAt P c u hu.1).continuousAt.continuousWithinAt
  exact hE.isOpen_inter_preimage (eulerDomain_open P) (allChart P a p).open_source

private theorem eulerChart_analytic (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) :
    ContDiffAt ℝ ω (eulerChartTransition P c a p) u :=
  ((allChart_analyticAt P a p (attachedEuler P c u) hu.2).comp u
    (attachedEuler_analyticAt P c u hu.1.1)).contDiffAt

private theorem eulerChart_fderiv (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) (v : E4) :
    fderiv ℝ (eulerChartTransition P c a p) u v =
      mfderiv NativeModel CoordinateModel (allChart P a p) (attachedEuler P c u)
        (mfderiv CoordinateModel NativeModel (attachedEuler P c) u v) := by
  have hc := mfderiv_comp_apply u
    ((allChart_analyticAt P a p (attachedEuler P c u) hu.2).mdifferentiableAt (by simp))
    ((attachedEuler_analyticAt P c u hu.1.1).mdifferentiableAt (by simp)) v
  change mfderiv CoordinateModel CoordinateModel (eulerChartTransition P c a p) u v = _ at hc
  rw [mfderiv_eq_fderiv] at hc
  exact hc

private theorem eulerChart_native (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) :
    allParameter P a p (eulerChartTransition P c a p u) = attachedEuler P c u := by
  simpa (config := {congrConsts := false}) only [eulerChartTransition, Function.comp_apply, allChart_inverse] using
    (allChart P a p).left_inv hu.2

private theorem eulerChart_push (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) (v : E4) :
    allDerivativeEquiv P a p (eulerChartTransition P c a p u)
        ((allChart P a p).map_source hu.2) (fderiv ℝ (eulerChartTransition P c a p) u v) =
      mfderiv CoordinateModel NativeModel (attachedEuler P c) u v := by
  rw [allDerivativeEquiv_apply, eulerChart_fderiv P c a p u hu v]
  have hi := congrArg
    (fun L : GlobalNative P (attachedEuler P c u) →L[ℝ]
      GlobalNative P (attachedEuler P c u) =>
        L (mfderiv CoordinateModel NativeModel (attachedEuler P c) u v))
    ((allChart_mdifferentiable P a p).symm_comp_deriv hu.2)
  simpa (config := {congrConsts := false}) only [allChart_inverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hi

-- P5330's scalar pairing helper is private: rederive only the required
-- literal full-vector CLM/native comparison from its PUBLIC definition.
private theorem kerrMetric_native (c : Chart) (u : E4) (hu : u ∈ eulerRegularSet P)
    (v w : E4) :
    kerrMetric (chartSign c) P.M P.a u v w = metric P (attachedEuler P c u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) u v)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) u w) := by
  rw [attachedEuler_metric_return P c u v w hu]
  have he : kerrMetric (chartSign c) P.M P.a u v w =
      ∑ i, ∑ j, C2KerrRingCurvature.fullMetric (chartSign c) P.M P.a u i j * v i * w j := by
    simp (config := {congrConsts := false}) only [kerrMetric, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact he.trans (C2KerrRingCurvature.fullMetric_pairing (chartSign c) P.M P.a u v w)

/-- Full-vector metric equation earned from the SAME actual native metric,
actual Euler differential and true actual allChart inverse derivative laws. -/
theorem euler_chart_metric_isometry (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) (v w : E4) :
    kerrMetric (chartSign c) P.M P.a u v w =
      C2GeodesicMetricConservation.chartMetric P a p (eulerChartTransition P c a p u)
        (fderiv ℝ (eulerChartTransition P c a p) u v)
        (fderiv ℝ (eulerChartTransition P c a p) u w) := by
  rw [kerrMetric_native P c u hu.1.1 v w,
    C2GeodesicMetricConservation.chartMetric_native_return P a p
      (eulerChartTransition P c a p u) ((allChart P a p).map_source hu.2),
    eulerChart_push P c a p u hu v, eulerChart_push P c a p u hu w,
    eulerChart_native P c a p u hu]

/-- Actual DT invertibility and full literal Euler-to-allChart connection
law. All coefficient hypotheses and the whole-domain metric equation are
earned; no desired connection or metric transport is supplied. -/
theorem euler_chart_connection_data (c : Chart) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ eulerChartDomain P c a p) :
    (fderiv ℝ (eulerChartTransition P c a p) u).IsInvertible ∧
      ∀ v w : E4,
        fderiv ℝ (eulerChartTransition P c a p) u
          (Gamma (kerrMetric (chartSign c) P.M P.a) u v w) =
        fderiv ℝ (fderiv ℝ (eulerChartTransition P c a p)) u v w +
          chartGamma P a p (eulerChartTransition P c a p u)
            (fderiv ℝ (eulerChartTransition P c a p) u v)
            (fderiv ℝ (eulerChartTransition P c a p) u w) := by
  obtain ⟨hR, hg, hsym, hnd, hcyc⟩ :=
    C2KerrCyclicFirstIntegrals.kerrMetric_applicability (chartSign c) P.M P.a (chartSign_square c)
  have hsub : eulerChartDomain P c a p ⊆ regularDomain P.a :=
    fun y hy => eulerDomain_regular P y hy.1
  have hT : ContDiffOn ℝ ω (eulerChartTransition P c a p) (eulerChartDomain P c a p) :=
    fun y hy => (eulerChart_analytic P c a p y hy).contDiffWithinAt
  have hmap : MapsTo (eulerChartTransition P c a p) (eulerChartDomain P c a p)
      (allChart P a p).target := fun y hy => (allChart P a p).map_source hy.2
  have hmetric := fun y hy v w => euler_chart_metric_isometry P c a p y hy v w
  have hndU := fun y hy v hv => hnd y (hsub hy) v hv
  refine ⟨C2LorentzIsometryConnection.isometry_derivative_isInvertible
    (kerrMetric (chartSign c) P.M P.a) (C2GeodesicMetricConservation.chartMetric P a p)
    (eulerChartTransition P c a p) hndU hmetric u hu, ?_⟩
  intro v w
  have hΓ := C2LorentzIsometryConnection.Gamma_transport
    (kerrMetric (chartSign c) P.M P.a) (C2GeodesicMetricConservation.chartMetric P a p)
    (eulerChartTransition P c a p) (eulerChartDomain_open P c a p) (allChart P a p).open_target
    (hg.mono hsub) (C2KerrLorentzConnectionReturn.chartMetric_contDiffOn P a p) hT
    (fun y hy v w => hsym y (hsub hy) v w)
    (fun y hy v w => C2KerrLorentzConnectionReturn.chartMetric_symmetric P a p y hy v w)
    hndU (fun y hy v hv => C2KerrLorentzConnectionReturn.chartMetric_nondegenerate P a p y hy v hv)
    hmap hmetric u hu v w
  rw [C2KerrLorentzConnectionReturn.Gamma_chartMetric_eq_chartGamma P a p
    (eulerChartTransition P c a p u) (hmap hu)] at hΓ
  exact hΓ

private theorem euler_pullback_affine_at (c : Chart) (a : Piece) (p : Sphere)
    (q b : ℝ → E4) (W : Set ℝ) (hW : IsOpen W) (hq : ContDiffOn ℝ 2 q W)
    (hdom : ∀ s ∈ W, q s ∈ eulerChartDomain P c a p)
    (heq : ∀ s ∈ W, eulerChartTransition P c a p (q s) = b s)
    (t : ℝ) (ht : t ∈ W)
    (hb : HasDerivAt (deriv b)
      (-chartGamma P a p (b t) (deriv b t) (deriv b t)) t) :
    HasDerivAt (deriv q)
      (-Gamma (kerrMetric (chartSign c) P.M P.a) (q t) (deriv q t) (deriv q t)) t := by
  let T := eulerChartTransition P c a p
  let V : ℝ → E4 := fun s => fderiv ℝ T (q s) (deriv q s)
  have hqAt := hq.contDiffAt (hW.mem_nhds ht)
  have hq1 : HasDerivAt q (deriv q t) t := (hqAt.differentiableAt (by norm_num)).hasDerivAt
  have hqd : ContDiffOn ℝ 1 (deriv q) W := hq.deriv_of_isOpen hW (by norm_num)
  have hq2 : HasDerivAt (deriv q) (deriv (deriv q) t) t :=
    ((hqd.contDiffAt (hW.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have he0 : T ∘ q =ᶠ[𝓝 t] b := by
    filter_upwards [hW.mem_nhds ht] with s hs
    exact heq s hs
  have heChain : deriv (T ∘ q) =ᶠ[𝓝 t] V := by
    filter_upwards [hW.mem_nhds ht] with s hs
    have hTs := ((eulerChart_analytic P c a p (q s) (hdom s hs)).differentiableAt
      (by simp)).hasFDerivAt
    have hqs : HasDerivAt q (deriv q s) s :=
      ((hq.contDiffAt (hW.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    exact (hTs.comp_hasDerivAt s hqs).deriv
  -- The ACTUAL derivative neighborhood identity precedes differentiation.
  have he1 : deriv b =ᶠ[𝓝 t] V := he0.deriv.symm.trans heChain
  have hTa := eulerChart_analytic P c a p (q t) (hdom t ht)
  have hDT : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) (q t)) (q t) :=
    ((hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hV := (hDT.comp_hasDerivAt t hq1).clm_apply hq2
  have hbV : HasDerivAt V (-chartGamma P a p (T (q t)) (V t) (V t)) t := by
    have hh := hb.congr_of_eventuallyEq he1.symm
    have hp : b t = T (q t) := he0.eq_of_nhds.symm
    have hv : deriv b t = V t := he1.eq_of_nhds
    rw [hp, hv] at hh
    exact hh
  have hSecond := hV.unique hbV
  dsimp only [Function.comp_apply] at hSecond
  obtain ⟨hInv, hΓ⟩ := euler_chart_connection_data P c a p (q t) (hdom t ht)
  have hsum : fderiv ℝ T (q t)
      (deriv (deriv q) t + Gamma (kerrMetric (chartSign c) P.M P.a)
        (q t) (deriv q t) (deriv q t)) = 0 := by
    rw [map_add, hΓ (deriv q t) (deriv q t)]
    calc
      _ = (fderiv ℝ (fderiv ℝ T) (q t) (deriv q t) (deriv q t) +
          fderiv ℝ T (q t) (deriv (deriv q) t)) +
          chartGamma P a p (T (q t)) (V t) (V t) := by dsimp only [V]; abel
      _ = -chartGamma P a p (T (q t)) (V t) (V t) +
          chartGamma P a p (T (q t)) (V t) (V t) := by rw [hSecond]
      _ = 0 := neg_add_cancel _
  have hz : deriv (deriv q) t + Gamma (kerrMetric (chartSign c) P.M P.a)
      (q t) (deriv q t) (deriv q t) = 0 :=
    hInv.injective (hsum.trans (map_zero (fderiv ℝ T (q t))).symm)
  have hvalue : deriv (deriv q) t =
      -Gamma (kerrMetric (chartSign c) P.M P.a) (q t) (deriv q t) (deriv q t) := by
    have hh := congrArg
      (fun z : E4 => z - Gamma (kerrMetric (chartSign c) P.M P.a)
        (q t) (deriv q t) (deriv q t)) hz
    simpa (config := {congrConsts := false}) only [add_sub_cancel_right, zero_sub] using hh
  exact hq2.congr_deriv hvalue

def eulerReadout (c : Chart) (x : E4) (hθ : Real.sin (x 2) ≠ 0)
    (δ : ℝ → Attached P) : ℝ → E4 := attachedEulerInverse P c x hθ ∘ δ
def localTime (δ : ℝ → Attached P) (J : Set ℝ) (N : Set (Attached P)) : Set ℝ := J ∩ δ ⁻¹' N

/-- Literal SAME-native-curve momentum with the actual Euler-pushed test vector. -/
def nativeMomentum (c : Chart) (x : E4) (hθ : Real.sin (x 2) ≠ 0)
    (δ : ℝ → Attached P) (v : E4) (t : ℝ) : ℝ :=
  metric P (δ t) (mfderiv 𝓘(ℝ,ℝ) NativeModel δ t 1)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (eulerReadout P c x hθ δ t) v)

private theorem actual_euler_neighborhood (c : Chart) (x : E4) (hx : x ∈ eulerRegularSet P)
    (hθ : Real.sin (x 2) ≠ 0) :
    ∃ N : Set (Attached P), IsOpen N ∧ attachedEuler P c x ∈ N ∧
      ∀ y ∈ N, ContMDiffAt NativeModel CoordinateModel ω (attachedEulerInverse P c x hθ) y ∧
        attachedEulerInverse P c x hθ y ∈ eulerDomain P ∧
        attachedEuler P c (attachedEulerInverse P c x hθ y) = y := by
  have hI := attachedEulerInverse_analyticAt P c x hx hθ
  have hIa : ∀ᶠ y in 𝓝 (attachedEuler P c x),
      ContMDiffAt NativeModel CoordinateModel ω (attachedEulerInverse P c x hθ) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := ω) (by simp)).mp hI
  have hxI : attachedEulerInverse P c x hθ (attachedEuler P c x) ∈ eulerDomain P := by
    rw [attachedEulerInverse_value P c x hx hθ]
    exact ⟨hx, hθ⟩
  have hIr := hI.continuousAt.tendsto.eventually ((eulerDomain_open P).mem_nhds hxI)
  have hnear : {y : Attached P | ContMDiffAt NativeModel CoordinateModel ω
      (attachedEulerInverse P c x hθ) y ∧ attachedEulerInverse P c x hθ y ∈ eulerDomain P ∧
      attachedEuler P c (attachedEulerInverse P c x hθ y) = y} ∈ 𝓝 (attachedEuler P c x) := by
    filter_upwards [hIa, hIr, attachedEulerInverse_right P c x hx hθ] with y hyA hyR hyI
    exact ⟨hyA, hyR, hyI⟩
  obtain ⟨N, hsub, hN, hxN⟩ := mem_nhds_iff.mp hnear
  exact ⟨N, hN, hxN, fun y hy => hsub hy⟩

/-- A concrete constructed OUTPUT for the actual fixed inverse readout.
This record is NEVER an input to the construction below. -/
structure LocalEulerFirstIntegrals (c : Chart) (x : E4) (hθ : Real.sin (x 2) ≠ 0)
    (δ : ℝ → Attached P) (J : Set ℝ) (t₀ : ℝ) where
  nativeNeighborhood : Set (Attached P)
  neighborhood_open : IsOpen nativeNeighborhood
  center_mem : attachedEuler P c x ∈ nativeNeighborhood
  time_open : IsOpen (localTime P δ J nativeNeighborhood)
  center_retained : t₀ ∈ localTime P δ J nativeNeighborhood
  center_readout : eulerReadout P c x hθ δ t₀ = x
  readout_regular : MapsTo (eulerReadout P c x hθ δ) (localTime P δ J nativeNeighborhood) (eulerDomain P)
  readout_C2 : ContDiffOn ℝ 2 (eulerReadout P c x hθ δ) (localTime P δ J nativeNeighborhood)
  point_return : ∀ t ∈ localTime P δ J nativeNeighborhood,
    attachedEuler P c (eulerReadout P c x hθ δ t) = δ t
  affine : ∀ t ∈ localTime P δ J nativeNeighborhood,
    HasDerivAt (eulerReadout P c x hθ δ) (deriv (eulerReadout P c x hθ δ) t) t ∧
    HasDerivAt (deriv (eulerReadout P c x hθ δ))
      (-Gamma (kerrMetric (chartSign c) P.M P.a) (eulerReadout P c x hθ δ t)
        (deriv (eulerReadout P c x hθ δ) t) (deriv (eulerReadout P c x hθ δ) t)) t
  native_return : ∀ t ∈ localTime P δ J nativeNeighborhood, ∀ v : E4,
    nativeMomentum P c x hθ δ v t = kerrMetric (chartSign c) P.M P.a
      (eulerReadout P c x hθ δ t) (deriv (eulerReadout P c x hθ δ) t) v
  conserved : ∀ l r b : ℝ, b ∈ Icc l r → Icc l r ⊆ localTime P δ J nativeNeighborhood →
    ∀ t ∈ Icc l r,
      energy (chartSign c) P.M P.a (eulerReadout P c x hθ δ t)
        (deriv (eulerReadout P c x hθ δ) t) =
      energy (chartSign c) P.M P.a (eulerReadout P c x hθ δ b)
        (deriv (eulerReadout P c x hθ δ) b) ∧
      angularMomentum (chartSign c) P.M P.a (eulerReadout P c x hθ δ t)
        (deriv (eulerReadout P c x hθ δ) t) =
      angularMomentum (chartSign c) P.M P.a (eulerReadout P c x hθ δ b)
        (deriv (eulerReadout P c x hθ δ) b) ∧
      -nativeMomentum P c x hθ δ (coordinateVector 0) t =
        -nativeMomentum P c x hθ δ (coordinateVector 0) b ∧
      nativeMomentum P c x hθ δ (coordinateVector 3) t =
        nativeMomentum P c x hθ δ (coordinateVector 3) b

/-- Actual native C2 plus actual every-allChart affinity EARNS literal Euler
Gamma affinity and actual E/Phi conservation on closed intervals in one
earned open local Euler region, with the SAME native curve/affine parameter. -/
theorem native_euler_geodesic_first_integrals (c : Chart) (x : E4)
    (hx : x ∈ eulerRegularSet P) (hθ : Real.sin (x 2) ≠ 0)
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) NativeModel 2 δ J)
    (haff : ∀ a : Piece, ∀ p : Sphere, ∀ t ∈ J, δ t ∈ (allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (hcenter : δ t₀ = attachedEuler P c x) :
    Nonempty (LocalEulerFirstIntegrals P c x hθ δ J t₀) := by
  obtain ⟨N, hN, hxN, hdata⟩ := actual_euler_neighborhood P c x hx hθ
  let q := eulerReadout P c x hθ δ
  let W := localTime P δ J N
  have hW : IsOpen W := hδ.continuousOn.isOpen_inter_preimage hJ hN
  have htW : t₀ ∈ W := by
    refine ⟨ht₀, ?_⟩
    change δ t₀ ∈ N
    rw [hcenter]
    exact hxN
  have hq0 : q t₀ = x := by
    change attachedEulerInverse P c x hθ (δ t₀) = x
    rw [hcenter, attachedEulerInverse_value P c x hx hθ]
  have hreg : MapsTo q W (eulerDomain P) := fun t ht => (hdata (δ t) ht.2).2.1
  have hpoint : ∀ t ∈ W, attachedEuler P c (q t) = δ t :=
    fun t ht => (hdata (δ t) ht.2).2.2
  have hI2 : ContMDiffOn NativeModel CoordinateModel 2 (attachedEulerInverse P c x hθ) N :=
    fun y hy => ((hdata y hy).1.of_le le_top).contMDiffWithinAt
  have hq : ContDiffOn ℝ 2 q W :=
    (hI2.comp (hδ.mono inter_subset_left) inter_subset_right).contDiffOn
  have hqa : ∀ t ∈ W, HasDerivAt q (deriv q t) t ∧
      HasDerivAt (deriv q) (-Gamma (kerrMetric (chartSign c) P.M P.a)
        (q t) (deriv q t) (deriv q t)) t := by
    intro t ht
    obtain ⟨a, p, u, hu, hz⟩ := all_point_parameter_cover P (δ t)
    have hchart : δ t ∈ (allChart P a p).source := by
      rw [←hz]
      simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
    let Wp := W ∩ δ ⁻¹' (allChart P a p).source
    have hWp : IsOpen Wp :=
      (hδ.continuousOn.mono inter_subset_left).isOpen_inter_preimage hW (allChart P a p).open_source
    have hdom : ∀ s ∈ Wp, q s ∈ eulerChartDomain P c a p := by
      intro s hs
      refine ⟨hreg hs.1, ?_⟩
      change attachedEuler P c (q s) ∈ (allChart P a p).source
      rw [hpoint s hs.1]
      exact hs.2
    have heq : ∀ s ∈ Wp, eulerChartTransition P c a p (q s) = ((allChart P a p) ∘ δ) s := by
      intro s hs
      change allChart P a p (attachedEuler P c (q s)) = allChart P a p (δ s)
      rw [hpoint s hs.1]
    refine ⟨((hq.contDiffAt (hW.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt, ?_⟩
    exact euler_pullback_affine_at P c a p q ((allChart P a p) ∘ δ) Wp hWp
      (hq.mono inter_subset_left) hdom heq t ⟨ht, hchart⟩ (haff a p t ht.1 hchart)
  have hnative : ∀ t ∈ W, ∀ v : E4, nativeMomentum P c x hθ δ v t =
      kerrMetric (chartSign c) P.M P.a (q t) (deriv q t) v := by
    intro t ht v
    have he : attachedEuler P c ∘ q =ᶠ[𝓝 t] δ := by
      filter_upwards [hW.mem_nhds ht] with s hs
      exact hpoint s hs
    have hd : mfderiv 𝓘(ℝ,ℝ) NativeModel (attachedEuler P c ∘ q) t =
        mfderiv 𝓘(ℝ,ℝ) NativeModel δ t := he.mfderiv_eq
    have hc := mfderiv_comp_apply t
      ((attachedEuler_analyticAt P c (q t) (hreg ht).1).mdifferentiableAt (by simp))
      (hqa t ht).1.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hqa t ht).1.hasFDerivAt.fderiv] at hc
    have hpush : mfderiv 𝓘(ℝ,ℝ) NativeModel (attachedEuler P c ∘ q) t 1 =
        mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) (deriv q t) := by
      have hunit : (ContinuousLinearMap.toSpanSingleton ℝ (deriv q t)) (1 : ℝ) = deriv q t := by
        simp (config := {congrConsts := false}) only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      exact hc.trans (congrArg
        (mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t)) hunit)
    have hvel : mfderiv 𝓘(ℝ,ℝ) NativeModel δ t 1 =
        mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) (deriv q t) :=
      (congrArg (fun L => L (1 : ℝ)) hd).symm.trans hpush
    change metric P (δ t) (mfderiv 𝓘(ℝ,ℝ) NativeModel δ t 1)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) v) = _
    rw [hvel, ←hpoint t ht]
    exact (kerrMetric_native P c (q t) (hreg ht).1 (deriv q t) v).symm
  refine ⟨{ nativeNeighborhood := N
            neighborhood_open := hN
            center_mem := hxN
            time_open := hW
            center_retained := htW
            center_readout := hq0
            readout_regular := hreg
            readout_C2 := hq
            point_return := hpoint
            affine := hqa
            native_return := hnative
            conserved := ?_ }⟩
  intro l r b hb hclosed t ht
  have hconst := C2KerrCyclicFirstIntegrals.energy_angular_conserved
    (chartSign c) P.M P.a (chartSign_square c) q (deriv q) l r b hb
    (fun s hs => eulerDomain_regular P (q s) (hreg (hclosed hs)))
    (fun s hs => (hqa s (hclosed hs)).1) (fun s hs => (hqa s (hclosed hs)).2)
  refine ⟨(hconst t ht).2.2.1, (hconst t ht).2.2.2, ?_, ?_⟩
  · calc
      -nativeMomentum P c x hθ δ (coordinateVector 0) t =
          energy (chartSign c) P.M P.a (q t) (deriv q t) := by rw [hnative t (hclosed ht)]; rfl
      _ = energy (chartSign c) P.M P.a (q b) (deriv q b) := (hconst t ht).2.2.1
      _ = -nativeMomentum P c x hθ δ (coordinateVector 0) b := by rw [hnative b (hclosed hb)]; rfl
  · calc
      nativeMomentum P c x hθ δ (coordinateVector 3) t =
          angularMomentum (chartSign c) P.M P.a (q t) (deriv q t) := hnative t (hclosed ht) _
      _ = angularMomentum (chartSign c) P.M P.a (q b) (deriv q b) := (hconst t ht).2.2.2
      _ = nativeMomentum P c x hθ δ (coordinateVector 3) b := (hnative b (hclosed hb) _).symm

open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)
open C2NativeAmbientFiniteExit (nativeCurve)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

private abbrev ambientNormedGroup (y : M) : NormedAddCommGroup (TangentSpace AmbientModel y) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] ambientNormedGroup
private abbrev ambientNormedSpace (y : M) : NormedSpace ℝ (TangentSpace AmbientModel y) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] ambientNormedSpace

/-- Concrete finite-exit application: the actual native Kerr pullback is
constructed INSIDE the proof. Each pre-exit point actually represented in an
earned regular nonpolar Euler domain receives the SAME local first integrals.
No exit/Euler-geodesic/conservation record is supplied as an input. -/
theorem actual_finite_exit_euler_first_integrals [ConnectedSpace M] (G : NativeMetric M)
    (hs : ∀ y : M, ∀ v w : TangentSpace AmbientModel y, G y v w = G y w v)
    (hn : ∀ y : M, ∀ v : TangentSpace AmbientModel y,
      (∀ w : TangentSpace AmbientModel y, G y v w = 0) → v = 0)
    (hneg : ∀ y : M, ∃ v : TangentSpace AmbientModel y, G y v v < 0)
    (hA : ∀ d : M, ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G d)
      (chartAt E4 d).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P, ∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X)
        (mfderiv ProductModel AmbientModel f z Y) = metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) (hproper : range f ≠ univ) :
    ∃ F : C2KerrAmbientGeodesicPullback.FiniteExitKerrPullback P G f ho,
      ∀ t₀ ∈ Ico 0 F.ambient.data.exitTime, ∀ c : Chart, ∀ x : E4,
        ∀ hx : x ∈ eulerRegularSet P, ∀ hθ : Real.sin (x 2) ≠ 0,
        liftCurve P f ho (nativeCurve G F.ambient.data.segment) t₀ = attachedEuler P c x →
        Nonempty (LocalEulerFirstIntegrals P c x hθ
          (liftCurve P f ho (nativeCurve G F.ambient.data.segment))
          (retainedTimeRegion P f (nativeCurve G F.ambient.data.segment)
            F.ambient.data.segment.piece.timeDomain) t₀) := by
  obtain ⟨F⟩ := C2KerrAmbientGeodesicPullback.actual_finite_exit_kerr_pullback
    P G hs hn hneg hA f hf hiso ho hproper
  refine ⟨F, ?_⟩
  intro t₀ ht₀ c x hx hθ hcenter
  exact native_euler_geodesic_first_integrals P c x hx hθ
    (liftCurve P f ho (nativeCurve G F.ambient.data.segment))
    (retainedTimeRegion P f (nativeCurve G F.ambient.data.segment)
      F.ambient.data.segment.piece.timeDomain) F.lifted.time_open F.lifted.native_C2
    (fun a p t ht hc => (F.lifted.source_affine a p t ⟨ht, hc⟩).2)
    t₀ (F.before_exit_retained t₀ ht₀) hcenter

end SixBirdsQGGR.Continuum.C2NativeEulerGeodesicFirstIntegrals

end
