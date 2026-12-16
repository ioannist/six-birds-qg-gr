import SixBirdsQGGR.Continuum.GeodesicChartDomain
import SixBirdsQGGR.Continuum.GeodesicMetricConservation
import SixBirdsQGGR.Continuum.KerrAttachedGlobalOrientation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
P5266 SOURCE CONSTRUCTION for original V2.C2.FAMILY.
The root alone compiles and audits. GeodesicMetricConservation is an intended
owning import; its source parent is not represented as accepted by this file.
Every field of the returned family is proved below from the actual retained
Picard family. No family/curve/velocity/conservation record is an input.
The affine equation here is the actual chosen-chart equation; its invariance
under changing the chart remains a distinct obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Metric Function IsManifold
open scoped Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeGeodesicFamily
open SixBirdsQGGR.P5253 SixBirdsQGGR.P5257
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrAllChartLocalConnection
open C2KerrGlobalCurvatureTensor C2GeodesicMetricConservation

variable (P : C2KerrCornerAttachment.Parameters)

def position (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ) : E4 :=
  (Φ (z,t)).1

def velocity (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ) : E4 :=
  (Φ (z,t)).2

def nativeCurve (a : Piece) (p : Sphere)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) : ℝ → Attached P :=
  allParameter P a p ∘ position Φ z

/-- The actual ordinary manifold derivative in real time, evaluated at 1.
This is not a freely chosen tangent field along a curve. -/
def curveDerivative (a : Piece) (p : Sphere)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ) :
    GlobalNative P (nativeCurve P a p Φ z t) :=
  mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeCurve P a p Φ z) t 1

private theorem projected_within (a : Piece) (p : Sphere)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt (fun τ => Φ (z,τ))
      (spray (chartGamma P a p) (Φ (z,t))) s t) :
    HasDerivWithinAt (position Φ z) (velocity Φ z t) s t ∧
    HasDerivWithinAt (velocity Φ z)
      (-chartGamma P a p (position Φ z t) (velocity Φ z t) (velocity Φ z t)) s t := by
  constructor
  · exact (ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt.comp_hasDerivWithinAt t h
  · exact (ContinuousLinearMap.snd ℝ E4 E4).hasFDerivAt.comp_hasDerivWithinAt t h

private theorem projected_at (a : Piece) (p : Sphere)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ)
    (h : HasDerivAt (fun τ => Φ (z,τ))
      (spray (chartGamma P a p) (Φ (z,t))) t) :
    HasDerivAt (position Φ z) (velocity Φ z t) t ∧
    HasDerivAt (velocity Φ z)
      (-chartGamma P a p (position Φ z t) (velocity Φ z t) (velocity Φ z t)) t := by
  constructor
  · exact (ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt.comp_hasDerivAt t h
  · exact (ContinuousLinearMap.snd ℝ E4 E4).hasFDerivAt.comp_hasDerivAt t h

/-- Earn time regularity from the actual ODE. Continuity of the actual
coefficients suffices for C1 velocity and hence C2 position. -/
private theorem position_C2 (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (s : Set ℝ) (hs : IsOpen s)
    (hQ : ∀ t∈s,q t∈(allChart P a p).target)
    (hq : ∀ t∈s,HasDerivAt q (v t) t)
    (hv : ∀ t∈s,HasDerivAt v (-chartGamma P a p (q t) (v t) (v t)) t) :
    ContDiffOn ℝ 2 q s := by
  have hA : ContinuousOn (fun t => -chartGamma P a p (q t) (v t) (v t)) s := by
    intro t ht
    have hG := (chartGamma_contDiffAt P a p (q t) (hQ t ht)).continuousAt.comp
      (hq t ht).continuousAt
    exact ((hG.clm_apply (hv t ht).continuousAt).clm_apply
      (hv t ht).continuousAt).neg.continuousWithinAt
  have hv1 : ContDiffOn ℝ 1 v s := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hs).2
    refine ⟨fun t ht => (hv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.mpr hA).congr (fun t ht => (hv t ht).deriv)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hs).2
  refine ⟨fun t ht => (hq t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hv1.congr (fun t ht => (hq t ht).deriv)

private theorem native_chain_rule (a : Piece) (p : Sphere)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ)
    (hQ : position Φ z t∈(allChart P a p).target)
    (hq : HasDerivAt (position Φ z) (velocity Φ z t) t) :
    curveDerivative P a p Φ z t=
      mfderiv CoordinateModel ProductModel (allParameter P a p)
        (position Φ z t) (velocity Φ z t) := by
  have hc := mfderiv_comp_apply t
    ((allParameter_analyticAt P a p (position Φ z t) hQ).mdifferentiableAt (by simp))
    hq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv,hq.hasFDerivAt.fderiv] at hc
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (velocity Φ z t)) (1 : ℝ)=
      velocity Φ z t := by
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  have hreturn := hc.trans (congrArg
    (fun w : E4 => mfderiv CoordinateModel ProductModel (allParameter P a p)
      (position Φ z t) w) he)
  simpa (config := {congrConsts := false}) only [curveDerivative,nativeCurve] using hreturn

/-- Output certificate for ONE constructed actual family. All fields are
earned in actual_native_geodesic_family, with no such certificate as input.
Closed-time energy uses the actual parameter differential; ordinary actual
curve derivatives, C2 regularity and their norm are stated on OPEN time. -/
structure NativeGeodesicFamily (a : Piece) (p : Sphere) (u : E4) where
  ε : ℝ
  r : ℝ
  h : ℝ
  Φ : (E4 × E4) × ℝ → E4 × E4
  endpoint : OpenPartialHomeomorph (E4 × E4) (E4 × E4)
  ε_pos : 0 < ε
  r_pos : 0 < r
  h_pos : 0 < h
  h_lt : h < ε
  joint_continuous : ContinuousOn Φ (closedBall (u,0) r ×ˢ Icc (-ε) ε)
  initial : ∀ z∈closedBall (u,0) r,Φ (z,0)=z
  spray_within : ∀ z∈closedBall (u,0) r,∀ t∈Icc (-ε) ε,
    HasDerivWithinAt (fun s => Φ (z,s))
      (spray (chartGamma P a p) (Φ (z,t))) (Icc (-ε) ε) t
  spray_at : ∀ z∈closedBall (u,0) r,∀ t∈Ioo (-ε) ε,
    HasDerivAt (fun s => Φ (z,s)) (spray (chartGamma P a p) (Φ (z,t))) t
  central : ∀ t∈Icc (-ε) ε,Φ ((u,0),t)=(u,0)
  in_target : ∀ z∈closedBall (u,0) r,∀ t∈Icc (-ε) ε,
    position Φ z t∈(allChart P a p).target
  endpoint_source : endpoint.source=ball (u,0) r
  endpoint_forward : ∀ z,endpoint z=(z.1,position Φ z h)
  endpoint_center : endpoint (u,0)=(u,u)
  center_in_target : (u,u)∈endpoint.target
  inverse_center : endpoint.symm (u,u)=(u,0)
  coordinate_ode : ∀ z∈closedBall (u,0) r,∀ t∈Icc (-ε) ε,
    HasDerivWithinAt (position Φ z) (velocity Φ z t) (Icc (-ε) ε) t ∧
    HasDerivWithinAt (velocity Φ z)
      (-chartGamma P a p (position Φ z t) (velocity Φ z t) (velocity Φ z t))
      (Icc (-ε) ε) t
  coordinate_ode_at : ∀ z∈closedBall (u,0) r,∀ t∈Ioo (-ε) ε,
    HasDerivAt (position Φ z) (velocity Φ z t) t ∧
    HasDerivAt (velocity Φ z)
      (-chartGamma P a p (position Φ z t) (velocity Φ z t) (velocity Φ z t)) t
  native_joint_continuous : ContinuousOn
    (fun zt => nativeCurve P a p Φ zt.1 zt.2) (closedBall (u,0) r ×ˢ Icc (-ε) ε)
  position_C2 : ∀ z∈closedBall (u,0) r,ContDiffOn ℝ 2 (position Φ z) (Ioo (-ε) ε)
  native_C2 : ∀ z∈closedBall (u,0) r,
    ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 (nativeCurve P a p Φ z) (Ioo (-ε) ε)
  native_derivative : ∀ z∈closedBall (u,0) r,∀ t∈Ioo (-ε) ε,
    curveDerivative P a p Φ z t=
      mfderiv CoordinateModel ProductModel (allParameter P a p)
        (position Φ z t) (velocity Φ z t)
  coordinate_conserved : ∀ z∈closedBall (u,0) r,∀ t∈Icc (-ε) ε,
    coordinateEnergy P a p (position Φ z) (velocity Φ z) t=
      coordinateEnergy P a p (position Φ z) (velocity Φ z) 0
  native_parameter_conserved : ∀ z∈closedBall (u,0) r,∀ t∈Icc (-ε) ε,
    nativeEnergy P a p (position Φ z) (velocity Φ z) t=
      nativeEnergy P a p (position Φ z) (velocity Φ z) 0
  actual_derivative_norm : ∀ z∈closedBall (u,0) r,∀ t∈Ioo (-ε) ε,
    metric P (nativeCurve P a p Φ z t)
      (curveDerivative P a p Φ z t) (curveDerivative P a p Φ z t)=
      nativeEnergy P a p (position Φ z) (velocity Φ z) 0

/-- For EVERY physical P, piece, sphere chart and actual target center:
construct the retained actual family, its genuine native C2 curves, identify
their ordinary derivatives, and conserve their actual metric norm. -/
theorem actual_native_geodesic_family (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    Nonempty (NativeGeodesicFamily P a p u) := by
  obtain ⟨ε,r,h,Φ,e,hε,hr,hh,hhε,hcont,hinit,hwithin,hat,hcenter,hQ,
    hsource,hforward,hecenter,hetarget,heinverse⟩ :=
    actual_kerr_chart_geodesic_endpoint_within P a p u hu
  have hzero : (0:ℝ)∈Icc (-ε) ε := ⟨by linarith,le_of_lt hε⟩
  have hODE := fun z hz t ht => projected_within P a p Φ z (Icc (-ε) ε) t (hwithin z hz t ht)
  have hODEat := fun z hz t ht => projected_at P a p Φ z t (hat z hz t ht)
  have hq2 (z : E4 × E4) (hz : z∈closedBall (u,0) r) :
      ContDiffOn ℝ 2 (position Φ z) (Ioo (-ε) ε) :=
    position_C2 P a p (position Φ z) (velocity Φ z) _ isOpen_Ioo
      (fun t ht => hQ z hz t (Ioo_subset_Icc_self ht))
      (fun t ht => (hODEat z hz t ht).1) (fun t ht => (hODEat z hz t ht).2)
  have hnativeD (z : E4 × E4) (hz : z∈closedBall (u,0) r)
      (t : ℝ) (ht : t∈Ioo (-ε) ε) :=
    native_chain_rule P a p Φ z t (hQ z hz t (Ioo_subset_Icc_self ht)) (hODEat z hz t ht).1
  have hnativeE (z : E4 × E4) (hz : z∈closedBall (u,0) r) :=
    nativeEnergy_conserved P a p (position Φ z) (velocity Φ z) (-ε) ε 0 hzero
      (hQ z hz) (fun t ht => (hODE z hz t ht).1) (fun t ht => (hODE z hz t ht).2)
  refine ⟨{
    ε := ε, r := r, h := h, Φ := Φ, endpoint := e,
    ε_pos := hε, r_pos := hr, h_pos := hh, h_lt := hhε,
    joint_continuous := hcont, initial := hinit,
    spray_within := hwithin, spray_at := hat, central := hcenter,
    in_target := hQ, endpoint_source := hsource, endpoint_forward := hforward,
    endpoint_center := hecenter, center_in_target := hetarget, inverse_center := heinverse,
    coordinate_ode := hODE, coordinate_ode_at := hODEat,
    native_joint_continuous := ?_, position_C2 := hq2,
    native_C2 := ?_, native_derivative := hnativeD,
    coordinate_conserved := ?_, native_parameter_conserved := hnativeE,
    actual_derivative_norm := ?_ }⟩
  · have hpcont : ContinuousOn (allParameter P a p) (allChart P a p).target :=
      fun x hx => (allParameter_analyticAt P a p x hx).continuousAt.continuousWithinAt
    exact hpcont.comp hcont.fst (fun zt hzt => hQ zt.1 hzt.1 zt.2 hzt.2)
  · intro z hz
    have hp2 : ContMDiffOn CoordinateModel ProductModel 2 (allParameter P a p)
        (allChart P a p).target := fun x hx =>
      ((allParameter_analyticAt P a p x hx).of_le le_top).contMDiffWithinAt
    exact hp2.comp (hq2 z hz).contMDiffOn
      (fun t ht => hQ z hz t (Ioo_subset_Icc_self ht))
  · intro z hz
    exact coordinateEnergy_conserved P a p (position Φ z) (velocity Φ z) (-ε) ε 0 hzero
      (hQ z hz) (fun t ht => (hODE z hz t ht).1) (fun t ht => (hODE z hz t ht).2)
  · intro z hz t ht
    rw [hnativeD z hz t ht]
    exact hnativeE z hz t (Ioo_subset_Icc_self ht)

private theorem small_timelike_velocity (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (r : ℝ) (hr : 0<r) :
    ∃ v : E4,(u,v)∈ball (u,0) r ∧ v≠0 ∧ chartMetric P a p u v v<0 := by
  let T := C2KerrAttachedGlobalOrientation.globalField P (allParameter P a p u)
  let D := allDerivativeEquiv P a p u hu
  let w : E4 := D.symm T
  let c : ℝ := r/(2*(‖w‖+1))
  have hden : 0<2*(‖w‖+1) := by positivity
  have hc : 0<c := div_pos hr hden
  have hsmall : c*‖w‖<r := by
    dsimp only [c]
    rw [div_mul_eq_mul_div₀]
    apply (div_lt_iff₀ hden).2
    nlinarith [norm_nonneg w,mul_nonneg hr.le (norm_nonneg w)]
  have hball : (u,c • w)∈ball (u,0) r := by
    change dist (u,c • w) (u,0)<r
    simpa (config := {congrConsts := false}) only [Prod.dist_eq,dist_self,
      dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc,max_lt_iff] using
        (show (0:ℝ)<r ∧ c*‖w‖<r from ⟨hr,hsmall⟩)
  have hneg : chartMetric P a p u (c • w) (c • w)<0 := by
    rw [chartMetric_native_return P a p u hu]
    change metric P (allParameter P a p u) (D (c • w)) (D (c • w))<0
    rw [map_smul]
    have hDw : D w=T := D.apply_symm_apply T
    rw [hDw,metric_smul_left,metric_smul_right]
    exact mul_neg_of_pos_of_neg hc
      (mul_neg_of_pos_of_neg hc (C2KerrAttachedGlobalOrientation.globalField_timelike P _))
  refine ⟨c • w,hball,?_,hneg⟩
  intro hv
  rw [hv] at hneg
  simpa (config := {congrConsts := false}) only [map_zero,ContinuousLinearMap.zero_apply,lt_self_iff_false] using hneg

/-- An earned nonconstant timelike native C2 curve through EVERY actual
chart center. The witness lies inside the SAME positive initial ball, and
its distinct native endpoints are proved by the retained endpoint inverse.
At all open times, timelikeness is the metric norm of the ACTUAL mfderiv.
No stationary Killing-vector, nonpolar, EF-only or positive-radius premise. -/
theorem actual_nonconstant_timelike_native_curve (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ∃ (F : NativeGeodesicFamily P a p u) (v : E4),
      (u,v)∈ball (u,0) F.r ∧ v≠0 ∧
      nativeCurve P a p F.Φ (u,v) 0=allParameter P a p u ∧
      (∀ t∈Icc (-F.ε) F.ε,
        nativeEnergy P a p (position F.Φ (u,v)) (velocity F.Φ (u,v)) t<0) ∧
      (∀ t∈Ioo (-F.ε) F.ε,
        metric P (nativeCurve P a p F.Φ (u,v) t)
          (curveDerivative P a p F.Φ (u,v) t)
          (curveDerivative P a p F.Φ (u,v) t)<0) ∧
      nativeCurve P a p F.Φ (u,v) F.h≠nativeCurve P a p F.Φ (u,v) 0 := by
  obtain ⟨F⟩ := actual_native_geodesic_family P a p u hu
  obtain ⟨v,hvball,hvzero,hvneg⟩ := small_timelike_velocity P a p u hu F.r F.r_pos
  have hz : (u,v)∈closedBall (u,0) F.r := ball_subset_closedBall hvball
  have hi := F.initial (u,v) hz
  have hq0 : position F.Φ (u,v) 0=u := congrArg Prod.fst hi
  have hv0 : velocity F.Φ (u,v) 0=v := congrArg Prod.snd hi
  have hn0 : nativeEnergy P a p (position F.Φ (u,v)) (velocity F.Φ (u,v)) 0<0 := by
    rw [nativeEnergy_coordinate_return P a p _ _ 0 (by rw [hq0]; exact hu)]
    change chartMetric P a p (position F.Φ (u,v) 0)
      (velocity F.Φ (u,v) 0) (velocity F.Φ (u,v) 0)<0
    rwa [hq0,hv0]
  have hγ0 : nativeCurve P a p F.Φ (u,v) 0=allParameter P a p u :=
    congrArg (allParameter P a p) hq0
  have hhclosed : F.h∈Icc (-F.ε) F.ε := ⟨by linarith [F.ε_pos,F.h_pos],le_of_lt F.h_lt⟩
  have hpos : position F.Φ (u,v) F.h≠u := by
    intro heq
    have hvsource : (u,v)∈F.endpoint.source := by rwa [F.endpoint_source]
    have h0source : (u,(0:E4))∈F.endpoint.source := by
      rw [F.endpoint_source]
      exact mem_ball_self F.r_pos
    have he : F.endpoint (u,v)=F.endpoint (u,0) := by
      rw [F.endpoint_forward,F.endpoint_center,heq]
    have hz0 := F.endpoint.injOn hvsource h0source he
    exact hvzero (congrArg Prod.snd hz0)
  refine ⟨F,v,hvball,hvzero,hγ0,?_,?_,?_⟩
  · intro t ht
    rw [F.native_parameter_conserved (u,v) hz t ht]
    exact hn0
  · intro t ht
    rw [F.actual_derivative_norm (u,v) hz t ht]
    exact hn0
  · intro heq
    rw [hγ0] at heq
    have hreturn (x : E4) (hx : x∈(allChart P a p).target) :
        allChart P a p (allParameter P a p x)=x := by
      rw [←allChart_inverse]
      exact (allChart P a p).right_inv hx
    have hc := congrArg (allChart P a p) heq
    change allChart P a p (allParameter P a p (position F.Φ (u,v) F.h))=
      allChart P a p (allParameter P a p u) at hc
    rw [hreturn _ (F.in_target (u,v) hz F.h hhclosed),hreturn u hu] at hc
    exact hpos hc

end SixBirdsQGGR.Continuum.C2NativeGeodesicFamily
end
