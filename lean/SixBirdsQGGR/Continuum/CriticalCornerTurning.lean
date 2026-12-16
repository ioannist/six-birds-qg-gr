import SixBirdsQGGR.Continuum.KerrAttachedRadius
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
P5416, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Two direct construction targets: actual timelike bifurcation-corner radial
force; real scalar no-contact/negative-speed return at a finite left limit.
No P5411/P5410/P5403 import and no endpoint/force/coordinate certificate.
Root owns the sole compiler/import/TYPE+VALUE axiom lane.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2CriticalCornerTurning
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAttachedRadius

private theorem positive_derivative_right_growth (r : ℝ → ℝ) (t d : ℝ)
    (hr : HasDerivAt r d t) (hd : 0<d) : ∀ᶠ u in 𝓝[>] t,r t<r u := by
  have hs : ∀ᶠ u in 𝓝[>] t,0<slope r t u :=
    (hr.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually (Ioi_mem_nhds hd)
  filter_upwards [hs,self_mem_nhdsWithin] with u hu htu
  exact (slope_pos_iff_of_le htu.le).mp hu

/- Genuine second-derivative chain rule at a stationary inner scalar.
Neighborhood derivative equality is earned before its differentiation. -/
private theorem stationary_composition_second (R s : ℝ → ℝ) (t : ℝ)
    (hR : ContDiffAt ℝ 2 R (s t)) (hs : ContDiffAt ℝ 2 s t)
    (hs0 : deriv s t=0) :
    HasDerivAt (deriv (R ∘ s)) (deriv R (s t)*deriv (deriv s) t) t := by
  have hRd : DifferentiableAt ℝ (deriv R) (s t) :=
    (hR.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hsd : DifferentiableAt ℝ (deriv s) t :=
    (hs.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hsDiff := hs.differentiableAt (by norm_num)
  have hFirst : HasDerivAt (deriv R ∘ s) 0 t := by
    simpa (config := {congrConsts := false}) only [hs0,mul_zero] using hRd.hasDerivAt.comp t hsDiff.hasDerivAt
  have hProd := hFirst.mul hsd.hasDerivAt
  have heq : deriv (R ∘ s)=ᶠ[𝓝 t] (fun u => deriv R (s u)*deriv s u) := by
    filter_upwards [hs.eventually (by norm_num),
      hs.continuousAt.tendsto.eventually (hR.eventually (by norm_num))] with u hsu hRu
    exact deriv_comp u (hRu.differentiableAt (by norm_num)) (hsu.differentiableAt (by norm_num))
  apply (hProd.congr_of_eventuallyEq heq).congr_deriv
  simp (config := {congrConsts := false}) only [zero_mul,zero_add,Function.comp_apply]

private theorem radial_product_second (R U V : ℝ → ℝ) (t lambdaSlope : ℝ)
    (hU : ContDiffAt ℝ 2 U t) (hV : ContDiffAt ℝ 2 V t)
    (hU0 : U t=0) (hV0 : V t=0)
    (hR : ContDiffAt ℝ 2 R 0) (hlambdaSlope : HasDerivAt R lambdaSlope 0) :
    HasDerivAt (deriv (fun u => R (-(U u*V u)))) (-2*lambdaSlope*deriv U t*deriv V t) t := by
  let s := fun u => -(U u*V u)
  have hUd := hU.differentiableAt (by norm_num)
  have hVd := hV.differentiableAt (by norm_num)
  have hUdd := (hU.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hVdd := (hV.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hsC : ContDiffAt ℝ 2 s t := (hU.mul hV).neg
  have hs0 : s t=0 := by simp (config := {congrConsts := false}) only [s,hU0,hV0,zero_mul,neg_zero]
  have hsD : deriv s t=0 := by
    have hd := (hUd.hasDerivAt.mul hVd.hasDerivAt).neg
    simpa (config := {congrConsts := false}) only [hU0,hV0,mul_zero,zero_mul,add_zero,neg_zero] using hd.deriv
  have heq : deriv s=ᶠ[𝓝 t] (fun u => -(deriv U u*V u+U u*deriv V u)) := by
    filter_upwards [hU.eventually (by norm_num),hV.eventually (by norm_num)] with u hUu hVu
    exact ((hUu.differentiableAt (by norm_num)).hasDerivAt.mul
      (hVu.differentiableAt (by norm_num)).hasDerivAt).neg.deriv
  have hSecond : HasDerivAt (deriv s) (-2*deriv U t*deriv V t) t := by
    have hd := ((hUdd.hasDerivAt.mul hVd.hasDerivAt).add
      (hUd.hasDerivAt.mul hVdd.hasDerivAt)).neg
    apply (hd.congr_of_eventuallyEq heq).congr_deriv
    simp (config := {congrConsts := false}) only [hU0,hV0,mul_zero,zero_mul,zero_add,add_zero]
    ring
  have hchain := stationary_composition_second R s t (by simpa (config := {congrConsts := false}) only [hs0] using hR) hsC hsD
  rw [hs0,hlambdaSlope.deriv,hSecond.deriv] at hchain
  convert hchain using 1 <;> ring

private theorem timelike_corner_product (P : C2KerrCornerAttachment.Parameters) (inner : Bool)
    (p : Sphere) (X : Fiber (angles 0 0,p))
    (ht : (if inner then C2KerrInnerBifurcation.metric P (angles 0 0,p) X X
      else C2KerrOuterBifurcation.metric P (angles 0 0,p) X X)<0) :
    if inner then X.1 0*X.1 1<0 else 0<X.1 0*X.1 1 := by
  cases inner
  · change C2KerrOuterBifurcation.metric P (C2KerrOuterBifurcation.corner p) X X<0 at ht
    rw [C2KerrOuterBifurcation.metric_corner] at ht
    have hc := C2KerrOuterBifurcation.c0_positive P _ (C2KerrOuterBifurcation.radii_order P) p
    have ha : 0≤C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.outer P) p*
        C2GlobalSphere.round p X.2 X.2+
        P.a^2*(1+C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p)*(axial p X.2)^2 := by
      by_cases hw : X.2=0
      · simp (config := {congrConsts := false}) only [hw,C2GlobalSphere.round,Submodule.coe_zero,inner_zero_left,map_zero,zero_pow (by decide : (2:ℕ)≠0),
          mul_zero,add_zero,le_refl]
      · exact (C2KerrOuterBifurcation.corner_angular_positive P p X.2 hw).le
    change 0<X.1 0*X.1 1
    by_contra hnot
    have hmul := mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hnot)
    nlinarith
  · change C2KerrInnerBifurcation.metric P (C2KerrInnerBifurcation.corner p) X X<0 at ht
    rw [C2KerrInnerBifurcation.metric_corner] at ht
    have hc := C2KerrInnerBifurcation.c0_negative P _ (C2KerrInnerBifurcation.radii_positive P).2
      (C2KerrInnerBifurcation.radii_order P) p
    have ha : 0≤C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.center P) p*
        C2GlobalSphere.round p X.2 X.2+
        P.a^2*(1+C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.center P) p)*(axial p X.2)^2 := by
      by_cases hw : X.2=0
      · simp (config := {congrConsts := false}) only [hw,C2GlobalSphere.round,Submodule.coe_zero,inner_zero_left,map_zero,zero_pow (by decide : (2:ℕ)≠0),
          mul_zero,add_zero,le_refl]
      · exact (C2KerrInnerBifurcation.corner_angular_positive P p X.2 hw).le
    change X.1 0*X.1 1<0
    by_contra hnot
    have hmul := mul_nonpos_of_nonpos_of_nonneg hc.le (le_of_not_gt hnot)
    nlinarith

/-- Return 1. ACTUAL ordinary native C2 timelike corner radial force.
Every integer tag, both physical root families, the full sphere and every
full native transverse tangent are included. Affinity is unnecessary:
at the actual critical corner dr=0, so the radial second derivative depends
only on actual velocity. Inner radius has positive second derivative;
outer radius has negative second derivative. No Hessian/force or supplied
coordinate-curve certificate is an input. -/
theorem actual_timelike_corner_radial_force (P : C2KerrCornerAttachment.Parameters)
    (inner : Bool) (k : ℤ) (p : Sphere) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J) (t : ℝ) (ht : t∈J)
    (hpoint : δ t=Sum.inr ((inner,k),p))
    (htimelike : metric P (δ t) (mfderiv 𝓘(ℝ,ℝ) ProductModel δ t 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel δ t 1)<0) :
    HasDerivAt (attachedRadius P ∘ δ) 0 t ∧
      ∃ A : ℝ,HasDerivAt (deriv (attachedRadius P ∘ δ)) A t ∧ (if inner then 0<A else A<0) := by
  let tag : Tag := (inner,k)
  let x0 := (cornerPoint P tag p).val
  let e := parameter P (.corner tag)
  let q := e.symm ∘ δ
  let U := coordinate 0 ∘ q
  let V := coordinate 1 ∘ q
  let lambdaSlope := inverseSlope P inner 0
  have hx0 : x0∈e.source := by rw [parameter_source]; exact (cornerPoint P tag p).property
  have hxp : e x0=Sum.inr (tag,p) := (parameter_apply P (.corner tag) (cornerPoint P tag p)).trans
    (fullChart_corner P tag p)
  have htarget : δ t∈e.target := by rw [hpoint,←hxp]; exact e.map_source hx0
  have hqt : q t=x0 := by
    change e.symm (δ t)=x0
    rw [hpoint,←hxp,e.left_inv hx0]
  have hδC : ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 2 δ t := hδ.contMDiffAt (hJ.mem_nhds ht)
  have hqC : ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 2 q t :=
    ((parameter_inverse_analyticAt P (.corner tag) (δ t) htarget).of_le (by simp)).comp t hδC
  have hUC : ContDiffAt ℝ 2 U t :=
    (((coordinate_analytic 0).contMDiffAt.of_le (by simp)).comp t hqC).contDiffAt
  have hVC : ContDiffAt ℝ 2 V t :=
    (((coordinate_analytic 1).contMDiffAt.of_le (by simp)).comp t hqC).contDiffAt
  have hU0 : U t=0 := by change (q t).1 0=0; rw [hqt]; rfl
  have hV0 : V t=0 := by change (q t).1 1=0; rw [hqt]; rfl
  have hRanalytic := radialInverse_analyticAt P inner x0 (by exact (cornerPoint P tag p).property)
  have hs0 : s x0=0 := by change -((0:ℝ)*0)=0; ring
  have hRC : ContDiffAt ℝ 2 (radialInverse P inner) 0 := by
    rw [hs0] at hRanalytic
    exact hRanalytic.contDiffAt
  have hlambdaSlope : HasDerivAt (radialInverse P inner) lambdaSlope 0 := by
    have h := radialInverse_hasDerivAt P inner x0 (cornerPoint P tag p).property
    simpa (config := {congrConsts := false}) only [hs0] using h
  have hlambdaSlopepos : 0<lambdaSlope := by
    have h := inverseSlope_positive P inner x0 (cornerPoint P tag p).property
    simpa (config := {congrConsts := false}) only [hs0] using h
  have hrGerm : attachedRadius P ∘ δ=ᶠ[𝓝 t]
      (fun u => radialInverse P inner (-(U u*V u))) := by
    filter_upwards [hδC.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget)] with u hu
    exact radius_inverse_return P (.corner tag) (δ u) hu
  have hFirst : HasDerivAt (attachedRadius P ∘ δ) 0 t := by
    have hrad : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t) :=
      (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
    have hd := (hrad.hasMFDerivAt.comp t (hδC.mdifferentiableAt (by norm_num)).hasMFDerivAt).hasFDerivAt.hasDerivAt
    have hc : mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t)=0 := by
      rw [hpoint]
      exact corner_critical P tag p
    simpa (config := {congrConsts := false}) only [hc,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply] using hd
  have hSecond := radial_product_second (radialInverse P inner) U V t lambdaSlope hUC hVC hU0 hV0 hRC hlambdaSlope
  have hSecondActual : HasDerivAt (deriv (attachedRadius P ∘ δ))
      (-2*lambdaSlope*deriv U t*deriv V t) t := hSecond.congr_of_eventuallyEq hrGerm.deriv
  let Y := mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1
  have hUderiv : deriv U t=Y.1 0 := by
    have h := ((coordinate_hasMFDerivAt 0 (q t)).comp t
      (hqC.mdifferentiableAt (by norm_num)).hasMFDerivAt).hasFDerivAt.hasDerivAt
    exact h.deriv
  have hVderiv : deriv V t=Y.1 1 := by
    have h := ((coordinate_hasMFDerivAt 1 (q t)).comp t
      (hqC.mdifferentiableAt (by norm_num)).hasMFDerivAt).hasFDerivAt.hasDerivAt
    exact h.deriv
  have hpush : mfderiv ProductModel ProductModel e x0 Y=mfderiv 𝓘(ℝ,ℝ) ProductModel δ t 1 := by
    have heq : e ∘ q=ᶠ[𝓝 t] δ := by
      filter_upwards [hδC.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget)] with u hu
      exact e.right_inv hu
    rw [←hqt,←mfderiv_comp_apply t
      ((parameter_analyticAt P (.corner tag) (q t) (e.map_target htarget)).mdifferentiableAt (by simp))
      (hqC.mdifferentiableAt (by norm_num)),heq.mfderiv_eq]
    rfl
  have hm := fullCollar_metric_return P tag x0 (cornerPoint P tag p).property Y Y
  rw [hpush,hxp,←hpoint] at hm
  have hlocal : (if inner then C2KerrInnerBifurcation.metric P (angles 0 0,p)
      (actualProductTangentEquiv x0 Y) (actualProductTangentEquiv x0 Y)
    else C2KerrOuterBifurcation.metric P (angles 0 0,p)
      (actualProductTangentEquiv x0 Y) (actualProductTangentEquiv x0 Y))<0 := by
    rw [hm] at htimelike
    exact htimelike
  have huv := timelike_corner_product P inner p (actualProductTangentEquiv x0 Y) hlocal
  have hprod : if inner then deriv U t*deriv V t<0 else 0<deriv U t*deriv V t := by
    simpa (config := {congrConsts := false}) only [hUderiv,hVderiv] using huv
  refine ⟨hFirst,-2*lambdaSlope*deriv U t*deriv V t,hSecondActual,?_⟩
  cases inner
  · change -2*lambdaSlope*deriv U t*deriv V t<0
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hlambdaSlopepos) hprod
    nlinarith
  · change 0< -2*lambdaSlope*deriv U t*deriv V t
    have hp := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) hlambdaSlopepos) hprod
    nlinarith

private theorem no_positive_increasing_point
    (r d : ℝ → ℝ) (base tau : ℝ)
    (hlim : Tendsto r (𝓝[<] tau) (𝓝 0))
    (hr : ∀ t∈Ico base tau,HasDerivAt r (d t) t)
    (hne : ∀ t∈Ico base tau,r t≠0 → d t≠0)
    (t : ℝ) (ht : t∈Ico base tau) (hrt : 0<r t) (hdt : 0<d t) : False := by
  have hgrowth := positive_derivative_right_growth r t (d t) (hr t ht) hdt
  have hright : ∀ᶠ u in 𝓝[>] t,u<tau :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ht.2)
  obtain ⟨s,hs,hsT,hsr⟩ := ((show ∀ᶠ u in 𝓝[>] t,t<u from self_mem_nhdsWithin).and (hright.and hgrowth)).exists
  let m := (s+tau)/2
  have hsm : s< m := by dsimp only [m]; linarith
  have hmT : m<tau := by dsimp only [m]; linarith
  have hlate : ∀ᶠ u in 𝓝[<] tau,u∈Ico m tau := Ico_mem_nhdsLT hmT
  obtain ⟨b,hb,hbr⟩ := (hlate.and (hlim.eventually (Iio_mem_nhds hrt))).exists
  have hsb : s<b := lt_of_lt_of_le hsm hb.1
  have htb : t<b := hs.trans hsb
  have hclosed : Icc t b⊆Ico base tau := fun u hu =>
    ⟨le_trans ht.1 hu.1,lt_of_le_of_lt hu.2 hb.2⟩
  have hcont : ContinuousOn r (Icc t b) := fun u hu => (hr u (hclosed hu)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t,left_mem_Icc.mpr htb.le⟩ hcont
  have hsClosed : s∈Icc t b := ⟨hs.le,hsb.le⟩
  have hsmax : r s≤r x := hmax hsClosed
  have hxt : t<x := lt_of_le_of_ne hx.1 (by intro he; rw [←he] at hsmax; linarith)
  have hxb : x<b := lt_of_le_of_ne hx.2 (by intro he; rw [he] at hsmax; linarith)
  have hlocal : IsLocalMax r x := hmax.isLocalMax (Icc_mem_nhds hxt hxb)
  have hzero : d x=0 := hlocal.hasDerivAt_eq_zero (hr x (hclosed hx))
  have hrx : r x≠0 := ne_of_gt (lt_of_lt_of_le (hrt.trans hsr) hsmax)
  exact hne x (hclosed hx) hrx hzero

/-- Return 2. Genuine finite-left scalar turning return, INCLUDING base.
Ordinary derivatives earn all continuity. No nonnegative branch can stick
at, revisit, or accumulate at zero: every point is positive with negative
actual derivative. In the outer-root application use r=h-r_actual and
d=-r_actual'. P5411 must earn these scalar inputs on its actual curve. -/
theorem nonnegative_simple_turning_no_contact
    (r d : ℝ → ℝ) (base tau : ℝ) (hbt : base<tau)
    (hnonneg : ∀ t∈Ico base tau,0≤r t)
    (hlim : Tendsto r (𝓝[<] tau) (𝓝 0))
    (hr : ∀ t∈Ico base tau,HasDerivAt r (d t) t)
    (hne : ∀ t∈Ico base tau,r t≠0 → d t≠0)
    (hturn : ∀ t∈Ico base tau,r t=0 → ∃ a : ℝ,HasDerivAt d a t ∧ 0<a) :
    ∀ t∈Ico base tau,0<r t ∧ d t<0 := by
  have hdnonpos : ∀ t∈Ico base tau,d t≤0 := by
    intro t ht
    by_contra hnot
    have hdt : 0<d t := lt_of_not_ge hnot
    by_cases hz : r t=0
    · obtain ⟨a,hda,ha⟩ := hturn t ht hz
      have hdnear : ∀ᶠ u in 𝓝[>] t,0<d u :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (hda.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hdt))
      have hrnear := positive_derivative_right_growth r t (d t) (hr t ht) hdt
      have hright : ∀ᶠ u in 𝓝[>] t,u<tau :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ht.2)
      obtain ⟨u,htu,huT,hdu,hru⟩ :=
        ((show ∀ᶠ u in 𝓝[>] t,t<u from self_mem_nhdsWithin).and (hright.and (hdnear.and hrnear))).exists
      exact no_positive_increasing_point r d base tau hlim hr hne u
        ⟨le_trans ht.1 htu.le,huT⟩ (by simpa (config := {congrConsts := false}) only [hz] using hru) hdu
    · exact no_positive_increasing_point r d base tau hlim hr hne t ht
        (lt_of_le_of_ne (hnonneg t ht) (Ne.symm hz)) hdt
  have hanti : AntitoneOn r (Ico base tau) :=
    antitoneOn_of_deriv_nonpos (convex_Ico base tau)
      (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hr t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hr t (interior_subset ht)).deriv]; exact hdnonpos t (interior_subset ht))
  have hnozero : ∀ t∈Ico base tau,r t≠0 := by
    intro t ht hz
    have hzero : ∀ u∈Ioo t tau,r u=0 := by
      intro u hu
      have huS : u∈Ico base tau := ⟨le_trans ht.1 hu.1.le,hu.2⟩
      have hle := hanti ht huS hu.1.le
      rw [hz] at hle
      exact le_antisymm hle (hnonneg u huS)
    have hdzero : ∀ u∈Ioo t tau,d u=0 := by
      intro u hu
      have huS : u∈Ico base tau := ⟨le_trans ht.1 hu.1.le,hu.2⟩
      have hrgerm : r=ᶠ[𝓝 u] (fun _ => (0:ℝ)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hzero
      calc
        d u=deriv r u := (hr u huS).deriv.symm
        _ = deriv (fun _ : ℝ => (0:ℝ)) u := hrgerm.deriv_eq
        _ = 0 := deriv_const u 0
    let u := (t+tau)/2
    have hu : u∈Ioo t tau := by dsimp only [u]; constructor <;> linarith [ht.2]
    have huS : u∈Ico base tau := ⟨le_trans ht.1 hu.1.le,hu.2⟩
    obtain ⟨a,hda,ha⟩ := hturn u huS (hzero u hu)
    have hdgerm : d=ᶠ[𝓝 u] (fun _ => (0:ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hdzero
    have hd0 : HasDerivAt d 0 u := (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hdgerm
    have ha0 : a=0 := hda.unique hd0
    exact (ne_of_gt ha) ha0
  intro t ht
  exact ⟨lt_of_le_of_ne (hnonneg t ht) (Ne.symm (hnozero t ht)),
    lt_of_le_of_ne (hdnonpos t ht) (hne t ht (hnozero t ht))⟩

end SixBirdsQGGR.Continuum.C2CriticalCornerTurning
end
