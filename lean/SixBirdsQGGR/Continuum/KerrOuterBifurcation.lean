import SixBirdsQGGR.Continuum.KerrHorizonTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic


/-! P5056 SOURCE ONLY: actual outer subextremal Kerr bifurcation collar.
Root owns all compilation and exported-axiom qualification. No target,
inverse, regularity, or metric return is an assumed structure field.
The only record fields below are physical parameters and their inequalities.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrOuterBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition

structure Parameters where
  M : ℝ
  a : ℝ
  hM : 0 < M
  ha : a≠0
  hsub : a^2 < M^2

variable (P : Parameters)
def outer : ℝ := rp P.M P.a
def inner : ℝ := rm P.M P.a
def R (r : ℝ) : ℝ := r^2+P.a^2
def kappa : ℝ := (outer P-inner P)/(2*R P (outer P))
def omega : ℝ := P.a/R P (outer P)
def Sigma (r : ℝ) (p : Sphere) : ℝ := r^2+P.a^2*(p:E3) 2^2
def HH (r : ℝ) (p : Sphere) : ℝ := 2*P.M*r/Sigma P r p

theorem radii_positive : 0 < inner P ∧ 0 < outer P :=
  C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub
theorem radii_order : inner P < outer P :=
  C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
theorem R_positive (r : ℝ) : 0 < R P r := by
  unfold R
  nlinarith [sq_nonneg r,sq_pos_of_ne_zero P.ha]
theorem kappa_positive : 0 < kappa P :=
  div_pos (sub_pos.mpr (radii_order P)) (mul_pos (by norm_num) (R_positive P _))
theorem outer_R : R P (outer P)=2*P.M*outer P := by
  have hs := root_sum P.M P.a
  have hp := root_product P.M P.a P.hsub
  unfold R outer at *
  linear_combination (rp P.M P.a)*hs-hp

def E (r : ℝ) : ℝ :=
  Real.exp (2*kappa P*r-inner P/outer P*Real.log (r-inner P))
def radialF (r : ℝ) : ℝ := (r-outer P)*E P r
/-- A−Ωr* with the singular outer logarithm CANCELLED exactly. -/
def regularRotation (r : ℝ) : ℝ :=
  -omega P*r-2*P.M*omega P*Real.log (r-inner P)

theorem E_positive (r : ℝ) : 0 < E P r := Real.exp_pos _
@[simp] theorem radialF_outer : radialF P (outer P)=0 := by simp (config := {congrConsts := false}) [radialF]

theorem E_analytic (r : ℝ) (hr : inner P < r) : AnalyticAt ℝ (E P) r := by
  have hl : AnalyticAt ℝ (fun t : ℝ => Real.log (t-inner P)) r :=
    (analyticAt_id.sub analyticAt_const).log (sub_pos.mpr hr)
  exact ((analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul hl)).rexp'

theorem radialF_analytic_outer : AnalyticAt ℝ (radialF P) (outer P) :=
  (analyticAt_id.sub analyticAt_const).mul (E_analytic P _ (radii_order P))

theorem radialF_derivative_outer :
    HasDerivAt (radialF P) (E P (outer P)) (outer P) := by
  have h := ((hasDerivAt_id (outer P)).sub_const (outer P)).mul
    (E_analytic P _ (radii_order P)).differentiableAt.hasDerivAt
  simpa (config := {congrConsts := false}) [radialF] using h

theorem radialF_deriv_ne : deriv (radialF P) (outer P)≠0 := by
  rw [(radialF_derivative_outer P).deriv]
  exact ne_of_gt (E_positive P _)

/-- ACTUAL IFT inverse, not a field supplied by a caller. -/
def radius : ℝ → ℝ :=
  (radialF_analytic_outer P).hasStrictDerivAt.localInverse
    (radialF P) (deriv (radialF P) (outer P)) (outer P) (radialF_deriv_ne P)

theorem radius_zero : radius P 0=outer P := by
  have h := (HasStrictDerivAt.eventually_left_inverse
    (radialF_analytic_outer P).hasStrictDerivAt (radialF_deriv_ne P)).self_of_nhds
  simpa (config := {congrConsts := false}) [radius] using h

theorem radius_analytic_zero : AnalyticAt ℝ (radius P) 0 := by
  simpa (config := {congrConsts := false}) [radius] using (radialF_analytic_outer P).analyticAt_localInverse (radialF_deriv_ne P)

theorem radius_right_eventually : ∀ᶠ s in 𝓝 (0:ℝ),radialF P (radius P s)=s := by
  simpa (config := {congrConsts := false}) [radius] using HasStrictDerivAt.eventually_right_inverse
    (radialF_analytic_outer P).hasStrictDerivAt (radialF_deriv_ne P)

/-- A derived, nonempty analytic inverse collar. No target law is a field. -/
theorem exists_inverse_collar : ∃ ε : ℝ,0 < ε ∧ ∀ s : ℝ,|s| < ε →
    radialF P (radius P s)=s ∧ inner P < radius P s ∧ AnalyticAt ℝ (radius P) s := by
  have hcont := (radius_analytic_zero P).continuousAt
  have hpos : ∀ᶠ s in 𝓝 (0:ℝ),inner P < radius P s := by
    apply hcont.tendsto.eventually
    apply Ioi_mem_nhds
    rw [radius_zero]
    exact radii_order P
  have he := (radius_right_eventually P).and (hpos.and (radius_analytic_zero P).eventually_analyticAt)
  rcases Metric.eventually_nhds_iff.mp he with ⟨ε,hε,hall⟩
  exact ⟨ε,hε,fun s hs => hall (by simpa (config := {congrConsts := false}) [Real.dist_eq] using hs)⟩

def collarSize : ℝ := Classical.choose (exists_inverse_collar P)
theorem collarSize_positive : 0 < collarSize P := (Classical.choose_spec (exists_inverse_collar P)).1

theorem radius_collar (s : ℝ) (hs : |s| < collarSize P) :
    radialF P (radius P s)=s ∧ inner P < radius P s ∧ AnalyticAt ℝ (radius P) s :=
  (Classical.choose_spec (exists_inverse_collar P)).2 s hs

/-- U,V times the ACTUAL entire sphere. All axes and the corner are included. -/
abbrev KSpace := Space
def productS (x : KSpace) : ℝ := -(x.1 0*x.1 1)
def collar : Set KSpace := {x | |productS x| < collarSize P}
def rr (x : KSpace) : ℝ := radius P (productS x)
def corner (p : Sphere) : KSpace := (angles 0 0,p)
@[simp] theorem rr_corner (p : Sphere) : rr P (corner p)=outer P := by
  simp (config := {congrConsts := false}) [rr,corner,productS,angles,radius_zero]
theorem corner_mem (p : Sphere) : corner p∈collar P := by
  simpa (config := {congrConsts := false}) [collar,corner,productS,angles] using collarSize_positive P

theorem collar_open : IsOpen (collar P) := by
  have h0 : Continuous (fun x : KSpace => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : KSpace => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  exact isOpen_lt (h0.mul h1).neg.abs continuous_const

theorem corner_embedding_analytic : ContMDiff (𝓡 2) ProductModel ω corner :=
  contMDiff_const.prodMk contMDiff_id

theorem corner_embedding_injective : Function.Injective corner := by
  intro p q h
  exact congrArg Prod.snd h

theorem rr_positive (x : KSpace) (hx : x∈collar P) : 0 < rr P x :=
  lt_trans (radii_positive P).1 (radius_collar P _ hx).2.1

theorem radial_relation (x : KSpace) (hx : x∈collar P) :
    (rr P x-outer P)*E P (rr P x)= -(x.1 0*x.1 1) :=
  (radius_collar P _ hx).1

theorem Sigma_positive (r : ℝ) (hr : 0 < r) (p : Sphere) : 0 < Sigma P r p := by
  unfold Sigma
  nlinarith [sq_pos_of_pos hr,mul_nonneg (sq_nonneg P.a) (sq_nonneg ((p:E3) 2))]

/- All coefficients below are already divided by the removable (r−outer)
factors. NONE divides by U,V,r−outer,Delta or sin(latitude). -/
def L (p : Sphere) : ℝ := 1-P.a*omega P*q p
def b1 (r : ℝ) : ℝ := -omega P*(r+outer P)
def W1 (r : ℝ) (p : Sphere) : ℝ :=
  (P.a*(r-inner P)*L P p-R P r*b1 P r)/Sigma P r p
def J2 (r : ℝ) (p : Sphere) : ℝ := q p/Sigma P r p*
  ((b1 P r)^2-P.a*b1 P r*(r-inner P)*(Sigma P r p+R P r*L P p)/(R P r)^2)
def c0 (r : ℝ) (p : Sphere) : ℝ :=
  Sigma P r p*(r-inner P)/(2*(kappa P)^2*(R P r)^2*E P r)
def aa (r : ℝ) (p : Sphere) : ℝ := J2 P r p/(4*(kappa P)^2*(E P r)^2)
def cc (r : ℝ) (p : Sphere) : ℝ := W1 P r p/(2*kappa P*E P r)
def eta (x : KSpace) (X : C2GlobalSphere.Fiber x) : ℝ := x.1 1*X.1 0-x.1 0*X.1 1

/-- Independent REGULAR extended bilinear metric on the actual full sphere. -/
def metric (x : KSpace) (X Y : C2GlobalSphere.Fiber x) : ℝ :=
  -c0 P (rr P x) x.2*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
    aa P (rr P x) x.2*eta x X*eta x Y+
    cc P (rr P x) x.2*(eta x X*axial x.2 Y.2+axial x.2 X.2*eta x Y)+
    Sigma P (rr P x) x.2*C2GlobalSphere.round x.2 X.2 Y.2+
    P.a^2*(1+HH P (rr P x) x.2)*axial x.2 X.2*axial x.2 Y.2

theorem c0_positive (r : ℝ) (hr : inner P < r) (p : Sphere) : 0 < c0 P r p := by
  have hr0 := lt_trans (radii_positive P).1 hr
  exact div_pos (mul_pos (Sigma_positive P r hr0 p) (sub_pos.mpr hr))
    (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (kappa_positive P)))
      (sq_pos_of_pos (R_positive P r))) (E_positive P r))

theorem metric_corner (p : Sphere) (X Y : C2GlobalSphere.Fiber (corner p)) :
    metric P (corner p) X Y=
      -c0 P (outer P) p*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
      Sigma P (outer P) p*C2GlobalSphere.round p X.2 Y.2+
      P.a^2*(1+HH P (outer P) p)*axial p X.2*axial p Y.2 := by
  simp only [metric,rr_corner]
  simp (config := {congrConsts := false}) [eta,corner,angles]

theorem corner_angular_positive (p : Sphere) (w : Tangent p) (hw : w≠0) :
    0 < Sigma P (outer P) p*C2GlobalSphere.round p w w+
      P.a^2*(1+HH P (outer P) p)*(axial p w)^2 := by
  have hSigma := Sigma_positive P _ (radii_positive P).2 p
  have hH : 0 < HH P (outer P) p := div_pos
    (mul_pos (mul_pos (by norm_num) P.hM) (radii_positive P).2) hSigma
  rw [round_positive]
  have hn : 0<‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hp := mul_pos hSigma hn
  have ha : 0 ≤ P.a^2*(1+HH P (outer P) p)*(axial p w)^2 := by positivity
  linarith

/-- Actual corner nondegeneracy, with EVERY whole-sphere tangent tested. -/
theorem corner_nondegenerate (p : Sphere) (X : C2GlobalSphere.Fiber (corner p))
    (hX : ∀ Y,metric P (corner p) X Y=0) : X=0 := by
  have hc := ne_of_gt (c0_positive P _ (radii_order P) p)
  have hu := hX (angles 0 1,0)
  have hv := hX (angles 1 0,0)
  rw [metric_corner] at hu hv
  have hx0 : X.1 0=0 := by
    simpa (config := {congrConsts := false}) [angles,C2GlobalSphere.round,hc] using hu
  have hx1 : X.1 1=0 := by
    simpa (config := {congrConsts := false}) [angles,C2GlobalSphere.round,hc] using hv
  have hw : X.2=0 := by
    by_contra hw
    have h := corner_angular_positive P p X.2 hw
    have hz := hX (0,X.2)
    rw [metric_corner] at hz
    simp (config := {congrConsts := false}) only [hx0,hx1,zero_mul,mul_zero,zero_add,add_zero] at hz
    nlinarith
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [hx0,hx1]
  · exact hw

theorem corner_timelike (p : Sphere) :
    metric P (corner p) (angles 1 1,0) (angles 1 1,0) < 0 := by
  rw [metric_corner]
  have hc := c0_positive P _ (radii_order P) p
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  linarith

theorem corner_spacelike_radial (p : Sphere) :
    0 < metric P (corner p) (angles 1 (-1),0) (angles 1 (-1),0) := by
  rw [metric_corner]
  have hc := c0_positive P _ (radii_order P) p
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  linarith

/-- The two actual null branches include their intersection; their metric
normality is derived from the regular metric, not from a horizon label. -/
theorem axisU_metric_normal (x : KSpace) (hx : x.1 0=0) (Y : C2GlobalSphere.Fiber x) :
    metric P x (angles 0 1,0) Y= -c0 P (outer P) x.2*Y.1 0 := by
  have hr : rr P x=outer P := by simp (config := {congrConsts := false}) [rr,productS,hx,radius_zero]
  simp (config := {congrConsts := false}) [metric,eta,hx,hr,angles,C2GlobalSphere.round]

theorem axisV_metric_normal (x : KSpace) (hx : x.1 1=0) (Y : C2GlobalSphere.Fiber x) :
    metric P x (angles 1 0,0) Y= -c0 P (outer P) x.2*Y.1 1 := by
  have hr : rr P x=outer P := by simp (config := {congrConsts := false}) [rr,productS,hx,radius_zero]
  simp (config := {congrConsts := false}) [metric,eta,hx,hr,angles,C2GlobalSphere.round]

theorem axisU_null (x : KSpace) (hx : x.1 0=0) :
    metric P x (angles 0 1,0) (angles 0 1,0)=0 := by
  rw [axisU_metric_normal P x hx]
  simp (config := {congrConsts := false}) [angles]

theorem axisV_null (x : KSpace) (hx : x.1 1=0) :
    metric P x (angles 1 0,0) (angles 1 0,0)=0 := by
  rw [axisV_metric_normal P x hx]
  simp (config := {congrConsts := false}) [angles]

/-- Actual local stationary boost, whose fixed set is the whole corner S². -/
def boost (t : ℝ) (x : KSpace) : KSpace :=
  (angles (Real.exp (-kappa P*t)*x.1 0) (Real.exp (kappa P*t)*x.1 1),x.2)
def boostTangent (t : ℝ) (x : KSpace) (X : C2GlobalSphere.Fiber x) : C2GlobalSphere.Fiber (boost P t x) :=
  (angles (Real.exp (-kappa P*t)*X.1 0) (Real.exp (kappa P*t)*X.1 1),X.2)
def boostGenerator (x : KSpace) : C2GlobalSphere.Fiber x :=
  (angles (-kappa P*x.1 0) (kappa P*x.1 1),0)

theorem boost_exps (t : ℝ) : Real.exp (-kappa P*t)*Real.exp (kappa P*t)=1 := by
  rw [←Real.exp_add]
  convert Real.exp_zero using 1 <;> ring

theorem boost_s (t : ℝ) (x : KSpace) : productS (boost P t x)=productS x := by
  unfold productS boost
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  calc
    _ = -(Real.exp (-kappa P*t)*Real.exp (kappa P*t))*(x.1 0*x.1 1) := by ring
    _ = _ := by rw [boost_exps]; ring

theorem boost_eta (t : ℝ) (x : KSpace) (X : C2GlobalSphere.Fiber x) :
    eta (boost P t x) (boostTangent P t x X)=eta x X := by
  unfold eta boost boostTangent
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  calc
    _ = (Real.exp (-kappa P*t)*Real.exp (kappa P*t))*(x.1 1*X.1 0-x.1 0*X.1 1) := by ring
    _ = _ := by rw [boost_exps]; ring

theorem boost_metric (t : ℝ) (x : KSpace) (X Y : C2GlobalSphere.Fiber x) :
    metric P (boost P t x) (boostTangent P t x X) (boostTangent P t x Y)=metric P x X Y := by
  have hr : rr P (boost P t x)=rr P x := by unfold rr; rw [boost_s]
  unfold metric
  rw [hr,boost_eta,boost_eta]
  simp (config := {congrConsts := false}) only [boost,boostTangent,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  have he := boost_exps P t
  linear_combination -(c0 P (rr P x) x.2)*(X.1 0*Y.1 1+X.1 1*Y.1 0)*he

theorem generator_zero_iff (x : KSpace) : boostGenerator P x=0 ↔ x.1 0=0 ∧ x.1 1=0 := by
  have hk := ne_of_gt (kappa_positive P)
  constructor
  · intro hx
    have h0 := congrArg (fun X : C2GlobalSphere.Fiber x => X.1 0) hx
    have h1 := congrArg (fun X : C2GlobalSphere.Fiber x => X.1 1) hx
    simp (config := {congrConsts := false}) [boostGenerator,angles,hk] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    simp (config := {congrConsts := false}) [boostGenerator,h0,h1,Null.angles_zero]

end SixBirdsQGGR.Continuum.C2KerrOuterBifurcation

end


/-! P5056 SOURCE ONLY. Derived radius differential, ACTUAL whole-sphere EF
maps and differentials, and independent metric return. Never compiled here. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrOuterBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual
variable (P : Parameters)

theorem E_derivative (r : ℝ) (hr : inner P < r) :
    HasDerivAt (E P) (E P r*(2*kappa P-inner P/(outer P*(r-inner P)))) r := by
  have hl := ((hasDerivAt_id r).sub_const (inner P)).log (ne_of_gt (sub_pos.mpr hr))
  have h : HasDerivAt (E P)
      (E P r*(2*kappa P-(inner P/outer P)*(1/(r-inner P)))) r := by
    simpa only [E,id_eq,Pi.sub_apply,mul_one] using
      (((hasDerivAt_id r).const_mul (2*kappa P)).sub
        (hl.const_mul (inner P/outer P))).exp
  convert h using 1
  congr 1 <;>
    field_simp [ne_of_gt (radii_positive P).2,ne_of_gt (sub_pos.mpr hr)] <;> ring

theorem radialF_derivative (r : ℝ) (hr : inner P < r) :
    HasDerivAt (radialF P) (2*kappa P*R P r*E P r/(r-inner P)) r := by
  have h := ((hasDerivAt_id r).sub_const (outer P)).mul (E_derivative P r hr)
  simp only [id_eq] at h
  convert h using 1 <;> try rfl
  have hp : P.a^2=outer P*inner P := (root_product P.M P.a P.hsub).symm
  have hRh : (outer P)^2+P.a^2 ≠ 0 := ne_of_gt (R_positive P (outer P))
  have hsum : outer P+inner P ≠ 0 :=
    ne_of_gt (add_pos (radii_positive P).2 (radii_positive P).1)
  unfold kappa R
  rw [hp] at hRh ⊢
  field_simp [hRh,hsum,ne_of_gt (radii_positive P).2,ne_of_gt (sub_pos.mpr hr)]
  <;> ring

theorem radius_derivative (s : ℝ) (hs : |s| < collarSize P) :
    HasDerivAt (radius P)
      ((radius P s-inner P)/(2*kappa P*R P (radius P s)*E P (radius P s))) s := by
  have hc := radius_collar P s hs
  have hR := hc.2.2.differentiableAt.hasDerivAt
  have hF := (radialF_derivative P _ hc.2.1).comp s hR
  have heq : (fun t : ℝ => radialF P (radius P t))=ᶠ[𝓝 s] id := by
    have hn : ∀ᶠ t in 𝓝 s,|t| < collarSize P :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [hn] with t ht
    exact (radius_collar P t ht).1
  have hprod := (hF.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id s)
  have hn : 2*kappa P*R P (radius P s)*E P (radius P s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ne_of_gt (kappa_positive P))) (ne_of_gt (R_positive P _))) (ne_of_gt (E_positive P _))
  field_simp [ne_of_gt (sub_pos.mpr hc.2.1)] at hprod
  have hder : deriv (radius P) s=
      (radius P s-inner P)/(2*kappa P*R P (radius P s)*E P (radius P s)) := by
    apply (eq_div_iff hn).mpr
    nlinarith [hprod]
  rw [←hder]
  exact hR

theorem regularRotation_derivative (r : ℝ) (hr : inner P < r) :
    HasDerivAt (regularRotation P) (b1 P r/(r-inner P)) r := by
  have hl := ((hasDerivAt_id r).sub_const (inner P)).log (ne_of_gt (sub_pos.mpr hr))
  simp only [id_eq] at hl
  have hs : 2*P.M=outer P+inner P := (root_sum P.M P.a).symm
  convert ((hasDerivAt_id r).const_mul (-omega P)).sub (hl.const_mul (2*P.M*omega P)) using 1 <;>
    try rfl
  unfold b1
  rw [hs]
  field_simp [ne_of_gt (sub_pos.mpr hr)]
  <;> ring

/-- Bool=true is ingoing, Bool=false outgoing. This is finite branch data,
not a record assuming the EF or extended metric return. -/
def esign (incoming : Bool) : ℝ := if incoming then 1 else -1
def ecoord (incoming : Bool) (z : E2) : ℝ := if incoming then z 1 else z 0
def sCoord (z : E2) : ℝ := -(z 0*z 1)
def efTime (incoming : Bool) (z : E2) : ℝ := esign incoming/kappa P*Real.log (ecoord incoming z)
def efRadius (z : E2) : ℝ := radius P (sCoord z)
def efPhase (incoming : Bool) (z : E2) : ℝ :=
  omega P*efTime P incoming z+esign incoming*regularRotation P (efRadius P z)
def efPoint (incoming : Bool) (x : Space) : Space :=
  (angles (efTime P incoming x.1) (rr P x),sphereRotate (efPhase P incoming x.1) x.2)
def efAmbient (incoming : Bool) (X : Ambient) : Ambient :=
  (angles (efTime P incoming X.1) (efRadius P X.1),rotate (efPhase P incoming X.1) X.2)
def efOverlap (incoming : Bool) : Set Space :=
  {x | x∈collar P ∧ ecoord incoming x.1≠0}
def dr (z dz : E2) : ℝ :=
  -(efRadius P z-inner P)*(z 1*dz 0+z 0*dz 1)/
    (2*kappa P*R P (efRadius P z)*E P (efRadius P z))
def dt (incoming : Bool) (z dz : E2) : ℝ :=
  esign incoming*ecoord incoming dz/(kappa P*ecoord incoming z)
def dphase (incoming : Bool) (z dz : E2) : ℝ :=
  omega P*dt P incoming z dz+esign incoming*b1 P (efRadius P z)/(efRadius P z-inner P)*dr P z dz

def efTangent (incoming : Bool) (x : Space) (X : C2GlobalSphere.Fiber x) : C2GlobalSphere.Fiber (efPoint P incoming x) :=
  (angles (dt P incoming x.1 X.1) (dr P x.1 X.1),
    tangentRotate (efPhase P incoming x.1) x.2
      (X.2+dphase P incoming x.1 X.1 • axialVector x.2))
def efAmbientDirection (incoming : Bool) (X W : Ambient) : Ambient :=
  (angles (dt P incoming X.1 W.1) (dr P X.1 W.1),
    rotate (efPhase P incoming X.1)
      (W.2+dphase P incoming X.1 W.1 • vec3 (-X.2 1) (X.2 0) 0))

theorem efRadius_analytic (z : E2) (hz : |sCoord z| < collarSize P) :
    AnalyticAt ℝ (efRadius P) z := by
  apply (radius_collar P _ hz).2.2.comp
  exact ((angleProj 0).analyticAt z |>.mul ((angleProj 1).analyticAt z)).neg

theorem efTime_smoothAt (incoming : Bool) (z : E2) (hz : ecoord incoming z≠0) :
    ContDiffAt ℝ ∞ (efTime P incoming) z := by
  have hc : ContDiffAt ℝ ∞ (ecoord incoming) z := by
    cases incoming <;> exact (angleProj _).contDiff.contDiffAt
  exact contDiffAt_const.mul (hc.log hz)

theorem regularRotation_analytic (r : ℝ) (hr : inner P < r) :
    AnalyticAt ℝ (regularRotation P) r := by
  exact (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul
    ((analyticAt_id.sub analyticAt_const).log (sub_pos.mpr hr)))

theorem efPhase_smoothAt (incoming : Bool) (z : E2)
    (hz : |sCoord z| < collarSize P) (hc : ecoord incoming z≠0) :
    ContDiffAt ℝ ∞ (efPhase P incoming) z := by
  have hr := (efRadius_analytic P z hz).contDiffAt (n:=∞)
  have hf := ((regularRotation_analytic P _ (radius_collar P _ hz).2.1).contDiffAt (n:=∞)).comp z hr
  exact (contDiffAt_const.mul (efTime_smoothAt P incoming z hc)).add (contDiffAt_const.mul hf)

theorem efPoint_smoothAt (incoming : Bool) (x : Space) (hx : x∈efOverlap P incoming) :
    ContMDiffAt ProductModel ProductModel ∞ (efPoint P incoming) x := by
  have ht : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ∞
      (fun y : Space => efTime P incoming y.1) x :=
    (efTime_smoothAt P incoming x.1 hx.2).contMDiffAt.comp
      (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have hr : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ∞
      (fun y : Space => efRadius P y.1) x :=
    ((efRadius_analytic P x.1 hx.1).contDiffAt (n := ∞)).contMDiffAt.comp
      (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have hvec : ContMDiffAt ProductModel 𝓘(ℝ,E2) ∞
      (fun y : Space => angles (efTime P incoming y.1) (efRadius P y.1)) x := by
    apply toE2.contMDiff.contMDiffAt.comp x
    apply contMDiffAt_pi_space.mpr
    intro i; fin_cases i <;> assumption
  have hθ : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ∞
      (fun y : Space => efPhase P incoming y.1) x :=
    (efPhase_smoothAt P incoming x.1 hx.1 hx.2).contMDiffAt.comp
      (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  exact hvec.prodMk (sphereAction_smooth.contMDiffAt.comp
    (f := fun y : Space => (efPhase P incoming y.1,y.2)) x
    (hθ.prodMk contMDiff_snd.contMDiffAt))

theorem efAmbient_smoothAt (incoming : Bool) (X : Ambient)
    (hs : |sCoord X.1| < collarSize P) (hc : ecoord incoming X.1≠0) :
    ContDiffAt ℝ ∞ (efAmbient P incoming) X := by
  have hf : ContDiffAt ℝ ∞ (fun Y : Ambient => Y.1) X := contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun Y : Ambient => efTime P incoming Y.1) X :=
    (efTime_smoothAt P incoming X.1 hc).comp (f := fun Y : Ambient => Y.1) X hf
  have hr : ContDiffAt ℝ ∞ (fun Y : Ambient => efRadius P Y.1) X :=
    ((efRadius_analytic P X.1 hs).contDiffAt (n := ∞)).comp (f := fun Y : Ambient => Y.1) X hf
  have hθ : ContDiffAt ℝ ∞ (fun Y : Ambient => efPhase P incoming Y.1) X :=
    (efPhase_smoothAt P incoming X.1 hs hc).comp (f := fun Y : Ambient => Y.1) X hf
  have hv : ContDiffAt ℝ ∞ (fun Y : Ambient => angles (efTime P incoming Y.1) (efRadius P Y.1)) X := by
    apply toE2.contDiff.contDiffAt.comp X
    apply contDiffAt_pi.mpr
    intro i; fin_cases i <;> assumption
  have hrot : ContDiffAt ℝ ∞ rotationAmbient (efPhase P incoming X.1,X.2) :=
    rotationAmbient_smooth.contDiffAt
  have hang : ContDiffAt ℝ ∞ (fun Y : Ambient => rotate (efPhase P incoming Y.1) Y.2) X :=
    hrot.comp (f := fun Y : Ambient => (efPhase P incoming Y.1,Y.2)) X
      (hθ.prodMk contDiffAt_snd)
  exact hv.prodMk hang

/-- The derived affine-line differential; all primitive derivatives above
are earned from the chosen inverse, not supplied by callers. -/
theorem efAmbient_line_derivative (incoming : Bool) (X W : Ambient)
    (hs : |sCoord X.1| < collarSize P) (hc : ecoord incoming X.1≠0) :
    HasDerivAt (fun t : ℝ => efAmbient P incoming (X+t • W))
      (efAmbientDirection P incoming X W) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (X+t • W).1 0) (W.1 0) 0 := by
    change HasDerivAt (fun t : ℝ => X.1 0+t*W.1 0) (W.1 0) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 0)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (W.1 0))
  have h1 : HasDerivAt (fun t : ℝ => (X+t • W).1 1) (W.1 1) 0 := by
    change HasDerivAt (fun t : ℝ => X.1 1+t*W.1 1) (W.1 1) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 1)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (W.1 1))
  have hp (i : Fin 3) : HasDerivAt (fun t : ℝ => (X+t • W).2 i) (W.2 i) 0 := by
    change HasDerivAt (fun t : ℝ => X.2 i+t*W.2 i) (W.2 i) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.2 i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (W.2 i))
  have hS := (h0.mul h1).neg
  have hs0 : |sCoord (X+(0:ℝ) • W).1| < collarSize P := by simpa (config := {congrConsts := false}) using hs
  have hR0 := (radius_derivative P _ hs0).comp 0 hS
  have hR : HasDerivAt (fun t : ℝ => efRadius P (X+t • W).1) (dr P X.1 W.1) 0 := by
    convert hR0 using 1 <;> simp (config := {congrConsts := false}) [efRadius,sCoord,dr] <;> ring
  have hC : HasDerivAt (fun t : ℝ => ecoord incoming (X+t • W).1)
      (ecoord incoming W.1) 0 := by cases incoming <;> assumption
  have hT0 := (hC.log (by simpa (config := {congrConsts := false}) using hc)).const_mul (esign incoming/kappa P)
  have hT : HasDerivAt (fun t : ℝ => efTime P incoming (X+t • W).1)
      (dt P incoming X.1 W.1) 0 := by
    convert hT0 using 1 <;> simp (config := {congrConsts := false}) [efTime,dt] <;> ring
  have hF := (regularRotation_derivative P (efRadius P (X+(0:ℝ) • W).1)
    (radius_collar P _ hs0).2.1).comp 0 hR
  have hθ0 := (hT.const_mul (omega P)).add (hF.const_mul (esign incoming))
  have hθ : HasDerivAt (fun t : ℝ => efPhase P incoming (X+t • W).1)
      (dphase P incoming X.1 W.1) 0 := by
    convert hθ0 using 1 <;> simp (config := {congrConsts := false}) [efPhase,dphase] <;> ring
  have hang := rotate_curve_derivative (fun t : ℝ => efPhase P incoming (X+t • W).1)
    (fun t : ℝ => (X+t • W).2) 0 (dphase P incoming X.1 W.1) W.2 hθ hp
  have hrad := hasDerivAt_angles _ _ _ _ 0 hT hR
  simpa (config := {congrConsts := false}) [efAmbient,efAmbientDirection] using hrad.prodMk hang

theorem efAmbient_fderiv (incoming : Bool) (X W : Ambient)
    (hs : |sCoord X.1| < collarSize P) (hc : ecoord incoming X.1≠0) :
    fderiv ℝ (efAmbient P incoming) X W=efAmbientDirection P incoming X W := by
  have hline : HasDerivAt (fun t : ℝ => X+t • W) W 0 := by
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) X).add ((hasDerivAt_id (0:ℝ)).smul_const W)
  have hF : HasFDerivAt (efAmbient P incoming) (fderiv ℝ (efAmbient P incoming) X) (X+(0:ℝ) • W) := by
    simpa (config := {congrConsts := false}) using ((efAmbient_smoothAt P incoming X hs hc).differentiableAt (by simp)).hasFDerivAt
  have hauto : HasDerivAt (fun t : ℝ => efAmbient P incoming (X+t • W))
      (fderiv ℝ (efAmbient P incoming) X W) 0 := by
    simpa only [Function.comp_def] using hF.comp_hasDerivAt 0 hline
  exact hauto.unique (efAmbient_line_derivative P incoming X W hs hc)

/-- Actual native product-manifold EF differential, including on the
nonzero horizon axis. The commuting-square argument uses genuine inclusion. -/
theorem efPoint_actual_mfderiv (incoming : Bool) (x : Space) (hx : x∈efOverlap P incoming)
    (X : TangentSpace ProductModel x) :
    actualProductTangentEquiv (efPoint P incoming x)
      (mfderiv ProductModel ProductModel (efPoint P incoming) x X)=
      efTangent P incoming x (actualProductTangentEquiv x X) := by
  have hΦ := (efPoint_smoothAt P incoming x hx).mdifferentiableAt (by simp)
  have hF := ((efAmbient_smoothAt P incoming (nativeEmbed x) hx.1 hx.2).differentiableAt (by simp)).mdifferentiableAt
  have hcomm : nativeEmbed ∘ efPoint P incoming=efAmbient P incoming ∘ nativeEmbed := rfl
  apply fiberEmbed_injective (efPoint P incoming x)
  calc
    fiberEmbed (efPoint P incoming x) (actualProductTangentEquiv (efPoint P incoming x)
      (mfderiv ProductModel ProductModel (efPoint P incoming) x X)) =
        mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed (efPoint P incoming x)
          (mfderiv ProductModel ProductModel (efPoint P incoming) x X) :=
      (nativeEmbed_actual_derivative _ _).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (nativeEmbed ∘ efPoint P incoming) x X :=
      (mfderiv_comp_apply x (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hΦ X).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (efAmbient P incoming ∘ nativeEmbed) x X := by rw [hcomm]
    _ = mfderiv 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) (efAmbient P incoming) (nativeEmbed x)
      (mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x X) :=
      mfderiv_comp_apply x hF (nativeEmbed_hasMFDerivAt x).mdifferentiableAt X
    _ = efAmbientDirection P incoming (nativeEmbed x) (fiberEmbed x (actualProductTangentEquiv x X)) := by
      rw [mfderiv_eq_fderiv,nativeEmbed_actual_derivative]
      exact efAmbient_fderiv P incoming (nativeEmbed x)
        (fiberEmbed x (actualProductTangentEquiv x X))
        (show |sCoord x.1| < collarSize P from hx.1) hx.2
    _ = fiberEmbed (efPoint P incoming x) (efTangent P incoming x (actualProductTangentEquiv x X)) := rfl

/- The following direct finite algebra is the analytic metric-return hinge.
It is independent of the IFT and uses the actual sphere axial and C2GlobalSphere.round laws. -/
theorem shifted_round (t b c : ℝ) (p : Sphere) (w z : Tangent p) :
    C2GlobalSphere.round (sphereRotate t p) (tangentRotate t p (w+b • axialVector p))
      (tangentRotate t p (z+c • axialVector p))=
      C2GlobalSphere.round p w z+b*axial p z+c*axial p w+b*c*q p := by
  rw [tangentRotate_round]
  have hw := round_axialVector p w
  have hz := round_axialVector p z
  have hk := round_axialVector p (axialVector p)
  rw [axial_axialVector] at hk
  have hw' : C2GlobalSphere.round p w (axialVector p)=axial p w := by rw [round_symmetric,hw]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial] at *
  rw [hz,hw',hk]
  ring

/-- The exact removable-factor identities used by the finite algebra.
These hold AT r=outer as well; no cancellation by r−outer is performed. -/
def corotatingC (r : ℝ) (p : Sphere) : ℝ :=
  (-((r-outer P)*(r-inner P))*(L P p)^2+q p*(P.a-omega P*R P r)^2)/Sigma P r p
def corotatingW (r : ℝ) (p : Sphere) : ℝ :=
  (P.a*(r-outer P)*(r-inner P)*L P p-R P r*(P.a-omega P*R P r))/Sigma P r p

theorem b_factor (r : ℝ) : P.a-omega P*R P r=(r-outer P)*b1 P r := by
  have hRh : P.a^2+(outer P)^2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero P.ha) (sq_nonneg (outer P)))
  have hRh' : (outer P)^2+P.a^2 ≠ 0 := ne_of_gt (R_positive P (outer P))
  unfold b1 omega R
  field_simp [hRh,hRh']
  <;> ring

theorem W_first_order_factor (r : ℝ) (p : Sphere) :
    corotatingW P r p=(r-outer P)*W1 P r p := by
  unfold corotatingW W1
  rw [b_factor]
  ring

theorem C_second_order_factor (r : ℝ) (hr : 0 < r) (p : Sphere) :
    corotatingC P r p+Sigma P r p*(r-outer P)*(r-inner P)/(R P r)^2=
      (r-outer P)^2*J2 P r p := by
  have hSigma := ne_of_gt (Sigma_positive P r hr p)
  have hR := ne_of_gt (R_positive P r)
  have hRh := ne_of_gt (R_positive P (outer P))
  unfold corotatingC J2
  rw [b_factor,q_eq]
  unfold Sigma L b1 omega R at *
  simp_rw (config := {congrConsts := false}) [q_eq] at *
  field_simp [hSigma,hR,hRh]
  <;> ring

theorem efPoint_metric_return (incoming : Bool) (x : Space) (hx : x∈efOverlap P incoming)
    (X Y : C2GlobalSphere.Fiber x) :
    signedKerr (esign incoming) P.M P.a (efPoint P incoming x)
      (efTangent P incoming x X) (efTangent P incoming x Y)=metric P x X Y := by
  run_tac Lean.logInfo "EF_METRIC:BEGIN"
  have hr : 0 < rr P x := rr_positive P x hx.1
  have hD : inner P < rr P x := (radius_collar P (productS x) hx.1).2.1
  have hSigma : Sigma P (rr P x) x.2 ≠ 0 := ne_of_gt (Sigma_positive P (rr P x) hr x.2)
  have hR := ne_of_gt (R_positive P (rr P x))
  have hE := ne_of_gt (E_positive P (rr P x))
  have hRh := ne_of_gt (R_positive P (outer P))
  have hk := ne_of_gt (kappa_positive P)
  have hh := ne_of_gt (radii_positive P).2
  have hc := hx.2
  have hrel := radial_relation P x hx.1
  have hp : P.a^2=outer P*inner P := (root_product P.M P.a P.hsub).symm
  have hs : 2*P.M=outer P+inner P := (root_sum P.M P.a).symm
  have hm : P.M=(outer P+inner P)/2 := by linarith only [hs]
  have hl : inner P=P.a^2/outer P := by
    apply (eq_div_iff hh).2
    nlinarith only [hp]
  have hNS : rhoSq P.a (efPoint P incoming x)=Sigma P (rr P x) x.2 := rfl
  have hNH : kerrH P.M P.a (efPoint P incoming x)=HH P (rr P x) x.2 := rfl
  run_tac Lean.logInfo "EF_METRIC:HYPOTHESES_DONE"
  unfold signedKerr metric
  rw [hNS,hNH]
  dsimp only [efPoint,efTangent]
  run_tac Lean.logInfo "EF_METRIC:POINT_DONE"
  simp (config := {congrConsts := false}) only [tangentRotate_axial,map_add,map_smul,axial_axialVector,
    smul_eq_mul,shifted_round]
  run_tac Lean.logInfo "EF_METRIC:ANGULAR_DONE"
  rw [q_eq]
  run_tac Lean.logInfo "EF_METRIC:Q_DONE"
  cases incoming
  all_goals
    simp (config := {congrConsts := false}) only [esign,ecoord,Bool.false_eq_true,ite_false,ite_true] at *
    run_tac Lean.logInfo "EF_METRIC:BOOL_DONE"
    unfold dphase dt dr c0 aa cc J2 W1 b1 L eta HH kerrH rhoSq
      efRadius rr productS sCoord at *
    simp only [esign,ecoord,Bool.false_eq_true,ite_false,ite_true,
      angles,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp_rw (config := {congrConsts := false}) [q_eq]
    run_tac Lean.logInfo "EF_METRIC:COEFFICIENTS_DONE"
    generalize hrad : radius P (-(x.1 0*x.1 1))=r at *
    generalize hexp : E P r=e at *
    run_tac Lean.logInfo "EF_METRIC:INVERSE_VALUE_FROZEN"
    first
    | have hv : x.1 1 = -((r-outer P)*e)/(x.1 0) := by
        apply (eq_div_iff hc).2
        nlinarith only [hrel]
      rw [hv]
    | have hu : x.1 0 = -((r-outer P)*e)/(x.1 1) := by
        apply (eq_div_iff hc).2
        nlinarith only [hrel]
      rw [hu]
    run_tac Lean.logInfo "EF_METRIC:NULL_COORDINATE_ELIMINATED"
    unfold omega
    generalize hSigmaEq : Sigma P r x.2=sigma0 at hSigma ⊢
    generalize hREq : R P r=radialR at hR ⊢
    generalize hRhEq : R P (outer P)=outerR at hRh ⊢
    run_tac Lean.logInfo "EF_METRIC:DENOMINATORS_FROZEN"
    field_simp [hSigma,hR,hRh,hE,hk,hh,hc,ne_of_gt (sub_pos.mpr hD)]
    run_tac Lean.logInfo "EF_METRIC:FIELDS_DONE"
    subst sigma0
    subst radialR
    subst outerR
    unfold Sigma R
    simp_rw (config := {congrConsts := false}) [hm,hl]
    field_simp [hh]
    run_tac Lean.logInfo "EF_METRIC:PARAMETERS_DONE"
    ring
    run_tac Lean.logInfo "EF_METRIC:RING_DONE"

/-- Complete actual-manifold pullback, with no assumed Jacobian field. -/
theorem efPoint_native_metric_return (incoming : Bool) (x : Space)
    (hx : x∈efOverlap P incoming) (X Y : TangentSpace ProductModel x) :
    signedKerr (esign incoming) P.M P.a (efPoint P incoming x)
      (actualProductTangentEquiv (efPoint P incoming x)
        (mfderiv ProductModel ProductModel (efPoint P incoming) x X))
      (actualProductTangentEquiv (efPoint P incoming x)
        (mfderiv ProductModel ProductModel (efPoint P incoming) x Y))=
      metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) := by
  rw [efPoint_actual_mfderiv P incoming x hx X,efPoint_actual_mfderiv P incoming x hx Y]
  exact efPoint_metric_return P incoming x hx _ _

end SixBirdsQGGR.Continuum.C2KerrOuterBifurcation

end


/-! P5056 SOURCE ONLY. Analytic coefficient regularity in the ACTUAL
stereographic charts and native corner nondegeneracy. No regularity field. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrOuterBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual
variable (P : Parameters)

theorem normSq_analytic (w : E2) : AnalyticAt ℝ (fun z : E2 => ‖z‖^2) w := by
  have heq : (fun z : E2 => ‖z‖^2)=(fun z : E2 => (z 0)^2+(z 1)^2) := by
    funext z
    calc
      ‖z‖^2 = ⟪z,z⟫ := (real_inner_self_eq_norm_sq z).symm
      _ = (z 0)^2+(z 1)^2 := by
        rw [PiLp.inner_apply]
        simp (config := {congrConsts := false}) [Fin.sum_univ_succ,pow_two] <;> ring
  rw [heq]
  exact ((angleProj 0).analyticAt w).pow 2 |>.add (((angleProj 1).analyticAt w).pow 2)

/-- The actual chart inclusion is rational analytic, independently of the
pointwise angular orthonormal frame used for signatures and determinants. -/
theorem ambientInverse_analytic (p : Sphere) (w : E2) : AnalyticAt ℝ (ambientInverse p) w := by
  have hn := normSq_analytic w
  have hden : AnalyticAt ℝ (fun z : E2 => ‖z‖^2+4) w :=
    hn.add (analyticAt_const (v := (4:ℝ)))
  have hd := hden.inv (ne_of_gt (denominator_positive w))
  have hl : AnalyticAt ℝ (fun z : E2 => (4:ℝ) • planeEmbed p z) w :=
    (analyticAt_const (v := (4:ℝ))).fun_smul ((planeEmbed p).analyticAt w)
  have hr : AnalyticAt ℝ (fun z : E2 => (‖z‖^2-4) • (p:E3)) w :=
    (hn.sub (analyticAt_const (v := (4:ℝ)))).fun_smul (analyticAt_const (v := (p:E3)))
  exact hd.fun_smul (hl.fun_add hr)

theorem inverseDerivative_vector_analytic (p : Sphere) (d w : E2) :
    AnalyticAt ℝ (fun z : E2 => inverseDerivative p z d) w := by
  have h := ((ContinuousLinearMap.apply ℝ E3 d).analyticAt _).comp
    (ambientInverse_analytic p w).fderiv
  have heq : (fun z : E2 => inverseDerivative p z d)=
      (fun z : E2 => fderiv ℝ (ambientInverse p) z d) := by
    funext z
    rw [(inverse_hasFDerivAt p z).fderiv]
  rw [heq]
  exact h

theorem stereoAxial_analytic (p : Sphere) (d w : E2) : AnalyticAt ℝ (stereoAxial p d) w := by
  let e (i : Fin 3) : E3 →L[ℝ] ℝ := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i
  have h0 := ((e 0).analyticAt _).comp (ambientInverse_analytic p w)
  have h1 := ((e 1).analyticAt _).comp (ambientInverse_analytic p w)
  have hd0 := ((e 0).analyticAt _).comp (inverseDerivative_vector_analytic p d w)
  have hd1 := ((e 1).analyticAt _).comp (inverseDerivative_vector_analytic p d w)
  have he : stereoAxial p d=(fun z => (ambientInverse p z) 0*(inverseDerivative p z d) 1-
      (ambientInverse p z) 1*(inverseDerivative p z d) 0) := by
    funext z
    change ((chart p).symm z:E3) 0*(inverseDerivative p z d) 1-
      ((chart p).symm z:E3) 1*(inverseDerivative p z d) 0=_
    rw [chart_inverse_ambient]
  rw [he]
  exact (h0.mul hd1).sub (h1.mul hd0)

theorem lambda_analytic (w : E2) : AnalyticAt ℝ C2GlobalSphereVolume.lambda w := by
  have hd : AnalyticAt ℝ (fun z : E2 => ‖z‖^2+4) w :=
    (normSq_analytic w).add (analyticAt_const (v := (4:ℝ)))
  change AnalyticAt ℝ (fun z : E2 => (16:ℝ)/(‖z‖^2+4)^2) w
  exact (analyticAt_const (v := (16:ℝ))).div (hd.pow 2) (by positivity)

/-- These are actual inverse-chart derivative vectors, not an independent
coordinate-matrix surrogate. The product variables are (U,V) and stereo w. -/
def chartEntry (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  metric P (C2GlobalSphereVolume.spacetimeStereo p z)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j)
def angularBasis (i : Fin 4) : E2 := angles (Null.basisVector i 2) (Null.basisVector i 3)
def radialEta (z : StereoCoordinates) (i : Fin 4) : ℝ :=
  z.1 1*Null.basisVector i 0-z.1 0*Null.basisVector i 1

theorem chartEntry_formula (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) :
    let r := radius P (-(z.1 0*z.1 1))
    let p' := (chart p).symm z.2
    chartEntry P p z i j=
      -c0 P r p'*(Null.basisVector i 0*Null.basisVector j 1+Null.basisVector i 1*Null.basisVector j 0)+
      aa P r p'*radialEta z i*radialEta z j+
      cc P r p'*(radialEta z i*stereoAxial p (angularBasis j) z.2+
        stereoAxial p (angularBasis i) z.2*radialEta z j)+
      Sigma P r p'*C2GlobalSphereVolume.lambda z.2*⟪angularBasis i,angularBasis j⟫+
      P.a^2*(1+HH P r p')*stereoAxial p (angularBasis i) z.2*stereoAxial p (angularBasis j) z.2 := by
  dsimp only
  have ha (v : E2) : axial ((chart p).symm z.2) (inverseTangentMap p z.2 v)=stereoAxial p v z.2 := rfl
  have hround (v w : E2) : C2GlobalSphere.round ((chart p).symm z.2)
      (inverseTangentMap p z.2 v) (inverseTangentMap p z.2 w)=
      C2GlobalSphereVolume.lambda z.2*⟪v,w⟫ := intrinsic_stereographic_return p z.2 v w
  unfold chartEntry
  change metric P (z.1,(chart p).symm z.2)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j)=_
  unfold metric eta rr productS Null.stereoBasis radialEta angularBasis
  dsimp only [Prod.map,id_eq]
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    ha,hround]
  ring

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- ALL actual chart coefficients are analytic on the inverse collar,
including (U,V)=(0,0) and both poles through their genuine sphere charts. -/
theorem chartEntry_analytic (p : Sphere) (z : StereoCoordinates)
    (hz : |-(z.1 0*z.1 1)| < collarSize P) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => chartEntry P p y i j) z := by
  have hs : AnalyticAt ℝ (fun y : StereoCoordinates => -(y.1 0*y.1 1)) z :=
    ((((angleProj 0).analyticAt _).comp analyticAt_fst).mul
      (((angleProj 1).analyticAt _).comp analyticAt_fst)).neg
  have hr : AnalyticAt ℝ (fun y : StereoCoordinates => radius P (-(y.1 0*y.1 1))) z :=
    (radius_collar P _ hz).2.2.comp (f := fun y : StereoCoordinates => -(y.1 0*y.1 1)) hs
  have ha : AnalyticAt ℝ (fun y : StereoCoordinates => ambientInverse p y.2) z :=
    (ambientInverse_analytic p z.2).comp analyticAt_snd
  have hp2 : AnalyticAt ℝ (fun y : StereoCoordinates => (ambientInverse p y.2) 2) z :=
    ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2).analyticAt _).comp ha
  have hσi : AnalyticAt ℝ (fun y : StereoCoordinates => stereoAxial p (angularBasis i) y.2) z :=
    (stereoAxial_analytic p (angularBasis i) z.2).comp analyticAt_snd
  have hσj : AnalyticAt ℝ (fun y : StereoCoordinates => stereoAxial p (angularBasis j) y.2) z :=
    (stereoAxial_analytic p (angularBasis j) z.2).comp analyticAt_snd
  have hLambda : AnalyticAt ℝ (fun y : StereoCoordinates => C2GlobalSphereVolume.lambda y.2) z :=
    (lambda_analytic z.2).comp analyticAt_snd
  have hE : AnalyticAt ℝ (fun y : StereoCoordinates => E P (radius P (-(y.1 0*y.1 1)))) z :=
    (E_analytic P _ (radius_collar P _ hz).2.1).comp
      (f := fun y : StereoCoordinates => radius P (-(y.1 0*y.1 1))) hr
  have hpos := lt_trans (radii_positive P).1 (radius_collar P _ hz).2.1
  have hSigma := ne_of_gt (Sigma_positive P _ hpos ((chart p).symm z.2))
  have hR := ne_of_gt (R_positive P (radius P (-(z.1 0*z.1 1))))
  have hk := ne_of_gt (kappa_positive P)
  have hEn := ne_of_gt (E_positive P (radius P (-(z.1 0*z.1 1))))
  let r : StereoCoordinates → ℝ := fun y => radius P (-(y.1 0*y.1 1))
  let s : StereoCoordinates → Sphere := fun y => (chart p).symm y.2
  have h0 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 0) z :=
    ((angleProj 0).analyticAt _).comp analyticAt_fst
  have h1 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp analyticAt_fst
  have hS : AnalyticAt ℝ (fun y => Sigma P (r y) (s y)) z := by
    simpa only [Sigma,s,chart_inverse_ambient] using
      (hr.pow 2).add (analyticAt_const.mul (hp2.pow 2))
  have hQ : AnalyticAt ℝ (fun y => q (s y)) z := by
    simpa only [q_eq,s,chart_inverse_ambient] using
      analyticAt_const.sub (hp2.pow 2)
  have hRp : AnalyticAt ℝ (fun y => R P (r y)) z := by
    simpa only [R] using (hr.pow 2).add analyticAt_const
  have hL : AnalyticAt ℝ (fun y => L P (s y)) z := by
    simpa only [L] using analyticAt_const.sub (analyticAt_const.mul hQ)
  have hb : AnalyticAt ℝ (fun y => b1 P (r y)) z := by
    simpa only [b1] using analyticAt_const.mul (hr.add analyticAt_const)
  have hW : AnalyticAt ℝ (fun y => W1 P (r y) (s y)) z := by
    simpa only [W1] using
      (((analyticAt_const.mul (hr.sub analyticAt_const)).mul hL).sub
        (hRp.mul hb)).div hS hSigma
  have hJ : AnalyticAt ℝ (fun y => J2 P (r y) (s y)) z := by
    simpa only [J2] using (hQ.div hS hSigma).mul
      ((hb.pow 2).sub
        ((((analyticAt_const.mul hb).mul (hr.sub analyticAt_const)).mul
          (hS.add (hRp.mul hL))).div (hRp.pow 2) (pow_ne_zero 2 hR)))
  have hd0 : 2*(kappa P)^2*(R P (r z))^2*E P (r z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
      (pow_ne_zero 2 hR)) hEn
  have hc0 : AnalyticAt ℝ (fun y => c0 P (r y) (s y)) z := by
    simpa only [c0] using (hS.mul (hr.sub analyticAt_const)).div
      ((analyticAt_const.mul (hRp.pow 2)).mul hE) hd0
  have hdA : 4*(kappa P)^2*(E P (r z))^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hEn)
  have hA : AnalyticAt ℝ (fun y => aa P (r y) (s y)) z := by
    simpa only [aa] using hJ.div (analyticAt_const.mul (hE.pow 2)) hdA
  have hdC : 2*kappa P*E P (r z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hk) hEn
  have hC : AnalyticAt ℝ (fun y => cc P (r y) (s y)) z := by
    simpa only [cc] using hW.div (analyticAt_const.mul hE) hdC
  have hH : AnalyticAt ℝ (fun y => HH P (r y) (s y)) z := by
    simpa only [HH] using (analyticAt_const.mul hr).div hS hSigma
  have hηi : AnalyticAt ℝ (fun y => radialEta y i) z := by
    simpa only [radialEta] using
      (h1.mul analyticAt_const).sub (h0.mul analyticAt_const)
  have hηj : AnalyticAt ℝ (fun y => radialEta y j) z := by
    simpa only [radialEta] using
      (h1.mul analyticAt_const).sub (h0.mul analyticAt_const)
  simp_rw (config := {congrConsts := false}) [chartEntry_formula]
  exact ((((hc0.neg.mul analyticAt_const).add ((hA.mul hηi).mul hηj)).add
    (hC.mul ((hηi.mul hσj).add (hσi.mul hηj)))).add
      ((hS.mul hLambda).mul analyticAt_const)).add
        (((analyticAt_const.mul (analyticAt_const.add hH)).mul hσi).mul hσj)

theorem corner_chartEntry_analytic (p : Sphere) (w : E2) (i j : Fin 4) :
    AnalyticAt ℝ (fun z : StereoCoordinates => chartEntry P p z i j) (angles 0 0,w) := by
  apply chartEntry_analytic P p _ _ i j
  simpa (config := {congrConsts := false}) [angles] using collarSize_positive P

/-- Nondegeneracy on the ACTUAL native manifold tangent, rather than merely
on a matrix whose coordinates are unconnected to the sphere. -/
theorem corner_native_nondegenerate (p : Sphere) (X : TangentSpace ProductModel (corner p))
    (hX : ∀ Y : TangentSpace ProductModel (corner p),
      metric P (corner p) (actualProductTangentEquiv (corner p) X)
        (actualProductTangentEquiv (corner p) Y)=0) : X=0 := by
  have h := corner_nondegenerate P p (actualProductTangentEquiv (corner p) X)
    (fun Z => by simpa (config := {congrConsts := false}) using hX ((actualProductTangentEquiv (corner p)).symm Z))
  exact (actualProductTangentEquiv (corner p)).injective (by simpa (config := {congrConsts := false}) using h)

end SixBirdsQGGR.Continuum.C2KerrOuterBifurcation

end
