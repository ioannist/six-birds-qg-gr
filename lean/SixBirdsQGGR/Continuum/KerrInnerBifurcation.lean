import SixBirdsQGGR.Continuum.KerrOuterBifurcation


/-! P5075 SOURCE ONLY: actual INNER subextremal Kerr bifurcation collar.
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
namespace SixBirdsQGGR.Continuum.C2KerrInnerBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition

abbrev Parameters := C2KerrOuterBifurcation.Parameters

variable (P : Parameters)
def center : ℝ := rm P.M P.a
def opposite : ℝ := rp P.M P.a
abbrev R (r : ℝ) : ℝ := r^2+P.a^2
def kappa : ℝ := (center P-opposite P)/(2*R P (center P))
def omega : ℝ := P.a/R P (center P)
abbrev Sigma (r : ℝ) (p : Sphere) : ℝ := r^2+P.a^2*(p:E3) 2^2
abbrev HH (r : ℝ) (p : Sphere) : ℝ := 2*P.M*r/Sigma P r p

theorem radii_positive : 0 < opposite P ∧ 0 < center P := by
  have h := C2KerrOuterBifurcation.radii_positive P
  exact ⟨h.2,h.1⟩
theorem radii_order : center P < opposite P :=
  C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
theorem R_positive (r : ℝ) : 0 < R P r := C2KerrOuterBifurcation.R_positive P r
theorem kappa_negative : kappa P < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr (radii_order P)) (mul_pos (by norm_num) (R_positive P _))
theorem kappa_ne_zero : kappa P≠0 := ne_of_lt (kappa_negative P)
theorem center_R : R P (center P)=2*P.M*center P := by
  have hs := root_sum P.M P.a
  have hp := root_product P.M P.a P.hsub
  unfold R center at *
  linear_combination (rm P.M P.a)*hs-hp

def E (r : ℝ) : ℝ :=
  Real.exp (2*kappa P*r-opposite P/center P*Real.log (opposite P-r))
def radialF (r : ℝ) : ℝ := (r-center P)*E P r
/-- A−Ωr* with the singular center logarithm CANCELLED exactly. -/
def regularRotation (r : ℝ) : ℝ :=
  -omega P*r-2*P.M*omega P*Real.log (opposite P-r)

theorem E_positive (r : ℝ) : 0 < E P r := Real.exp_pos _
@[simp] theorem radialF_center : radialF P (center P)=0 := by simp (config := {congrConsts := false}) [radialF]

theorem E_analytic (r : ℝ) (hr : r < opposite P) : AnalyticAt ℝ (E P) r := by
  have hl : AnalyticAt ℝ (fun t : ℝ => Real.log (opposite P-t)) r :=
    (analyticAt_const.sub analyticAt_id).log (sub_pos.mpr hr)
  exact ((analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul hl)).rexp'

theorem radialF_analytic_center : AnalyticAt ℝ (radialF P) (center P) :=
  (analyticAt_id.sub analyticAt_const).mul (E_analytic P _ (radii_order P))

theorem radialF_derivative_center :
    HasDerivAt (radialF P) (E P (center P)) (center P) := by
  have h := ((hasDerivAt_id (center P)).sub_const (center P)).mul
    (E_analytic P _ (radii_order P)).differentiableAt.hasDerivAt
  simpa (config := {congrConsts := false}) [radialF] using h

theorem radialF_deriv_ne : deriv (radialF P) (center P)≠0 := by
  rw [(radialF_derivative_center P).deriv]
  exact ne_of_gt (E_positive P _)

/-- ACTUAL IFT inverse, not a field supplied by a caller. -/
def radius : ℝ → ℝ :=
  (radialF_analytic_center P).hasStrictDerivAt.localInverse
    (radialF P) (deriv (radialF P) (center P)) (center P) (radialF_deriv_ne P)

theorem radius_zero : radius P 0=center P := by
  have h := (HasStrictDerivAt.eventually_left_inverse
    (radialF_analytic_center P).hasStrictDerivAt (radialF_deriv_ne P)).self_of_nhds
  simpa (config := {congrConsts := false}) [radius] using h

theorem radius_analytic_zero : AnalyticAt ℝ (radius P) 0 := by
  simpa (config := {congrConsts := false}) [radius] using (radialF_analytic_center P).analyticAt_localInverse (radialF_deriv_ne P)

theorem radius_right_eventually : ∀ᶠ s in 𝓝 (0:ℝ),radialF P (radius P s)=s := by
  simpa (config := {congrConsts := false}) [radius] using HasStrictDerivAt.eventually_right_inverse
    (radialF_analytic_center P).hasStrictDerivAt (radialF_deriv_ne P)

/-- A derived, nonempty analytic inverse collar. No target law is a field. -/
theorem exists_inverse_collar : ∃ ε : ℝ,0 < ε ∧ ∀ s : ℝ,|s| < ε →
    radialF P (radius P s)=s ∧ 0 < radius P s ∧ radius P s < opposite P ∧ AnalyticAt ℝ (radius P) s := by
  have hcont := (radius_analytic_zero P).continuousAt
  have hpos : ∀ᶠ s in 𝓝 (0:ℝ),0 < radius P s := by
    apply hcont.tendsto.eventually
    apply Ioi_mem_nhds
    rw [radius_zero]
    exact (radii_positive P).2
  have hupper : ∀ᶠ s in 𝓝 (0:ℝ),radius P s < opposite P := by
    have hu : radius P 0 < opposite P := by
      rw [radius_zero]
      exact radii_order P
    exact hcont.tendsto.eventually (p := fun r : ℝ => r < opposite P) (Iio_mem_nhds hu)
  have he := (radius_right_eventually P).and (hpos.and (hupper.and (radius_analytic_zero P).eventually_analyticAt))
  rcases Metric.eventually_nhds_iff.mp he with ⟨ε,hε,hall⟩
  exact ⟨ε,hε,fun s hs => hall (by simpa (config := {congrConsts := false}) [Real.dist_eq] using hs)⟩

def collarSize : ℝ := Classical.choose (exists_inverse_collar P)
theorem collarSize_positive : 0 < collarSize P := (Classical.choose_spec (exists_inverse_collar P)).1

theorem radius_collar (s : ℝ) (hs : |s| < collarSize P) :
    radialF P (radius P s)=s ∧ radius P s < opposite P ∧ AnalyticAt ℝ (radius P) s := by
  have h := (Classical.choose_spec (exists_inverse_collar P)).2 s hs
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩
theorem radius_positive_collar (s : ℝ) (hs : |s| < collarSize P) : 0 < radius P s :=
  ((Classical.choose_spec (exists_inverse_collar P)).2 s hs).2.1

/-- U,V times the ACTUAL entire sphere. All axes and the corner are included. -/
abbrev KSpace := Space
def productS (x : KSpace) : ℝ := -(x.1 0*x.1 1)
def collar : Set KSpace := {x | |productS x| < collarSize P}
def rr (x : KSpace) : ℝ := radius P (productS x)
def corner (p : Sphere) : KSpace := (angles 0 0,p)
@[simp] theorem rr_corner (p : Sphere) : rr P (corner p)=center P := by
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
  radius_positive_collar P _ hx

theorem radial_relation (x : KSpace) (hx : x∈collar P) :
    (rr P x-center P)*E P (rr P x)= -(x.1 0*x.1 1) :=
  (radius_collar P _ hx).1

theorem Sigma_positive (r : ℝ) (hr : 0 < r) (p : Sphere) : 0 < Sigma P r p :=
  C2KerrOuterBifurcation.Sigma_positive P r hr p

/- All coefficients below are already divided by the removable (r−center)
factors. NONE divides by U,V,r−center,Delta or sin(latitude). -/
def L (p : Sphere) : ℝ := 1-P.a*omega P*q p
def b1 (r : ℝ) : ℝ := -omega P*(r+center P)
def W1 (r : ℝ) (p : Sphere) : ℝ :=
  (P.a*(r-opposite P)*L P p-R P r*b1 P r)/Sigma P r p
def J2 (r : ℝ) (p : Sphere) : ℝ := q p/Sigma P r p*
  ((b1 P r)^2-P.a*b1 P r*(r-opposite P)*(Sigma P r p+R P r*L P p)/(R P r)^2)
def c0 (r : ℝ) (p : Sphere) : ℝ :=
  Sigma P r p*(r-opposite P)/(2*(kappa P)^2*(R P r)^2*E P r)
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

theorem c0_negative (r : ℝ) (hr0 : 0 < r) (hr : r < opposite P) (p : Sphere) : c0 P r p < 0 := by
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (Sigma_positive P r hr0 p) (sub_neg.mpr hr)
  · exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (kappa_ne_zero P)))
      (sq_pos_of_pos (R_positive P r))) (E_positive P r)

theorem metric_corner (p : Sphere) (X Y : C2GlobalSphere.Fiber (corner p)) :
    metric P (corner p) X Y=
      -c0 P (center P) p*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
      Sigma P (center P) p*C2GlobalSphere.round p X.2 Y.2+
      P.a^2*(1+HH P (center P) p)*axial p X.2*axial p Y.2 := by
  simp (config := {congrConsts := false}) only [metric,rr_corner]
  simp (config := {congrConsts := false}) [eta,corner,angles]

theorem corner_angular_positive (p : Sphere) (w : Tangent p) (hw : w≠0) :
    0 < Sigma P (center P) p*C2GlobalSphere.round p w w+
      P.a^2*(1+HH P (center P) p)*(axial p w)^2 := by
  have hSigma := Sigma_positive P _ (radii_positive P).2 p
  have hH : 0 < HH P (center P) p := div_pos
    (mul_pos (mul_pos (by norm_num) P.hM) (radii_positive P).2) hSigma
  rw [round_positive]
  have hn : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hp := mul_pos hSigma hn
  have ha : 0 ≤ P.a^2*(1+HH P (center P) p)*(axial p w)^2 := by positivity
  linarith

/-- Actual corner nondegeneracy, with EVERY whole-sphere tangent tested. -/
theorem corner_nondegenerate (p : Sphere) (X : C2GlobalSphere.Fiber (corner p))
    (hX : ∀ Y,metric P (corner p) X Y=0) : X=0 := by
  have hc := ne_of_lt (c0_negative P _ (radii_positive P).2 (radii_order P) p)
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
    metric P (corner p) (angles 1 (-1),0) (angles 1 (-1),0) < 0 := by
  rw [metric_corner]
  have hc := c0_negative P _ (radii_positive P).2 (radii_order P) p
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  linarith

theorem corner_spacelike_radial (p : Sphere) :
    0 < metric P (corner p) (angles 1 1,0) (angles 1 1,0) := by
  rw [metric_corner]
  have hc := c0_negative P _ (radii_positive P).2 (radii_order P) p
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  linarith

/-- The two actual null branches include their intersection; their metric
normality is derived from the regular metric, not from a horizon label. -/
theorem axisU_metric_normal (x : KSpace) (hx : x.1 0=0) (Y : C2GlobalSphere.Fiber x) :
    metric P x (angles 0 1,0) Y= -c0 P (center P) x.2*Y.1 0 := by
  have hr : rr P x=center P := by simp (config := {congrConsts := false}) [rr,productS,hx,radius_zero]
  simp (config := {congrConsts := false}) [metric,eta,hx,hr,angles,C2GlobalSphere.round]

theorem axisV_metric_normal (x : KSpace) (hx : x.1 1=0) (Y : C2GlobalSphere.Fiber x) :
    metric P x (angles 1 0,0) Y= -c0 P (center P) x.2*Y.1 1 := by
  have hr : rr P x=center P := by simp (config := {congrConsts := false}) [rr,productS,hx,radius_zero]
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
  have hk := kappa_ne_zero P
  constructor
  · intro hx
    have h0 := congrArg (fun X : C2GlobalSphere.Fiber x => X.1 0) hx
    have h1 := congrArg (fun X : C2GlobalSphere.Fiber x => X.1 1) hx
    simp (config := {congrConsts := false}) [boostGenerator,angles,hk] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    simp (config := {congrConsts := false}) [boostGenerator,h0,h1,Null.angles_zero]

end SixBirdsQGGR.Continuum.C2KerrInnerBifurcation

end


/-! P5075 SOURCE ONLY. Derived radius differential, ACTUAL whole-sphere EF
maps and differentials, and independent metric return. Never compiled here. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrInnerBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual
variable (P : Parameters)

theorem E_derivative (r : ℝ) (hr : r < opposite P) :
    HasDerivAt (E P) (E P r*(2*kappa P-opposite P/(center P*(r-opposite P)))) r := by
  have hl := ((hasDerivAt_const r (opposite P)).sub (hasDerivAt_id r)).log
    (ne_of_gt (sub_pos.mpr hr))
  have h : HasDerivAt (E P)
      (E P r*(2*kappa P-(opposite P/center P)*(-1/(opposite P-r)))) r := by
    simpa (config := {congrConsts := false}) only [E,id_eq,Pi.sub_apply,mul_one,zero_sub] using
      (((hasDerivAt_id r).const_mul (2*kappa P)).sub
        (hl.const_mul (opposite P/center P))).exp
  convert h using 1
  congr 1 <;>
    field_simp [ne_of_gt (radii_positive P).2,ne_of_gt (sub_pos.mpr hr),
      ne_of_lt (sub_neg.mpr hr)] <;> ring

theorem radialF_derivative (r : ℝ) (hr : r < opposite P) :
    HasDerivAt (radialF P) (2*kappa P*R P r*E P r/(r-opposite P)) r := by
  have h := ((hasDerivAt_id r).sub_const (center P)).mul (E_derivative P r hr)
  simp (config := {congrConsts := false}) only [id_eq] at h
  convert h using 1 <;> try rfl
  have hp : P.a^2=center P*opposite P := by
    simpa (config := {congrConsts := false}) [center,opposite,mul_comm] using (root_product P.M P.a P.hsub).symm
  have hRh : (center P)^2+P.a^2 ≠ 0 := ne_of_gt (R_positive P (center P))
  have hsum : center P+opposite P ≠ 0 :=
    ne_of_gt (add_pos (radii_positive P).2 (radii_positive P).1)
  unfold kappa R
  rw [hp] at hRh ⊢
  field_simp [hRh,hsum,ne_of_gt (radii_positive P).2,ne_of_lt (sub_neg.mpr hr)]
  <;> ring

theorem radius_derivative (s : ℝ) (hs : |s| < collarSize P) :
    HasDerivAt (radius P)
      ((radius P s-opposite P)/(2*kappa P*R P (radius P s)*E P (radius P s))) s := by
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
      (kappa_ne_zero P)) (ne_of_gt (R_positive P _))) (ne_of_gt (E_positive P _))
  field_simp [ne_of_lt (sub_neg.mpr hc.2.1)] at hprod
  have hder : deriv (radius P) s=
      (radius P s-opposite P)/(2*kappa P*R P (radius P s)*E P (radius P s)) := by
    apply (eq_div_iff hn).mpr
    nlinarith [hprod]
  rw [←hder]
  exact hR

theorem regularRotation_derivative (r : ℝ) (hr : r < opposite P) :
    HasDerivAt (regularRotation P) (b1 P r/(r-opposite P)) r := by
  have hl := ((hasDerivAt_const r (opposite P)).sub (hasDerivAt_id r)).log
    (ne_of_gt (sub_pos.mpr hr))
  simp (config := {congrConsts := false}) only [Pi.sub_apply,id_eq,zero_sub] at hl
  have hs : 2*P.M=center P+opposite P := by
    simpa (config := {congrConsts := false}) [center,opposite,add_comm] using (root_sum P.M P.a).symm
  convert ((hasDerivAt_id r).const_mul (-omega P)).sub (hl.const_mul (2*P.M*omega P)) using 1 <;>
    try rfl
  unfold b1
  rw [hs]
  field_simp [ne_of_gt (sub_pos.mpr hr),ne_of_lt (sub_neg.mpr hr)]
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
  -(efRadius P z-opposite P)*(z 1*dz 0+z 0*dz 1)/
    (2*kappa P*R P (efRadius P z)*E P (efRadius P z))
def dt (incoming : Bool) (z dz : E2) : ℝ :=
  esign incoming*ecoord incoming dz/(kappa P*ecoord incoming z)
def dphase (incoming : Bool) (z dz : E2) : ℝ :=
  omega P*dt P incoming z dz+esign incoming*b1 P (efRadius P z)/(efRadius P z-opposite P)*dr P z dz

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

theorem regularRotation_analytic (r : ℝ) (hr : r < opposite P) :
    AnalyticAt ℝ (regularRotation P) r := by
  exact (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul
    ((analyticAt_const.sub analyticAt_id).log (sub_pos.mpr hr)))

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
    simpa (config := {congrConsts := false}) only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 0)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (W.1 0))
  have h1 : HasDerivAt (fun t : ℝ => (X+t • W).1 1) (W.1 1) 0 := by
    change HasDerivAt (fun t : ℝ => X.1 1+t*W.1 1) (W.1 1) 0
    simpa (config := {congrConsts := false}) only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 1)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (W.1 1))
  have hp (i : Fin 3) : HasDerivAt (fun t : ℝ => (X+t • W).2 i) (W.2 i) 0 := by
    change HasDerivAt (fun t : ℝ => X.2 i+t*W.2 i) (W.2 i) 0
    simpa (config := {congrConsts := false}) only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.2 i)).add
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
    simpa (config := {congrConsts := false}) only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) X).add ((hasDerivAt_id (0:ℝ)).smul_const W)
  have hF : HasFDerivAt (efAmbient P incoming) (fderiv ℝ (efAmbient P incoming) X) (X+(0:ℝ) • W) := by
    simpa (config := {congrConsts := false}) using ((efAmbient_smoothAt P incoming X hs hc).differentiableAt (by simp)).hasFDerivAt
  have hauto : HasDerivAt (fun t : ℝ => efAmbient P incoming (X+t • W))
      (fderiv ℝ (efAmbient P incoming) X W) 0 := by
    simpa (config := {congrConsts := false}) only [Function.comp_def] using hF.comp_hasDerivAt 0 hline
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
      C2GlobalSphere.round p w z+b*axial p z+c*axial p w+b*c*q p :=
  C2KerrOuterBifurcation.shifted_round t b c p w z

/-- The exact removable-factor identities used by the finite algebra.
These hold AT r=center as well; no cancellation by r−center is performed. -/
def corotatingC (r : ℝ) (p : Sphere) : ℝ :=
  (-((r-center P)*(r-opposite P))*(L P p)^2+q p*(P.a-omega P*R P r)^2)/Sigma P r p
def corotatingW (r : ℝ) (p : Sphere) : ℝ :=
  (P.a*(r-center P)*(r-opposite P)*L P p-R P r*(P.a-omega P*R P r))/Sigma P r p

theorem b_factor (r : ℝ) : P.a-omega P*R P r=(r-center P)*b1 P r := by
  have hRh : P.a^2+(center P)^2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero P.ha) (sq_nonneg (center P)))
  have hRh' : (center P)^2+P.a^2 ≠ 0 := ne_of_gt (R_positive P (center P))
  unfold b1 omega R
  field_simp [hRh,hRh']
  <;> ring

theorem W_first_order_factor (r : ℝ) (p : Sphere) :
    corotatingW P r p=(r-center P)*W1 P r p := by
  unfold corotatingW W1
  rw [b_factor]
  ring

theorem C_second_order_factor (r : ℝ) (hr : 0 < r) (p : Sphere) :
    corotatingC P r p+Sigma P r p*(r-center P)*(r-opposite P)/(R P r)^2=
      (r-center P)^2*J2 P r p := by
  have hSigma := ne_of_gt (Sigma_positive P r hr p)
  have hR := ne_of_gt (R_positive P r)
  have hRh := ne_of_gt (R_positive P (center P))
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
  have hr : 0 < rr P x := rr_positive P x hx.1
  have hD : rr P x < opposite P := (radius_collar P (productS x) hx.1).2.1
  have hSigma : Sigma P (rr P x) x.2 ≠ 0 := ne_of_gt (Sigma_positive P (rr P x) hr x.2)
  have hR := ne_of_gt (R_positive P (rr P x))
  have hE := ne_of_gt (E_positive P (rr P x))
  have hRh := ne_of_gt (R_positive P (center P))
  have hk := kappa_ne_zero P
  have hh := ne_of_gt (radii_positive P).2
  have hc := hx.2
  have hrel := radial_relation P x hx.1
  have hp : P.a^2=center P*opposite P := by
    simpa (config := {congrConsts := false}) [center,opposite,mul_comm] using (root_product P.M P.a P.hsub).symm
  have hs : 2*P.M=center P+opposite P := by
    simpa (config := {congrConsts := false}) [center,opposite,add_comm] using (root_sum P.M P.a).symm
  have hm : P.M=(center P+opposite P)/2 := by linarith only [hs]
  have hl : opposite P=P.a^2/center P := by
    apply (eq_div_iff hh).2
    nlinarith only [hp]
  have hNS : rhoSq P.a (efPoint P incoming x)=Sigma P (rr P x) x.2 := rfl
  have hNH : kerrH P.M P.a (efPoint P incoming x)=HH P (rr P x) x.2 := rfl
  unfold signedKerr metric
  rw [hNS,hNH]
  dsimp only [efPoint,efTangent]
  simp (config := {congrConsts := false}) only [tangentRotate_axial,map_add,map_smul,axial_axialVector,
    smul_eq_mul,shifted_round]
  rw [q_eq]
  cases incoming
  all_goals
    simp (config := {congrConsts := false}) only [esign,ecoord,Bool.false_eq_true,ite_false,ite_true] at *
    unfold dphase dt dr c0 aa cc J2 W1 b1 L eta HH kerrH rhoSq
      efRadius rr productS sCoord at *
    simp (config := {congrConsts := false}) only [esign,ecoord,Bool.false_eq_true,ite_false,ite_true,
      angles,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp_rw (config := {congrConsts := false}) [q_eq]
    generalize hrad : radius P (-(x.1 0*x.1 1))=r at *
    generalize hexp : E P r=e at *
    first
    | have hv : x.1 1 = -((r-center P)*e)/(x.1 0) := by
        apply (eq_div_iff hc).2
        nlinarith only [hrel]
      rw [hv]
    | have hu : x.1 0 = -((r-center P)*e)/(x.1 1) := by
        apply (eq_div_iff hc).2
        nlinarith only [hrel]
      rw [hu]
    unfold omega
    generalize hSigmaEq : Sigma P r x.2=sigma0 at hSigma ⊢
    generalize hREq : R P r=radialR at hR ⊢
    generalize hRhEq : R P (center P)=outerR at hRh ⊢
    field_simp [hSigma,hR,hRh,hE,hk,hh,hc,ne_of_lt (sub_neg.mpr hD)]
    subst sigma0
    subst radialR
    subst outerR
    unfold Sigma R
    simp_rw (config := {congrConsts := false}) [hm,hl]
    field_simp [hh]
    ring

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

end SixBirdsQGGR.Continuum.C2KerrInnerBifurcation

end


/-! P5075 SOURCE ONLY. Analytic coefficient regularity in the ACTUAL
stereographic charts and native corner nondegeneracy. No regularity field. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrInnerBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual
variable (P : Parameters)

open C2KerrOuterBifurcation (ambientInverse_analytic stereoAxial_analytic lambda_analytic)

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
  have hpos := radius_positive_collar P _ hz
  have hSigma := ne_of_gt (Sigma_positive P _ hpos ((chart p).symm z.2))
  have hR := ne_of_gt (R_positive P (radius P (-(z.1 0*z.1 1))))
  have hk := kappa_ne_zero P
  have hEn := ne_of_gt (E_positive P (radius P (-(z.1 0*z.1 1))))
  let r : StereoCoordinates → ℝ := fun y => radius P (-(y.1 0*y.1 1))
  let s : StereoCoordinates → Sphere := fun y => (chart p).symm y.2
  have h0 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 0) z :=
    ((angleProj 0).analyticAt _).comp analyticAt_fst
  have h1 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp analyticAt_fst
  have hS : AnalyticAt ℝ (fun y => Sigma P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [Sigma,s,chart_inverse_ambient] using
      (hr.pow 2).add (analyticAt_const.mul (hp2.pow 2))
  have hQ : AnalyticAt ℝ (fun y => q (s y)) z := by
    simpa (config := {congrConsts := false}) only [q_eq,s,chart_inverse_ambient] using
      analyticAt_const.sub (hp2.pow 2)
  have hRp : AnalyticAt ℝ (fun y => R P (r y)) z := by
    simpa (config := {congrConsts := false}) only [R] using (hr.pow 2).add analyticAt_const
  have hL : AnalyticAt ℝ (fun y => L P (s y)) z := by
    simpa (config := {congrConsts := false}) only [L] using analyticAt_const.sub (analyticAt_const.mul hQ)
  have hb : AnalyticAt ℝ (fun y => b1 P (r y)) z := by
    simpa (config := {congrConsts := false}) only [b1] using analyticAt_const.mul (hr.add analyticAt_const)
  have hW : AnalyticAt ℝ (fun y => W1 P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [W1] using
      (((analyticAt_const.mul (hr.sub analyticAt_const)).mul hL).sub
        (hRp.mul hb)).div hS hSigma
  have hJ : AnalyticAt ℝ (fun y => J2 P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [J2] using (hQ.div hS hSigma).mul
      ((hb.pow 2).sub
        ((((analyticAt_const.mul hb).mul (hr.sub analyticAt_const)).mul
          (hS.add (hRp.mul hL))).div (hRp.pow 2) (pow_ne_zero 2 hR)))
  have hd0 : 2*(kappa P)^2*(R P (r z))^2*E P (r z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
      (pow_ne_zero 2 hR)) hEn
  have hc0 : AnalyticAt ℝ (fun y => c0 P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [c0] using (hS.mul (hr.sub analyticAt_const)).div
      ((analyticAt_const.mul (hRp.pow 2)).mul hE) hd0
  have hdA : 4*(kappa P)^2*(E P (r z))^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hEn)
  have hA : AnalyticAt ℝ (fun y => aa P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [aa] using hJ.div (analyticAt_const.mul (hE.pow 2)) hdA
  have hdC : 2*kappa P*E P (r z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hk) hEn
  have hC : AnalyticAt ℝ (fun y => cc P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [cc] using hW.div (analyticAt_const.mul hE) hdC
  have hH : AnalyticAt ℝ (fun y => HH P (r y) (s y)) z := by
    simpa (config := {congrConsts := false}) only [HH] using (analyticAt_const.mul hr).div hS hSigma
  have hηi : AnalyticAt ℝ (fun y => radialEta y i) z := by
    simpa (config := {congrConsts := false}) only [radialEta] using
      (h1.mul analyticAt_const).sub (h0.mul analyticAt_const)
  have hηj : AnalyticAt ℝ (fun y => radialEta y j) z := by
    simpa (config := {congrConsts := false}) only [radialEta] using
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

end SixBirdsQGGR.Continuum.C2KerrInnerBifurcation

end

/-! P5075 SOURCE ONLY. Root owns every compiler/axiom check.
Original V2.C2.FAMILY: a DERIVED full-sphere neighborhood with actual
nondegenerate metric and a continuous native timelike orientation.
No target-equivalent structure field, angular-coordinate replacement,
assumed determinant, assumed continuity, or assumed collar endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrInnerBifurcation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2KerrInnerBifurcation
variable (P : Parameters)

def angularB (x : KSpace) : ℝ := P.a^2*(1+HH P (rr P x) x.2)
def angularDen (x : KSpace) : ℝ := Sigma P (rr P x) x.2+angularB P x*q x.2
def angularForm (x : KSpace) (w z : Tangent x.2) : ℝ :=
  Sigma P (rr P x) x.2*C2GlobalSphere.round x.2 w z+angularB P x*axial x.2 w*axial x.2 z
def reducedA (x : KSpace) : ℝ :=
  aa P (rr P x) x.2-(cc P (rr P x) x.2)^2*q x.2/angularDen P x
def shiftedAngular (x : KSpace) (X : Fiber x) : Tangent x.2 :=
  X.2+(cc P (rr P x) x.2/angularDen P x*eta x X) • axialVector x.2
def margin (x : KSpace) : ℝ := c0 P (rr P x) x.2+2*reducedA P x*x.1 0*x.1 1

def orientation (x : KSpace) : Fiber x := (angles 1 (-1),0)
def orientationNorm (x : KSpace) : ℝ := metric P x (orientation x) (orientation x)

theorem angularB_nonnegative (x : KSpace) (hx : x∈collar P) : 0≤ angularB P x := by
  have hr := rr_positive P x hx
  have hSigma := Sigma_positive P _ hr x.2
  have hH : 0 < HH P (rr P x) x.2 :=
    div_pos (mul_pos (mul_pos (by norm_num) P.hM) hr) hSigma
  unfold angularB
  positivity

theorem angularDen_positive (x : KSpace) (hx : x∈collar P) : 0 < angularDen P x := by
  have hSigma := Sigma_positive P _ (rr_positive P x hx) x.2
  have hq : 0≤ q x.2 := by unfold q; positivity
  have hB := angularB_nonnegative P x hx
  unfold angularDen
  nlinarith

theorem angularForm_positive (x : KSpace) (hx : x∈collar P)
    (w : Tangent x.2) (hw : w≠0) : 0 < angularForm P x w w := by
  have hSigma := Sigma_positive P _ (rr_positive P x hx) x.2
  have hn : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hB := angularB_nonnegative P x hx
  unfold angularForm
  rw [round_positive]
  nlinarith [mul_pos hSigma hn,mul_nonneg hB (sq_nonneg (axial x.2 w))]

/-- Actual angular completion of the square on p-perp. -/
theorem angular_shift (x : KSpace) (w z : Tangent x.2) (b c : ℝ) :
    angularForm P x (w+b • axialVector x.2) (z+c • axialVector x.2)=
      angularForm P x w z+angularDen P x*(b*axial x.2 z+c*axial x.2 w)+
      b*c*angularDen P x*q x.2 := by
  have hw := round_axialVector x.2 w
  have hz := round_axialVector x.2 z
  have hk := round_axialVector x.2 (axialVector x.2)
  rw [axial_axialVector] at hk
  have hw' : C2GlobalSphere.round x.2 w (axialVector x.2)=axial x.2 w := by rw [round_symmetric,hw]
  unfold angularForm angularDen
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axial_axialVector]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial] at *
  rw [hz,hw',hk]
  ring

/-- The independent metric is a positive angular form plus an explicit
2x2 radial form. No smooth angular frame or determinant is needed. -/
theorem metric_completed_square (x : KSpace) (hx : x∈collar P) (X Y : Fiber x) :
    metric P x X Y=angularForm P x (shiftedAngular P x X) (shiftedAngular P x Y)-
      c0 P (rr P x) x.2*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
      reducedA P x*eta x X*eta x Y := by
  have hd := ne_of_gt (angularDen_positive P x hx)
  unfold shiftedAngular
  rw [angular_shift]
  unfold metric angularForm reducedA angularB
  field_simp [hd]
  <;> ring

/-- Direct kernel calculation for the explicit radial form. -/
theorem radial_kernel (c b u v x y : ℝ) (hc : c < 0) (hm : c+2*b*u*v < 0)
    (h0 : b*v^2*x+(-c-b*u*v)*y=0)
    (h1 : (-c-b*u*v)*x+b*u^2*y=0) : x=0 ∧ y=0 := by
  have hn : c*(c+2*b*u*v)≠0 := ne_of_gt (mul_pos_of_neg_of_neg hc hm)
  have hx : c*(c+2*b*u*v)*x=0 := by
    linear_combination (-c-b*u*v)*h1-(b*u^2)*h0
  have hy : c*(c+2*b*u*v)*y=0 := by
    linear_combination (-c-b*u*v)*h0-(b*v^2)*h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hn,(mul_eq_zero.mp hy).resolve_left hn⟩

/-- Full ACTUAL-fiber nondegeneracy under a concrete scalar inequality,
which is earned uniformly on a neighborhood below. -/
theorem metric_nondegenerate_of_margin (x : KSpace) (hx : x∈collar P)
    (hm : margin P x < 0) (X : Fiber x) (hX : ∀ Y,metric P x X Y=0) : X=0 := by
  have hshift : shiftedAngular P x X=0 := by
    by_contra hne
    have hp := angularForm_positive P x hx (shiftedAngular P x X) hne
    have h := hX (0,shiftedAngular P x X)
    rw [metric_completed_square P x hx] at h
    simp (config := {congrConsts := false}) only [shiftedAngular,eta,PiLp.zero_apply,zero_mul,mul_zero,sub_zero,zero_sub,
      smul_zero,zero_smul,add_zero,zero_add] at h
    change angularForm P x (shiftedAngular P x X) (shiftedAngular P x X)=0 at h
    linarith
  have h0 := hX (angles 1 0,0)
  have h1 := hX (angles 0 1,0)
  rw [metric_completed_square P x hx] at h0 h1
  rw [hshift] at h0 h1
  have h0' : reducedA P x*(x.1 1)^2*X.1 0+
      (-c0 P (rr P x) x.2-reducedA P x*x.1 0*x.1 1)*X.1 1=0 := by
    simp (config := {congrConsts := false}) [angularForm,C2GlobalSphere.round,eta,angles] at h0
    linear_combination h0
  have h1' : (-c0 P (rr P x) x.2-reducedA P x*x.1 0*x.1 1)*X.1 0+
      reducedA P x*(x.1 0)^2*X.1 1=0 := by
    simp (config := {congrConsts := false}) [angularForm,C2GlobalSphere.round,eta,angles] at h1
    linear_combination h1
  have hr := radial_kernel _ _ _ _ _ _
    (c0_negative P _ (rr_positive P x hx) (radius_collar P _ hx).2.1 x.2) hm h0' h1'
  have hw : X.2=0 := by simpa (config := {congrConsts := false}) [shiftedAngular,eta,hr.1,hr.2] using hshift
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [hr.1,hr.2]
  · exact hw

/-- Explicit norm of the requested fixed actual vector. -/
theorem orientationNorm_formula (x : KSpace) : orientationNorm P x=
    2*c0 P (rr P x) x.2+aa P (rr P x) x.2*(x.1 1+x.1 0)^2 := by
  unfold orientationNorm orientation metric eta
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round,map_zero]
  ring

/- Corner coefficient continuity is proved directly from the actual radius
and sphere inclusion. It is not assumed from a metric smoothness record. -/
theorem corner_coefficients_continuous (p : Sphere) :
    ContinuousAt (fun x : KSpace => c0 P (rr P x) x.2) (corner p) ∧
    ContinuousAt (fun x : KSpace => aa P (rr P x) x.2) (corner p) ∧
    ContinuousAt (fun x : KSpace => cc P (rr P x) x.2) (corner p) ∧
    ContinuousAt (angularDen P) (corner p) ∧
    ContinuousAt (fun x : KSpace => q x.2) (corner p) := by
  have h0 : Continuous (fun x : KSpace => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : KSpace => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  have hs : ContinuousAt productS (corner p) := (h0.mul h1).neg.continuousAt
  have hr : ContinuousAt (rr P) (corner p) := by
    have hbase : productS (corner p)=0 := by simp (config := {congrConsts := false}) [corner,productS,angles]
    have hi : ContinuousAt (radius P) (productS (corner p)) := by
      rw [hbase]
      exact (radius_analytic_zero P).continuousAt
    exact hi.comp hs
  have hz (i : Fin 3) : Continuous (fun x : KSpace => (x.2:E3) i) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have hSigma : ContinuousAt (fun x : KSpace => Sigma P (rr P x) x.2) (corner p) :=
    (hr.pow 2).add (continuousAt_const.mul ((hz 2).continuousAt.pow 2))
  have hq : ContinuousAt (fun x : KSpace => q x.2) (corner p) :=
    ((hz 0).continuousAt.pow 2).add ((hz 1).continuousAt.pow 2)
  have hR : ContinuousAt (fun x : KSpace => R P (rr P x)) (corner p) :=
    (hr.pow 2).add continuousAt_const
  have hE : ContinuousAt (fun x : KSpace => E P (rr P x)) (corner p) := by
    have hi : ContinuousAt (E P) (rr P (corner p)) := by
      rw [rr_corner]
      exact (E_analytic P _ (radii_order P)).continuousAt
    exact hi.comp hr
  have hkneg := kappa_negative P
  have hRpos := R_positive P (rr P (corner p))
  have hEpos := E_positive P (rr P (corner p))
  have hSigman : Sigma P (rr P (corner p)) p≠0 := by
    rw [rr_corner]
    exact ne_of_gt (Sigma_positive P _ (radii_positive P).2 p)
  have hRn : R P (rr P (corner p))≠0 := ne_of_gt (R_positive P _)
  have hEn : E P (rr P (corner p))≠0 := ne_of_gt (E_positive P _)
  have hk := kappa_ne_zero P
  have hH : ContinuousAt (fun x : KSpace => HH P (rr P x) x.2) (corner p) :=
    (continuousAt_const.mul hr).div hSigma hSigman
  have hB : ContinuousAt (angularB P) (corner p) :=
    continuousAt_const.mul (continuousAt_const.add hH)
  have hDen : ContinuousAt (angularDen P) (corner p) := hSigma.add (hB.mul hq)
  have hL : ContinuousAt (fun x : KSpace => L P x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [L] using continuousAt_const.sub (continuousAt_const.mul hq)
  have hb : ContinuousAt (fun x : KSpace => b1 P (rr P x)) (corner p) := by
    simpa (config := {congrConsts := false}) only [b1] using continuousAt_const.mul (hr.add continuousAt_const)
  have hW : ContinuousAt (fun x : KSpace => W1 P (rr P x) x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [W1] using
      (((continuousAt_const.mul (hr.sub continuousAt_const)).mul hL).sub
        (hR.mul hb)).div hSigma hSigman
  have hJ : ContinuousAt (fun x : KSpace => J2 P (rr P x) x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [J2] using (hq.div hSigma hSigman).mul
      ((hb.pow 2).sub ((((continuousAt_const.mul hb).mul
        (hr.sub continuousAt_const)).mul (hSigma.add (hR.mul hL))).div
        (hR.pow 2) (pow_ne_zero 2 hRn)))
  have hd0 : 2*(kappa P)^2*(R P (rr P (corner p)))^2*E P (rr P (corner p))≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
      (pow_ne_zero 2 hRn)) hEn
  have hc0 : ContinuousAt (fun x : KSpace => c0 P (rr P x) x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [c0] using (hSigma.mul (hr.sub continuousAt_const)).div
      ((continuousAt_const.mul (hR.pow 2)).mul hE) hd0
  have hdA : 4*(kappa P)^2*(E P (rr P (corner p)))^2≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hEn)
  have hA : ContinuousAt (fun x : KSpace => aa P (rr P x) x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [aa] using hJ.div (continuousAt_const.mul (hE.pow 2)) hdA
  have hdC : 2*kappa P*E P (rr P (corner p))≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hk) hEn
  have hC : ContinuousAt (fun x : KSpace => cc P (rr P x) x.2) (corner p) := by
    simpa (config := {congrConsts := false}) only [cc] using hW.div (continuousAt_const.mul hE) hdC
  exact ⟨hc0,hA,hC,hDen,hq⟩

theorem corner_margin_continuous (p : Sphere) : ContinuousAt (margin P) (corner p) := by
  rcases corner_coefficients_continuous P p with ⟨hc,ha,hcc,hd,hq⟩
  have hdn := ne_of_gt (angularDen_positive P (corner p) (corner_mem P p))
  have hb : ContinuousAt (reducedA P) (corner p) :=
    ha.sub (((hcc.pow 2).mul hq).div hd hdn)
  have h0 := ((angleProj 0).continuous.comp continuous_fst).continuousAt (x:=corner p)
  have h1 := ((angleProj 1).continuous.comp continuous_fst).continuousAt (x:=corner p)
  exact hc.add (((continuousAt_const.mul hb).mul h0).mul h1)

theorem corner_orientationNorm_continuous (p : Sphere) :
    ContinuousAt (orientationNorm P) (corner p) := by
  rcases corner_coefficients_continuous P p with ⟨hc,ha,hcc,hd,hq⟩
  have h0 := ((angleProj 0).continuous.comp continuous_fst).continuousAt (x:=corner p)
  have h1 := ((angleProj 1).continuous.comp continuous_fst).continuousAt (x:=corner p)
  change ContinuousAt (fun x : KSpace => orientationNorm P x) (corner p)
  simp_rw (config := {congrConsts := false}) [orientationNorm_formula]
  exact (continuousAt_const.mul hc).add (ha.mul ((h1.add h0).pow 2))

def good (x : KSpace) : Prop := x∈collar P ∧ margin P x < 0 ∧ orientationNorm P x < 0

theorem good_eventually_corner (p : Sphere) : ∀ᶠ x in 𝓝 (corner p),good P x := by
  have hc : ∀ᶠ x in 𝓝 (corner p),x∈collar P := (collar_open P).mem_nhds (corner_mem P p)
  have hm : margin P (corner p) < 0 := by
    unfold margin
    rw [rr_corner]
    simpa (config := {congrConsts := false}) [corner,angles] using
      c0_negative P _ (radii_positive P).2 (radii_order P) p
  have ht : orientationNorm P (corner p) < 0 := corner_timelike P p
  have hme := (corner_margin_continuous P p).tendsto.eventually (Iio_mem_nhds hm)
  have hte := (corner_orientationNorm_continuous P p).tendsto.eventually (Iio_mem_nhds ht)
  exact hc.and (hme.and hte)

/-- Compactness over the ENTIRE actual sphere earns ONE nonempty radial
neighborhood. No point-dependent radius is promoted to a uniform one. -/
theorem exists_uniform_neighborhood : ∃ δ : ℝ,0 < δ ∧
    ∀ z : E2,‖z‖ < δ → ∀ p : Sphere,good P (z,p) := by
  have hK : IsCompact (univ : Set Sphere) := isCompact_univ
  have he : ∀ᶠ z : E2 in 𝓝 (0:E2),∀ p : Sphere,good P (z,p) := by
    have h := hK.eventually_forall_of_forall_eventually (x₀:=(0:E2))
      (P:=fun z p => good P (z,p)) (fun p hp => by
        simpa (config := {congrConsts := false}) [corner,Null.angles_zero] using good_eventually_corner P p)
    simpa (config := {congrConsts := false}) using h
  rcases Metric.eventually_nhds_iff.mp he with ⟨δ,hδ,hall⟩
  exact ⟨δ,hδ,fun z hz p => hall (by simpa (config := {congrConsts := false}) using hz) p⟩

def neighborhoodSize : ℝ := Classical.choose (exists_uniform_neighborhood P)
theorem neighborhoodSize_positive : 0 < neighborhoodSize P :=
  (Classical.choose_spec (exists_uniform_neighborhood P)).1
def neighborhood : Set KSpace := {x | ‖x.1‖ < neighborhoodSize P}
theorem neighborhood_open : IsOpen (neighborhood P) :=
  isOpen_lt (continuous_fst.norm) continuous_const

theorem neighborhood_good (x : KSpace) (hx : x∈neighborhood P) : good P x :=
  (Classical.choose_spec (exists_uniform_neighborhood P)).2 x.1 hx x.2

theorem whole_corner_in_neighborhood (p : Sphere) : corner p∈neighborhood P := by
  simpa (config := {congrConsts := false}) [neighborhood,corner,Null.angles_zero] using neighborhoodSize_positive P

theorem neighborhood_nonempty : (neighborhood P).Nonempty :=
  ⟨corner north,whole_corner_in_neighborhood P north⟩

theorem neighborhood_subset_collar : neighborhood P⊆collar P :=
  fun x hx => (neighborhood_good P x hx).1

theorem neighborhood_nondegenerate (x : KSpace) (hx : x∈neighborhood P)
    (X : Fiber x) (hX : ∀ Y,metric P x X Y=0) : X=0 :=
  metric_nondegenerate_of_margin P x (neighborhood_good P x hx).1
    (neighborhood_good P x hx).2.1 X hX

theorem neighborhood_native_nondegenerate (x : KSpace) (hx : x∈neighborhood P)
    (X : TangentSpace ProductModel x)
    (hX : ∀ Y : TangentSpace ProductModel x,
      metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)=0) : X=0 := by
  have h := neighborhood_nondegenerate P x hx (actualProductTangentEquiv x X)
    (fun Z => by simpa (config := {congrConsts := false}) using hX ((actualProductTangentEquiv x).symm Z))
  exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) using h)

theorem neighborhood_orientation_timelike (x : KSpace) (hx : x∈neighborhood P) :
    metric P x (orientation x) (orientation x) < 0 := (neighborhood_good P x hx).2.2

/- Continuity is in the ACTUAL native tangent bundle topology. The sphere
component is its genuine zero section, not a selected angular frame. -/
def nativeOrientation (x : KSpace) : TangentSpace ProductModel x := (angles 1 (-1),0)
def nativeOrientationSection (x : KSpace) : TangentBundle ProductModel KSpace :=
  ⟨x,nativeOrientation x⟩

theorem nativeOrientation_return (x : KSpace) :
    actualProductTangentEquiv x (nativeOrientation x)=orientation x := by
  change (angles 1 (-1),manifoldTangentEquiv x.2 0)=(angles 1 (-1),(0 : Tangent x.2))
  rw [map_zero]

theorem nativeOrientationSection_continuous : Continuous nativeOrientationSection := by
  let rad : KSpace → TangentBundle 𝓘(ℝ,E2) E2 :=
    fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm (x.1,angles 1 (-1))
  let ang : KSpace → TangentBundle (𝓡 2) Sphere := fun x => ⟨x.2,0⟩
  have hr : Continuous rad :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have ha : Continuous ang := by
    let sphereTangents : Sphere → Type := fun q => TangentSpace (𝓡 2) q
    have hz : Continuous (Bundle.zeroSection E2 sphereTangents) :=
      (Bundle.contMDiff_zeroSection (𝕜:=ℝ) (B:=Sphere) (F:=E2)
        (E:=sphereTangents) (IB:=𝓡 2) (n:=∞)).continuous
    exact hz.comp continuous_snd
  have hi : Continuous (equivTangentBundleProd 𝓘(ℝ,E2) E2 (𝓡 2) Sphere).symm :=
    (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,E2)) (I':=𝓡 2) (n:=∞)).continuous
  exact hi.comp (hr.prodMk ha)

theorem neighborhood_nativeOrientation_continuous :
    Continuous (fun x : neighborhood P => nativeOrientationSection x.1) :=
  nativeOrientationSection_continuous.comp continuous_subtype_val

theorem neighborhood_native_orientation_timelike (x : KSpace) (hx : x∈neighborhood P) :
    metric P x (actualProductTangentEquiv x (nativeOrientation x))
      (actualProductTangentEquiv x (nativeOrientation x)) < 0 := by
  rw [nativeOrientation_return]
  exact neighborhood_orientation_timelike P x hx

end SixBirdsQGGR.Continuum.C2KerrInnerBifurcation

end
