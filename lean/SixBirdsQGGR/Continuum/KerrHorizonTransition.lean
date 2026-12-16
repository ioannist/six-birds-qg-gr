import SixBirdsQGGR.Continuum.C2KerrVaidya
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Log.Deriv


/-! P5048 SOURCE ONLY; ROOT OWNS ALL COMPILER AND AXIOM CHECKS.
Original milestone V2.C2.FAMILY. This is a concrete whole-S² overlap bridge,
not the maximal analytic Kerr atlas or an event/Cauchy-horizon recognition.
All maps, rotations, radial primitives, and metric-normal vectors are actual
functions. No target or transition theorem is an assumed record field.
The proposed proofs below have NEVER been compiled by the construction agent.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrHorizonTransition
open C2GlobalSphere C2KerrVaidya

/- Radial primitives: Real.log is the real log of the absolute value.
No value or derivative at either root is used in a transition theorem. -/
abbrev rp := C2KerrTarget.outerRadius
abbrev rm := C2KerrTarget.innerRadius
def Delta (M a r : ℝ) : ℝ := r^2-2*M*r+a^2
def gap (M a : ℝ) : ℝ := rp M a-rm M a
def tortoise (M a r : ℝ) : ℝ := r+
    (2*M*rp M a/gap M a)*Real.log (r-rp M a)-
    (2*M*rm M a/gap M a)*Real.log (r-rm M a)
def azimuth (M a r : ℝ) : ℝ :=
    a/gap M a*(Real.log (r-rp M a)-Real.log (r-rm M a))
def timeSlope (M a r : ℝ) : ℝ := 2*(r^2+a^2)/Delta M a r
def angleSlope (M a r : ℝ) : ℝ := 2*a/Delta M a r

theorem root_sum (M a : ℝ) : rp M a+rm M a=2*M := by
  unfold rp rm C2KerrTarget.outerRadius C2KerrTarget.innerRadius
  ring
theorem root_product (M a : ℝ) (hsub : a^2<M^2) : rp M a*rm M a=a^2 := by
  have hs := Real.sq_sqrt (show 0≤M^2-a^2 by linarith)
  unfold rp rm C2KerrTarget.outerRadius C2KerrTarget.innerRadius
  nlinarith
theorem Delta_factor (M a r : ℝ) (hsub : a^2<M^2) :
    Delta M a r=(r-rp M a)*(r-rm M a) := by
  unfold Delta
  linear_combination r*(root_sum M a)-(root_product M a hsub)

theorem gap_positive (M a : ℝ) (hsub : a^2<M^2) : 0<gap M a := by
  exact sub_pos.mpr (C2KerrTarget.horizon_radii_distinct M a hsub)

theorem tortoise_derivative (M a r : ℝ) (hsub : a^2<M^2)
    (hp : r≠rp M a) (hm : r≠rm M a) :
    HasDerivAt (tortoise M a) ((r^2+a^2)/Delta M a r) r := by
  have hlp := ((hasDerivAt_id r).sub_const (rp M a)).log (sub_ne_zero.mpr hp)
  have hlm := ((hasDerivAt_id r).sub_const (rm M a)).log (sub_ne_zero.mpr hm)
  have h := ((hasDerivAt_id r).add (hlp.const_mul (2*M*rp M a/gap M a))).sub
    (hlm.const_mul (2*M*rm M a/gap M a))
  simp only [id_eq] at h
  convert h using 1 <;> try rfl
  rw [Delta_factor M a r hsub]
  have hg := ne_of_gt (gap_positive M a hsub)
  have hs := root_sum M a
  have hp' := root_product M a hsub
  field_simp [hg,sub_ne_zero.mpr hp,sub_ne_zero.mpr hm]
  unfold gap at *
  linear_combination ((rp M a-rm M a)*r)*hs-(rp M a-rm M a)*hp'

theorem azimuth_derivative (M a r : ℝ) (hsub : a^2<M^2)
    (hp : r≠rp M a) (hm : r≠rm M a) :
    HasDerivAt (azimuth M a) (a/Delta M a r) r := by
  have hlp := ((hasDerivAt_id r).sub_const (rp M a)).log (sub_ne_zero.mpr hp)
  have hlm := ((hasDerivAt_id r).sub_const (rm M a)).log (sub_ne_zero.mpr hm)
  have h := (hlp.sub hlm).const_mul (a/gap M a)
  simp only [id_eq] at h
  convert h using 1 <;> try rfl
  rw [Delta_factor M a r hsub]
  field_simp [ne_of_gt (gap_positive M a hsub),sub_ne_zero.mpr hp,sub_ne_zero.mpr hm]
  unfold gap
  ring

/- Actual axial rotations of Euclidean R³ and its unit sphere. -/
def rotate (t : ℝ) (x : E3) : E3 :=
  vec3 (Real.cos t*x 0-Real.sin t*x 1)
    (Real.sin t*x 0+Real.cos t*x 1) (x 2)

theorem inner_coordinates (x y : E3) :
    inner ℝ x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp (config := {congrConsts := false}) [PiLp.inner_apply,Fin.sum_univ_succ] <;> ring

theorem rotate_inner (t : ℝ) (x y : E3) :
    inner ℝ (rotate t x) (rotate t y)=inner ℝ x y := by
  rw [rotate,rotate,inner_vec3,inner_coordinates]
  linear_combination (x 0*y 0+x 1*y 1)*(Real.sin_sq_add_cos_sq t)

theorem rotate_add (t : ℝ) (x y : E3) : rotate t (x+y)=rotate t x+rotate t y := by
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [rotate,vec3] <;> ring

theorem rotate_smul (t c : ℝ) (x : E3) : rotate t (c • x)=c • rotate t x := by
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [rotate,vec3,smul_eq_mul] <;> ring

theorem rotate_comp (t s : ℝ) (x : E3) : rotate t (rotate s x)=rotate (t+s) x := by
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [rotate,vec3,Real.sin_add,Real.cos_add] <;> ring

@[simp] theorem rotate_zero (x : E3) : rotate 0 x=x := by
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [rotate,vec3]

@[simp] theorem rotate_z (t : ℝ) (x : E3) : (rotate t x) 2=x 2 := rfl

def sphereRotate (t : ℝ) (p : Sphere) : Sphere := ⟨rotate t p,by
  rw [mem_sphere_zero_iff_norm]
  have hi := rotate_inner t (p:E3) (p:E3)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hi
  nlinarith [norm_nonneg (rotate t (p:E3))]⟩

theorem sphereRotate_comp (t s : ℝ) (p : Sphere) :
    sphereRotate t (sphereRotate s p)=sphereRotate (t+s) p := by
  apply Subtype.ext
  exact rotate_comp t s p
@[simp] theorem sphereRotate_zero (p : Sphere) : sphereRotate 0 p=p := by
  apply Subtype.ext
  exact rotate_zero p

/-- Differential of a FIXED axial rotation. -/
def tangentRotate (t : ℝ) (p : Sphere) (w : Tangent p) : Tangent (sphereRotate t p) :=
  ⟨rotate t w,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [show (sphereRotate t p:E3)=rotate t p by rfl,rotate_inner]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property⟩

def q (p : Sphere) : ℝ := (p:E3) 0^2+(p:E3) 1^2
/-- Global axial vector. In particular it is ZERO at both poles. -/
def axialVector (p : Sphere) : Tangent p := ⟨vec3 (-(p:E3) 1) ((p:E3) 0) 0,by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [inner_coordinates]
  simp (config := {congrConsts := false}) [vec3]
  ring⟩

theorem q_eq (p : Sphere) : q p=1-(p:E3) 2^2 := by
  have hi := pole_inner p
  rw [inner_coordinates] at hi
  unfold q
  nlinarith

theorem round_axialVector (p : Sphere) (w : Tangent p) :
    C2GlobalSphere.round p (axialVector p) w=axial p w := by
  change inner ℝ (vec3 (-(p:E3) 1) ((p:E3) 0) 0) (w:E3)=
    (p:E3) 0*(w:E3) 1-(p:E3) 1*(w:E3) 0
  rw [inner_coordinates]
  simp (config := {congrConsts := false}) [vec3]
  ring

theorem axial_axialVector (p : Sphere) : axial p (axialVector p)=q p := by
  change (p:E3) 0*(vec3 (-(p:E3) 1) ((p:E3) 0) 0) 1-
    (p:E3) 1*(vec3 (-(p:E3) 1) ((p:E3) 0) 0) 0=q p
  simp (config := {congrConsts := false}) [q,vec3]
  ring

theorem tangentRotate_axial (t : ℝ) (p : Sphere) (w : Tangent p) :
    axial (sphereRotate t p) (tangentRotate t p w)=axial p w := by
  change (rotate t (p:E3)) 0*(rotate t (w:E3)) 1-
    (rotate t (p:E3)) 1*(rotate t (w:E3)) 0=_
  simp (config := {congrConsts := false}) only [rotate,vec3,Matrix.cons_val_zero,Matrix.cons_val_one]
  change _ = (p:E3) 0*(w:E3) 1-(p:E3) 1*(w:E3) 0
  linear_combination ((p:E3) 0*(w:E3) 1-(p:E3) 1*(w:E3) 0)*
    (Real.sin_sq_add_cos_sq t)

theorem tangentRotate_round (t : ℝ) (p : Sphere) (w z : Tangent p) :
    C2GlobalSphere.round (sphereRotate t p) (tangentRotate t p w) (tangentRotate t p z)=C2GlobalSphere.round p w z :=
  rotate_inner t w z

/- Exact domain and actual invertible overlap maps. -/
def overlap (M a : ℝ) : Set Space := {x | 0<x.1 1 ∧ Delta M a (x.1 1)≠0}
def exteriorBlock (M a : ℝ) : Set Space := {x | rp M a<x.1 1}
def middleBlock (M a : ℝ) : Set Space := {x | rm M a<x.1 1 ∧ x.1 1<rp M a}
def innerPositiveBlock (M a : ℝ) : Set Space := {x | 0<x.1 1 ∧ x.1 1<rm M a}

theorem overlap_excludes_roots (M a : ℝ) (hsub : a^2<M^2) (x : Space)
    (hx : x∈overlap M a) : x.1 1≠rp M a ∧ x.1 1≠rm M a := by
  have hD := hx.2
  rw [Delta_factor M a (x.1 1) hsub] at hD
  exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hD).1,
    sub_ne_zero.mp (mul_ne_zero_iff.mp hD).2⟩

/-- The overlap has exactly the three positive-r Carter radial blocks.
This does not claim coverage of a maximal spacetime. -/
theorem overlap_three_blocks (M a : ℝ) (hM : 0<M) (ha : a≠0) (hsub : a^2<M^2) :
    overlap M a=exteriorBlock M a ∪ middleBlock M a ∪ innerPositiveBlock M a := by
  have hpos := C2KerrTarget.horizon_radius_positive M a hM ha hsub
  have horder := C2KerrTarget.horizon_radii_distinct M a hsub
  ext x
  constructor
  · intro hx
    have hn := overlap_excludes_roots M a hsub x hx
    by_cases ho : rp M a<x.1 1
    · exact Or.inl (Or.inl ho)
    · have ho' : x.1 1<rp M a := lt_of_le_of_ne (le_of_not_gt ho) hn.1
      by_cases hi : rm M a<x.1 1
      · exact Or.inl (Or.inr ⟨hi,ho'⟩)
      · exact Or.inr ⟨hx.1,lt_of_le_of_ne (le_of_not_gt hi) hn.2⟩
  · intro hx
    rcases hx with (ho | hi) | hi
    · refine ⟨lt_trans hpos.2 ho,?_⟩
      rw [Delta_factor M a (x.1 1) hsub]
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt ho))
        (sub_ne_zero.mpr (ne_of_gt (lt_trans horder ho)))
    · refine ⟨lt_trans hpos.1 hi.1,?_⟩
      rw [Delta_factor M a (x.1 1) hsub]
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hi.2))
        (sub_ne_zero.mpr (ne_of_gt hi.1))
    · refine ⟨hi.1,?_⟩
      rw [Delta_factor M a (x.1 1) hsub]
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt (lt_trans hi.2 horder)))
        (sub_ne_zero.mpr (ne_of_lt hi.2))

/-- ε=1: outgoing to ingoing; ε=-1: its actual inverse.
Total definitions at the excluded roots are never used as overlap charts. -/
def transition (ε M a : ℝ) (x : Space) : Space :=
  (angles (x.1 0+ε*2*tortoise M a (x.1 1)) (x.1 1),
    sphereRotate (ε*2*azimuth M a (x.1 1)) x.2)

@[simp] theorem transition_r (ε M a : ℝ) (x : Space) : (transition ε M a x).1 1=x.1 1 := rfl
@[simp] theorem transition_z (ε M a : ℝ) (x : Space) :
    ((transition ε M a x).2:E3) 2=(x.2:E3) 2 := rfl

theorem transition_inverse (ε M a : ℝ) (x : Space) :
    transition (-ε) M a (transition ε M a x)=x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [transition,angles] <;> ring
  · change sphereRotate ((-ε)*2*azimuth M a (x.1 1))
      (sphereRotate (ε*2*azimuth M a (x.1 1)) x.2)=x.2
    rw [sphereRotate_comp]
    convert sphereRotate_zero x.2 using 1 <;> ring

theorem transition_mem_overlap (ε M a : ℝ) (x : Space) :
    transition ε M a x∈overlap M a ↔ x∈overlap M a := Iff.rfl

/-- ACTUAL candidate differential, earned analytically in the curve lemmas
below: both radial twists act on genuine whole-sphere tangent vectors. -/
def transitionTangent (ε M a : ℝ) (x : Space) (u : C2GlobalSphere.Fiber x) : C2GlobalSphere.Fiber (transition ε M a x) :=
  (angles (u.1 0+ε*timeSlope M a (x.1 1)*u.1 1) (u.1 1),
    tangentRotate (ε*2*azimuth M a (x.1 1)) x.2
      (u.2+(ε*angleSlope M a (x.1 1)*u.1 1) • axialVector x.2))

theorem transition_axial (ε M a : ℝ) (x : Space) (u : C2GlobalSphere.Fiber x) :
    axial (transition ε M a x).2 (transitionTangent ε M a x u).2=
      axial x.2 u.2+ε*angleSlope M a (x.1 1)*u.1 1*q x.2 := by
  dsimp only [transition,transitionTangent]
  rw [tangentRotate_axial,map_add,map_smul,axial_axialVector]
  rfl

theorem transition_round (ε M a : ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) :
    C2GlobalSphere.round (transition ε M a x).2 (transitionTangent ε M a x u).2
      (transitionTangent ε M a x v).2=C2GlobalSphere.round x.2 u.2 v.2+
      (ε*angleSlope M a (x.1 1))*(axial x.2 u.2*v.1 1+u.1 1*axial x.2 v.2)+
      (ε*angleSlope M a (x.1 1))^2*u.1 1*v.1 1*q x.2 := by
  dsimp only [transition,transitionTangent]
  rw [tangentRotate_round]
  have hu := round_axialVector x.2 u.2
  have hv := round_axialVector x.2 v.2
  have hK := round_axialVector x.2 (axialVector x.2)
  rw [axial_axialVector] at hK
  have hu' : C2GlobalSphere.round x.2 u.2 (axialVector x.2)=axial x.2 u.2 := by
    rw [round_symmetric,hu]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial] at *
  rw [hv,hu',hK]
  ring

/-- Independent outgoing Kerr form; s=1 is precisely P5018's ingoing Kerr.
The angular s-independent terms and BOTH s-dependent radial terms matter. -/
def signedKerr (s M a : ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) : ℝ :=
  -(1-kerrH M a x)*u.1 0*v.1 0+s*(u.1 0*v.1 1+u.1 1*v.1 0)-
    s*a*(axial x.2 u.2*v.1 1+u.1 1*axial x.2 v.2)-
    a*kerrH M a x*(axial x.2 u.2*v.1 0+u.1 0*axial x.2 v.2)+
    rhoSq a x*C2GlobalSphere.round x.2 u.2 v.2+
    a^2*(1+kerrH M a x)*axial x.2 u.2*axial x.2 v.2

theorem signedKerr_ing (M a : ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) :
    signedKerr 1 M a x u v=kerr M a x u v := by
  unfold signedKerr kerr
  ring

theorem signedKerr_null_return (s M a : ℝ) (x : Space) (hx : x∈domain) (u v : C2GlobalSphere.Fiber x) :
    signedKerr s M a x u v=Null.pairing x.2 (twist a x) (kerrH M a x) (rho a x) s u v := by
  unfold signedKerr Null.pairing Null.N Null.L
  rw [rho_square a x hx]
  simp (config := {congrConsts := false}) only [twist,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem signedKerr_nondegenerate (s M a : ℝ) (hs : s^2=1) (x : Space) (hx : x∈domain)
    (u : C2GlobalSphere.Fiber x) (hu : ∀ v,signedKerr s M a x u v=0) : u=0 := by
  apply Null.pairing_nondegenerate _ _ _ _ _ (rho_positive a x hx) hs u
  intro v
  rw [←signedKerr_null_return s M a x hx]
  exact hu v

/-- FULL BILINEAR PULLBACK, including the dr–axial mixed terms.
No use of an Euler/longitude chart, no deletion of the poles. -/
theorem actual_full_sphere_metric_transition (M a : ℝ) (x : Space)
    (hx : x∈overlap M a) (u v : C2GlobalSphere.Fiber x) :
    kerr M a (transition 1 M a x) (transitionTangent 1 M a x u)
      (transitionTangent 1 M a x v)=signedKerr (-1) M a x u v := by
  have hS := ne_of_gt (rhoSq_positive a x hx.1)
  have hD := hx.2
  have hSigma : rhoSq a (transition 1 M a x)=rhoSq a x := rfl
  have hH : kerrH M a (transition 1 M a x)=kerrH M a x := rfl
  unfold kerr
  rw [hSigma,hH,transition_axial,transition_axial,transition_round]
  simp (config := {congrConsts := false}) only [transitionTangent,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
  rw [q_eq]
  unfold signedKerr kerrH rhoSq timeSlope angleSlope Delta at *
  generalize hsEq : (x.1 1)^2+a^2*((x.2:E3) 2)^2 = sigma0 at hS ⊢
  generalize hdEq : (x.1 1)^2-2*M*x.1 1+a^2 = delta0 at hD ⊢
  field_simp [hS,hD]
  subst sigma0
  subst delta0
  ring

/- Causal-patch incidence matters: the SAME connected pair of charts
cannot be glued on every block while keeping a global time orientation. -/
def outgoingKerrOrientation (M a : ℝ) (x : Space) : C2GlobalSphere.Fiber x :=
  Null.orientation x.2 (kerrH M a x) (-1)
def orientationNumerator (M a : ℝ) (x : Space) : ℝ :=
  rhoSq a x*Delta M a (x.1 1)+2*M^2*(x.1 1)^2

theorem orientationNumerator_sum_of_squares (M a : ℝ) (x : Space) :
    orientationNumerator M a x=(rhoSq a x-M*x.1 1)^2+(M*x.1 1)^2+
      rhoSq a x*a^2*q x.2 := by
  rw [q_eq]
  unfold orientationNumerator rhoSq Delta
  ring

theorem orientationNumerator_positive (M a : ℝ) (hM : 0<M) (x : Space) (hx : x∈domain) :
    0<orientationNumerator M a x := by
  rw [orientationNumerator_sum_of_squares]
  have hmid : 0<(M*x.1 1)^2 := sq_pos_of_pos (mul_pos hM hx)
  have hlast : 0≤rhoSq a x*a^2*q x.2 := by
    unfold q
    exact mul_nonneg (mul_nonneg (rhoSq_positive a x hx).le (sq_nonneg a))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith [sq_nonneg (rhoSq a x-M*x.1 1)]

/-- Negative on Delta>0, positive on Delta<0. This is an ACTUAL metric
comparison of the chosen time orientations, not an orientation label. -/
theorem transition_orientation_pairing (M a : ℝ) (x : Space) (hx : x∈overlap M a) :
    kerr M a (transition 1 M a x)
      (transitionTangent 1 M a x (outgoingKerrOrientation M a x))
      (kerrOrientation M a (transition 1 M a x))=
      -(orientationNumerator M a x/(rhoSq a x*Delta M a (x.1 1))) := by
  have hS := ne_of_gt (rhoSq_positive a x hx.1)
  have hD := hx.2
  have hSigma : rhoSq a (transition 1 M a x)=rhoSq a x := rfl
  have hH : kerrH M a (transition 1 M a x)=kerrH M a x := rfl
  have hO : kerrOrientation M a (transition 1 M a x)=
      Null.orientation (transition 1 M a x).2 (kerrH M a (transition 1 M a x)) 1 := rfl
  rw [hO]
  unfold kerr
  rw [transition_axial]
  simp (config := {congrConsts := false}) only [outgoingKerrOrientation,Null.orientation,transitionTangent,
    angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_zero,C2GlobalSphere.round,Submodule.coe_zero,inner_zero_right,mul_zero,zero_mul,add_zero,zero_add,one_mul,neg_neg]
  rw [hH,q_eq]
  unfold orientationNumerator kerrH rhoSq timeSlope angleSlope Delta at *
  generalize hsEq : (x.1 1)^2+a^2*((x.2:E3) 2)^2 = sigma0 at hS ⊢
  generalize hdEq : (x.1 1)^2-2*M*x.1 1+a^2 = delta0 at hD ⊢
  field_simp [hS,hD]
  subst sigma0
  subst delta0
  ring

/- Actual analytic derivatives, using all ambient curves rather than
assuming transitionTangent is a derivative. Together with the explicit
smooth coordinate formulas this determines the genuine manifold derivative.
-/
theorem hasDerivAt_vec3 (f g h : ℝ → ℝ) (f' g' h' t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => vec3 (f s) (g s) (h s)) (vec3 f' g' h') t := by
  have hp : HasDerivAt (fun s => ![f s,g s,h s]) ![f',g',h'] t :=
    hasDerivAt_pi.mpr (by intro i; fin_cases i <;> assumption)
  exact (PiLp.hasFDerivAt_toLp 2 ![f t,g t,h t]).comp_hasDerivAt t hp

theorem rotate_curve_derivative (θ : ℝ → ℝ) (P : ℝ → E3)
    (t θ' : ℝ) (W : E3) (hθ : HasDerivAt θ θ' t)
    (hP : ∀ i,HasDerivAt (fun s => P s i) (W i) t) :
    HasDerivAt (fun s => rotate (θ s) (P s))
      (rotate (θ t) (W+θ' • vec3 (-(P t) 1) ((P t) 0) 0)) t := by
  have h := hasDerivAt_vec3 _ _ _ _ _ _ t
    ((hθ.cos.mul (hP 0)).sub (hθ.sin.mul (hP 1)))
    ((hθ.sin.mul (hP 0)).add (hθ.cos.mul (hP 1))) (hP 2)
  convert h using 1 <;> try rfl
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [rotate,vec3,smul_eq_mul] <;> ring

/-- For EVERY actual sphere curve, the angular component derivative is
exactly the angular component of transitionTangent. This theorem includes
radial variation and the previously easy-to-miss axial radial contribution.
-/
theorem transition_sphere_curve_derivative (ε M a : ℝ) (hsub : a^2<M^2)
    (R : ℝ → ℝ) (P : ℝ → Sphere) (t r' : ℝ) (W : Tangent (P t))
    (hR : HasDerivAt R r' t)
    (hP : ∀ i,HasDerivAt (fun s => (P s:E3) i) ((W:E3) i) t)
    (hp : R t≠rp M a) (hm : R t≠rm M a) :
    HasDerivAt (fun s => (sphereRotate (ε*2*azimuth M a (R s)) (P s):E3))
      (rotate (ε*2*azimuth M a (R t))
        ((W:E3)+(ε*angleSlope M a (R t)*r') • (axialVector (P t):E3))) t := by
  have ha := ((azimuth_derivative M a (R t) hsub hp hm).comp t hR).const_mul (ε*2)
  convert rotate_curve_derivative (fun s => ε*2*azimuth M a (R s))
    (fun s => (P s:E3)) t _ (W:E3) ha hP using 1 <;>
    simp (config := {congrConsts := false}) [angleSlope,axialVector] <;> ring

theorem transition_time_curve_derivative (ε M a : ℝ) (hsub : a^2<M^2)
    (V R : ℝ → ℝ) (t v' r' : ℝ) (hV : HasDerivAt V v' t) (hR : HasDerivAt R r' t)
    (hp : R t≠rp M a) (hm : R t≠rm M a) :
    HasDerivAt (fun s => V s+ε*2*tortoise M a (R s))
      (v'+ε*timeSlope M a (R t)*r') t := by
  convert hV.add (((tortoise_derivative M a (R t) hsub hp hm).comp t hR).const_mul (ε*2)) using 1 <;>
    simp (config := {congrConsts := false}) [timeSlope] <;> ring

/- Metric-derived nullity of BOTH actual full-sphere radius level sets. -/
def radiusGradient (M a : ℝ) (x : Space) : C2GlobalSphere.Fiber x :=
  (angles (((x.1 1)^2+a^2)/rhoSq a x) (Delta M a (x.1 1)/rhoSq a x),
    (a/rhoSq a x) • axialVector x.2)

theorem radiusGradient_return (M a : ℝ) (x : Space) (hx : x∈domain) (u : C2GlobalSphere.Fiber x) :
    kerr M a x (radiusGradient M a x) u=u.1 1 := by
  have hS := ne_of_gt (rhoSq_positive a x hx)
  unfold kerr radiusGradient
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_smul,smul_eq_mul,axial_axialVector]
  have hround : C2GlobalSphere.round x.2 ((a/rhoSq a x) • axialVector x.2) u.2=
      a/rhoSq a x*axial x.2 u.2 := by
    simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_smul,inner_smul_left,starRingEnd_apply,star_trivial]
    rw [show inner ℝ (axialVector x.2:E3) (u.2:E3)=axial x.2 u.2 from round_axialVector _ _]
  rw [hround,q_eq]
  unfold kerrH rhoSq Delta at *
  field_simp [hS]
  <;> ring

theorem radiusGradient_norm (M a : ℝ) (x : Space) (hx : x∈domain) :
    kerr M a x (radiusGradient M a x) (radiusGradient M a x)=
      Delta M a (x.1 1)/rhoSq a x := by
  rw [radiusGradient_return M a x hx]
  rfl

/-- Nonzero normal even where its squared norm vanishes. -/
theorem radiusGradient_nonzero (M a : ℝ) (x : Space) (hx : x∈domain) :
    radiusGradient M a x≠0 := by
  intro hz
  have h := radiusGradient_return M a x hx (angles 0 1,0)
  rw [hz] at h
  simp (config := {congrConsts := false}) [kerr,angles,C2GlobalSphere.round] at h

def radiusLevel (h : ℝ) : Set Space := {x | x.1 1=h}
def horizonPoint (v h : ℝ) (p : Sphere) : Space := (angles v h,p)

theorem both_full_sphere_horizon_points (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (v : ℝ) (p : Sphere) :
    horizonPoint v (rm M a) p∈domain ∧ horizonPoint v (rp M a) p∈domain :=
  C2KerrTarget.horizon_radius_positive M a hM ha hsub

theorem Delta_roots (M a : ℝ) (hsub : a^2<M^2) :
    Delta M a (rm M a)=0 ∧ Delta M a (rp M a)=0 := by
  constructor <;> rw [Delta_factor M a _ hsub] <;> ring

/-- Tangency, metric normality and nullity are DERIVED from g, not stipulated
by a definition calling Delta=0 a horizon. Hypotheses identify a smooth
radius level; global event/Cauchy recognition is deliberately not asserted. -/
theorem null_level_from_metric (M a h : ℝ) (hh : 0<h) (hD : Delta M a h=0)
    (x : Space) (hx : x∈radiusLevel h) :
    radiusGradient M a x≠0 ∧ (radiusGradient M a x).1 1=0 ∧
      kerr M a x (radiusGradient M a x) (radiusGradient M a x)=0 ∧
      (∀ u : C2GlobalSphere.Fiber x,u.1 1=0 → kerr M a x (radiusGradient M a x) u=0) := by
  have hr : x.1 1=h := hx
  have hdom : x∈domain := by change 0<x.1 1; rw [hr]; exact hh
  refine ⟨radiusGradient_nonzero M a x hdom,?_,?_,?_⟩
  · change Delta M a (x.1 1)/rhoSq a x=0
    rw [hr,hD,zero_div]
  · rw [radiusGradient_norm M a x hdom,hr,hD,zero_div]
  · intro u hu
    rw [radiusGradient_return M a x hdom u,hu]

/-- Both complete S² level sets, with all v∈ℝ, have the derived null
normal. The labels event and Cauchy require the separate global atlas proof. -/
theorem both_null_levels (M a : ℝ) (hM : 0<M) (ha : a≠0) (hsub : a^2<M^2) :
    ∀ h∈({rm M a,rp M a} : Set ℝ), ∀ x∈radiusLevel h,
      radiusGradient M a x≠0 ∧ (radiusGradient M a x).1 1=0 ∧
      kerr M a x (radiusGradient M a x) (radiusGradient M a x)=0 ∧
      (∀ u : C2GlobalSphere.Fiber x,u.1 1=0 → kerr M a x (radiusGradient M a x) u=0) := by
  have hpos := C2KerrTarget.horizon_radius_positive M a hM ha hsub
  have hz := Delta_roots M a hsub
  intro h hh x hx
  rcases Set.mem_insert_iff.mp hh with hh | hh
  · exact null_level_from_metric M a (rm M a) hpos.1 hz.1 x (by simpa only [hh] using hx)
  · have hh' : h=rp M a := Set.mem_singleton_iff.mp hh
    exact null_level_from_metric M a (rp M a) hpos.2 hz.2 x (by simpa only [hh'] using hx)

/-- Explicit horizon-crossing collars stay inside the actual positive-r target. -/
def collar (h ε : ℝ) : Set Space := {x | |x.1 1-h|<ε}
theorem collar_positive (h ε : ℝ) (hε : ε<h) (x : Space) (hx : x∈collar h ε) :
    x∈domain := by
  have h := (abs_lt.mp (show |x.1 1-h|<ε from hx)).1
  change 0<x.1 1
  linarith

theorem collar_contains_level (h ε : ℝ) (hε : 0<ε) (x : Space)
    (hx : x∈radiusLevel h) : x∈collar h ε := by
  change |x.1 1-h|<ε
  rw [show x.1 1=h from hx,sub_self,abs_zero]
  exact hε

end SixBirdsQGGR.Continuum.C2KerrHorizonTransition

end


/-! P5048 CONTINUATION, SOURCE ONLY. Never compiled by the construction agent.
Original milestone V2.C2.FAMILY. This distinct file closes the mathematical
actual-differential bridge left open by KerrHorizonTransition.lean.
All old source/report files are preserved. The ROOT owns all compiler checks.
No record field assumes a derivative, metric pullback, or chart endpoint.
The three blockwise maps retain the orientation-sign obstruction of P5048;
no maximal Carter atlas or global event/Cauchy recognition is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrHorizonTransition.Actual
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition

abbrev Ambient := E2 × E3
abbrev ActionModel := (𝓘(ℝ,ℝ)).prod (𝓡 2)
abbrev toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

/- The actual globally smooth sphere rotation action. This is proved using
Mathlib's genuine sphere codomain restriction, not a presumed derivative. -/
def rotationAmbient (z : ℝ × E3) : E3 := rotate z.1 z.2

theorem rotationAmbient_smooth : ContDiff ℝ ∞ rotationAmbient := by
  have hθ : ContDiff ℝ ∞ (fun z : ℝ × E3 => z.1) := contDiff_fst
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × E3 => z.2 i) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_snd
  unfold rotationAmbient rotate vec3
  apply C2GlobalSphere.toE3.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (hθ.cos.mul (hp 0)).sub (hθ.sin.mul (hp 1))
  · exact (hθ.sin.mul (hp 0)).add (hθ.cos.mul (hp 1))
  · exact hp 2

def sphereAction (z : ℝ × Sphere) : Sphere := sphereRotate z.1 z.2

theorem sphereAction_smooth : ContMDiff ActionModel (𝓡 2) ∞ sphereAction := by
  run_tac Lean.logInfo "ACTION:BEGIN"
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ,E3) ∞ (fun p : Sphere => (p:E3)) :=
    contMDiff_coe_sphere
  have hp : ContMDiff ActionModel 𝓘(ℝ,E3) ∞ (fun z : ℝ × Sphere => (z.2:E3)) :=
    hcoe.comp (f := fun z : ℝ × Sphere => z.2) contMDiff_snd
  run_tac Lean.logInfo "ACTION:COE_DONE"
  have hpair : ContMDiff ActionModel 𝓘(ℝ,ℝ × E3) ∞
      (fun z : ℝ × Sphere => (z.1,(z.2:E3))) := contMDiff_fst.prodMk_space hp
  have hrot : ContMDiff 𝓘(ℝ,ℝ × E3) 𝓘(ℝ,E3) ∞ rotationAmbient :=
    rotationAmbient_smooth.contMDiff
  have ha : ContMDiff ActionModel 𝓘(ℝ,E3) ∞
      (fun z : ℝ × Sphere => rotate z.1 (z.2:E3)) :=
    hrot.comp (f := fun z : ℝ × Sphere => (z.1,(z.2:E3))) hpair
  run_tac Lean.logInfo "ACTION:AMBIENT_DONE"
  exact ha.codRestrict_sphere (n := 2) (fun z => (sphereRotate z.1 z.2).property)

/- Ordinary smoothness of the actual logarithmic primitives. These statements
require precisely the two nonzero log arguments. No gap derivative is taken. -/
theorem tortoise_smoothAt (M a r : ℝ) (hp : r≠rp M a) (hm : r≠rm M a) :
    ContDiffAt ℝ ∞ (tortoise M a) r := by
  have hp' : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s-rp M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_ne_zero.mpr hp)
  have hm' : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s-rm M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_ne_zero.mpr hm)
  exact (contDiffAt_id.add (contDiffAt_const.mul hp')).sub (contDiffAt_const.mul hm')

theorem azimuth_smoothAt (M a r : ℝ) (hp : r≠rp M a) (hm : r≠rm M a) :
    ContDiffAt ℝ ∞ (azimuth M a) r := by
  have hp' : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s-rp M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_ne_zero.mpr hp)
  have hm' : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s-rm M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_ne_zero.mpr hm)
  exact contDiffAt_const.mul (hp'.sub hm')

def radialTransition (ε M a : ℝ) (z : E2) : E2 :=
  angles (z 0+ε*2*tortoise M a (z 1)) (z 1)
def radialAngle (ε M a : ℝ) (z : E2) : ℝ := ε*2*azimuth M a (z 1)

theorem radialTransition_smoothAt (ε M a : ℝ) (z : E2)
    (hp : z 1≠rp M a) (hm : z 1≠rm M a) :
    ContDiffAt ℝ ∞ (radialTransition ε M a) z := by
  have h0 := (angleProj 0).contDiff.contDiffAt (n:=∞) (x:=z)
  have h1 := (angleProj 1).contDiff.contDiffAt (n:=∞) (x:=z)
  have ht := (tortoise_smoothAt M a (z 1) hp hm).comp z h1
  unfold radialTransition angles
  apply toE2.contDiff.contDiffAt.comp z
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h0.add (contDiffAt_const.mul ht)
  · exact h1

theorem radialAngle_smoothAt (ε M a : ℝ) (z : E2)
    (hp : z 1≠rp M a) (hm : z 1≠rm M a) :
    ContDiffAt ℝ ∞ (radialAngle ε M a) z := by
  have hr : ContDiffAt ℝ ∞ (fun w : E2 => azimuth M a (w 1)) z :=
    (azimuth_smoothAt M a (z 1) hp hm).comp (f := fun w : E2 => w 1) z
      ((angleProj 1).contDiff.contDiffAt (n := ∞) (x := z))
  exact contDiffAt_const.mul hr

/-- Native smoothness at EVERY actual overlap point, including both axes.
The map has the original ProductModel as both source and target. -/
theorem transition_contMDiffAt (ε M a : ℝ) (hsub : a^2<M^2)
    (x : Space) (hx : x∈overlap M a) :
    ContMDiffAt ProductModel ProductModel ∞ (transition ε M a) x := by
  have hn := overlap_excludes_roots M a hsub x hx
  have hrad : ContMDiffAt ProductModel 𝓘(ℝ,E2) ∞
      (fun y : Space => radialTransition ε M a y.1) x :=
    (radialTransition_smoothAt ε M a x.1 hn.1 hn.2).contMDiffAt.comp x
      contMDiff_fst.contMDiffAt
  have hθ : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ∞
      (fun y : Space => radialAngle ε M a y.1) x :=
    (radialAngle_smoothAt ε M a x.1 hn.1 hn.2).contMDiffAt.comp x
      contMDiff_fst.contMDiffAt
  have hang : ContMDiffAt ProductModel (𝓡 2) ∞
      (fun y : Space => sphereAction (radialAngle ε M a y.1,y.2)) x :=
    sphereAction_smooth.contMDiffAt.comp x (hθ.prodMk contMDiff_snd.contMDiffAt)
  exact hrad.prodMk hang

theorem transition_contMDiffOn (ε M a : ℝ) (hsub : a^2<M^2) :
    ContMDiffOn ProductModel ProductModel ∞ (transition ε M a) (overlap M a) := by
  intro x hx
  exact (transition_contMDiffAt ε M a hsub x hx).contMDiffWithinAt

/- The actual Euclidean extension and its earned directional derivative.
The original curve formulas are reused; ambient fderiv is determined by
smoothness and uniqueness of derivatives along affine lines. -/
def ambientTransition (ε M a : ℝ) (X : Ambient) : Ambient :=
  (radialTransition ε M a X.1,rotate (radialAngle ε M a X.1) X.2)
def ambientDirection (ε M a : ℝ) (X U : Ambient) : Ambient :=
  (angles (U.1 0+ε*timeSlope M a (X.1 1)*U.1 1) (U.1 1),
    rotate (ε*2*azimuth M a (X.1 1))
      (U.2+(ε*angleSlope M a (X.1 1)*U.1 1) • vec3 (-X.2 1) (X.2 0) 0))

theorem ambientTransition_smoothAt (ε M a : ℝ) (X : Ambient)
    (hp : X.1 1≠rp M a) (hm : X.1 1≠rm M a) :
    ContDiffAt ℝ ∞ (ambientTransition ε M a) X := by
  run_tac Lean.logInfo "AMBIENT:BEGIN"
  have hf : ContDiffAt ℝ ∞ (fun Y : Ambient => Y.1) X := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun Y : Ambient => Y.2) X := contDiffAt_snd
  have hrad : ContDiffAt ℝ ∞ (fun Y : Ambient => radialTransition ε M a Y.1) X :=
    (radialTransition_smoothAt ε M a X.1 hp hm).comp (f := fun Y : Ambient => Y.1) X hf
  have hθ : ContDiffAt ℝ ∞ (fun Y : Ambient => radialAngle ε M a Y.1) X :=
    (radialAngle_smoothAt ε M a X.1 hp hm).comp (f := fun Y : Ambient => Y.1) X hf
  run_tac Lean.logInfo "AMBIENT:RADIAL_DONE"
  have hpair : ContDiffAt ℝ ∞ (fun Y : Ambient => (radialAngle ε M a Y.1,Y.2)) X :=
    hθ.prodMk hs
  have hrot : ContDiffAt ℝ ∞ rotationAmbient (radialAngle ε M a X.1,X.2) :=
    rotationAmbient_smooth.contDiffAt
  have hang : ContDiffAt ℝ ∞
      (fun Y : Ambient => rotate (radialAngle ε M a Y.1) Y.2) X :=
    hrot.comp (f := fun Y : Ambient => (radialAngle ε M a Y.1,Y.2)) X hpair
  run_tac Lean.logInfo "AMBIENT:ROTATION_DONE"
  exact hrad.prodMk hang

theorem hasDerivAt_angles (f g : ℝ → ℝ) (f' g' t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => angles (f s) (g s)) (angles f' g') t := by
  have hp : HasDerivAt (fun s => ![f s,g s]) ![f',g'] t :=
    hasDerivAt_pi.mpr (by intro i; fin_cases i <;> assumption)
  exact toE2.hasFDerivAt.comp_hasDerivAt t hp

theorem ambientTransition_line_derivative (ε M a : ℝ) (hsub : a^2<M^2)
    (X U : Ambient) (hp : X.1 1≠rp M a) (hm : X.1 1≠rm M a) :
    HasDerivAt (fun t : ℝ => ambientTransition ε M a (X+t • U))
      (ambientDirection ε M a X U) 0 := by
  have hV : HasDerivAt (fun t : ℝ => (X+t • U).1 0) (U.1 0) 0 := by
    change HasDerivAt (fun t : ℝ => X.1 0+t*U.1 0) (U.1 0) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 0)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (U.1 0))
  have hR : HasDerivAt (fun t : ℝ => (X+t • U).1 1) (U.1 1) 0 := by
    change HasDerivAt (fun t : ℝ => X.1 1+t*U.1 1) (U.1 1) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.1 1)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (U.1 1))
  have hP (i : Fin 3) : HasDerivAt (fun t : ℝ => (X+t • U).2 i) (U.2 i) 0 := by
    change HasDerivAt (fun t : ℝ => X.2 i+t*U.2 i) (U.2 i) 0
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (X.2 i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (U.2 i))
  have hp0 : (X+(0:ℝ) • U).1 1≠rp M a := by simpa (config := {congrConsts := false}) using hp
  have hm0 : (X+(0:ℝ) • U).1 1≠rm M a := by simpa (config := {congrConsts := false}) using hm
  have htime : HasDerivAt
      (fun t : ℝ => (X+t • U).1 0+ε*2*tortoise M a ((X+t • U).1 1))
      (U.1 0+ε*timeSlope M a (X.1 1)*U.1 1) 0 := by
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using transition_time_curve_derivative ε M a hsub
      (fun t : ℝ => (X+t • U).1 0) (fun t : ℝ => (X+t • U).1 1)
      0 (U.1 0) (U.1 1) hV hR hp0 hm0
  have hrad := hasDerivAt_angles _ _ _ _ 0 htime hR
  have hθ : HasDerivAt (fun t : ℝ => ε*2*azimuth M a ((X+t • U).1 1))
      (ε*angleSlope M a (X.1 1)*U.1 1) 0 := by
    convert (((azimuth_derivative M a ((X+(0:ℝ) • U).1 1) hsub hp0 hm0).comp 0 hR).const_mul (ε*2)) using 1 <;>
      simp (config := {congrConsts := false}) only [zero_smul,add_zero] <;> unfold angleSlope <;> ring
  have hang0 := rotate_curve_derivative
    (fun t : ℝ => ε*2*azimuth M a ((X+t • U).1 1))
    (fun t : ℝ => (X+t • U).2) 0 (ε*angleSlope M a (X.1 1)*U.1 1) U.2 hθ hP
  have hang : HasDerivAt
      (fun t : ℝ => rotate (ε*2*azimuth M a ((X+t • U).1 1)) (X+t • U).2)
      (ambientDirection ε M a X U).2 0 := by
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero,ambientDirection] using hang0
  simpa (config := {congrConsts := false}) only [ambientTransition,radialTransition,radialAngle,ambientDirection] using hrad.prodMk hang

theorem ambientTransition_fderiv_apply (ε M a : ℝ) (hsub : a^2<M^2)
    (X U : Ambient) (hp : X.1 1≠rp M a) (hm : X.1 1≠rm M a) :
    fderiv ℝ (ambientTransition ε M a) X U=ambientDirection ε M a X U := by
  have hline : HasDerivAt (fun t : ℝ => X+t • U) U 0 := by
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) X).add ((hasDerivAt_id (0:ℝ)).smul_const U)
  have hF : HasFDerivAt (ambientTransition ε M a)
      (fderiv ℝ (ambientTransition ε M a) X) (X+(0:ℝ) • U) := by
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using
      ((ambientTransition_smoothAt ε M a X hp hm).differentiableAt (by simp)).hasFDerivAt
  have hauto : HasDerivAt (fun t : ℝ => ambientTransition ε M a (X+t • U))
      (fderiv ℝ (ambientTransition ε M a) X U) 0 :=
    by simpa only [Function.comp_def] using hF.comp_hasDerivAt 0 hline
  exact hauto.unique (ambientTransition_line_derivative ε M a hsub X U hp hm)

/- The native sphere inclusion uses the GENUINE mfderiv from Mathlib.
Its range/injectivity were already earned in C2GlobalSphere. -/
def nativeEmbed (x : Space) : Ambient := (x.1,(x.2:E3))
def fiberEmbed (x : Space) (U : C2GlobalSphere.Fiber x) : Ambient := (U.1,(U.2:E3))
def nativeEmbedDerivative (x : Space) : TangentSpace ProductModel x →L[ℝ] Ambient :=
  (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2)).prod
    ((inclusionDerivative x.2).comp (ContinuousLinearMap.snd ℝ E2 (TangentSpace (𝓡 2) x.2)))

theorem fiberEmbed_injective (x : Space) : Function.Injective (fiberEmbed x) := by
  intro U V h
  change (U.1,(U.2:E3))=(V.1,(V.2:E3)) at h
  apply Prod.ext
  · exact congrArg (fun W : Ambient => W.1) h
  · apply Subtype.ext
    exact congrArg (fun W : Ambient => W.2) h

theorem nativeEmbed_smooth : ContMDiff ProductModel 𝓘(ℝ,Ambient) ∞ nativeEmbed :=
  contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem nativeEmbed_hasMFDerivAt (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,Ambient) nativeEmbed x (nativeEmbedDerivative x) := by
  have hf : HasMFDerivAt ProductModel 𝓘(ℝ,E2) (fun y : Space => y.1) x
      (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2)) := hasMFDerivAt_fst x
  have hp : HasMFDerivAt ProductModel 𝓘(ℝ,E3) (fun y : Space => (y.2:E3)) x
      ((inclusionDerivative x.2).comp (ContinuousLinearMap.snd ℝ E2 (TangentSpace (𝓡 2) x.2))) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hasMFDerivAt_snd x)
  exact ⟨hf.1.prodMk hp.1,hf.2.prodMk hp.2⟩

/-- This is exactly the established native tangent identification; in
particular the angular map is the actual sphere inclusion derivative. -/
theorem nativeEmbed_actual_derivative (x : Space) (U : TangentSpace ProductModel x) :
    mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x U=
      fiberEmbed x (actualProductTangentEquiv x U) := by
  rw [(nativeEmbed_hasMFDerivAt x).mfderiv]
  rfl

/-- Explicit commuting square of actual functions, globally and at the poles. -/
theorem native_ambient_commute (ε M a : ℝ) :
    nativeEmbed ∘ transition ε M a=ambientTransition ε M a ∘ nativeEmbed := rfl

theorem ambientDirection_fiber (ε M a : ℝ) (x : Space) (U : C2GlobalSphere.Fiber x) :
    ambientDirection ε M a (nativeEmbed x) (fiberEmbed x U)=
      fiberEmbed (transition ε M a x) (transitionTangent ε M a x U) := rfl

/-- THE MISSING NATIVE DIFFERENTIAL WRAPPER. Every actual product-manifold
vector is returned through the established actualProductTangentEquiv, with
no arbitrary angular frame, assumed Jacobian or assumed mfderiv field. -/
theorem actual_transition_mfderiv (ε M a : ℝ) (hsub : a^2<M^2)
    (x : Space) (hx : x∈overlap M a) (U : TangentSpace ProductModel x) :
    actualProductTangentEquiv (transition ε M a x)
      (mfderiv ProductModel ProductModel (transition ε M a) x U)=
      transitionTangent ε M a x (actualProductTangentEquiv x U) := by
  have hn := overlap_excludes_roots M a hsub x hx
  have hΦ : MDifferentiableAt ProductModel ProductModel (transition ε M a) x :=
    (transition_contMDiffAt ε M a hsub x hx).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient)
      (ambientTransition ε M a) (nativeEmbed x) :=
    ((ambientTransition_smoothAt ε M a (nativeEmbed x) hn.1 hn.2).differentiableAt (by simp)).mdifferentiableAt
  apply fiberEmbed_injective (transition ε M a x)
  calc
    fiberEmbed (transition ε M a x) (actualProductTangentEquiv (transition ε M a x)
        (mfderiv ProductModel ProductModel (transition ε M a) x U)) =
      mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed (transition ε M a x)
        (mfderiv ProductModel ProductModel (transition ε M a) x U) :=
      (nativeEmbed_actual_derivative _ _).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (nativeEmbed ∘ transition ε M a) x U :=
      (mfderiv_comp_apply x (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hΦ U).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (ambientTransition ε M a ∘ nativeEmbed) x U := by
      rw [native_ambient_commute]
    _ = mfderiv 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) (ambientTransition ε M a) (nativeEmbed x)
        (mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x U) :=
      mfderiv_comp_apply x hF (nativeEmbed_hasMFDerivAt x).mdifferentiableAt U
    _ = ambientDirection ε M a (nativeEmbed x) (fiberEmbed x (actualProductTangentEquiv x U)) := by
      rw [mfderiv_eq_fderiv,nativeEmbed_actual_derivative]
      exact ambientTransition_fderiv_apply ε M a hsub (nativeEmbed x)
        (fiberEmbed x (actualProductTangentEquiv x U)) hn.1 hn.2
    _ = fiberEmbed (transition ε M a x)
        (transitionTangent ε M a x (actualProductTangentEquiv x U)) :=
      ambientDirection_fiber ε M a x (actualProductTangentEquiv x U)

/- The physical metric is now pulled back on its ACTUAL manifold differential. -/
def nativeIngoing (M a : ℝ) (x : Space) (U V : TangentSpace ProductModel x) : ℝ :=
  kerr M a x (actualProductTangentEquiv x U) (actualProductTangentEquiv x V)
def nativeOutgoing (M a : ℝ) (x : Space) (U V : TangentSpace ProductModel x) : ℝ :=
  signedKerr (-1) M a x (actualProductTangentEquiv x U) (actualProductTangentEquiv x V)

/-- Full bilinear equality on every native manifold tangent pair. -/
theorem actual_manifold_metric_pullback (M a : ℝ) (hsub : a^2<M^2)
    (x : Space) (hx : x∈overlap M a) (U V : TangentSpace ProductModel x) :
    nativeIngoing M a (transition 1 M a x)
      (mfderiv ProductModel ProductModel (transition 1 M a) x U)
      (mfderiv ProductModel ProductModel (transition 1 M a) x V)=nativeOutgoing M a x U V := by
  unfold nativeIngoing nativeOutgoing
  rw [actual_transition_mfderiv 1 M a hsub x hx U,
    actual_transition_mfderiv 1 M a hsub x hx V]
  exact actual_full_sphere_metric_transition M a x hx
    (actualProductTangentEquiv x U) (actualProductTangentEquiv x V)

/-- The old orientation comparison is now a comparison on the ACTUAL
native manifold differential as well. It still reverses sign in B_mid. -/
theorem actual_manifold_orientation_pairing (M a : ℝ) (hsub : a^2<M^2)
    (x : Space) (hx : x∈overlap M a) :
    nativeIngoing M a (transition 1 M a x)
      (mfderiv ProductModel ProductModel (transition 1 M a) x
        ((actualProductTangentEquiv x).symm (outgoingKerrOrientation M a x)))
      ((actualProductTangentEquiv (transition 1 M a x)).symm
        (kerrOrientation M a (transition 1 M a x)))=
      -(orientationNumerator M a x/(rhoSq a x*Delta M a (x.1 1))) := by
  unfold nativeIngoing
  rw [actual_transition_mfderiv 1 M a hsub x hx]
  simp (config := {congrConsts := false}) only [LinearEquiv.apply_symm_apply]
  exact transition_orientation_pairing M a x hx

/- EXACTLY the three positive-radius radial blocks, each with the original
native ProductModel. Nothing below asserts a maximal spacetime cover. -/
def blocks (M a : ℝ) (i : Fin 3) : Set Space :=
  ![exteriorBlock M a,middleBlock M a,innerPositiveBlock M a] i

theorem block_transition_mem (ε M a : ℝ) (i : Fin 3) (x : Space) :
    transition ε M a x∈blocks M a i ↔ x∈blocks M a i := by
  fin_cases i <;> rfl

theorem block_subset_overlap (M a : ℝ) (hM : 0<M) (ha : a≠0) (hsub : a^2<M^2)
    (i : Fin 3) : blocks M a i⊆overlap M a := by
  intro x hx
  rw [overlap_three_blocks M a hM ha hsub]
  fin_cases i
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem actual_block_transition_smooth (ε M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (i : Fin 3) :
    ContMDiffOn ProductModel ProductModel ∞ (transition ε M a) (blocks M a i) :=
  (transition_contMDiffOn ε M a hsub).mono (block_subset_overlap M a hM ha hsub i)

theorem actual_block_transition_mfderiv (ε M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (i : Fin 3) (x : Space) (hx : x∈blocks M a i)
    (U : TangentSpace ProductModel x) :
    actualProductTangentEquiv (transition ε M a x)
      (mfderiv ProductModel ProductModel (transition ε M a) x U)=
      transitionTangent ε M a x (actualProductTangentEquiv x U) :=
  actual_transition_mfderiv ε M a hsub x (block_subset_overlap M a hM ha hsub i hx) U

theorem actual_block_metric_pullback (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (i : Fin 3) (x : Space) (hx : x∈blocks M a i)
    (U V : TangentSpace ProductModel x) :
    nativeIngoing M a (transition 1 M a x)
      (mfderiv ProductModel ProductModel (transition 1 M a) x U)
      (mfderiv ProductModel ProductModel (transition 1 M a) x V)=nativeOutgoing M a x U V :=
  actual_manifold_metric_pullback M a hsub x (block_subset_overlap M a hM ha hsub i hx) U V

end SixBirdsQGGR.Continuum.C2KerrHorizonTransition.Actual

end
