import SixBirdsQGGR.Continuum.KerrActualTimeOrientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! P5152 SOURCE ONLY, original V2.C2.FAMILY. Actual signed radial gradient,
native differential return, and local causal radial barriers. No event/Cauchy
horizon recognition, global maximality or geodesic claim. Root owns all
compiler/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrRadialCausalBarriers
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrActualTimeOrientation

/-- Actual radius function on the existing native product manifold. -/
def radialCoordinate (x : Space) : ℝ := x.1 1

def radialDifferential (x : Space) : TangentSpace ProductModel x →L[ℝ] ℝ :=
  (angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))

theorem radialCoordinate_hasMFDerivAt (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) radialCoordinate x (radialDifferential x) :=
  (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)

theorem radialCoordinate_mfderiv (x : Space) (X : TangentSpace ProductModel x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate x X = X.1 1 := by
  rw [(radialCoordinate_hasMFDerivAt x).mfderiv]
  rfl

theorem radialCoordinate_continuous : Continuous radialCoordinate :=
  (angleProj 1).continuous.comp continuous_fst

/-- Candidate earned below against EVERY actual fiber vector. All signs
are part of the actual expanded signedKerr, not remembered inverse coefficients. -/
def signedRadialGradient (s M a : ℝ) (x : Space) : Fiber x :=
  (angles (s*((x.1 1)^2+a^2)/rhoSq a x) (Delta M a (x.1 1)/rhoSq a x),
    (s*a/rhoSq a x) • axialVector x.2)

/-- This strongest algebraic return only needs Sigma>0 and s^2=1. It is
independent of the physical sign of M or the radius. -/
theorem signedRadialGradient_pairing (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) (u : Fiber x) :
    signedKerr s M a x (signedRadialGradient s M a x) u=u.1 1 := by
  have hS := ne_of_gt hx
  unfold signedKerr signedRadialGradient
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_smul,smul_eq_mul,axial_axialVector]
  have hround : C2GlobalSphere.round x.2 ((s*a/rhoSq a x) • axialVector x.2) u.2=
      s*a/rhoSq a x*axial x.2 u.2 := by
    dsimp only [C2GlobalSphere.round]
    simp (config := {congrConsts := false}) only [Submodule.coe_smul,
      inner_smul_left,starRingEnd_apply,star_trivial]
    rw [show inner ℝ (axialVector x.2:E3) (u.2:E3)=axial x.2 u.2 from round_axialVector _ _]
  rw [hround,q_eq]
  unfold kerrH rhoSq Delta at *
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> field_simp [hS] <;> ring

theorem signedRadialGradient_norm (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) :
    signedKerr s M a x (signedRadialGradient s M a x) (signedRadialGradient s M a x)=
      Delta M a (x.1 1)/rhoSq a x := by
  rw [signedRadialGradient_pairing s M a hs x hx]
  rfl

theorem signedRadialGradient_ne_zero (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) : signedRadialGradient s M a x≠0 := by
  intro hz
  have h := signedRadialGradient_pairing s M a hs x hx (angles 0 1,0)
  rw [hz] at h
  dsimp only [signedKerr,C2GlobalSphere.round] at h
  simp (config := {congrConsts := false}) [angles] at h

/-- Both signs of the actual gradient are timelike precisely when Delta< 0. -/
theorem signedRadialGradient_timelike_iff (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) :
    signedKerr s M a x (signedRadialGradient s M a x) (signedRadialGradient s M a x)< 0 ↔
      Delta M a (x.1 1)< 0 := by
  rw [signedRadialGradient_norm s M a hs x hx,div_lt_iff₀ hx,zero_mul]

/-- Null/nonzero gradient at either actual root, with every sphere point
and every radius sign still controlled by the one regularity hypothesis. -/
theorem signedRadialGradient_null_iff (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) :
    signedKerr s M a x (signedRadialGradient s M a x) (signedRadialGradient s M a x)=0 ↔
      Delta M a (x.1 1)=0 := by
  rw [signedRadialGradient_norm s M a hs x hx]
  simp (config := {congrConsts := false}) only [div_eq_zero_iff,ne_of_gt hx,or_false]

/-- Native metric readout using the existing earned actual tangent equivalence. -/
def nativeSignedMetric (s M a : ℝ) (x : Space)
    (X Y : TangentSpace ProductModel x) : ℝ :=
  signedKerr s M a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

def nativeRadialGradient (s M a : ℝ) (x : Space) : TangentSpace ProductModel x :=
  (actualProductTangentEquiv x).symm (signedRadialGradient s M a x)

theorem nativeRadialGradient_return (s M a : ℝ) (x : Space) :
    actualProductTangentEquiv x (nativeRadialGradient s M a x)=signedRadialGradient s M a x :=
  (actualProductTangentEquiv x).apply_symm_apply _

/-- Exact native gradient identity for the actual manifold derivative of
radius, tested against EVERY real native tangent vector. -/
theorem nativeRadialGradient_pairing (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) (X : TangentSpace ProductModel x) :
    nativeSignedMetric s M a x (nativeRadialGradient s M a x) X =
      mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate x X := by
  unfold nativeSignedMetric
  rw [nativeRadialGradient_return,signedRadialGradient_pairing s M a hs x hx,
    radialCoordinate_mfderiv]
  rfl

theorem nativeRadialGradient_norm (s M a : ℝ) (hs : s^2=1)
    (x : Space) (hx : 0< rhoSq a x) :
    nativeSignedMetric s M a x (nativeRadialGradient s M a x) (nativeRadialGradient s M a x)=
      Delta M a (x.1 1)/rhoSq a x := by
  unfold nativeSignedMetric
  simp (config := {congrConsts := false}) only [nativeRadialGradient_return]
  exact signedRadialGradient_norm s M a hs x hx

/-! Nonzero causal-vector extension of the accepted pointwise cone law.
Only this genuinely new null boundary case is proved here; the actual
metric/null-frame return is imported unchanged from accepted P5131. -/

theorem coordinate_causal_time_ne_zero (y : Null.Coord)
    (hy : coordinatePair y y≤ 0) (hy0 : y≠0) : y 0≠0 := by
  intro ht
  apply hy0
  dsimp only [coordinatePair] at hy
  rw [ht] at hy
  ext i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 from by fin_cases i <;> simp) with rfl | rfl | rfl | rfl
  · exact ht
  · apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]
  · apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]
  · apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]

theorem coordinate_causal_timelike_bound (y z : Null.Coord)
    (hy : coordinatePair y y≤ 0) (hy0 : y≠0) (hz : coordinatePair z z< 0) :
    ‖spatial y‖*‖spatial z‖< |y 0*z 0| := by
  have hny : ‖spatial y‖≤|y 0| := by
    have he : ‖spatial y‖^2=(y 1)^2+(y 2)^2+(y 3)^2 := vec3_norm_sq _ _ _
    dsimp only [coordinatePair] at hy
    nlinarith [sq_abs (y 0),norm_nonneg (spatial y),abs_nonneg (y 0)]
  have hnz : ‖spatial z‖< |z 0| := by
    have he : ‖spatial z‖^2=(z 1)^2+(z 2)^2+(z 3)^2 := vec3_norm_sq _ _ _
    dsimp only [coordinatePair] at hz
    nlinarith [sq_abs (z 0),norm_nonneg (spatial z),abs_nonneg (z 0)]
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hny (norm_nonneg _))
    (mul_lt_mul_of_pos_left hnz (abs_pos.mpr (coordinate_causal_time_ne_zero y hy hy0)))

theorem coordinate_causal_timelike_ne_zero (y z : Null.Coord)
    (hy : coordinatePair y y≤ 0) (hy0 : y≠0) (hz : coordinatePair z z< 0) :
    coordinatePair y z≠0 := by
  intro hp
  have hbound := coordinate_causal_timelike_bound y z hy hy0 hz
  have hinner := abs_real_inner_le_norm (spatial y) (spatial z)
  have he : inner ℝ (spatial y) (spatial z)=y 0*z 0 := by
    simp (config := {congrConsts := false}) only [spatial,inner_vec3]
    dsimp only [coordinatePair] at hp
    linarith
  rw [he] at hinner
  linarith

theorem coordinate_causal_timelike_negative_iff (y z : Null.Coord)
    (hy : coordinatePair y y≤ 0) (hy0 : y≠0) (hz : coordinatePair z z< 0) :
    coordinatePair y z< 0 ↔ 0< y 0*z 0 := by
  have hprod := coordinate_causal_timelike_bound y z hy hy0 hz
  have hnonzero : y 0*z 0≠0 := by
    have hz0 : z≠0 := by
      intro he; subst z
      dsimp only [coordinatePair] at hz
      norm_num at hz
    exact mul_ne_zero (coordinate_causal_time_ne_zero y hy hy0)
      (coordinate_causal_time_ne_zero z hz.le hz0)
  have hb := abs_le.mp (abs_real_inner_le_norm (spatial y) (spatial z))
  have he : coordinatePair y z=-(y 0*z 0)+inner ℝ (spatial y) (spatial z) := by
    simp (config := {congrConsts := false}) only [spatial,inner_vec3]
    dsimp only [coordinatePair]
    ring
  rw [he]
  constructor
  · intro hp
    by_contra hn
    have hneg := lt_of_le_of_ne (le_of_not_gt hn) hnonzero
    rw [abs_of_neg hneg] at hprod
    linarith
  · intro hp
    rw [abs_of_pos hp] at hprod
    linarith

theorem coordinate_causal_cone_transitive (u v w : Null.Coord)
    (hu : coordinatePair u u≤ 0) (hu0 : u≠0)
    (hv : coordinatePair v v< 0) (hw : coordinatePair w w< 0)
    (huv : coordinatePair u v< 0) (hvw : coordinatePair v w< 0) :
    coordinatePair u w< 0 := by
  apply (coordinate_causal_timelike_negative_iff u w hu hu0 hw).mpr
  have h1 := (coordinate_causal_timelike_negative_iff u v hu hu0 hv).mp huv
  have h2 := (coordinatePair_negative_iff v w hv hw).mp hvw
  have hp := mul_pos h1 h2
  have he : (u 0*v 0)*(v 0*w 0)=(v 0)^2*(u 0*w 0) := by ring
  rw [he] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

variable (Q : C2CarterRegularEF.Parameters)

theorem signedKerr_symmetric (s : ℝ) (x : Space) (hx : x∈regularSet Q) (u v : Fiber x) :
    signedKerr s Q.M Q.a x u v=signedKerr s Q.M Q.a x v u := by
  rw [signed_null_return_regular Q s x hx,signed_null_return_regular Q s x hx]
  exact Null.pairing_symmetric _ _ _ _ _ _ _

theorem actual_unframe_ne_zero (s : ℝ) (hs : s^2=1) (x : Space)
    (hx : x∈regularSet Q) (u : Fiber x) (hu0 : u≠0) :
    Null.unframe x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s u≠0 := by
  intro hz
  apply hu0
  have hR : 0< rho Q.a x := Real.sqrt_pos.mpr hx
  rw [←Null.frame_right_inverse x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s hR hs u,hz]
  exact (Null.frameEquiv x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s hR hs).map_zero

theorem signed_causal_timelike_pairing_ne_zero (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (u v : Fiber x)
    (hu : signedKerr s Q.M Q.a x u u≤ 0) (hu0 : u≠0)
    (hv : signedKerr s Q.M Q.a x v v< 0) :
    signedKerr s Q.M Q.a x u v≠0 := by
  have hu' := actual_unframe_ne_zero Q s hs x hx u hu0
  simp (config := {congrConsts := false}) only [signedKerr_unframe Q s hs x hx] at hu hv ⊢
  exact coordinate_causal_timelike_ne_zero _ _ hu hu' hv

theorem signed_causal_cone_transitive (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (u v w : Fiber x)
    (hu : signedKerr s Q.M Q.a x u u≤ 0) (hu0 : u≠0)
    (hv : signedKerr s Q.M Q.a x v v< 0) (hw : signedKerr s Q.M Q.a x w w< 0)
    (huv : signedKerr s Q.M Q.a x u v< 0) (hvw : signedKerr s Q.M Q.a x v w< 0) :
    signedKerr s Q.M Q.a x u w< 0 := by
  have hu' := actual_unframe_ne_zero Q s hs x hx u hu0
  simp (config := {congrConsts := false}) only [signedKerr_unframe Q s hs x hx] at hu hv hw huv hvw ⊢
  exact coordinate_causal_cone_transitive _ _ _ hu hu' hv hw huv hvw

/-- EVERY nonzero causal vector has nonzero radial derivative when the
actual radial gradient is timelike. This includes both null directions. -/
theorem causal_radial_ne_zero (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0)
    (u : Fiber x) (hu : signedKerr s Q.M Q.a x u u≤ 0) (hu0 : u≠0) : u.1 1≠0 := by
  have hG := (signedRadialGradient_timelike_iff s Q.M Q.a hs x hx).mpr hD
  have hp := signed_causal_timelike_pairing_ne_zero Q s hs x hx u
    (signedRadialGradient s Q.M Q.a x) hu hu0 hG
  rw [signedKerr_symmetric Q s x hx u _,signedRadialGradient_pairing s Q.M Q.a hs x hx] at hp
  exact hp

/-- The strictly timelike specialization needs no separate nonzero premise. -/
theorem timelike_radial_ne_zero (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0)
    (u : Fiber x) (hu : signedKerr s Q.M Q.a x u u< 0) : u.1 1≠0 := by
  have hu0 : u≠0 := by
    intro hz
    rw [hz] at hu
    dsimp only [signedKerr,C2GlobalSphere.round] at hu
    simp (config := {congrConsts := false}) at hu
  exact causal_radial_ne_zero Q s hs x hx hD u hu.le hu0

/-- Delta< 0 earns the usual between-root/positive-radius applicability;
it is not imposed on the full gradient statement. -/
theorem delta_negative_between (r : ℝ) (hr : Delta Q.M Q.a r< 0) :
    rm Q.M Q.a< r ∧ r< rp Q.M Q.a := by
  rw [Delta_factor Q.M Q.a r Q.hsub] at hr
  have ho := C2KerrTarget.horizon_radii_distinct Q.M Q.a Q.hsub
  constructor
  · by_contra hn
    have h1 : r-rm Q.M Q.a≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
    have h2 : r-rp Q.M Q.a≤ 0 := by linarith
    have hp := mul_nonneg_of_nonpos_of_nonpos h2 h1
    linarith
  · by_contra hn
    have h1 : 0≤ r-rp Q.M Q.a := sub_nonneg.mpr (le_of_not_gt hn)
    have h2 : 0≤ r-rm Q.M Q.a := by linarith
    have hp := mul_nonneg h1 h2
    linarith

theorem kerrH_positive_of_delta_negative (x : Space) (hx : x∈regularSet Q)
    (hD : Delta Q.M Q.a (x.1 1)< 0) : 0< kerrH Q.M Q.a x := by
  have hpos := (C2KerrTarget.horizon_radius_positive Q.M Q.a Q.hM Q.ha Q.hsub).1
  have hr := lt_trans hpos (delta_negative_between Q _ hD).1
  exact div_pos (mul_pos (mul_pos (by norm_num) Q.hM) hr) hx

/-- Product of the actual chart orientation sign with the metric sign. -/
def radialTimeSign (c : Chart) : ℝ := orientationSign c*efSign c.1

theorem radialTimeSign_square (c : Chart) : (radialTimeSign c)^2=1 := by
  rw [radialTimeSign,mul_pow,orientationSign_square,efSign_square]
  norm_num

/-- The future radial sign depends on the actual sheet bit, not EF kind. -/
theorem radialTimeSign_eq_sheetSign (c : Chart) : radialTimeSign c=sheetSign c.2 := by
  rcases c with ⟨i,k,b⟩
  cases i <;> cases b <;> dsimp only [radialTimeSign,orientationSign,sheetSign,efSign] <;> norm_num

theorem gradient_reference_pairing (c : Chart) (x : Space) (hx : x∈regularSet Q) :
    signedKerr (efSign c.1) Q.M Q.a x
      (signedRadialGradient (efSign c.1) Q.M Q.a x) (efOrientation Q c x)=
      -radialTimeSign c*kerrH Q.M Q.a x/2 := by
  rw [signedRadialGradient_pairing _ _ _ (efSign_square c.1) x hx]
  change orientationSign c*(-efSign c.1*kerrH Q.M Q.a x/2)=_
  unfold radialTimeSign
  ring

def orientedRadialGradient (c : Chart) (x : Space) : Fiber x :=
  radialTimeSign c • signedRadialGradient (efSign c.1) Q.M Q.a x

theorem orientedRadialGradient_timelike (c : Chart) (x : Space) (hx : x∈regularSet Q)
    (hD : Delta Q.M Q.a (x.1 1)< 0) :
    signedKerr (efSign c.1) Q.M Q.a x
      (orientedRadialGradient Q c x) (orientedRadialGradient Q c x)< 0 := by
  unfold orientedRadialGradient
  rw [signedKerr_smul,signedRadialGradient_norm _ _ _ (efSign_square c.1) x hx]
  have he : radialTimeSign c*radialTimeSign c=1 := by nlinarith [radialTimeSign_square c]
  rw [he,one_mul]
  exact div_neg_of_neg_of_pos hD hx

theorem orientedRadialGradient_reference_negative (c : Chart) (x : Space)
    (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0) :
    signedKerr (efSign c.1) Q.M Q.a x (orientedRadialGradient Q c x) (efOrientation Q c x)< 0 := by
  unfold orientedRadialGradient
  have he := signedKerr_smul (efSign c.1) Q.M Q.a (radialTimeSign c) 1 x
    (signedRadialGradient (efSign c.1) Q.M Q.a x) (efOrientation Q c x)
  simp (config := {congrConsts := false}) only [one_smul,mul_one] at he
  rw [he,gradient_reference_pairing Q c x hx]
  have hH := kerrH_positive_of_delta_negative Q x hx hD
  have heq : radialTimeSign c*(-radialTimeSign c*kerrH Q.M Q.a x/2)= -kerrH Q.M Q.a x/2 := by
    calc
      _= -(radialTimeSign c)^2*kerrH Q.M Q.a x/2 := by ring
      _= -kerrH Q.M Q.a x/2 := by rw [radialTimeSign_square]; ring
  rw [heq]
  linarith

/-- Local strict causal radial barrier with the ACTUAL P5131 future reference.
A nonzero future null vector is included. The sheet sign is earned above. -/
theorem future_causal_radial_sign (c : Chart) (x : Space) (hx : x∈regularSet Q)
    (hD : Delta Q.M Q.a (x.1 1)< 0) (u : Fiber x)
    (hu : signedKerr (efSign c.1) Q.M Q.a x u u≤ 0) (hu0 : u≠0)
    (hf : signedKerr (efSign c.1) Q.M Q.a x u (efOrientation Q c x)< 0) :
    sheetSign c.2*u.1 1< 0 := by
  have hT : signedKerr (efSign c.1) Q.M Q.a x (efOrientation Q c x) (efOrientation Q c x)< 0 := by
    rw [efOrientation_unit Q c x hx]
    norm_num
  have hG := orientedRadialGradient_timelike Q c x hx hD
  have hTG : signedKerr (efSign c.1) Q.M Q.a x
      (efOrientation Q c x) (orientedRadialGradient Q c x)< 0 := by
    rw [signedKerr_symmetric Q _ x hx]
    exact orientedRadialGradient_reference_negative Q c x hx hD
  have hp := signed_causal_cone_transitive Q (efSign c.1) (efSign_square c.1) x hx
    u (efOrientation Q c x) (orientedRadialGradient Q c x) hu hu0 hT hG hf hTG
  unfold orientedRadialGradient at hp
  have he := signedKerr_smul (efSign c.1) Q.M Q.a 1 (radialTimeSign c) x u
    (signedRadialGradient (efSign c.1) Q.M Q.a x)
  simp (config := {congrConsts := false}) only [one_smul,one_mul] at he
  rw [he,signedKerr_symmetric Q _ x hx u _,
    signedRadialGradient_pairing _ _ _ (efSign_square c.1) x hx,
    radialTimeSign_eq_sheetSign] at hp
  exact hp

/-- Both signs are visible, rather than naming every sheet 'trapped'. -/
theorem future_causal_radius_decreases (c : Chart) (hc : c.2.2=false)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0) (u : Fiber x)
    (hu : signedKerr (efSign c.1) Q.M Q.a x u u≤ 0) (hu0 : u≠0)
    (hf : signedKerr (efSign c.1) Q.M Q.a x u (efOrientation Q c x)< 0) : u.1 1< 0 := by
  have h := future_causal_radial_sign Q c x hx hD u hu hu0 hf
  simpa (config := {congrConsts := false}) only [sheetSign,hc,Bool.false_eq_true,if_false,one_mul] using h

theorem future_causal_radius_increases (c : Chart) (hc : c.2.2=true)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0) (u : Fiber x)
    (hu : signedKerr (efSign c.1) Q.M Q.a x u u≤ 0) (hu0 : u≠0)
    (hf : signedKerr (efSign c.1) Q.M Q.a x u (efOrientation Q c x)< 0) : 0< u.1 1 := by
  have h := future_causal_radial_sign Q c x hx hD u hu hu0 hf
  simp (config := {congrConsts := false}) only [sheetSign,hc,if_true,neg_one_mul,neg_lt_zero] at h
  exact h

/-- Genuine native causal non-tangency to an actual radius level. -/
theorem native_causal_radial_ne_zero (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0)
    (X : TangentSpace ProductModel x)
    (hX : nativeSignedMetric s Q.M Q.a x X X≤ 0) (hX0 : X≠0) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate x X≠0 := by
  have hn : actualProductTangentEquiv x X≠0 := by
    intro hz
    apply hX0
    exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) only [map_zero] using hz)
  have h := causal_radial_ne_zero Q s hs x hx hD (actualProductTangentEquiv x X) hX hn
  rw [radialCoordinate_mfderiv]
  exact h

theorem native_causal_level_tangent_impossible (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (hD : Delta Q.M Q.a (x.1 1)< 0)
    (X : TangentSpace ProductModel x)
    (hX : nativeSignedMetric s Q.M Q.a x X X≤ 0) (hX0 : X≠0)
    (htangent : mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate x X=0) : False :=
  native_causal_radial_ne_zero Q s hs x hx hD X hX hX0 htangent

/-- The actual native P5131 future direction, with exact radius mfderiv. -/
theorem native_future_causal_radial_sign (c : Chart) (x : Space) (hx : x∈regularSet Q)
    (hD : Delta Q.M Q.a (x.1 1)< 0) (X : TangentSpace ProductModel x)
    (hX : nativeSignedMetric (efSign c.1) Q.M Q.a x X X≤ 0) (hX0 : X≠0)
    (hf : nativeSignedMetric (efSign c.1) Q.M Q.a x X (nativeEFOrientation Q c x)< 0) :
    (· * · : ℝ → ℝ → ℝ) (sheetSign c.2) (mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate x X)< 0 := by
  have hn : actualProductTangentEquiv x X≠0 := by
    intro hz
    apply hX0
    exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) only [map_zero] using hz)
  unfold nativeSignedMetric at hX hf
  rw [nativeEFOrientation_return] at hf
  have h := future_causal_radial_sign Q c x hx hD (actualProductTangentEquiv x X) hX hn hf
  rw [radialCoordinate_mfderiv]
  exact h

/-- Actual chain rule along native manifold curves. The derivative map is
supplied as derivative evidence, never as a causal-barrier hypothesis field. -/
theorem radialCoordinate_curve_hasDerivAt (γ : ℝ → Space) (t : ℝ)
    (dγ : ℝ →L[ℝ] TangentSpace ProductModel (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ,ℝ) ProductModel γ t dγ) :
    HasDerivAt (fun τ : ℝ => radialCoordinate (γ τ))
      (mfderiv ProductModel 𝓘(ℝ,ℝ) radialCoordinate (γ t) (dγ 1)) t := by
  have h := ((radialCoordinate_hasMFDerivAt (γ t)).comp t hγ).hasFDerivAt.hasDerivAt
  rw [(radialCoordinate_hasMFDerivAt (γ t)).mfderiv]
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] using h

/-- On every convex parameter interval, the signed radius along any C1
(or merely differentiable as stated) nonzero future causal curve in Delta< 0
is strictly antitone. It cannot turn back or return to a radius level there.
No completeness or global named-horizon conclusion is drawn. -/
theorem future_causal_curve_signed_radius_strictAntiOn (c : Chart)
    (D : Set ℝ) (hDconv : Convex ℝ D) (γ : ℝ → Space) (hγcont : ContinuousOn γ D)
    (dγ : (t : ℝ) → ℝ →L[ℝ] TangentSpace ProductModel (γ t))
    (hγ : ∀ t∈interior D,HasMFDerivAt 𝓘(ℝ,ℝ) ProductModel γ t (dγ t))
    (hreg : ∀ t∈interior D,γ t∈regularSet Q)
    (hDelta : ∀ t∈interior D,Delta Q.M Q.a ((γ t).1 1)< 0)
    (hcausal : ∀ t∈interior D,nativeSignedMetric (efSign c.1) Q.M Q.a (γ t)
      (dγ t 1) (dγ t 1)≤ 0)
    (hne : ∀ t∈interior D,dγ t 1≠0)
    (hfuture : ∀ t∈interior D,nativeSignedMetric (efSign c.1) Q.M Q.a (γ t)
      (dγ t 1) (nativeEFOrientation Q c (γ t))< 0) :
    StrictAntiOn (fun t : ℝ => sheetSign c.2*radialCoordinate (γ t)) D := by
  apply strictAntiOn_of_deriv_neg hDconv
  · exact continuousOn_const.mul (radialCoordinate_continuous.comp_continuousOn hγcont)
  · intro t ht
    have hd := (radialCoordinate_curve_hasDerivAt γ t (dγ t) (hγ t ht)).const_mul (sheetSign c.2)
    rw [hd.deriv]
    exact native_future_causal_radial_sign Q c (γ t) (hreg t ht) (hDelta t ht)
      (dγ t 1) (hcausal t ht) (hne t ht) (hfuture t ht)

/-- A direct local no-crossing readout from any earned monotone segment.
This consumes the actual signed-radius conclusion, rather than assuming a
horizon-recognition or global causal-trapping record. -/
theorem signed_radius_no_crossing (c : Chart) (D : Set ℝ) (γ : ℝ → Space)
    (hanti : StrictAntiOn (fun t : ℝ => sheetSign c.2*radialCoordinate (γ t)) D)
    (t₀ t₁ R : ℝ) (ht₀ : t₀∈D) (ht₁ : t₁∈D) (hlt : t₀< t₁)
    (hstart : sheetSign c.2*radialCoordinate (γ t₀)≤ sheetSign c.2*R) :
    sheetSign c.2*radialCoordinate (γ t₁)< sheetSign c.2*R :=
  lt_of_lt_of_le (hanti ht₀ ht₁ hlt) hstart

end SixBirdsQGGR.Continuum.C2KerrRadialCausalBarriers
end
