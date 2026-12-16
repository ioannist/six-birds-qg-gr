import SixBirdsQGGR.Continuum.KerrCarterQuadraticIntegral
import SixBirdsQGGR.Continuum.KerrSeparatedPotentials
import SixBirdsQGGR.Continuum.KerrAttachedTimeFlow
import SixBirdsQGGR.Continuum.KerrAttachedAxialRotation
import SixBirdsQGGR.Continuum.KerrNativeEulerCoordinates
import SixBirdsQGGR.Continuum.NativeEulerGeodesicFirstIntegrals
import SixBirdsQGGR.Continuum.NativeNoetherConstants
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Module

/-! P5366, original V2.C2.FAMILY. SOURCE CONSTRUCTION, NOT QUALIFIED.
Actual full-sphere Carter K, explicit removable-factor cancellation in BOTH
root collars, and actual all-piece descent on unchanged Attached P.
No Killing tensor/conserved integral/descent certificate is supplied.
Actual phase-space transport, earned BASE density and continuous jet
extension supply native K/Q conservation, including axes/corner curves.
Root owns all compilation, focused repairs and exported-axiom qualification.
The current axial import is ACCEPTED P5365; its original P5360 packet stays
frozen historical source. The NativeNoetherConstants import is the frozen
P5361 SOURCE-ONLY dependency awaiting root qualification. No pending target
is renamed accepted. This complete new packet is SOURCE ONLY and uncounted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace BigOperators

namespace SixBirdsQGGR.Continuum.C2GlobalCarterQuadraticIntegral
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrNativeEulerCoordinates

variable (P : C2KerrCornerAttachment.Parameters)

/-- A pole-free angular square. The vector is an actual sphere tangent;
there is no sin(theta), U, V, Delta or r-horizon division. -/
def angularVector (a σ : ℝ) (x : Space) (X : Fiber x) (b : ℝ) : Tangent x.2 :=
  σ • X.2 + (a^2*axial x.2 X.2+b) • axialVector x.2

def angularPair (a σ : ℝ) (x : Space) (X Y : Fiber x) (b c : ℝ) : ℝ :=
  C2GlobalSphere.round x.2 (angularVector a σ x X b) (angularVector a σ x Y c)

private theorem angularPair_expanded (a σ : ℝ) (x : Space) (X Y : Fiber x) (b c : ℝ) :
    angularPair a σ x X Y b c = σ^2*C2GlobalSphere.round x.2 X.2 Y.2 +
      σ*((a^2*axial x.2 X.2+b)*axial x.2 Y.2+
        (a^2*axial x.2 Y.2+c)*axial x.2 X.2) +
      (a^2*axial x.2 X.2+b)*(a^2*axial x.2 Y.2+c)*q x.2 := by
  have hX := round_axialVector x.2 X.2
  have hY := round_axialVector x.2 Y.2
  have hXY : C2GlobalSphere.round x.2 X.2 (axialVector x.2)=axial x.2 X.2 := by
    rw [round_symmetric,hX]
  have hKK := (round_axialVector x.2 (axialVector x.2)).trans (axial_axialVector x.2)
  dsimp only [angularPair,angularVector]
  simp (config := {congrConsts := false}) only [Submodule.coe_add,Submodule.coe_smul,
    C2GlobalSphere.round,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_trivial] at *
  rw [hXY,hY,hKK]
  ring

/-- The accepted fixed signed inverse radii and signed kappa are reused.
The INNER coefficient retains its actual negative kappa. -/
def collarBeta (inner : Bool) (x : Space) : ℝ :=
  if inner then
    -C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.rr P x)/
      (2*C2KerrInnerBifurcation.kappa P*C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x))
  else
    -C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.rr P x)/
      (2*C2KerrOuterBifurcation.kappa P*C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x))

def angularShift : Piece → (x : Space) → Fiber x → ℝ
  | .ef _,_,X => -P.a*X.1 0
  | .corner t,x,X => collarBeta P t.1 x*(x.1 1*X.1 0-x.1 0*X.1 1)

def localRadius : Piece → Space → ℝ
  | .ef _,x => x.1 1
  | .corner t,x => C2KerrCornerAttachment.radialInverse P t.1 (s x)
def localSigma (a : Piece) (x : Space) : ℝ :=
  (localRadius P a x)^2+P.a^2*(x.2:E3) 2^2

/-- Explicit local Carter bilinear form. Its diagonal is Carter K.
The metric term is the SAME actual independently constructed local metric. -/
def fiberK (a : Piece) (x : Space) (X Y : Fiber x) : ℝ :=
  angularPair P.a (localSigma P a x) x X Y
      (angularShift P a x X) (angularShift P a x Y) -
    P.a^2*(x.2:E3) 2^2*fiberMetric P a x X Y
def localK (a : Piece) (x : Space) (X Y : Native x) : ℝ :=
  fiberK P a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

/-- Actual EF pole removal. Every full fiber vector is tested, including
all genuine nonzero angular vectors at either sphere pole. -/
private theorem old_pole_free_K (c : Chart) (x : Space) (X Y : Fiber x) :
    fiberK P (.ef c) x X Y =
      (rhoSq P.a x)^2*C2GlobalSphere.round x.2 X.2 Y.2 +
      rhoSq P.a x*((P.a^2*axial x.2 X.2-P.a*X.1 0)*axial x.2 Y.2+
        (P.a^2*axial x.2 Y.2-P.a*Y.1 0)*axial x.2 X.2)+
      (P.a^2*axial x.2 X.2-P.a*X.1 0)*(P.a^2*axial x.2 Y.2-P.a*Y.1 0)*q x.2-
      P.a^2*(x.2:E3) 2^2*signedKerr (chartSign c) P.M P.a x X Y := by
  rw [fiberK,angularPair_expanded]
  dsimp only [localSigma,localRadius,angularShift,fiberMetric,C2KerrVaidya.rhoSq]
  ring

/- The following finite algebra is the genuine removable-factor hinge.
Its hypotheses are the exact actual inverse radial relation, nonzero
selected null coordinate, nonzero signed kappa/E/R and nonzero opposite gap.
The root radius r=h itself is explicitly ALLOWED. -/
private theorem root_coefficient_cancellation (U V dU dV r h o a Ω κ e : ℝ)
    (hκ : κ≠0) (he : e≠0) (hR : r^2+a^2≠0) (hgap : r-o≠0)
    (hroot : a-Ω*(r^2+a^2)=(r-h)*(-Ω*(r+h)))
    (hrad : (r-h)*e= -(U*V)) (incoming : Bool)
    (hselected : (if incoming then V else U)≠0) :
    let sign : ℝ := if incoming then 1 else -1
    let dt := sign*(if incoming then dV else dU)/(κ*(if incoming then V else U))
    let dr := -(r-o)*(V*dU+U*dV)/(2*κ*(r^2+a^2)*e)
    (r^2+a^2)*(Ω*dt+sign*(-Ω*(r+h))/(r-o)*dr)-a*dt =
      -(-Ω*(r+h))/(2*κ*e)*(V*dU-U*dV) := by
  dsimp only
  have hf : Ω*(r^2+a^2)-a= -(r-h)*(-Ω*(r+h)) := by linarith [hroot]
  let dt := (if incoming then (1 : ℝ) else -1)*
    (if incoming then dV else dU)/(κ*(if incoming then V else U))
  let dr := -(r-o)*(V*dU+U*dV)/(2*κ*(r^2+a^2)*e)
  change (r^2+a^2)*(Ω*dt+(if incoming then (1 : ℝ) else -1)*(-Ω*(r+h))/(r-o)*dr)-a*dt=_
  calc
    _=(Ω*(r^2+a^2)-a)*dt+
        (r^2+a^2)*(if incoming then (1 : ℝ) else -1)*(-Ω*(r+h))/(r-o)*dr := by ring
    _= -(r-h)*(-Ω*(r+h))*dt+
        (r^2+a^2)*(if incoming then (1 : ℝ) else -1)*(-Ω*(r+h))/(r-o)*dr := by rw [hf]
    _=_ := by
      cases incoming
      · have hU : U≠0 := hselected
        have hV : V= -((r-h)*e)/U := by
          apply (eq_div_iff hU).mpr
          nlinarith only [hrad]
        dsimp only [dt,dr]
        simp (config := {congrConsts := false}) only [Bool.false_eq_true,if_false]
        rw [hV]
        field_simp [hκ,he,hR,hgap,hU]
        ring
      · have hV : V≠0 := hselected
        have hU : U= -((r-h)*e)/V := by
          apply (eq_div_iff hV).mpr
          nlinarith only [hrad]
        dsimp only [dt,dr]
        simp (config := {congrConsts := false}) only [if_true]
        rw [hU]
        field_simp [hκ,he,hR,hgap,hV]
        ring

/-- The actual OUTER angular coefficient extends across U=V=0. This is
the literal derivative expression of the accepted EF map, with genuine
collar/selected-coordinate hypotheses and every full tangent. -/
private theorem outer_coefficient_return (incoming : Bool) (x : Space)
    (hx : x∈C2KerrOuterBifurcation.efOverlap P incoming) (X : Fiber x) :
    C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x)*
      C2KerrOuterBifurcation.dphase P incoming x.1 X.1-
      P.a*C2KerrOuterBifurcation.dt P incoming x.1 X.1=
      collarBeta P false x*C2KerrOuterBifurcation.eta x X := by
  have hD := (C2KerrOuterBifurcation.radius_collar P _ hx.1).2.1
  have h := root_coefficient_cancellation (x.1 0) (x.1 1) (X.1 0) (X.1 1)
    (C2KerrOuterBifurcation.rr P x) (C2KerrOuterBifurcation.outer P)
    (C2KerrOuterBifurcation.inner P) P.a (C2KerrOuterBifurcation.omega P)
    (C2KerrOuterBifurcation.kappa P) (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x))
    (ne_of_gt (C2KerrOuterBifurcation.kappa_positive P))
    (ne_of_gt (C2KerrOuterBifurcation.E_positive P _))
    (ne_of_gt (C2KerrOuterBifurcation.R_positive P _)) (ne_of_gt (sub_pos.mpr hD))
    (C2KerrOuterBifurcation.b_factor P _) (C2KerrOuterBifurcation.radial_relation P x hx.1)
    incoming hx.2
  simpa (config := {congrConsts := false}) only [C2KerrOuterBifurcation.R,
    C2KerrOuterBifurcation.dphase,C2KerrOuterBifurcation.dr,C2KerrOuterBifurcation.dt,
    C2KerrOuterBifurcation.b1,C2KerrOuterBifurcation.rr,C2KerrOuterBifurcation.efRadius,
    C2KerrOuterBifurcation.sCoord,C2KerrOuterBifurcation.productS,
    C2KerrOuterBifurcation.esign,C2KerrOuterBifurcation.ecoord,
    collarBeta,Bool.false_eq_true,if_false,C2KerrOuterBifurcation.eta] using h

/-- The SAME cancellation at the actual INNER root, with negative kappa. -/
private theorem inner_coefficient_return (incoming : Bool) (x : Space)
    (hx : x∈C2KerrInnerBifurcation.efOverlap P incoming) (X : Fiber x) :
    C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x)*
      C2KerrInnerBifurcation.dphase P incoming x.1 X.1-
      P.a*C2KerrInnerBifurcation.dt P incoming x.1 X.1=
      collarBeta P true x*C2KerrInnerBifurcation.eta x X := by
  have hD := (C2KerrInnerBifurcation.radius_collar P _ hx.1).2.1
  have h := root_coefficient_cancellation (x.1 0) (x.1 1) (X.1 0) (X.1 1)
    (C2KerrInnerBifurcation.rr P x) (C2KerrInnerBifurcation.center P)
    (C2KerrInnerBifurcation.opposite P) P.a (C2KerrInnerBifurcation.omega P)
    (C2KerrInnerBifurcation.kappa P) (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x))
    (C2KerrInnerBifurcation.kappa_ne_zero P)
    (ne_of_gt (C2KerrInnerBifurcation.E_positive P _))
    (ne_of_gt (C2KerrInnerBifurcation.R_positive P _)) (ne_of_lt (sub_neg.mpr hD))
    (C2KerrInnerBifurcation.b_factor P _) (C2KerrInnerBifurcation.radial_relation P x hx.1)
    incoming hx.2
  simpa (config := {congrConsts := false}) only [C2KerrInnerBifurcation.R,
    C2KerrInnerBifurcation.dphase,C2KerrInnerBifurcation.dr,C2KerrInnerBifurcation.dt,
    C2KerrInnerBifurcation.b1,C2KerrInnerBifurcation.rr,C2KerrInnerBifurcation.efRadius,
    C2KerrInnerBifurcation.sCoord,C2KerrInnerBifurcation.productS,
    C2KerrInnerBifurcation.esign,C2KerrInnerBifurcation.ecoord,
    collarBeta,if_true,C2KerrInnerBifurcation.eta] using h

private theorem angularPair_shifted (a σ t b c d e : ℝ) (x : Space) (X Y : Fiber x)
    (z rX rY : E2) :
    let y := (z,sphereRotate t x.2)
    let Z : Fiber y := (rX,tangentRotate t x.2 (X.2+d • axialVector x.2))
    let W : Fiber y := (rY,tangentRotate t x.2 (Y.2+e • axialVector x.2))
    angularPair a σ y Z W b c=
      angularPair a σ x X Y (b+(σ+a^2*q x.2)*d) (c+(σ+a^2*q x.2)*e) := by
  dsimp only
  rw [angularPair_expanded,angularPair_expanded]
  simp (config := {congrConsts := false}) only [tangentRotate_axial,map_add,map_smul,
    axial_axialVector,smul_eq_mul,C2KerrAttachedTimeFlow.q_sphereRotate,
    C2KerrOuterBifurcation.shifted_round]
  ring

private theorem sigma_plus_q (r a : ℝ) (p : Sphere) :
    r^2+a^2*(p:E3) 2^2+a^2*q p=r^2+a^2 := by rw [q_eq]; ring

private theorem outer_fiberK_return (incoming : Bool) (x : Space)
    (hx : x∈C2KerrOuterBifurcation.efOverlap P incoming) (X Y : Fiber x) :
    let c : Chart := (incoming,(0,false))
    fiberK P (.ef c) (C2KerrOuterBifurcation.efPoint P incoming x)
      (C2KerrOuterBifurcation.efTangent P incoming x X)
      (C2KerrOuterBifurcation.efTangent P incoming x Y)=fiberK P (.corner (false,0)) x X Y := by
  dsimp only
  have hX := outer_coefficient_return P incoming x hx X
  have hY := outer_coefficient_return P incoming x hx Y
  have hmetric := C2KerrOuterBifurcation.efPoint_metric_return P incoming x hx X Y
  unfold fiberK
  have hσ : localSigma P (.ef (incoming,(0,false)))
      (C2KerrOuterBifurcation.efPoint P incoming x)=localSigma P (.corner (false,0)) x := rfl
  rw [hσ]
  dsimp only [angularShift,C2KerrOuterBifurcation.efTangent,C2KerrOuterBifurcation.efPoint]
  rw [angularPair_shifted]
  have hsum : localSigma P (.corner (false,0)) x+P.a^2*q x.2=
      C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x) := sigma_plus_q _ _ _
  rw [hsum]
  have hbx : -P.a*C2KerrOuterBifurcation.dt P incoming x.1 X.1+
      C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x)*
        C2KerrOuterBifurcation.dphase P incoming x.1 X.1=
      collarBeta P false x*C2KerrOuterBifurcation.eta x X := by linarith [hX]
  have hby : -P.a*C2KerrOuterBifurcation.dt P incoming x.1 Y.1+
      C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x)*
        C2KerrOuterBifurcation.dphase P incoming x.1 Y.1=
      collarBeta P false x*C2KerrOuterBifurcation.eta x Y := by linarith [hY]
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero]
  rw [hbx,hby]
  have hs : chartSign (incoming,(0,false))=C2KerrOuterBifurcation.esign incoming := rfl
  simpa (config := {congrConsts := false}) only [fiberMetric,hs,if_false,Bool.false_eq_true,
    C2KerrOuterBifurcation.eta,angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    C2KerrAttachedTimeFlow.sphereRotate_z] using congrArg
      (fun z : ℝ => angularPair P.a (localSigma P (.corner (false,0)) x) x X Y
        (collarBeta P false x*C2KerrOuterBifurcation.eta x X)
        (collarBeta P false x*C2KerrOuterBifurcation.eta x Y)-P.a^2*(x.2:E3) 2^2*z) hmetric

private theorem inner_fiberK_return (incoming : Bool) (x : Space)
    (hx : x∈C2KerrInnerBifurcation.efOverlap P incoming) (X Y : Fiber x) :
    let c : Chart := (incoming,(0,false))
    fiberK P (.ef c) (C2KerrInnerBifurcation.efPoint P incoming x)
      (C2KerrInnerBifurcation.efTangent P incoming x X)
      (C2KerrInnerBifurcation.efTangent P incoming x Y)=fiberK P (.corner (true,0)) x X Y := by
  dsimp only
  have hX := inner_coefficient_return P incoming x hx X
  have hY := inner_coefficient_return P incoming x hx Y
  have hmetric := C2KerrInnerBifurcation.efPoint_metric_return P incoming x hx X Y
  unfold fiberK
  have hσ : localSigma P (.ef (incoming,(0,false)))
      (C2KerrInnerBifurcation.efPoint P incoming x)=localSigma P (.corner (true,0)) x := rfl
  rw [hσ]
  dsimp only [angularShift,C2KerrInnerBifurcation.efTangent,C2KerrInnerBifurcation.efPoint]
  rw [angularPair_shifted]
  have hsum : localSigma P (.corner (true,0)) x+P.a^2*q x.2=
      C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x) := sigma_plus_q _ _ _
  rw [hsum]
  have hbx : -P.a*C2KerrInnerBifurcation.dt P incoming x.1 X.1+
      C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x)*
        C2KerrInnerBifurcation.dphase P incoming x.1 X.1=
      collarBeta P true x*C2KerrInnerBifurcation.eta x X := by linarith [hX]
  have hby : -P.a*C2KerrInnerBifurcation.dt P incoming x.1 Y.1+
      C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x)*
        C2KerrInnerBifurcation.dphase P incoming x.1 Y.1=
      collarBeta P true x*C2KerrInnerBifurcation.eta x Y := by linarith [hY]
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero]
  rw [hbx,hby]
  have hs : chartSign (incoming,(0,false))=C2KerrInnerBifurcation.esign incoming := rfl
  simpa (config := {congrConsts := false}) only [fiberMetric,hs,if_true,
    C2KerrInnerBifurcation.eta,angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    C2KerrAttachedTimeFlow.sphereRotate_z] using congrArg
      (fun z : ℝ => angularPair P.a (localSigma P (.corner (true,0)) x) x X Y
        (collarBeta P true x*C2KerrInnerBifurcation.eta x X)
        (collarBeta P true x*C2KerrInnerBifurcation.eta x Y)-P.a^2*(x.2:E3) 2^2*z) hmetric

private theorem old_angular_transition (ε : ℝ) (x : Space) (X Y : Fiber x) :
    angularPair P.a (rhoSq P.a x) (transition ε P.M P.a x)
      (transitionTangent ε P.M P.a x X) (transitionTangent ε P.M P.a x Y)
      (-P.a*(transitionTangent ε P.M P.a x X).1 0)
      (-P.a*(transitionTangent ε P.M P.a x Y).1 0)=
    angularPair P.a (rhoSq P.a x) x X Y (-P.a*X.1 0) (-P.a*Y.1 0) := by
  dsimp only [transitionTangent,C2KerrHorizonTransition.transition]
  rw [angularPair_shifted]
  have hR : rhoSq P.a x+P.a^2*q x.2=(x.1 1)^2+P.a^2 := sigma_plus_q _ _ _
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero]
  rw [hR]
  have hX : -P.a*(X.1 0+ε*timeSlope P.M P.a (x.1 1)*X.1 1)+
      ((x.1 1)^2+P.a^2)*(ε*angleSlope P.M P.a (x.1 1)*X.1 1)= -P.a*X.1 0 := by
    unfold timeSlope angleSlope
    ring
  have hY : -P.a*(Y.1 0+ε*timeSlope P.M P.a (x.1 1)*Y.1 1)+
      ((x.1 1)^2+P.a^2)*(ε*angleSlope P.M P.a (x.1 1)*Y.1 1)= -P.a*Y.1 0 := by
    unfold timeSlope angleSlope
    ring
  rw [hX,hY]

/-- Actual full-vector EF overlap return, including negative/zero regular
radii wherever the actual old overlap exists. This uses the actual native
differential, not an assumed Jacobian. -/
private theorem old_native_transition_K (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hD : Delta P.M P.a (x.1 1)≠0) (X Y : Native x) :
    localK P (.ef (true,(0,false))) (transition 1 P.M P.a x)
      (mfderiv ProductModel ProductModel (transition 1 P.M P.a) x X)
      (mfderiv ProductModel ProductModel (transition 1 P.M P.a) x Y)=
      localK P (.ef (false,(0,false))) x X Y := by
  have hmetric := C2CarterRegularEF.metric_native_return_regular
    (C2KerrPuncturedCollarEmbeddings.regularParameters P) x hx hD X Y
  dsimp only [C2KerrPuncturedCollarEmbeddings.regularParameters] at hmetric
  have hDX := C2CarterRegularEF.transition_actual_mfderiv_regular
    (C2KerrPuncturedCollarEmbeddings.regularParameters P) 1 x hD X
  have hDY := C2CarterRegularEF.transition_actual_mfderiv_regular
    (C2KerrPuncturedCollarEmbeddings.regularParameters P) 1 x hD Y
  dsimp only [C2KerrPuncturedCollarEmbeddings.regularParameters] at hDX hDY
  unfold localK fiberK
  rw [hDX,hDY]
  have hσ : localSigma P (.ef (true,(0,false))) (transition 1 P.M P.a x)=rhoSq P.a x := rfl
  rw [hσ]
  dsimp only [angularShift]
  rw [old_angular_transition]
  have hz : ((transition 1 P.M P.a x).2:E3) 2=(x.2:E3) 2 := rfl
  rw [hz]
  have hmetric' := hmetric
  rw [hDX,hDY] at hmetric'
  simpa (config := {congrConsts := false}) only [fiberMetric,localSigma,localRadius,
    chartSign,if_true,if_false,Bool.false_eq_true,signedKerr_ing] using
    congrArg (fun z : ℝ => angularPair P.a (rhoSq P.a x) x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
      (-P.a*(actualProductTangentEquiv x X).1 0)
      (-P.a*(actualProductTangentEquiv x Y).1 0)-P.a^2*(x.2:E3) 2^2*z) hmetric'

/-- Native return on every actual signed punctured collar patch. The
OUTPUT is the new regular collar form, including the selected axis.
Both new corner values themselves are defined by the regular formula. -/
private theorem patch_K_return (t : Tag) (incoming positive : Bool) (x : Space)
    (hx : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive).source)
    (X Y : Native x) :
    localK P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive))
      (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive x)
      (mfderiv ProductModel ProductModel
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive) x X)
      (mfderiv ProductModel ProductModel
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive) x Y)=
      localK P (.corner t) x X Y := by
  cases hi : t.1
  · have hs : x∈C2KerrOuterEFCharts.source P incoming positive := by
      dsimp only [C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa (config := {congrConsts := false}) only [hi,if_false,Bool.false_eq_true] using hx
    have ho := C2KerrOuterEFCharts.source_overlap P incoming positive x hs
    have h := outer_fiberK_return P incoming x ho
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
    rw [←C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x ho X,
      ←C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x ho Y] at h
    cases incoming <;> cases positive
    all_goals
      dsimp only [localK,fiberK,fiberMetric,angularShift,
        localSigma,localRadius,C2KerrPuncturedCollarEmbeddings.patch,
        C2KerrPuncturedCollarEmbeddings.label,C2KerrOuterEFCharts.efChart,
        C2KerrOuterEFCharts.inLabel,C2KerrOuterEFCharts.outLabel,chartSign] at h ⊢
      simpa (config := {congrConsts := false}) only [hi,Bool.false_eq_true,if_false,if_true] using h
  · have hs : x∈C2KerrInnerEFCharts.source P incoming positive := by
      dsimp only [C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa (config := {congrConsts := false}) only [hi,if_true] using hx
    have ho := C2KerrInnerEFCharts.source_overlap P incoming positive x hs
    have h := inner_fiberK_return P incoming x ho
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
    rw [←C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x ho X,
      ←C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x ho Y] at h
    cases incoming <;> cases positive
    all_goals
      dsimp only [localK,fiberK,fiberMetric,angularShift,
        localSigma,localRadius,C2KerrPuncturedCollarEmbeddings.patch,
        C2KerrPuncturedCollarEmbeddings.label,C2KerrInnerEFCharts.efChart,
        C2KerrInnerEFCharts.inLabel,C2KerrInnerEFCharts.outLabel,chartSign] at h ⊢
      simpa (config := {congrConsts := false}) only [hi,Bool.false_eq_true,if_false,if_true] using h

private def KCompatible (a b : Piece) (x : Space) : Prop := ∀ X Y : Native x,
  localK P b (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)=localK P a x X Y

private theorem K_reverse (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source)
    (h : KCompatible P b a (changeMap P a b x)) : KCompatible P a b x := by
  intro X Y
  have hi := (change_mDifferentiable P a b).symm_comp_deriv hx
  have hiX := congrFun (congrArg DFunLike.coe hi) X
  have hiY := congrFun (congrArg DFunLike.coe hi) Y
  have he := h (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)
  have hinv : (⇑(changeMap P b a))=⇑(changeMap P a b).symm := rfl
  rw [hinv] at he
  change mfderiv ProductModel ProductModel (changeMap P a b).symm (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x X)=X at hiX
  change mfderiv ProductModel ProductModel (changeMap P a b).symm (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)=Y at hiY
  rw [hiX,hiY,(changeMap P a b).left_inv hx] at he
  exact he.symm

private theorem old_same_K (c d : Chart) (hpol : c.1=d.1) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) : KCompatible P (.ef c) (.ef d) x := by
  have he : ∀ y∈(changeMap P (.ef c) (.ef d)).source,changeMap P (.ef c) (.ef d) y=y := by
    intro y hy
    by_cases hcd : c=d
    · subst d; exact old_change_self P c y hy
    · have h := (old_change_nontrivial P c d hcd y hy).2
      have hz : potential d-potential c=0 := by simp (config := {congrConsts := false}) only [potential,hpol,sub_self]
      rw [hz,AnalyticGeometry.transition_zero_value] at h
      exact h
  have hev : changeMap P (.ef c) (.ef d)=ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem ((changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx) he
  intro X Y
  rw [he x hx,hev.mfderiv_eq,mfderiv_id]
  simp (config := {congrConsts := false}) only [localK,fiberK,fiberMetric,localSigma,localRadius,
    angularShift,chartSign,hpol,ContinuousLinearMap.id_apply]

private theorem old_out_in_K (c d : Chart) (hc : c.1=false) (hd : d.1=true)
    (x : Space) (hx : x∈(changeMap P (.ef c) (.ef d)).source) : KCompatible P (.ef c) (.ef d) x := by
  have hcd : c≠d := by intro he; have := congrArg Prod.fst he; simp (config := {congrConsts := false}) [hc,hd] at this
  have ht : ∀ y∈(changeMap P (.ef c) (.ef d)).source,
      changeMap P (.ef c) (.ef d) y=transition 1 P.M P.a y := by
    intro y hy
    have h := (old_change_nontrivial P c d hcd y hy).2
    have hp : potential d-potential c=1 := by norm_num [potential,hc,hd]
    rwa [hp] at h
  have he : changeMap P (.ef c) (.ef d)=ᶠ[𝓝 x] transition 1 P.M P.a :=
    Filter.eventuallyEq_of_mem ((changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx) ht
  intro X Y
  rw [ht x hx,he.mfderiv_eq]
  have h := old_native_transition_K P x (change_data P (.ef c) (.ef d) x hx).1
    (old_change_nontrivial P c d hcd x hx).1 X Y
  simpa (config := {congrConsts := false}) only [localK,fiberK,fiberMetric,localSigma,localRadius,
    angularShift,chartSign,hc,hd,Bool.false_eq_true,if_false,if_true] using h

private theorem old_K_compatible (c d : Chart) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) : KCompatible P (.ef c) (.ef d) x := by
  by_cases hpol : c.1=d.1
  · exact old_same_K P c d hpol x hx
  · cases hc : c.1 <;> cases hd : d.1
    · exact False.elim (hpol (hc.trans hd.symm))
    · exact old_out_in_K P c d hc hd x hx
    · exact K_reverse P (.ef c) (.ef d) x hx
        (old_out_in_K P d c hd hc _ (reverse_change_source P _ _ x hx))
    · exact False.elim (hpol (hc.trans hd.symm))

private theorem collar_old_K (t : Tag) (c : Chart) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source) : KCompatible P (.corner t) (.ef c) x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨x,(shrink_spec P t.1 x hd.1).1,collar_old_punctured P t c x hx⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  have hs : x∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
  have hl := collar_old_leaf_source P t c i s x hx hs
  have he : changeMap P (.corner t) (.ef c)=ᶠ[𝓝 x] changeMap P (.ef d) (.ef c) ∘ e := by
    filter_upwards [(changeMap P (.corner t) (.ef c)).open_source.mem_nhds hx,
      e.open_source.mem_nhds hs] with z hz hzs
    change (parameter P (.ef c)).symm (parameter P (.corner t) z)=
      (parameter P (.ef c)).symm (parameter P (.ef d) (e z))
    rw [collar_leaf_diagram P t i s z (change_data P _ _ z hz).1 hzs]
  have hD := mfderiv_comp x
    ((changeMap_analyticAt P (.ef d) (.ef c) (e x) hl).mdifferentiableAt (by simp))
    ((ef_forward_analyticAt P t.1 i s x hs).mdifferentiableAt (by simp))
  intro X Y
  rw [he.eq_of_nhds,he.mfderiv_eq,hD]
  exact (old_K_compatible P d c (e x) hl _ _).trans (patch_K_return P t i s x hs X Y)

private theorem corner_K (t u : Tag) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.corner u)).source) : KCompatible P (.corner t) (.corner u) x := by
  by_cases ht : t=u
  · subst u
    have he : changeMap P (.corner t) (.corner t)=ᶠ[𝓝 x] id := by
      filter_upwards [(changeMap P (.corner t) (.corner t)).open_source.mem_nhds hx] with y hy
      exact (parameter P (.corner t)).left_inv hy.1
    intro X Y
    rw [he.eq_of_nhds,he.mfderiv_eq,mfderiv_id]
    rfl
  · have hd := change_data P (.corner t) (.corner u) x hx
    have he : fullChart P u ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩=
        fullChart P t ⟨x,hd.1⟩ :=
      (parameter_apply P (.corner u) ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩).symm.trans
        (hd.2.2.trans (parameter_apply P (.corner t) ⟨x,hd.1⟩))
    exact False.elim (ht (fullChart_eq_implies_tag P u t _ _ he).symm)

/-- Actual whole atlas descent. Full vectors in BOTH independent slots,
all old integer labels, both corner families and sphere poles retained. -/
private theorem localK_compatible (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source) :
    ∀ X Y : Native x,localK P b (changeMap P a b x)
      (mfderiv ProductModel ProductModel (changeMap P a b) x X)
      (mfderiv ProductModel ProductModel (changeMap P a b) x Y)=localK P a x X Y := by
  cases a with
  | ef c =>
    cases b with
    | ef d => exact old_K_compatible P c d x hx
    | corner t =>
      exact K_reverse P (.ef c) (.corner t) x hx
        (collar_old_K P t c _ (reverse_change_source P _ _ x hx))
  | corner t =>
    cases b with
    | ef c => exact collar_old_K P t c x hx
    | corner u => exact corner_K P t u x hx

private def transportedK (a : Piece) (z : Attached P) (X Y : GlobalNative P z) : ℝ :=
  localK P a ((parameter P a).symm z)
    (mfderiv ProductModel ProductModel (parameter P a).symm z X)
    (mfderiv ProductModel ProductModel (parameter P a).symm z Y)

private theorem transportedK_independent (a b : Piece) (z : Attached P)
    (ha : z∈(parameter P a).target) (hb : z∈(parameter P b).target)
    (X Y : GlobalNative P z) : transportedK P a z X Y=transportedK P b z X Y := by
  have hx : (parameter P b).symm z∈(changeMap P b a).source := by
    refine ⟨(parameter P b).map_target hb,?_⟩
    change parameter P b ((parameter P b).symm z)∈(parameter P a).target
    rwa [(parameter P b).right_inv hb]
  have h := localK_compatible P b a _ hx
    (mfderiv ProductModel ProductModel (parameter P b).symm z X)
    (mfderiv ProductModel ProductModel (parameter P b).symm z Y)
  rw [inverse_change_derivative P a b z ha hb X,inverse_change_derivative P a b z ha hb Y] at h
  change localK P a ((parameter P a).symm (parameter P b ((parameter P b).symm z))) _ _=_ at h
  rw [(parameter P b).right_inv hb] at h
  exact h

/-- The actual global native Carter K form. Its choice is eliminated by
the independently earned whole atlas compatibility, not supplied as a field. -/
def globalK (z : Attached P) (X Y : GlobalNative P z) : ℝ :=
  transportedK P (chosenPiece P z) z X Y

/-- Exact return to every literal full collar/EF representative. -/
private theorem globalK_parameter_return (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) (X Y : Native x) :
    globalK P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (mfderiv ProductModel ProductModel (parameter P a) x Y)=localK P a x X Y := by
  have ht : parameter P a x∈(parameter P a).target := (parameter P a).map_source hx
  have h := transportedK_independent P (chosenPiece P (parameter P a x)) a
    (parameter P a x) (Classical.choose_spec (parameter_cover P (parameter P a x))) ht
    (mfderiv ProductModel ProductModel (parameter P a) x X)
    (mfderiv ProductModel ProductModel (parameter P a) x Y)
  change globalK P (parameter P a x) _ _=transportedK P a (parameter P a x) _ _ at h
  rw [h]
  unfold transportedK
  have hX := congrFun (congrArg DFunLike.coe ((parameter_mDifferentiable P a).symm_comp_deriv hx)) X
  have hY := congrFun (congrArg DFunLike.coe ((parameter_mDifferentiable P a).symm_comp_deriv hx)) Y
  change mfderiv ProductModel ProductModel (parameter P a).symm (parameter P a x)
    (mfderiv ProductModel ProductModel (parameter P a) x X)=X at hX
  change mfderiv ProductModel ProductModel (parameter P a).symm (parameter P a x)
    (mfderiv ProductModel ProductModel (parameter P a) x Y)=Y at hY
  rw [hX,hY,(parameter P a).left_inv hx]

private theorem coordinate_metric_pairing (sign M a : ℝ)
    (x v w : C2KerrRingCurvature.Coord) :
    C2KerrCyclicFirstIntegrals.kerrMetric sign M a x v w=
      C2KerrRingCurvature.coordinatePairing sign M a x v w := by
  have he : C2KerrCyclicFirstIntegrals.kerrMetric sign M a x v w=
      ∑ i,∑ j,C2KerrRingCurvature.fullMetric sign M a x i j*v i*w j := by
    simp (config := {congrConsts := false}) only [C2KerrCyclicFirstIntegrals.kerrMetric,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact he.trans (C2KerrRingCurvature.fullMetric_pairing sign M a x v w)

private theorem fiberK_Euler (c : Chart) (x v : Coord) (hθ : Real.sin (x 2)≠0) :
    fiberK P (.ef c) (EulerPoint x) (EulerTangent x v) (EulerTangent x v)=
      C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a x v := by
  let E := C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a x v
  let Φ := C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a x v
  let S := C2KerrEquatorialDerivativeBridges.Sigma P.a x
  have hsum : S+P.a^2*(Real.sin (x 2))^2=(x 1)^2+P.a^2 := by
    dsimp only [S,C2KerrEquatorialDerivativeBridges.Sigma]
    linear_combination P.a^2*(Real.sin_sq_add_cos_sq (x 2))
  have hEL : Φ-P.a*(Real.sin (x 2))^2*E=
      (Real.sin (x 2))^2*(((x 1)^2+P.a^2)*v 3-P.a*v 0) := by
    obtain ⟨hE,hL⟩ := C2KerrCyclicFirstIntegrals.energy_angular_formulas
      (chartSign c) P.M P.a x v
    dsimp only [E,Φ]
    rw [hE,hL]
    dsimp only [C2KerrEquatorialDerivativeBridges.Sigma]
    have htrig := Real.sin_sq_add_cos_sq (x 2)
    linear_combination P.a^2*(Real.sin (x 2))^2*v 3*htrig
  have hAng : (P.a*E*Real.sin (x 2)-Φ/Real.sin (x 2))^2=
      (Real.sin (x 2))^2*(((x 1)^2+P.a^2)*v 3-P.a*v 0)^2 := by
    have hΦ : Φ=P.a*(Real.sin (x 2))^2*E+
        (Real.sin (x 2))^2*(((x 1)^2+P.a^2)*v 3-P.a*v 0) := by linarith [hEL]
    rw [hΦ]
    field_simp [hθ]
    ring
  have hpolar : (C2KerrCarterQuadraticIntegral.polarMomentum (chartSign c) P.M P.a x v)^2=
      S^2*(v 2)^2 := by
    have h := (C2KerrCarterQuadraticIntegral.carterQ_formula (chartSign c) P.M P.a x v hθ).1
    dsimp only [C2KerrCarterQuadraticIntegral.carterQ] at h
    linarith only [h]
  rw [old_pole_free_K]
  have hσ : rhoSq P.a (EulerPoint x)=S := rfl
  have hax : axial (EulerPoint x).2 (EulerTangent x v).2=(Real.sin (x 2))^2*v 3 :=
    axial_Euler_return _ _
  have hround : C2GlobalSphere.round (EulerPoint x).2 (EulerTangent x v).2 (EulerTangent x v).2=
      (v 2)^2+(Real.sin (x 2))^2*(v 3)^2 := by
    simpa (config := {congrConsts := false}) [EulerPoint,EulerTangent,angles,pow_two,mul_assoc] using
      intrinsic_Euler_return (angles (x 2) (x 3)) (angles (v 2) (v 3)) (angles (v 2) (v 3))
  have hq : q (EulerPoint x).2=(Real.sin (x 2))^2 := by
    rw [q_eq]
    change 1-(Real.cos (x 2))^2=(Real.sin (x 2))^2
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hz : ((EulerPoint x).2:E3) 2=Real.cos (x 2) := rfl
  have ht : (EulerTangent x v).1 0=v 0 := rfl
  rw [hσ,hax,hround,hq,hz,ht,C2KerrRingCurvature.actual_Euler_metric_return,
    ←coordinate_metric_pairing]
  unfold C2KerrCarterQuadraticIntegral.carterK
  rw [hpolar]
  change _=S^2*(v 2)^2+(P.a*E*Real.sin (x 2)-Φ/Real.sin (x 2))^2+
    P.a^2*C2KerrCarterQuadraticIntegral.massSquared (chartSign c) P.M P.a x v*(Real.cos (x 2))^2
  rw [hAng]
  dsimp only [C2KerrCarterQuadraticIntegral.massSquared]
  rw [←hsum]
  ring

/-- Exact return to BOTH accepted coordinate conventions. K is the actual
global tensor diagonal; subtracting the actual coordinate (Phi-aE)^2 gives
the accepted coordinate Q. The native carrier/form has no Euler restriction;
this coordinate readout necessarily uses its genuine nonpolar domain. -/
private theorem globalK_Euler_return (c : Chart) (x v : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    let V := mfderiv CoordinateModel ProductModel (attachedEuler P c) x v
    globalK P (attachedEuler P c x) V V=
      C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a x v ∧
    globalK P (attachedEuler P c x) V V-
      (C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a x v-
        P.a*C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a x v)^2=
      C2KerrCarterQuadraticIntegral.carterQ (chartSign c) P.M P.a x v := by
  dsimp only
  have hsource : EulerPoint x∈(parameter P (.ef c)).source := by rwa [parameter_source]
  have hK : globalK P (attachedEuler P c x)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x v)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x v)=
        C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a x v := by
    rw [attachedEuler_native_derivative P c x v hx]
    change globalK P (parameter P (.ef c) (EulerPoint x)) _ _=_
    rw [globalK_parameter_return P (.ef c) (EulerPoint x) hsource]
    simp (config := {congrConsts := false}) only [localK,LinearEquiv.apply_symm_apply]
    exact fiberK_Euler P c x v hθ
  refine ⟨hK,?_⟩
  rw [hK]
  exact (C2KerrCarterQuadraticIntegral.carterQ_formula (chartSign c) P.M P.a x v hθ).2.symm

/-- Actual point/fiber energy and axial momentum, defined from the actual
global orbit derivatives. The P5360 owner is a pending source dependency. -/
def nativeEnergy (z : Attached P) (V : GlobalNative P z) : ℝ :=
  -metric P z V (C2KerrAttachedTimeFlow.generator P z)
def nativePhi (z : Attached P) (V : GlobalNative P z) : ℝ :=
  metric P z V (C2KerrAttachedAxialRotation.generator P z)
def globalQ (z : Attached P) (V W : GlobalNative P z) : ℝ :=
  globalK P z V W-(nativePhi P z V-P.a*nativeEnergy P z V)*
    (nativePhi P z W-P.a*nativeEnergy P z W)

private theorem Euler_time_vector (x : Coord) :
    EulerTangent x (coordinateVector 0)=(angles 1 0,0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [EulerTangent,coordinateVector,angles]
  · have hzero : angles ((coordinateVector 0) 2) ((coordinateVector 0) 3)=0 := by
      ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [coordinateVector,angles]
    change eulerTangentMap _ (angles ((coordinateVector 0) 2) ((coordinateVector 0) 3))=0
    rw [hzero,map_zero]

/-- Actual GLOBAL Q agrees with accepted coordinate Q on every genuine
regular nonpolar signed Euler representation. Both native readout generators
are identified by their actual derivative formulas before metric return. -/
private theorem globalQ_Euler_return (c : Chart) (x v : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    let V := mfderiv CoordinateModel ProductModel (attachedEuler P c) x v
    nativeEnergy P (attachedEuler P c x) V=C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a x v ∧
    nativePhi P (attachedEuler P c x) V=C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a x v ∧
    globalQ P (attachedEuler P c x) V V=C2KerrCarterQuadraticIntegral.carterQ (chartSign c) P.M P.a x v := by
  dsimp only
  have htime : C2KerrAttachedTimeFlow.generator P (attachedEuler P c x)=
      mfderiv CoordinateModel ProductModel (attachedEuler P c) x (coordinateVector 0) := by
    change C2KerrAttachedTimeFlow.generator P (parameter P (.ef c) (EulerPoint x))=_
    rw [C2KerrAttachedTimeFlow.generator_oldEF P c (EulerPoint x) hx,
      attachedEuler_native_derivative P c x (coordinateVector 0) hx,Euler_time_vector]
  have haxial := (C2KerrAttachedAxialRotation.rotation_generator_return P).2.1 c x hx
  have hE : nativeEnergy P (attachedEuler P c x)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x v)=
      C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a x v := by
    unfold nativeEnergy
    rw [htime,attachedEuler_metric_return P c x v (coordinateVector 0) hx,
      ←coordinate_metric_pairing]
    rfl
  have hPhi : nativePhi P (attachedEuler P c x)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x v)=
      C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a x v := by
    unfold nativePhi
    rw [haxial,attachedEuler_metric_return P c x v (coordinateVector 3) hx,
      ←coordinate_metric_pairing]
    rfl
  refine ⟨hE,hPhi,?_⟩
  unfold globalQ
  rw [(globalK_Euler_return P c x v hx hθ).1,hPhi,hE]
  simpa (config := {congrConsts := false}) only [pow_two] using
    (C2KerrCarterQuadraticIntegral.carterQ_formula (chartSign c) P.M P.a x v hθ).2.symm

private def angularBasis (i : Fin 4) : E2 :=
  angles (C2KerrVaidya.Null.basisVector i 2) (C2KerrVaidya.Null.basisVector i 3)
private def stereoShift (a : Piece) (p : Sphere) (z : StereoCoordinates) (i : Fin 4) : ℝ :=
  angularShift P a (C2GlobalSphereVolume.spacetimeStereo p z) (C2KerrVaidya.Null.stereoBasis p z.2 i)
private def stereoKEntry (a : Piece) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  fiberK P a (C2GlobalSphereVolume.spacetimeStereo p z)
    (C2KerrVaidya.Null.stereoBasis p z.2 i) (C2KerrVaidya.Null.stereoBasis p z.2 j)

private theorem stereoRadius_Comega (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) :
    ContDiffAt ℝ ω (fun y => localRadius P a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
  have hs : C2GlobalSphereVolume.spacetimeStereo p z∈(parameter P a).source := by rwa [parameter_source]
  have h := (C2KerrAttachedRadius.representative_analyticAt P a _ hs).comp z
    (AnalyticGeometry.spacetimeStereo_contMDiff p).contMDiffAt
  exact h.contDiffAt

private theorem stereoBeta_Comega (inner : Bool) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈collarSet P inner) :
    ContDiffAt ℝ ω (fun y => collarBeta P inner (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
  let x := C2GlobalSphereVolume.spacetimeStereo p z
  have hb := (shrink_spec P inner x hz).1
  have hr := stereoRadius_Comega P (.corner (inner,0)) p z hz
  cases inner
  · have hc := C2KerrOuterEFCharts.subcollar_subset P hb
    have hE := (C2KerrOuterBifurcation.E_analytic P _
      (C2KerrOuterBifurcation.radius_collar P _ hc).2.1).contDiffAt.comp z hr
    have hB := (show ContDiffAt ℝ ω
        (fun _ : StereoCoordinates => -C2KerrOuterBifurcation.omega P) z from contDiffAt_const).mul
      (hr.add (show ContDiffAt ℝ ω
        (fun _ : StereoCoordinates => C2KerrOuterBifurcation.outer P) z from contDiffAt_const))
    have hden : 2*C2KerrOuterBifurcation.kappa P*C2KerrOuterBifurcation.E P
        (C2KerrOuterBifurcation.rr P x)≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)))
        (ne_of_gt (C2KerrOuterBifurcation.E_positive P _))
    have hd := hB.neg.div ((show ContDiffAt ℝ ω
      (fun _ : StereoCoordinates => 2*C2KerrOuterBifurcation.kappa P) z from contDiffAt_const).mul hE) hden
    dsimp only [collarBeta,C2KerrOuterBifurcation.b1,localRadius,
      C2KerrCornerAttachment.radialInverse] at hd ⊢
    simpa (config := {congrConsts := false}) only [Bool.false_eq_true,if_false] using hd
  · have hc := C2KerrInnerEFCharts.subcollar_subset P hb
    have hE := (C2KerrInnerBifurcation.E_analytic P _
      (C2KerrInnerBifurcation.radius_collar P _ hc).2.1).contDiffAt.comp z hr
    have hB := (show ContDiffAt ℝ ω
        (fun _ : StereoCoordinates => -C2KerrInnerBifurcation.omega P) z from contDiffAt_const).mul
      (hr.add (show ContDiffAt ℝ ω
        (fun _ : StereoCoordinates => C2KerrInnerBifurcation.center P) z from contDiffAt_const))
    have hden : 2*C2KerrInnerBifurcation.kappa P*C2KerrInnerBifurcation.E P
        (C2KerrInnerBifurcation.rr P x)≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (C2KerrInnerBifurcation.kappa_ne_zero P))
        (ne_of_gt (C2KerrInnerBifurcation.E_positive P _))
    have hd := hB.neg.div ((show ContDiffAt ℝ ω
      (fun _ : StereoCoordinates => 2*C2KerrInnerBifurcation.kappa P) z from contDiffAt_const).mul hE) hden
    dsimp only [collarBeta,C2KerrInnerBifurcation.b1,localRadius,
      C2KerrCornerAttachment.radialInverse] at hd ⊢
    simpa (config := {congrConsts := false}) only [if_true] using hd

private theorem stereoShift_Comega (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i : Fin 4) :
    ContDiffAt ℝ ω (fun y => stereoShift P a p y i) z := by
  cases a with
  | ef c =>
    change ContDiffAt ℝ ω (fun _ : StereoCoordinates => -P.a*C2KerrVaidya.Null.basisVector i 0) z
    exact contDiffAt_const
  | corner t =>
    have h0 : ContDiffAt ℝ ω (fun y : StereoCoordinates => y.1 0) z :=
      (((angleProj 0).analyticAt z.1).comp analyticAt_fst).contDiffAt
    have h1 : ContDiffAt ℝ ω (fun y : StereoCoordinates => y.1 1) z :=
      (((angleProj 1).analyticAt z.1).comp analyticAt_fst).contDiffAt
    exact (stereoBeta_Comega P t.1 p z hz).mul
      ((h1.mul (show ContDiffAt ℝ ω
        (fun _ : StereoCoordinates => C2KerrVaidya.Null.basisVector i 0) z from contDiffAt_const)).sub
        (h0.mul (show ContDiffAt ℝ ω
          (fun _ : StereoCoordinates => C2KerrVaidya.Null.basisVector i 1) z from contDiffAt_const)))

private theorem stereoKEntry_formula (a : Piece) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) :
    let σ := localSigma P a (C2GlobalSphereVolume.spacetimeStereo p z)
    let A := P.a^2*stereoAxial p (angularBasis i) z.2+stereoShift P a p z i
    let B := P.a^2*stereoAxial p (angularBasis j) z.2+stereoShift P a p z j
    stereoKEntry P a p z i j=
      σ^2*C2GlobalSphereVolume.lambda z.2*⟪angularBasis i,angularBasis j⟫+
      σ*(A*stereoAxial p (angularBasis j) z.2+B*stereoAxial p (angularBasis i) z.2)+
      A*B*(1-((ambientInverse p z.2) 2)^2)-
      P.a^2*((ambientInverse p z.2) 2)^2*localEntry P a p z i j := by
  dsimp only
  unfold stereoKEntry fiberK
  rw [angularPair_expanded,q_eq]
  have hround := intrinsic_stereographic_return p z.2 (angularBasis i) (angularBasis j)
  have hmet : fiberMetric P a (C2GlobalSphereVolume.spacetimeStereo p z)
      (C2KerrVaidya.Null.stereoBasis p z.2 i) (C2KerrVaidya.Null.stereoBasis p z.2 j)=
        localEntry P a p z i j := by
    cases a with
    | ef c => rfl
    | corner t => cases t.1 <;> rfl
  rw [hmet]
  have hround' : C2GlobalSphere.round (C2GlobalSphereVolume.spacetimeStereo p z).2
      (C2KerrVaidya.Null.stereoBasis p z.2 i).2 (C2KerrVaidya.Null.stereoBasis p z.2 j).2=
      C2GlobalSphereVolume.lambda z.2*⟪angularBasis i,angularBasis j⟫ := hround
  have hai : axial (C2GlobalSphereVolume.spacetimeStereo p z).2
      (C2KerrVaidya.Null.stereoBasis p z.2 i).2=stereoAxial p (angularBasis i) z.2 := rfl
  have haj : axial (C2GlobalSphereVolume.spacetimeStereo p z).2
      (C2KerrVaidya.Null.stereoBasis p z.2 j).2=stereoAxial p (angularBasis j) z.2 := rfl
  have hz2 : ((C2GlobalSphereVolume.spacetimeStereo p z).2:E3) 2=(ambientInverse p z.2) 2 := by
    change ((chart p).symm z.2:E3) 2=(ambientInverse p z.2) 2
    rw [chart_inverse_ambient]
  rw [hround',hai,haj,hz2]
  dsimp only [stereoShift]
  ring

private theorem stereoKEntry_Comega (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i j : Fin 4) :
    ContDiffAt ℝ ω (fun y => stereoKEntry P a p y i j) z := by
  have hr := stereoRadius_Comega P a p z hz
  have hAmbient : AnalyticAt ℝ (fun y : StereoCoordinates => ambientInverse p y.2) z :=
    (C2KerrOuterBifurcation.ambientInverse_analytic p z.2).comp analyticAt_snd
  have hZ : ContDiffAt ℝ ω (fun y : StereoCoordinates => (ambientInverse p y.2) 2) z :=
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2).analyticAt _).comp hAmbient).contDiffAt
  have hSigma : ContDiffAt ℝ ω
      (fun y : StereoCoordinates => localSigma P a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
    have hS := (hr.pow 2).add ((show ContDiffAt ℝ ω
      (fun _ : StereoCoordinates => P.a^2) z from contDiffAt_const).mul (hZ.pow 2))
    apply hS.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => by
      change (localRadius P a (C2GlobalSphereVolume.spacetimeStereo p y))^2+
        P.a^2*((chart p).symm y.2:E3) 2^2=_
      rw [chart_inverse_ambient])
  have hAi : ContDiffAt ℝ ω (fun y : StereoCoordinates => stereoAxial p (angularBasis i) y.2) z :=
    ((C2KerrOuterBifurcation.stereoAxial_analytic p (angularBasis i) z.2).comp analyticAt_snd).contDiffAt
  have hAj : ContDiffAt ℝ ω (fun y : StereoCoordinates => stereoAxial p (angularBasis j) y.2) z :=
    ((C2KerrOuterBifurcation.stereoAxial_analytic p (angularBasis j) z.2).comp analyticAt_snd).contDiffAt
  have hA := ((show ContDiffAt ℝ ω
    (fun _ : StereoCoordinates => P.a^2) z from contDiffAt_const).mul hAi).add
    (stereoShift_Comega P a p z hz i)
  have hB := ((show ContDiffAt ℝ ω
    (fun _ : StereoCoordinates => P.a^2) z from contDiffAt_const).mul hAj).add
    (stereoShift_Comega P a p z hz j)
  have hLambda : ContDiffAt ℝ ω (fun y : StereoCoordinates => C2GlobalSphereVolume.lambda y.2) z :=
    ((C2KerrOuterBifurcation.lambda_analytic z.2).comp analyticAt_snd).contDiffAt
  have hg : ContDiffAt ℝ ω (fun y : StereoCoordinates => localEntry P a p y i j) z :=
    (localEntry_analyticAt P a p z hz i j).contDiffAt
  have hscale : ContDiffAt ℝ ω
      (fun _ : StereoCoordinates => ⟪angularBasis i,angularBasis j⟫) z := contDiffAt_const
  have hf := ((((hSigma.pow 2).mul hLambda).mul hscale).add
    (hSigma.mul ((hA.mul hAj).add (hB.mul hAi)))).add
    ((hA.mul hB).mul ((show ContDiffAt ℝ ω
      (fun _ : StereoCoordinates => (1 : ℝ)) z from contDiffAt_const).sub (hZ.pow 2)))
  have h := hf.sub (((show ContDiffAt ℝ ω
    (fun _ : StereoCoordinates => P.a^2) z from contDiffAt_const).mul (hZ.pow 2)).mul hg)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => (stereoKEntry_formula P a p y i j))

/-- Actual global tensor coefficients have C^omega regularity in EVERY
covering native stereographic chart, including both corners and poles.
This is regularity of the actual global form, not a formal tensor field input. -/
private theorem globalK_native_coefficients_Comega (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i j : Fin 4) :
    ContDiffAt ℝ ω (fun y : StereoCoordinates =>
      globalK P (stereoParameter P a p y)
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) y
          (AnalyticGeometry.coordinateVector i))
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) y
          (AnalyticGeometry.coordinateVector j))) z := by
  have ho : IsOpen (C2GlobalSphereVolume.spacetimeStereo p ⁻¹' domainSet P a) :=
    (domain_open P a).preimage (AnalyticGeometry.spacetimeStereo_contMDiff p).continuous
  apply (stereoKEntry_Comega P a p z hz i j).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with y hy
  have hx : C2GlobalSphereVolume.spacetimeStereo p y∈(parameter P a).source := by rwa [parameter_source]
  have hD := mfderiv_comp y
    ((parameter_analyticAt P a _ hx).mdifferentiableAt (by simp))
    ((AnalyticGeometry.spacetimeStereo_contMDiff p).contMDiffAt.mdifferentiableAt (by simp))
  unfold stereoParameter
  rw [hD]
  simp (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [globalK_parameter_return P a _ hx]
  unfold localK
  rw [AnalyticGeometry.spacetimeStereo_basis_return,AnalyticGeometry.spacetimeStereo_basis_return]
  rfl

/-- Genuine phase-space jet, earned from actual accepted coordinate Q
conservation using explicit probe curves. It quantifies EVERY velocity.
No curve-density premise, Killing tensor or conservation field is supplied. -/
private theorem coordinateQ_phase_jet_zero (sign M a : ℝ) (hsign : sign^2=1)
    (x v : C2AmbientLorentzChartConnection.E4)
    (hx : x∈C2KerrCyclicFirstIntegrals.regularDomain a) :
    let F : C2AmbientLorentzChartConnection.E4 × C2AmbientLorentzChartConnection.E4 → ℝ :=
      fun w => C2KerrCarterQuadraticIntegral.carterQ sign M a w.1 w.2
    fderiv ℝ F (x,v)
      (v,-C2AmbientLorentzChartConnection.Gamma (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x v v)=0 := by
  let A := -C2AmbientLorentzChartConnection.Gamma
    (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x v v
  let q : ℝ → C2AmbientLorentzChartConnection.E4 := fun t => x+t • v
  let u : ℝ → C2AmbientLorentzChartConnection.E4 := fun t => v+t • A
  have hq : HasDerivAt q v 0 := by
    simpa (config := {congrConsts := false}) only [q,one_smul,zero_add] using (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hu : HasDerivAt u A 0 := by
    simpa (config := {congrConsts := false}) only [u,one_smul,zero_add] using (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const A)
  have hq0 : q 0=x := by simp (config := {congrConsts := false}) [q]
  have hu0 : u 0=v := by simp (config := {congrConsts := false}) [u]
  have hz := C2KerrCarterQuadraticIntegral.carterQ_hasDerivAt_zero sign M a hsign q u 0
    (by simpa (config := {congrConsts := false}) only [hq0] using hx) (by simpa (config := {congrConsts := false}) only [hu0] using hq)
    (by simpa (config := {congrConsts := false}) only [hq0,hu0] using hu)
  have hF : DifferentiableAt ℝ
      (fun w : C2AmbientLorentzChartConnection.E4 × C2AmbientLorentzChartConnection.E4 =>
        C2KerrCarterQuadraticIntegral.carterQ sign M a w.1 w.2) (x,v) := by
    have hmetric : DifferentiableAt ℝ (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x :=
      ((C2KerrCyclicFirstIntegrals.kerrMetric_applicability sign M a hsign).2.1.contDiffAt
      ((C2KerrCyclicFirstIntegrals.kerrMetric_applicability sign M a hsign).1.mem_nhds hx)).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ
        (fun w : Coord × Coord => C2KerrCyclicFirstIntegrals.kerrMetric sign M a w.1) (x,v) :=
      DifferentiableAt.comp (𝕜 := ℝ) (f := fun w : Coord × Coord => w.1)
        (g := C2KerrCyclicFirstIntegrals.kerrMetric sign M a) (x,v) hmetric differentiableAt_fst
    have hp := (hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 2))
    have hm := (hg.clm_apply differentiableAt_snd).clm_apply differentiableAt_snd
    have hE := (hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 0))
    have hL := (hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 3))
    have hθ := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : Coord →L[ℝ] ℝ).differentiableAt.comp
      (x,v) differentiableAt_fst
    have hA := (differentiableAt_const (a^2)).mul (hm.neg.sub (hE.neg.pow 2))
    have hI : DifferentiableAt ℝ
        (fun w : Coord × Coord => ((Real.sin (w.1 2))^2)⁻¹) (x,v) :=
      (hθ.sin.pow 2).inv (z := (x,v)) (pow_ne_zero 2 hx.2)
    dsimp only [C2KerrCarterQuadraticIntegral.carterQ]
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv] using
      (hp.pow 2).add ((hθ.cos.pow 2).mul (hA.add ((hL.pow 2).mul hI)))
  have hd := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hq.prodMk hu) (by simp (config := {congrConsts := false}) [hq0,hu0])
  exact hd.unique hz

private theorem coordinateK_hasDerivAt_zero (sign M a : ℝ) (hsign : sign^2=1)
    (q v : ℝ → C2AmbientLorentzChartConnection.E4) (t : ℝ)
    (hx : q t∈C2KerrCyclicFirstIntegrals.regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-C2AmbientLorentzChartConnection.Gamma
      (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun τ => C2KerrCarterQuadraticIntegral.carterK sign M a (q τ) (v τ)) 0 t := by
  obtain ⟨hU,hg,hsym,hnd,hcyc⟩ := C2KerrCyclicFirstIntegrals.kerrMetric_applicability sign M a hsign
  have hQ := C2KerrCarterQuadraticIntegral.carterQ_hasDerivAt_zero sign M a hsign q v t hx hq hv
  have hE0 := C2KerrCyclicFirstIntegrals.cyclicMomentum_hasDerivAt_zero
    (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) hU hg hnd
    (coordinateVector 0) (hcyc 0 (Or.inl rfl)) q v t hx hq hv
  have hL := C2KerrCyclicFirstIntegrals.cyclicMomentum_hasDerivAt_zero
    (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) hU hg hnd
    (coordinateVector 3) (hcyc 3 (Or.inr rfl)) q v t hx hq hv
  have hE : HasDerivAt (fun τ => C2KerrCyclicFirstIntegrals.energy sign M a (q τ) (v τ)) 0 t := by
    simpa (config := {congrConsts := false}) only [neg_zero] using hE0.neg
  have hC : HasDerivAt (fun τ =>
      (C2KerrCyclicFirstIntegrals.angularMomentum sign M a (q τ) (v τ)-
        a*C2KerrCyclicFirstIntegrals.energy sign M a (q τ) (v τ))^2) 0 t := by
    simpa (config := {congrConsts := false}) only [mul_zero,sub_self] using (hL.sub (hE.const_mul a)).pow 2
  have hθ : ContinuousAt (fun τ => Real.sin (q τ 2)) t :=
    Real.continuous_sin.continuousAt.comp
      (((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : Coord →L[ℝ] ℝ).continuous.continuousAt).comp hq.continuousAt)
  have hne : ∀ᶠ τ in 𝓝 t,Real.sin (q τ 2)≠0 := hθ.eventually_ne hx.2
  have he : (fun τ => C2KerrCarterQuadraticIntegral.carterK sign M a (q τ) (v τ))=ᶠ[𝓝 t]
      (fun τ => C2KerrCarterQuadraticIntegral.carterQ sign M a (q τ) (v τ)+
        (C2KerrCyclicFirstIntegrals.angularMomentum sign M a (q τ) (v τ)-
          a*C2KerrCyclicFirstIntegrals.energy sign M a (q τ) (v τ))^2) := by
    filter_upwards [hne] with τ hτ
    have h := (C2KerrCarterQuadraticIntegral.carterQ_formula sign M a (q τ) (v τ) hτ).2
    linarith only [h]
  exact ((hQ.add hC).congr_deriv (zero_add (0 : ℝ))).congr_of_eventuallyEq he

/-- The actual coordinate K phase-space jet, at EVERY full velocity.
This is the specific jet whose native continuation remains unpaid below. -/
private theorem coordinateK_phase_jet_zero (sign M a : ℝ) (hsign : sign^2=1)
    (x v : C2AmbientLorentzChartConnection.E4)
    (hx : x∈C2KerrCyclicFirstIntegrals.regularDomain a) :
    let F : C2AmbientLorentzChartConnection.E4 × C2AmbientLorentzChartConnection.E4 → ℝ :=
      fun w => C2KerrCarterQuadraticIntegral.carterK sign M a w.1 w.2
    fderiv ℝ F (x,v)
      (v,-C2AmbientLorentzChartConnection.Gamma (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x v v)=0 := by
  let A := -C2AmbientLorentzChartConnection.Gamma (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x v v
  let q : ℝ → Coord := fun t => x+t • v
  let u : ℝ → Coord := fun t => v+t • A
  have hq : HasDerivAt q v 0 := by
    simpa (config := {congrConsts := false}) only [q,one_smul,zero_add] using (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hu : HasDerivAt u A 0 := by
    simpa (config := {congrConsts := false}) only [u,one_smul,zero_add] using (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const A)
  have hq0 : q 0=x := by simp (config := {congrConsts := false}) [q]
  have hu0 : u 0=v := by simp (config := {congrConsts := false}) [u]
  have hz := coordinateK_hasDerivAt_zero sign M a hsign q u 0
    (by simpa (config := {congrConsts := false}) only [hq0] using hx) (by simpa (config := {congrConsts := false}) only [hu0] using hq)
    (by simpa (config := {congrConsts := false}) only [hq0,hu0] using hu)
  have hF : DifferentiableAt ℝ
      (fun w : Coord × Coord => C2KerrCarterQuadraticIntegral.carterK sign M a w.1 w.2) (x,v) := by
    have hmetric : DifferentiableAt ℝ (C2KerrCyclicFirstIntegrals.kerrMetric sign M a) x :=
      ((C2KerrCyclicFirstIntegrals.kerrMetric_applicability sign M a hsign).2.1.contDiffAt
      ((C2KerrCyclicFirstIntegrals.kerrMetric_applicability sign M a hsign).1.mem_nhds hx)).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ
        (fun w : Coord × Coord => C2KerrCyclicFirstIntegrals.kerrMetric sign M a w.1) (x,v) :=
      DifferentiableAt.comp (𝕜 := ℝ) (f := fun w : Coord × Coord => w.1)
        (g := C2KerrCyclicFirstIntegrals.kerrMetric sign M a) (x,v) hmetric differentiableAt_fst
    have hp := (hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 2))
    have hm := (hg.clm_apply differentiableAt_snd).clm_apply differentiableAt_snd
    have hE := ((hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 0))).neg
    have hL := (hg.clm_apply differentiableAt_snd).clm_apply (differentiableAt_const (coordinateVector 3))
    have hθ := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : Coord →L[ℝ] ℝ).differentiableAt.comp
      (x,v) differentiableAt_fst
    have hI : DifferentiableAt ℝ
        (fun w : Coord × Coord => (Real.sin (w.1 2))⁻¹) (x,v) :=
      hθ.sin.inv (z := (x,v)) hx.2
    have hA := ((hE.const_mul a).mul hθ.sin).sub (hL.mul hI)
    dsimp only [C2KerrCarterQuadraticIntegral.carterK]
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv] using
      ((hp.pow 2).add (hA.pow 2)).add (((hm.neg.const_mul (a^2))).mul (hθ.cos.pow 2))
  have hd := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hq.prodMk hu) (by simp (config := {congrConsts := false}) [hq0,hu0])
  exact hd.unique hz

private theorem shift_add (a : Piece) (x : Space) (X Y : Fiber x) :
    angularShift P a x (X+Y)=angularShift P a x X+angularShift P a x Y := by
  cases a with
  | ef c => change -P.a*(X.1 0+Y.1 0)= -P.a*X.1 0+-P.a*Y.1 0; ring
  | corner t =>
    change collarBeta P t.1 x*(x.1 1*(X.1 0+Y.1 0)-x.1 0*(X.1 1+Y.1 1))=
      collarBeta P t.1 x*(x.1 1*X.1 0-x.1 0*X.1 1)+
        collarBeta P t.1 x*(x.1 1*Y.1 0-x.1 0*Y.1 1)
    ring
private theorem shift_smul (a : Piece) (x : Space) (r : ℝ) (X : Fiber x) :
    angularShift P a x (r • X)=r*angularShift P a x X := by
  cases a with
  | ef c => change -P.a*(r*X.1 0)=r*(-P.a*X.1 0); ring
  | corner t =>
    change collarBeta P t.1 x*(x.1 1*(r*X.1 0)-x.1 0*(r*X.1 1))=
      r*(collarBeta P t.1 x*(x.1 1*X.1 0-x.1 0*X.1 1))
    ring
private theorem angular_add (a : Piece) (x : Space) (X Y : Fiber x) :
    angularVector P.a (localSigma P a x) x (X+Y) (angularShift P a x (X+Y))=
      angularVector P.a (localSigma P a x) x X (angularShift P a x X)+
        angularVector P.a (localSigma P a x) x Y (angularShift P a x Y) := by
  rw [shift_add]
  simp (config := {congrConsts := false}) only [angularVector,Prod.snd_add,map_add]
  module
private theorem angular_smul (a : Piece) (x : Space) (r : ℝ) (X : Fiber x) :
    angularVector P.a (localSigma P a x) x (r • X) (angularShift P a x (r • X))=
      r • angularVector P.a (localSigma P a x) x X (angularShift P a x X) := by
  rw [shift_smul]
  change localSigma P a x • (r • X.2)+
      (P.a^2*axial x.2 (r • X.2)+r*angularShift P a x X) • axialVector x.2=
    r • (localSigma P a x • X.2+(P.a^2*axial x.2 X.2+angularShift P a x X) • axialVector x.2)
  simp (config := {congrConsts := false}) only [map_smul,smul_eq_mul]
  module
private theorem fiberK_add (a : Piece) (x : Space) (X Y Z : Fiber x) :
    fiberK P a x (X+Y) Z=fiberK P a x X Z+fiberK P a x Y Z := by
  unfold fiberK angularPair
  rw [angular_add,fiberMetric_add_left]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_add,inner_add_left]
  ring
private theorem fiberK_smul (a : Piece) (x : Space) (r : ℝ) (X Y : Fiber x) :
    fiberK P a x (r • X) Y=r*fiberK P a x X Y := by
  unfold fiberK angularPair
  rw [angular_smul,fiberMetric_smul_left]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_smul,inner_smul_left,starRingEnd_apply,star_trivial]
  ring
private theorem fiberK_symm (a : Piece) (x : Space) (X Y : Fiber x) :
    fiberK P a x X Y=fiberK P a x Y X := by
  unfold fiberK angularPair
  rw [round_symmetric,fiberMetric_symmetric]

private theorem globalK_add (z : Attached P) (X Y Z : GlobalNative P z) :
    globalK P z (X+Y) Z=globalK P z X Z+globalK P z Y Z := by
  unfold globalK transportedK localK
  rw [map_add,map_add,fiberK_add]
private theorem globalK_smul (z : Attached P) (r : ℝ) (X Y : GlobalNative P z) :
    globalK P z (r • X) Y=r*globalK P z X Y := by
  unfold globalK transportedK localK
  rw [map_smul,map_smul,fiberK_smul]
private theorem globalK_symm (z : Attached P) (X Y : GlobalNative P z) :
    globalK P z X Y=globalK P z Y X := by
  unfold globalK transportedK localK
  exact fiberK_symm P _ _ _ _

/-- The actual global form is genuinely symmetric bilinear on every full
native tangent fiber; it is not an arbitrary quadratic readout assignment. -/
def globalKBilin (z : Attached P) : LinearMap.BilinForm ℝ (GlobalNative P z) where
  toFun X :=
    { toFun := fun Y => globalK P z X Y
      map_add' := by intro Y Z; rw [globalK_symm,globalK_add,globalK_symm P z Y X,globalK_symm P z Z X]
      map_smul' := by intro r Y; rw [globalK_symm,globalK_smul,globalK_symm P z Y X]; rfl }
  map_add' := by intro X Y; ext Z; exact globalK_add P z X Y Z
  map_smul' := by intro r X; ext Y; exact globalK_smul P z r X Y

open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2NativeEulerGeodesicFirstIntegrals

private def chartKBilin (a : Piece) (p : Sphere) (u : Coord) : LinearMap.BilinForm ℝ Coord :=
  let L : Coord →L[ℝ] GlobalNative P (allParameter P a p u) :=
    mfderiv CoordinateModel ProductModel (allParameter P a p) u
  (globalKBilin P (allParameter P a p u)).compl₁₂ L.toLinearMap L.toLinearMap

def chartKEntry (a : Piece) (p : Sphere) (u : Coord) (i j : Fin 4) : ℝ :=
  chartKBilin P a p u (coordinateVector i) (coordinateVector j)
def phaseK (a : Piece) (p : Sphere) (w : Coord × Coord) : ℝ :=
  ∑ i,∑ j,chartKEntry P a p w.1 i j*w.2 i*w.2 j

/-- Every full coordinate velocity returns the SAME actual native K.
Finite basis expansion is justified by actual independently earned bilinearity. -/
private theorem phaseK_native_return (a : Piece) (p : Sphere) (u v : Coord) :
    phaseK P a p (u,v)=globalK P (allParameter P a p u)
      (mfderiv CoordinateModel ProductModel (allParameter P a p) u v)
      (mfderiv CoordinateModel ProductModel (allParameter P a p) u v) := by
  exact (bilinear_basis_expansion (chartKBilin P a p u) v v).symm

private theorem chartKEntry_stereo (a : Piece) (p : Sphere) (u : Coord)
    (hu : u∈(allChart P a p).target) (i j : Fin 4) :
    chartKEntry P a p u i j=
      globalK P (stereoParameter P a p (splitEquiv u))
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) (splitEquiv u)
          (AnalyticGeometry.coordinateVector i))
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) (splitEquiv u)
          (AnalyticGeometry.coordinateVector j)) := by
  change globalK P (allParameter P a p u)
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector i))
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector j))=_
  rw [parameter_derivative_split P a p u hu,parameter_derivative_split P a p u hu,
    splitEquiv_basis,splitEquiv_basis]
  rfl

private theorem chartKEntry_Comega (a : Piece) (p : Sphere) (u : Coord)
    (hu : u∈(allChart P a p).target) (i j : Fin 4) :
    ContDiffAt ℝ ω (fun y => chartKEntry P a p y i j) u := by
  have h := (globalK_native_coefficients_Comega P a p (splitEquiv u)
    ((allChart_target_iff P a p u).mp hu) i j).comp u splitEquiv.contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(allChart P a p).open_target.mem_nhds hu] with y hy
  exact chartKEntry_stereo P a p y hy i j

private theorem phaseK_Comega (a : Piece) (p : Sphere) (w : Coord × Coord)
    (hw : w.1∈(allChart P a p).target) : ContDiffAt ℝ ω (phaseK P a p) w := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  have hiV : ContDiffAt ℝ ω (fun y : Coord × Coord => y.2 i) w :=
    (ContinuousLinearMap.proj (R := ℝ) i : Coord →L[ℝ] ℝ).contDiff.contDiffAt.comp w contDiffAt_snd
  have hjV : ContDiffAt ℝ ω (fun y : Coord × Coord => y.2 j) w :=
    (ContinuousLinearMap.proj (R := ℝ) j : Coord →L[ℝ] ℝ).contDiff.contDiffAt.comp w contDiffAt_snd
  exact (((chartKEntry_Comega P a p w.1 hw i j).comp w contDiffAt_fst).mul hiV).mul hjV

def chartKJet (a : Piece) (p : Sphere) (u v : Coord) : ℝ :=
  fderiv ℝ (phaseK P a p) (u,v) (v,-chartGamma P a p u v v)

/-- The actual phase jet is continuous in its BASE variable, with every
velocity fixed independently. This is the correct domain for density. -/
private theorem chartKJet_continuousAt (a : Piece) (p : Sphere) (u v : Coord)
    (hu : u∈(allChart P a p).target) : ContinuousAt (fun y => chartKJet P a p y v) u := by
  have hD := ((phaseK_Comega P a p (u,v) hu).fderiv_right (m := ω) (by simp)).continuousAt
  have hbase : ContinuousAt (fun y : Coord => (y,v)) u := continuousAt_id.prodMk continuousAt_const
  have hG := (chartGamma_contDiffAt P a p u hu).continuousAt
  have hA : ContinuousAt (fun y : Coord => -chartGamma P a p y v v) u :=
    ((hG.clm_apply (show ContinuousAt (fun _ : Coord => v) u from continuousAt_const)).clm_apply
      (show ContinuousAt (fun _ : Coord => v) u from continuousAt_const)).neg
  have hDc : ContinuousAt (fun y : Coord => fderiv ℝ (phaseK P a p) (y,v)) u :=
    ContinuousAt.comp (f := fun y : Coord => (y,v))
      (g := fderiv ℝ (phaseK P a p)) (x := u) hD hbase
  have hdir : ContinuousAt (fun y : Coord => (v,-chartGamma P a p y v v)) u :=
    (show ContinuousAt (fun _ : Coord => v) u from continuousAt_const).prodMk hA
  exact hDc.clm_apply hdir

private theorem eulerTransition_domain_open (c : Chart) (a : Piece) (p : Sphere) :
    IsOpen (eulerChartDomain P c a p) := by
  have hD : IsOpen (eulerDomain P) := (eulerRegularSet_open P).inter
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const)
  have hE : ContinuousOn (attachedEuler P c) (eulerDomain P) :=
    fun x hx => (attachedEuler_analyticAt P c x hx.1).continuousAt.continuousWithinAt
  exact hE.isOpen_inter_preimage hD (allChart P a p).open_source

private theorem eulerTransition_Comega (c : Chart) (a : Piece) (p : Sphere) (x : Coord)
    (hx : x∈eulerChartDomain P c a p) : ContDiffAt ℝ ω (eulerChartTransition P c a p) x :=
  ((allChart_analyticAt P a p _ hx.2).comp x (attachedEuler_analyticAt P c x hx.1.1)).contDiffAt

private theorem eulerTransition_native (c : Chart) (a : Piece) (p : Sphere) (x : Coord)
    (hx : x∈eulerChartDomain P c a p) :
    allParameter P a p (eulerChartTransition P c a p x)=attachedEuler P c x := by
  simpa (config := {congrConsts := false}) only [eulerChartTransition,Function.comp_apply,allChart_inverse] using
    (allChart P a p).left_inv hx.2

private theorem eulerTransition_push (c : Chart) (a : Piece) (p : Sphere) (x v : Coord)
    (hx : x∈eulerChartDomain P c a p) :
    mfderiv CoordinateModel ProductModel (allParameter P a p) (eulerChartTransition P c a p x)
      (fderiv ℝ (eulerChartTransition P c a p) x v)=
      mfderiv CoordinateModel ProductModel (attachedEuler P c) x v := by
  have he : allParameter P a p ∘ eulerChartTransition P c a p=ᶠ[𝓝 x] attachedEuler P c := by
    filter_upwards [(eulerTransition_domain_open P c a p).mem_nhds hx] with y hy
    exact eulerTransition_native P c a p y hy
  have hT := (eulerTransition_Comega P c a p x hx).differentiableAt (by simp)
  have hp := mfderiv_comp_apply x
    ((allParameter_analyticAt P a p _ ((allChart P a p).map_source hx.2)).mdifferentiableAt (by simp))
    hT.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at hp
  exact hp.symm.trans (congrArg (fun L => L v)
    (he.mfderiv_eq (I := CoordinateModel) (I' := ProductModel)))

private theorem phaseK_euler_pullback (c : Chart) (a : Piece) (p : Sphere) (x v : Coord)
    (hx : x∈eulerChartDomain P c a p) :
    phaseK P a p (eulerChartTransition P c a p x,fderiv ℝ (eulerChartTransition P c a p) x v)=
      C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a x v := by
  rw [phaseK_native_return,eulerTransition_push P c a p x v hx,
    eulerTransition_native P c a p x hx]
  exact (globalK_Euler_return P c x v hx.1.1 hx.1.2).1

/-- Actual phase-space transport to an arbitrary containing allChart.
The input is an ordinary real Euler base point and arbitrary FULL target
velocity. Actual invertibility earns its source vector. Whole-neighborhood
scalar K equality is differentiated; the actual second-derivative terms
cancel by the accepted full metric-derived Gamma transport. -/
private theorem chartKJet_zero_on_Euler_base (c : Chart) (a : Piece) (p : Sphere) (x V : Coord)
    (hx : x∈eulerChartDomain P c a p) :
    chartKJet P a p (eulerChartTransition P c a p x) V=0 := by
  let T := eulerChartTransition P c a p
  obtain ⟨hInv,hΓ⟩ := euler_chart_connection_data P c a p x hx
  let v := (fderiv ℝ T x).inverse V
  let G := C2AmbientLorentzChartConnection.Gamma (C2KerrCyclicFirstIntegrals.kerrMetric
    (chartSign c) P.M P.a) x v v
  let Ψ : Coord × Coord → Coord × Coord := fun w => (T w.1,fderiv ℝ T w.1 w.2)
  have hV : fderiv ℝ T x v=V := hInv.self_apply_inverse V
  have hTa := eulerTransition_Comega P c a p x hx
  have hTD := hTa.differentiableAt (by simp)
  have hDD := (hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  have hfst : HasFDerivAt (fun w : Coord × Coord => w.1)
      (ContinuousLinearMap.fst ℝ Coord Coord) (x,v) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : Coord × Coord => w.2)
      (ContinuousLinearMap.snd ℝ Coord Coord) (x,v) := hasFDerivAt_snd
  let DΨ : (Coord × Coord) →L[ℝ] (Coord × Coord) :=
    ((fderiv ℝ T x).comp (ContinuousLinearMap.fst ℝ Coord Coord)).prod
      (((fderiv ℝ T x).comp (ContinuousLinearMap.snd ℝ Coord Coord))+
        ((fderiv ℝ (fderiv ℝ T) x).comp (ContinuousLinearMap.fst ℝ Coord Coord)).flip v)
  have hpos : HasFDerivAt (fun w : Coord × Coord => T w.1)
      ((fderiv ℝ T x).comp (ContinuousLinearMap.fst ℝ Coord Coord)) (x,v) :=
    HasFDerivAt.comp (f := fun w : Coord × Coord => w.1) (g := T) (x,v) hTD.hasFDerivAt hfst
  have hDiff : HasFDerivAt (fun w : Coord × Coord => fderiv ℝ T w.1)
      ((fderiv ℝ (fderiv ℝ T) x).comp (ContinuousLinearMap.fst ℝ Coord Coord)) (x,v) :=
    HasFDerivAt.comp (f := fun w : Coord × Coord => w.1) (g := fderiv ℝ T)
      (x,v) hDD.hasFDerivAt hfst
  have hΨ : HasFDerivAt Ψ DΨ (x,v) := hpos.prodMk (hDiff.clm_apply hsnd)
  have hdir : fderiv ℝ Ψ (x,v) (v,-G)=
      (fderiv ℝ T x v,-chartGamma P a p (T x) (fderiv ℝ T x v) (fderiv ℝ T x v)) := by
    rw [hΨ.fderiv]
    dsimp only [DΨ]
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    apply Prod.ext
    · rfl
    · rw [map_neg,hΓ v v]
      change -(fderiv ℝ (fderiv ℝ T) x v v+
        chartGamma P a p (T x) (fderiv ℝ T x v) (fderiv ℝ T x v))+
        fderiv ℝ (fderiv ℝ T) x v v=_
      abel
  have hF := (phaseK_Comega P a p (T x,fderiv ℝ T x v)
    ((allChart P a p).map_source hx.2)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (phaseK P a p ∘ Ψ) (x,v)=
      (fderiv ℝ (phaseK P a p) (Ψ (x,v))).comp (fderiv ℝ Ψ (x,v)) :=
    fderiv_comp (x,v) hF hΨ.differentiableAt
  have he : (phaseK P a p ∘ Ψ)=ᶠ[𝓝 (x,v)]
      (fun w : Coord × Coord => C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a w.1 w.2) := by
    have hn : ∀ᶠ w : Coord × Coord in 𝓝 (x,v),w.1∈eulerChartDomain P c a p :=
      continuous_fst.continuousAt.preimage_mem_nhds ((eulerTransition_domain_open P c a p).mem_nhds hx)
    filter_upwards [hn] with w hw
    exact phaseK_euler_pullback P c a p w.1 w.2 hw
  have hc := congrArg (fun L => L (v,-G)) (hcomp.symm.trans he.fderiv_eq)
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] at hc
  rw [hdir] at hc
  have hxR : x∈C2KerrCyclicFirstIntegrals.regularDomain P.a :=
    ⟨ne_of_gt ((eulerRegularSet_formula P x).mp hx.1.1),hx.1.2⟩
  have hz := coordinateK_phase_jet_zero (chartSign c) P.M P.a (chartSign_square c) x v hxR
  have h := hc.trans hz
  change chartKJet P a p (T x) (fderiv ℝ T x v)=0 at h
  rw [hV] at h
  exact h

private theorem sphere_nonpolar_bounds (p : Sphere) (hn : p≠north) (hs : p≠south) :
    -1<(p:E3) 2 ∧ (p:E3) 2<1 := by
  have hunit := pole_inner p
  rw [inner_coordinates] at hunit
  have hZ : -1≤(p:E3) 2 ∧ (p:E3) 2≤1 := by
    constructor <;> nlinarith [sq_nonneg ((p:E3) 0),sq_nonneg ((p:E3) 1)]
  have hN : (p:E3) 2≠1 := by
    intro hz
    have h0 : (p:E3) 0=0 := by nlinarith [sq_nonneg ((p:E3) 1)]
    have h1 : (p:E3) 1=0 := by nlinarith [sq_nonneg ((p:E3) 0)]
    apply hn
    apply Subtype.ext
    ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [north,vec3,h0,h1,hz]
  have hS : (p:E3) 2≠ -1 := by
    intro hz
    have h0 : (p:E3) 0=0 := by nlinarith [sq_nonneg ((p:E3) 1)]
    have h1 : (p:E3) 1=0 := by nlinarith [sq_nonneg ((p:E3) 0)]
    apply hs
    apply Subtype.ext
    ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [south,north,vec3,h0,h1,hz]
  exact ⟨lt_of_le_of_ne hZ.1 hS.symm,lt_of_le_of_ne hZ.2 hN⟩

/-- Actual nonpolar Euler coverage, constructed from arccos and the actual
complex argument. Both norm*trigonometric identities hold without a
normalization denominator. No Euler-surjectivity certificate is an input. -/
private theorem nonpolar_sphere_Euler_coverage (p : Sphere) (hz : -1<(p:E3) 2 ∧ (p:E3) 2<1) :
    ∃ θ φ : ℝ,Real.sin θ≠0 ∧ eulerMap (angles θ φ)=p := by
  let θ := Real.arccos ((p:E3) 2)
  let z : ℂ := ((p:E3) 0 : ℂ)+((p:E3) 1 : ℂ)*Complex.I
  let φ := Complex.arg z
  have hθ0 : 0<θ := Real.arccos_pos.mpr hz.2
  have hθπ : θ<Real.pi := Real.arccos_lt_pi.mpr hz.1
  have hsin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hcos : Real.cos θ=(p:E3) 2 := Real.cos_arccos hz.1.le hz.2.le
  have hunit := pole_inner p
  rw [inner_coordinates] at hunit
  have hznorm : ‖z‖^2=((p:E3) 0)^2+((p:E3) 1)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    exact Complex.normSq_add_mul_I _ _
  have hnorm : ‖z‖=Real.sin θ := by
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hcos] at htrig
    nlinarith [norm_nonneg z]
  have hX : Real.sin θ*Real.cos φ=(p:E3) 0 := by
    have h := Complex.norm_mul_cos_arg z
    rw [hnorm] at h
    simpa (config := {congrConsts := false}) [z,φ] using h
  have hY : Real.sin θ*Real.sin φ=(p:E3) 1 := by
    have h := Complex.norm_mul_sin_arg z
    rw [hnorm] at h
    simpa (config := {congrConsts := false}) [z,φ] using h
  refine ⟨θ,φ,ne_of_gt hsin,?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa (config := {congrConsts := false}) [eulerMap,eulerAmbient,angles,vec3] using hX
  · simpa (config := {congrConsts := false}) [eulerMap,eulerAmbient,angles,vec3] using hY
  · simpa (config := {congrConsts := false}) [eulerMap,eulerAmbient,angles,vec3] using hcos

private theorem old_Euler_representative (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hz : -1<(x.2:E3) 2 ∧ (x.2:E3) 2<1) :
    ∃ e : Coord,e∈eulerRegularSet P ∧ Real.sin (e 2)≠0 ∧
      attachedEuler P c e=parameter P (.ef c) x := by
  obtain ⟨θ,φ,hθ,hp⟩ := nonpolar_sphere_Euler_coverage x.2 hz
  let e : Coord := ![x.1 0,x.1 1,θ,φ]
  have he : EulerPoint e=x := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [EulerPoint,e,angles]
    · simpa (config := {congrConsts := false}) [EulerPoint,e] using hp
  refine ⟨e,?_,?_,?_⟩
  · change EulerPoint e∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)
    rwa [he]
  · simpa (config := {congrConsts := false}) [e] using hθ
  · change parameter P (.ef c) (EulerPoint e)=parameter P (.ef c) x
    rw [he]

private def safeAngular (p : Sphere) : Set E2 :=
  {u | u≠chart p north ∧ u≠chart p south}
private def safeRadial : Set E2 := {u | u 0≠0 ∧ u 1≠0}
private def safeBase (p : Sphere) : Set Coord :=
  splitEquiv ⁻¹' (safeRadial ×ˢ safeAngular p)

private theorem safeAngular_dense (p : Sphere) : Dense (safeAngular p) := by
  have hn := dense_compl_singleton (chart p north)
  have hs := dense_compl_singleton (chart p south)
  simpa (config := {congrConsts := false}) only [safeAngular,Set.mem_compl_iff,Set.mem_singleton_iff,Set.setOf_and] using
    hn.inter_of_isOpen_right hs isOpen_compl_singleton

private theorem safeRadial_dense : Dense safeRadial := by
  have h0 : Surjective (angleProj 0) := by
    intro r
    exact ⟨angles r 0,by simp (config := {congrConsts := false}) [angleProj,angles]⟩
  have h1 : Surjective (angleProj 1) := by
    intro r
    exact ⟨angles 0 r,by simp (config := {congrConsts := false}) [angleProj,angles]⟩
  have hd0 := (dense_compl_singleton (0 : ℝ)).preimage ((angleProj 0).isOpenMap h0)
  have hd1 := (dense_compl_singleton (0 : ℝ)).preimage ((angleProj 1).isOpenMap h1)
  have ho1 : IsOpen {u : E2 | u 1≠0} := isOpen_ne_fun (angleProj 1).continuous continuous_const
  simpa (config := {congrConsts := false}) only [safeRadial,Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff,
    Set.setOf_and] using hd0.inter_of_isOpen_right hd1 ho1

private theorem safeBase_dense (p : Sphere) : Dense (safeBase p) :=
  (safeRadial_dense.prod (safeAngular_dense p)).preimage splitEquiv.toHomeomorph.isOpenMap

private theorem safeAngular_nonpolar (p : Sphere) (u : E2) (hu : u∈safeAngular p) :
    (chart p).symm u≠north ∧ (chart p).symm u≠south := by
  have ht : u∈(chart p).target := by rw [chart_target]; trivial
  constructor
  · intro he
    apply hu.1
    rw [←he,(chart p).right_inv ht]
  · intro he
    apply hu.2
    rw [←he,(chart p).right_inv ht]

/-- Dense BASE applicability is earned inside every actual allChart
target, including arbitrary sphere chart centers and both collar families.
The convenience dense subset deletes both null-coordinate axes and at most
TWO angular chart points; it is not confused with the punctured collar. -/
private theorem dense_Euler_base_applicability (a : Piece) (p : Sphere) :
    (allChart P a p).target⊆closure
      {u : Coord | u∈(allChart P a p).target ∧
        ∃ c : Chart,∃ e : Coord,e∈eulerChartDomain P c a p ∧
          eulerChartTransition P c a p e=u} := by
  intro u hu
  have hcl := (safeBase_dense p).open_subset_closure_inter (allChart P a p).open_target hu
  apply closure_mono (s := (allChart P a p).target∩safeBase p) ?_ hcl
  intro y hy
  let x := C2GlobalSphereVolume.spacetimeStereo p (splitEquiv y)
  have hx : x∈domainSet P a := (allChart_target_iff P a p y).mp hy.1
  have hsafe := hy.2
  have hnonpolar := safeAngular_nonpolar p (splitEquiv y).2 hsafe.2
  have hZ : -1<(x.2:E3) 2 ∧ (x.2:E3) 2<1 := sphere_nonpolar_bounds x.2 hnonpolar.1 hnonpolar.2
  have hparam : allParameter P a p y=parameter P a x := rfl
  have hsource : allParameter P a p y∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hy.1
  have hEuler : ∃ c : Chart,∃ e : Coord,e∈eulerRegularSet P ∧ Real.sin (e 2)≠0 ∧
      attachedEuler P c e=allParameter P a p y := by
    cases a with
    | ef c =>
      obtain ⟨e,he,hθ,hpoint⟩ := old_Euler_representative P c x hx hZ
      exact ⟨c,e,he,hθ,hpoint.trans hparam.symm⟩
    | corner t =>
      have hU : x.1 0≠0 := hsafe.1.1
      have hV : x.1 1≠0 := hsafe.1.2
      let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
        ⟨x,(shrink_spec P t.1 x hx).1,fun hc => hU hc.1⟩
      let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
      let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
      let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
      let z := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x
      have hs : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).source :=
        C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
      have hzreg : z∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
        C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 i s
          ((C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).map_source hs)
      have hz2 : (z.2:E3) 2=(x.2:E3) 2 := by
        dsimp only [z]
        rw [C2KerrPuncturedCollarEmbeddings.patch_apply]
        dsimp only [C2KerrPuncturedCollarEmbeddings.pointMap]
        cases hi : t.1 <;> rfl
      have hzZ : -1<(z.2:E3) 2 ∧ (z.2:E3) 2<1 := by rwa [hz2]
      obtain ⟨e,he,hθ,hpoint⟩ := old_Euler_representative P d z hzreg hzZ
      exact ⟨d,e,he,hθ,hpoint.trans
        ((collar_leaf_diagram P t i s x hx hs).symm.trans hparam.symm)⟩
  obtain ⟨c,e,he,hθ,hepoint⟩ := hEuler
  refine ⟨hy.1,c,e,⟨⟨he,hθ⟩,?_⟩,?_⟩
  · change attachedEuler P c e∈(allChart P a p).source
    rwa [hepoint]
  · change allChart P a p (attachedEuler P c e)=y
    rw [hepoint]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hy.1

/-- Actual whole-vector native-chart Killing phase jet at EVERY base
point, including poles and corner centers, with no Euler applicability field
or conserved-quantity hypothesis. Density is in the BASE, never the curve. -/
private theorem chartKJet_zero (a : Piece) (p : Sphere) (u v : Coord)
    (hu : u∈(allChart P a p).target) : chartKJet P a p u v=0 := by
  have hcl := dense_Euler_base_applicability P a p hu
  apply (chartKJet_continuousAt P a p u v hu).continuousWithinAt.eq_const_of_mem_closure hcl
  intro y hy
  obtain ⟨hy,c,e,he,hpoint⟩ := hy
  rw [←hpoint]
  exact chartKJet_zero_on_Euler_base P c a p e v he

open C2NativeNoetherConstants (nativeVelocity)
def nativeKReadout (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  globalK P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t)
def nativeQReadout (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  globalQ P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t)

/-- Public return 1. The actual global symmetric bilinear K, exact
all-piece/native/Euler K/Q returns and actual full-atlas C^omega coefficients.
All premises are ordinary physical parameters and genuine chart domains;
no Killing tensor, gluing or invariant-recognition record is supplied. -/
theorem actual_global_carter_return :
    (∀ z : Attached P,∀ X Y : GlobalNative P z,globalKBilin P z X Y=globalK P z X Y) ∧
    (∀ a : Piece,∀ x : Space,x∈(parameter P a).source → ∀ X Y : Native x,
      globalK P (parameter P a x)
        (mfderiv ProductModel ProductModel (parameter P a) x X)
        (mfderiv ProductModel ProductModel (parameter P a) x Y)=localK P a x X Y) ∧
    (∀ c : Chart,∀ x v : Coord,x∈eulerRegularSet P → Real.sin (x 2)≠0 →
      let V := mfderiv CoordinateModel ProductModel (attachedEuler P c) x v
      globalK P (attachedEuler P c x) V V=C2KerrCarterQuadraticIntegral.carterK (chartSign c) P.M P.a x v ∧
      globalQ P (attachedEuler P c x) V V=C2KerrCarterQuadraticIntegral.carterQ (chartSign c) P.M P.a x v) ∧
    (∀ a : Piece,∀ p : Sphere,∀ z : StereoCoordinates,
      C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a → ∀ i j : Fin 4,
      ContDiffAt ℝ ω (fun y : StereoCoordinates =>
        globalK P (stereoParameter P a p y)
          (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) y
            (AnalyticGeometry.coordinateVector i))
          (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) y
            (AnalyticGeometry.coordinateVector j))) z) := by
  refine ⟨fun _ _ _ => rfl,globalK_parameter_return P,?_,globalK_native_coefficients_Comega P⟩
  intro c x v hx hθ
  exact ⟨(globalK_Euler_return P c x v hx hθ).1,(globalQ_Euler_return P c x v hx hθ).2.2⟩

private theorem native_curve_chart_data (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J) (a : Piece) (p : Sphere) :
    let S := J∩δ ⁻¹' (allChart P a p).source
    let q := (allChart P a p) ∘ δ
    IsOpen S ∧ ContDiffOn ℝ 2 q S ∧
      ∀ t∈S,q t∈(allChart P a p).target ∧ allParameter P a p (q t)=δ t ∧
        nativeVelocity P δ t=mfderiv CoordinateModel ProductModel (allParameter P a p) (q t) (deriv q t) := by
  let S := J∩δ ⁻¹' (allChart P a p).source
  let q := (allChart P a p) ∘ δ
  have hS : IsOpen S := hδ.continuousOn.isOpen_inter_preimage hJ (allChart P a p).open_source
  have hC : ContMDiffOn ProductModel CoordinateModel 2 (allChart P a p) (allChart P a p).source :=
    fun z hz => ((allChart_analyticAt P a p z hz).of_le le_top).contMDiffWithinAt
  have hq : ContDiffOn ℝ 2 q S :=
    (hC.comp (hδ.mono inter_subset_left) inter_subset_right).contDiffOn
  refine ⟨hS,hq,?_⟩
  intro t ht
  have htarget := (allChart P a p).map_source ht.2
  have hpoint : allParameter P a p (q t)=δ t := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv ht.2
  refine ⟨htarget,hpoint,?_⟩
  have he : allParameter P a p ∘ q=ᶠ[𝓝 t] δ := by
    filter_upwards [hS.mem_nhds ht] with s hs
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hs.2
  have hq1 := ((hq.contDiffAt (hS.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hc := mfderiv_comp_apply t
    ((allParameter_analyticAt P a p (q t) htarget).mdifferentiableAt (by simp))
    hq1.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv,hq1.hasFDerivAt.fderiv] at hc
  have hunit : ContinuousLinearMap.toSpanSingleton ℝ (deriv q t) (1 : ℝ)=deriv q t := by simp (config := {congrConsts := false})
  replace hc := hc.trans (congrArg
    (fun V : Coord => mfderiv CoordinateModel ProductModel (allParameter P a p) (q t) V) hunit)
  exact (congrArg (fun L => L (1 : ℝ))
    (he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := ProductModel))).symm.trans hc

/-- Public return 2. Actual GLOBAL native K/Q derivatives are zero on
arbitrary open native C2/every-containing-allChart affine curves. The curve
may remain on an axis or corner sphere. No constants, Killing identity,
Euler applicability, dense-time or invariant certificate is a premise. -/
theorem actual_native_carter_derivative_zero
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (t : ℝ) (ht : t∈J) : HasDerivAt (nativeKReadout P δ) 0 t ∧ HasDerivAt (nativeQReadout P δ) 0 t := by
  obtain ⟨a,p,u,hu,hpoint⟩ := all_point_parameter_cover P (δ t)
  have hsource : δ t∈(allChart P a p).source := by
    rw [←hpoint]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  let S := J∩δ ⁻¹' (allChart P a p).source
  let q := (allChart P a p) ∘ δ
  obtain ⟨hS,hq,hdata⟩ := native_curve_chart_data P δ J hJ hδ a p
  have htS : t∈S := ⟨ht,hsource⟩
  have hq1 := ((hq.contDiffAt (hS.mem_nhds htS)).differentiableAt (by norm_num)).hasDerivAt
  have hv1 := haff a p t ht hsource
  have hd := ((phaseK_Comega P a p (q t,deriv q t) (hdata t htS).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (hq1.prodMk hv1)
  have hz := chartKJet_zero P a p (q t) (deriv q t) (hdata t htS).1
  have hscalar : HasDerivAt (fun s => phaseK P a p (q s,deriv q s)) 0 t := hd.congr_deriv hz
  have he : nativeKReadout P δ=ᶠ[𝓝 t] (fun s => phaseK P a p (q s,deriv q s)) := by
    filter_upwards [hS.mem_nhds htS] with s hs
    obtain ⟨hqs,hps,hvs⟩ := hdata s hs
    unfold nativeKReadout
    rw [hvs,←hps,phaseK_native_return]
  have hK := hscalar.congr_of_eventuallyEq he
  have hN := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).1 t ht
  have hC : HasDerivAt (fun s =>
      (nativePhi P (δ s) (nativeVelocity P δ s)-P.a*nativeEnergy P (δ s) (nativeVelocity P δ s))^2) 0 t := by
    simpa (config := {congrConsts := false}) only [mul_zero,sub_self] using (hN.2.2.sub (hN.2.1.const_mul P.a)).pow 2
  refine ⟨hK,?_⟩
  simpa (config := {congrConsts := false}) only [nativeQReadout,globalQ,nativeKReadout,sub_self,pow_two] using hK.sub hC

private theorem closed_scalar_constant (f : ℝ → ℝ) (l r b : ℝ) (hb : b∈Icc l r)
    (hf : ∀ t∈Icc l r,HasDerivAt f 0 t) : ∀ t∈Icc l r,f t=f b := by
  have hc : ∀ t∈Icc l r,f t=f l := by
    apply constant_of_has_deriv_right_zero
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (mem_Icc_of_Ico ht)).hasDerivWithinAt
  exact fun t ht => (hc t ht).trans (hc b hb).symm

/-- Public return 3. CLOSED conservation of the actual global native
Carter K and Q, endpoints and arbitrary actual base time included. -/
theorem actual_native_carter_closed_conservation
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (l r b : ℝ) (hb : b∈Icc l r) (hclosed : Icc l r⊆J) :
    ∀ t∈Icc l r,nativeKReadout P δ t=nativeKReadout P δ b ∧
      nativeQReadout P δ t=nativeQReadout P δ b := by
  have hd := fun t ht => actual_native_carter_derivative_zero P δ J hJ hδ haff t (hclosed ht)
  exact fun t ht => ⟨closed_scalar_constant (nativeKReadout P δ) l r b hb (fun s hs => (hd s hs).1) t ht,
    closed_scalar_constant (nativeQReadout P δ) l r b hb (fun s hs => (hd s hs).2) t ht⟩

open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeAmbientFiniteExit (nativeCurve)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)
open C2KerrAmbientGeodesicPullback (FiniteExitKerrPullback)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Coord M] [IsManifold AmbientModel ω M]
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup Coord)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ Coord)
attribute [local instance] nativeNormedSpace

/-- Public return 4. INTERNALLY construct SAME actual finite pullback F,
then actual global K/Q equal their ACTUAL arbitrary pre-exit base-time
readouts. The SAME F has the actual no-source-point-limit return. No F,
affinity, constants, Killing tensor or Euler retention field is supplied. -/
theorem actual_finite_exit_global_carter_constants [ConnectedSpace M] [T2Space M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w=G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,(∀ w : TangentSpace AmbientModel x,G x v w=0) → v=0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v<0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c) (chartAt Coord c).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P,∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X) (mfderiv ProductModel AmbientModel f z Y)=metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) (hproper : range f≠univ) :
    ∃ F : FiniteExitKerrPullback P G f ho,
      let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
      let τ := F.ambient.data.exitTime
      (∀ z : Attached P,¬Tendsto δ (𝓝[<] τ) (𝓝 z)) ∧
      (∀ b∈Ico 0 τ,∀ t∈Ico 0 τ,nativeKReadout P δ t=nativeKReadout P δ b ∧
        nativeQReadout P δ t=nativeQReadout P δ b) := by
  obtain ⟨F,hno,hconstants,hclosed⟩ := C2NativeNoetherConstants.actual_finite_exit_global_constants
    P G hs hn hneg hA f hf hiso ho hproper
  let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
  let τ := F.ambient.data.exitTime
  let J := retainedTimeRegion P f (nativeCurve G F.ambient.data.segment) F.ambient.data.segment.piece.timeDomain
  have haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t := by
    intro a p t ht hc
    exact (F.lifted.source_affine a p t ⟨ht,hc⟩).2
  refine ⟨F,hno,?_⟩
  intro b hb t ht
  have hsub : Icc (min t b) (max t b)⊆J := by
    intro s hs
    exact F.before_exit_retained s ⟨(le_min ht.1 hb.1).trans hs.1,hs.2.trans_lt (max_lt ht.2 hb.2)⟩
  exact actual_native_carter_closed_conservation P δ J F.lifted.time_open F.lifted.native_C2 haff
    (min t b) (max t b) b ⟨min_le_right t b,le_max_right t b⟩ hsub t ⟨min_le_left t b,le_max_left t b⟩

end SixBirdsQGGR.Continuum.C2GlobalCarterQuadraticIntegral
end
