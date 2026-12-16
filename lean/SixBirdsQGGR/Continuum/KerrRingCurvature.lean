import SixBirdsQGGR.Continuum.KerrAttachedMetric
import Mathlib.Topology.Algebra.Order.Field

/-!
P5167 SOURCE ONLY. Original milestone V2.C2.FAMILY.

This file separates (1) the actual whole-sphere metric's Euler pullback,
(2) finite algebra on explicit equatorial 2-jet tables, and (3) divergence
of that computed algebraic contraction. Root owns compilation and axiom
qualification. No intrinsic native connection or physical maximality is
asserted. In particular, equality of actualFirstJet/actualSecondJet with
the tables is NOT yet a Lean theorem here. exact_curvature.py derives the
tables by differentiating the FULL 4D trigonometric metric first.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold RealInnerProductSpace Classical
namespace SixBirdsQGGR.Continuum.C2KerrRingCurvature
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual

abbrev Coord := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev PairMat := Matrix (Fin 6) (Fin 6) ℝ

/-- No radial restriction: the pullback identity is an identity of the
actual forms, also at regular negative r. Coordinates are v,r,theta,phi. -/
def coordinatePairing (s M a : ℝ) (x u v : Coord) : ℝ :=
  let S := (x 1)^2+a^2*(Real.cos (x 2))^2
  let Q := (Real.sin (x 2))^2
  let H := 2*M*x 1/S;
  -(1-H)*u 0*v 0+s*(u 0*v 1+u 1*v 0)-
    s*a*Q*(u 3*v 1+u 1*v 3)-a*H*Q*(u 3*v 0+u 0*v 3)+
    S*(u 2*v 2+Q*u 3*v 3)+a^2*(1+H)*Q^2*u 3*v 3

theorem actual_Euler_metric_return (s M a : ℝ) (x u v : Coord) :
    signedKerr s M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v)=
      coordinatePairing s M a x u v := by
  dsimp only [signedKerr]
  simp (config := {congrConsts := false}) only
    [EulerTangent,EulerPoint,axial_Euler_return,intrinsic_Euler_return,
     angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp only [coordinatePairing,kerrH,rhoSq,eulerMap,eulerAmbient,vec3,angles]
  simp (config := {congrConsts := false}) only
    [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

/-- Explicit unrestricted 4D coefficient metric, before equator restriction. -/
def fullMetric (s M a : ℝ) (x : Coord) : Mat :=
  let S := (x 1)^2+a^2*(Real.cos (x 2))^2
  let Q := (Real.sin (x 2))^2
  let H := 2*M*x 1/S
  !![H-1,s,0,-a*H*Q;
     s,0,0,-s*a*Q;
     0,0,S,0;
     -a*H*Q,-s*a*Q,0,S*Q+a^2*(1+H)*Q^2]

theorem fullMetric_pairing (s M a : ℝ) (x u v : Coord) :
    (∑ i, ∑ j,fullMetric s M a x i j*u i*v j)=coordinatePairing s M a x u v := by
  simp (config := {congrConsts := false}) [fullMetric,coordinatePairing,Fin.sum_univ_succ]
  <;> ring

/-- Actual partial derivative operators, provided so the unpaid analytic-jet
bridge is literally stated over derivatives, rather than silently replaced. -/
def coordinateD (f : Coord → ℝ) (x : Coord) (k : Fin 4) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x k t)) (x k)
def actualFirstJet (s M a : ℝ) (x : Coord) (k i j : Fin 4) : ℝ :=
  coordinateD (fun y => fullMetric s M a y i j) x k
def actualSecondJet (s M a : ℝ) (x : Coord) (k l i j : Fin 4) : ℝ :=
  coordinateD (fun y => actualFirstJet s M a y l i j) x k

/-- The following tables are independent explicit rational data. Their
equality to the above actual derivatives is earned in exact Python, but
NOT yet mechanized in Lean. All algebra below quantifies over real r!=0. -/

def equatorMetric (s M a r : ℝ) : Mat :=
  !![(-1*(1/(r^1))*(r+(-2*M))),s,0,(-2*M*a*(1/(r^1)));
     s,0,0,(-1*a*s);
     0,0,(r^2),0;
     (-2*M*a*(1/(r^1))),(-1*a*s),0,((1/(r^1))*((r^3)+(r*(a^2))+(2*M*(a^2))))]

def equatorInverse (s M a r : ℝ) : Mat :=
  !![((a^2)*(1/(r^2))),(s*(1/(r^2))*((a^2)+(r^2))),0,(a*(1/(r^2)));
     (s*(1/(r^2))*((a^2)+(r^2))),((1/(r^2))*((a^2)+(r^2)+(-2*M*r))),0,(a*s*(1/(r^2)));
     0,0,(1/(r^2)),0;
     (a*(1/(r^2))),(a*s*(1/(r^2))),0,(1/(r^2))]

def radialFirst (s M a r : ℝ) : Mat :=
  !![(-2*M*(1/(r^2))),0,0,(2*M*a*(1/(r^2)));
     0,0,0,0;
     0,0,(2*r),0;
     (2*M*a*(1/(r^2))),0,0,(2*(1/(r^2))*((r^3)+(-1*M*(a^2))))]

def radialSecond (s M a r : ℝ) : Mat :=
  !![(4*M*(1/(r^3))),0,0,(-4*M*a*(1/(r^3)));
     0,0,0,0;
     0,0,2,0;
     (-4*M*a*(1/(r^3))),0,0,(2*(1/(r^3))*((r^3)+(2*M*(a^2))))]

def transverseSecond (s M a r : ℝ) : Mat :=
  !![(-4*M*(a^2)*(1/(r^3))),0,0,(4*M*a*(1/(r^3))*((a^2)+(r^2)));
     0,0,0,(2*a*s);
     0,0,(2*(a^2)),0;
     (4*M*a*(1/(r^3))*((a^2)+(r^2))),(2*a*s),0,(-2*(1/(r^3))*((r^5)+((a^2)*(r^3))+(2*M*(a^4))+(4*M*(a^2)*(r^2))))]

def riemannPairTable (s M a r : ℝ) : PairMat :=
  !![(-2*M*(1/(r^3))),0,(-1*M*a*s*(1/(r^3))),0,(-2*M*a*(1/(r^3))),0;
     0,(M*(1/(r^3))*((r^2)+(3*(a^2))+(-2*M*r))),0,(-1*M*s*(1/(r^1))),0,(M*a*(1/(r^3))*((3*(a^2))+(3*(r^2))+(-2*M*r)));
     (-1*M*a*s*(1/(r^3))),0,(M*(1/(r^3))*((a^2)+(r^2)+(-2*M*r))),0,(-1*M*s*(1/(r^3))*((a^2)+(r^2))),0;
     0,(-1*M*s*(1/(r^1))),0,0,0,(-1*M*a*s*(1/(r^1)));
     (-2*M*a*(1/(r^3))),0,(-1*M*s*(1/(r^3))*((a^2)+(r^2))),0,(-2*M*(a^2)*(1/(r^3))),0;
     0,(M*a*(1/(r^3))*((3*(a^2))+(3*(r^2))+(-2*M*r))),0,(-1*M*a*s*(1/(r^1))),0,(M*(1/(r^3))*((2*(r^4))+(3*(a^4))+(5*(a^2)*(r^2))+(-2*M*r*(a^2))))]

def inverseWedgeTable (s M a r : ℝ) : PairMat :=
  !![(-1*(1/(r^3))*((r^3)+(r*(a^2))+(2*M*(a^2)))),0,(-1*a*s*(1/(r^2))),0,(2*M*a*(1/(r^3))),0;
     0,((a^2)*(1/(r^4))),0,(s*(1/(r^4))*((a^2)+(r^2))),0,(-1*a*(1/(r^4)));
     (-1*a*s*(1/(r^2))),0,0,0,(s*(1/(r^2))),0;
     0,(s*(1/(r^4))*((a^2)+(r^2))),0,((1/(r^4))*((a^2)+(r^2)+(-2*M*r))),0,(-1*a*s*(1/(r^4)));
     (2*M*a*(1/(r^3))),0,(s*(1/(r^2))),0,((1/(r^3))*(r+(-2*M))),0;
     0,(-1*a*(1/(r^4))),0,(-1*a*s*(1/(r^4))),0,(1/(r^4))]

def inverseTimesRiemannTable (s M a r : ℝ) : PairMat :=
  !![(M*(1/(r^5))*((2*(r^2))+(3*(a^2)))),0,0,0,(3*M*a*(1/(r^5))*((a^2)+(r^2))),0;
     0,(-1*M*(1/(r^5))*((r^2)+(3*(a^2)))),0,0,0,(-3*M*a*(1/(r^5))*((a^2)+(r^2)));
     0,0,(-1*M*(1/(r^3))),0,0,0;
     0,0,0,(-1*M*(1/(r^3))),0,0;
     (-3*M*a*(1/(r^5))),0,0,0,(-1*M*(1/(r^5))*((r^2)+(3*(a^2)))),0;
     0,(3*M*a*(1/(r^5))),0,0,0,(M*(1/(r^5))*((2*(r^2))+(3*(a^2))))]

def raisedRiemannTable (s M a r : ℝ) : PairMat :=
  !![(-1*M*(1/(r^7))*((2*(r^4))+(3*(a^4))+(5*(a^2)*(r^2))+(-2*M*r*(a^2)))),0,(M*a*s*(1/(r^5))),0,(M*a*(1/(r^7))*((3*(a^2))+(3*(r^2))+(-2*M*r))),0;
     0,(2*M*(a^2)*(1/(r^7))),0,(-1*M*s*(1/(r^7))*((a^2)+(r^2))),0,(-2*M*a*(1/(r^7)));
     (M*a*s*(1/(r^5))),0,0,0,(-1*M*s*(1/(r^5))),0;
     0,(-1*M*s*(1/(r^7))*((a^2)+(r^2))),0,(-1*M*(1/(r^7))*((a^2)+(r^2)+(-2*M*r))),0,(M*a*s*(1/(r^7)));
     (M*a*(1/(r^7))*((3*(a^2))+(3*(r^2))+(-2*M*r))),0,(-1*M*s*(1/(r^5))),0,(-1*M*(1/(r^7))*((r^2)+(3*(a^2))+(-2*M*r))),0;
     0,(-2*M*a*(1/(r^7))),0,(M*a*s*(1/(r^7))),0,(2*M*(1/(r^7)))]

def equatorPoint (t r phi : ℝ) : Coord := ![t,r,Real.pi/2,phi]

theorem fullMetric_at_equator (s M a t r phi : ℝ) (hr : r≠0) :
    fullMetric s M a (equatorPoint t r phi)=equatorMetric s M a r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [fullMetric,equatorPoint,equatorMetric] <;>
    field_simp [hr] <;> ring

theorem equatorMetric_mul_inverse (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    equatorMetric s M a r*equatorInverse s M a r=1 := by
  rcases sq_eq_one_iff.mp hs with h | h
  all_goals
    subst s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false})
        [Matrix.mul_apply,equatorMetric,equatorInverse,Fin.sum_univ_succ] <;>
      field_simp [hr] <;> ring

def firstJet (s M a r : ℝ) (k i j : Fin 4) : ℝ :=
  if k=1 then radialFirst s M a r i j else 0
def secondJet (s M a r : ℝ) (k l i j : Fin 4) : ℝ :=
  if k=1 ∧ l=1 then radialSecond s M a r i j else
    if k=2 ∧ l=2 then transverseSecond s M a r i j else 0

/-- Christoffel symbols of the first kind on the explicit 2-jet. -/
def christoffelFirst (s M a r : ℝ) (e b c : Fin 4) : ℝ :=
  (firstJet s M a r b e c+firstJet s M a r c e b-firstJet s M a r e b c)/2

/-- Lowered Riemann coordinate 2-jet formula, with R^i_jkl = d_k Γ^i_lj
minus d_l Γ^i_kj plus Γ^i_ke Γ^e_lj minus Γ^i_le Γ^e_kj.
This is an independently specified tensor calculation, not the scalar answer.
No native connection is defined by this name. -/
def jetRiemann (s M a r : ℝ) (i j k l : Fin 4) : ℝ :=
  (secondJet s M a r j k i l+secondJet s M a r i l j k-
    secondJet s M a r j l i k-secondJet s M a r i k j l)/2+
  ∑ e,∑ f,equatorInverse s M a r e f*
    (christoffelFirst s M a r e i l*christoffelFirst s M a r f j k-
      christoffelFirst s M a r e i k*christoffelFirst s M a r f j l)

def pairFirst : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def pairSecond : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def jetPair (s M a r : ℝ) : PairMat := fun p q =>
  jetRiemann s M a r (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)
def inverseWedge (s M a r : ℝ) : PairMat := fun p q =>
  equatorInverse s M a r (pairFirst p) (pairFirst q)*
      equatorInverse s M a r (pairSecond p) (pairSecond q)-
    equatorInverse s M a r (pairFirst p) (pairSecond q)*
      equatorInverse s M a r (pairSecond p) (pairFirst q)

private theorem jetPair_eq_table_positive_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 0 j=riemannPairTable (1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_positive_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 1 j=riemannPairTable (1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_positive_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 2 j=riemannPairTable (1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_positive_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 3 j=riemannPairTable (1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_positive_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 4 j=riemannPairTable (1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_positive_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (1:ℝ) M a r 5 j=riemannPairTable (1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 0 j=riemannPairTable (-1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 1 j=riemannPairTable (-1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 2 j=riemannPairTable (-1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 3 j=riemannPairTable (-1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 4 j=riemannPairTable (-1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem jetPair_eq_table_negative_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    jetPair (-1:ℝ) M a r 5 j=riemannPairTable (-1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [jetPair,pairFirst,pairSecond,jetRiemann,christoffelFirst,firstJet,secondJet,radialFirst,radialSecond,transverseSecond,equatorInverse,riemannPairTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

theorem jetPair_eq_table (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    jetPair s M a r=riemannPairTable s M a r := by
  rcases sq_eq_one_iff.mp hs with h | h
  · subst s
    ext i j
    fin_cases i
    · exact jetPair_eq_table_positive_row0 M a r hr j
    · exact jetPair_eq_table_positive_row1 M a r hr j
    · exact jetPair_eq_table_positive_row2 M a r hr j
    · exact jetPair_eq_table_positive_row3 M a r hr j
    · exact jetPair_eq_table_positive_row4 M a r hr j
    · exact jetPair_eq_table_positive_row5 M a r hr j
  · subst s
    ext i j
    fin_cases i
    · exact jetPair_eq_table_negative_row0 M a r hr j
    · exact jetPair_eq_table_negative_row1 M a r hr j
    · exact jetPair_eq_table_negative_row2 M a r hr j
    · exact jetPair_eq_table_negative_row3 M a r hr j
    · exact jetPair_eq_table_negative_row4 M a r hr j
    · exact jetPair_eq_table_negative_row5 M a r hr j

theorem inverseWedge_eq_table (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    inverseWedge s M a r=inverseWedgeTable s M a r := by
  rcases sq_eq_one_iff.mp hs with h | h
  all_goals
    subst s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false})
        [inverseWedge,pairFirst,pairSecond,equatorInverse,inverseWedgeTable] <;>
      field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 0 j=inverseTimesRiemannTable (1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 1 j=inverseTimesRiemannTable (1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 2 j=inverseTimesRiemannTable (1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 3 j=inverseTimesRiemannTable (1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 4 j=inverseTimesRiemannTable (1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_positive_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (1:ℝ) M a r*riemannPairTable (1:ℝ) M a r) 5 j=inverseTimesRiemannTable (1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 0 j=inverseTimesRiemannTable (-1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 1 j=inverseTimesRiemannTable (-1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 2 j=inverseTimesRiemannTable (-1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 3 j=inverseTimesRiemannTable (-1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 4 j=inverseTimesRiemannTable (-1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem inverse_times_riemann_negative_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseWedgeTable (-1:ℝ) M a r*riemannPairTable (-1:ℝ) M a r) 5 j=inverseTimesRiemannTable (-1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseWedgeTable,riemannPairTable,inverseTimesRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

theorem inverse_times_riemann (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    inverseWedgeTable s M a r*riemannPairTable s M a r=
      inverseTimesRiemannTable s M a r := by
  rcases sq_eq_one_iff.mp hs with h | h
  · subst s
    ext i j
    fin_cases i
    · exact inverse_times_riemann_positive_row0 M a r hr j
    · exact inverse_times_riemann_positive_row1 M a r hr j
    · exact inverse_times_riemann_positive_row2 M a r hr j
    · exact inverse_times_riemann_positive_row3 M a r hr j
    · exact inverse_times_riemann_positive_row4 M a r hr j
    · exact inverse_times_riemann_positive_row5 M a r hr j
  · subst s
    ext i j
    fin_cases i
    · exact inverse_times_riemann_negative_row0 M a r hr j
    · exact inverse_times_riemann_negative_row1 M a r hr j
    · exact inverse_times_riemann_negative_row2 M a r hr j
    · exact inverse_times_riemann_negative_row3 M a r hr j
    · exact inverse_times_riemann_negative_row4 M a r hr j
    · exact inverse_times_riemann_negative_row5 M a r hr j

private theorem times_inverse_raised_positive_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 0 j=raisedRiemannTable (1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_positive_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 1 j=raisedRiemannTable (1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_positive_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 2 j=raisedRiemannTable (1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_positive_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 3 j=raisedRiemannTable (1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_positive_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 4 j=raisedRiemannTable (1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_positive_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (1:ℝ) M a r*inverseWedgeTable (1:ℝ) M a r) 5 j=raisedRiemannTable (1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row0 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 0 j=raisedRiemannTable (-1:ℝ) M a r 0 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row1 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 1 j=raisedRiemannTable (-1:ℝ) M a r 1 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row2 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 2 j=raisedRiemannTable (-1:ℝ) M a r 2 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row3 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 3 j=raisedRiemannTable (-1:ℝ) M a r 3 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row4 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 4 j=raisedRiemannTable (-1:ℝ) M a r 4 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

private theorem times_inverse_raised_negative_row5 (M a r : ℝ) (hr : r≠0) (j : Fin 6) :
    (inverseTimesRiemannTable (-1:ℝ) M a r*inverseWedgeTable (-1:ℝ) M a r) 5 j=raisedRiemannTable (-1:ℝ) M a r 5 j := by
  fin_cases j <;>
    simp (config := {congrConsts := false})
      [Matrix.mul_apply,inverseTimesRiemannTable,inverseWedgeTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
    field_simp [hr] <;> ring

theorem times_inverse_raised (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    inverseTimesRiemannTable s M a r*inverseWedgeTable s M a r=
      raisedRiemannTable s M a r := by
  rcases sq_eq_one_iff.mp hs with h | h
  · subst s
    ext i j
    fin_cases i
    · exact times_inverse_raised_positive_row0 M a r hr j
    · exact times_inverse_raised_positive_row1 M a r hr j
    · exact times_inverse_raised_positive_row2 M a r hr j
    · exact times_inverse_raised_positive_row3 M a r hr j
    · exact times_inverse_raised_positive_row4 M a r hr j
    · exact times_inverse_raised_positive_row5 M a r hr j
  · subst s
    ext i j
    fin_cases i
    · exact times_inverse_raised_negative_row0 M a r hr j
    · exact times_inverse_raised_negative_row1 M a r hr j
    · exact times_inverse_raised_negative_row2 M a r hr j
    · exact times_inverse_raised_negative_row3 M a r hr j
    · exact times_inverse_raised_negative_row4 M a r hr j
    · exact times_inverse_raised_negative_row5 M a r hr j

def raisedPair (s M a r : ℝ) : PairMat :=
  inverseWedge s M a r*jetPair s M a r*inverseWedge s M a r
theorem raisedPair_eq_table (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    raisedPair s M a r=raisedRiemannTable s M a r := by
  simp (config := {congrConsts := false}) only [raisedPair,jetPair_eq_table s M a r hs hr,
    inverseWedge_eq_table s M a r hs hr,inverse_times_riemann s M a r hs hr,
    times_inverse_raised s M a r hs hr]

/-- Full tensor contraction written on the six ordered independent index
pairs. The factor four accounts for both antisymmetric index pairs. The
general equivalence with the native 4-index contraction remains unpaid in
Lean; exact_curvature.py checks it directly for the actual calculated R. -/
def equatorialJetScalar (s M a r : ℝ) : ℝ :=
  4*∑ i,∑ j,jetPair s M a r i j*raisedPair s M a r i j

theorem equatorialJetScalar_eq (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    equatorialJetScalar s M a r=48*M^2/r^6 := by
  rw [equatorialJetScalar,jetPair_eq_table s M a r hs hr,
    raisedPair_eq_table s M a r hs hr]
  rcases sq_eq_one_iff.mp hs with h | h
  all_goals
    subst s
    simp (config := {congrConsts := false})
      [riemannPairTable,raisedRiemannTable,Fin.sum_univ_succ] <;>
      field_simp [hr] <;> ring

/-- Real two-sided/pathwise divergence, not merely a rational sequence.
The source can be ANY filter with radius tending to zero and eventually
nonzero radius. No angular or causal hypothesis is hidden in this lemma:
the input readout is explicitly the equatorial computed jet scalar. -/
theorem equatorialJetScalar_tendsto_atTop {α : Type*} (F : Filter α)
    (radius : α → ℝ) (s M a : ℝ) (hs : s^2=1) (hM : 0< M)
    (hr : Tendsto radius F (𝓝 0)) (hne : ∀ᶠ z in F,radius z≠0) :
    Tendsto (fun z => equatorialJetScalar s M a (radius z)) F atTop := by
  have hp : Tendsto (fun z => (radius z)^6) F (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa (config := {congrConsts := false}) using hr.pow 6,?_⟩
    filter_upwards [hne] with z hz
    exact (by norm_num : Even (6:ℕ)).pow_pos hz
  have hc : Tendsto (fun _ : α => (48:ℝ)*M^2) F (𝓝 (48*M^2)) :=
    tendsto_const_nhds
  have hpos : 0<(48:ℝ)*M^2 := by positivity
  have hdiv : Tendsto (fun z => 48*M^2/(radius z)^6) F atTop := by
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop hpos hc hp.inv_tendsto_nhdsGT_zero
  apply hdiv.congr'
  filter_upwards [hne] with z hz
  exact (equatorialJetScalar_eq s M a (radius z) hs hz).symm

theorem equatorialJetScalar_no_finite_limit {α : Type*} (F : Filter α) [NeBot F]
    (radius : α → ℝ) (s M a : ℝ) (hs : s^2=1) (hM : 0< M)
    (hr : Tendsto radius F (𝓝 0)) (hne : ∀ᶠ z in F,radius z≠0) (L : ℝ) :
    ¬Tendsto (fun z => equatorialJetScalar s M a (radius z)) F (𝓝 L) :=
  not_tendsto_nhds_of_tendsto_atTop
    (equatorialJetScalar_tendsto_atTop F radius s M a hs hM hr hne) L

end SixBirdsQGGR.Continuum.C2KerrRingCurvature
end
