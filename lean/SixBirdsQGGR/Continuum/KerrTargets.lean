import SixBirdsQGGR.Continuum.LorentzianTargets

/-!
Local construction for the stationary Kerr branch of
original V2.C2.FAMILY. This file proves no original C2 endpoint.

Primary formula: Finster--Kamran--Smoller--Yau, arXiv:0801.1423v4,
§2 (2.1)--(2.4), local PDF identified in PROVENANCE.md. Their convention is
(+---); `publishedBL` below is exactly that factored formula, whereas the
ingoing target uses (-+++). The exact bilinear Jacobian return includes this
minus sign. This is a regular ingoing coordinate domain, not a maximal Kerr
atlas or a theorem about global event/Cauchy horizons, vacuum curvature,
sampling, native networks, or convergence.

All coordinates and tangent vectors have carrier Fin 4 → ℝ. Coordinate order
is (v,r,theta,phi_ing), or (t,r,theta,phi_BL) for publishedBL. The common open
domain is r>0 and sin(theta)>0; a single physical angular strip 0<theta<pi
is included. No endpoint, signature, or convergence property is a record field.
-/

noncomputable section
open Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrTarget

abbrev Coord := Fin 4 → ℝ
abbrev regularSet : Set Coord := C2LorentzTargets.regularSet
abbrev basisVector := C2LorentzTargets.basisVector

def sigma (a : ℝ) (x : Coord) : ℝ := (x 1)^2 + a^2 * (Real.cos (x 2))^2
def delta (M a : ℝ) (x : Coord) : ℝ := (x 1)^2 - 2*M*x 1 + a^2
def radialSquare (a : ℝ) (x : Coord) : ℝ := (x 1)^2+a^2
def rootSigma (a : ℝ) (x : Coord) : ℝ := Real.sqrt (sigma a x)
def alpha (a : ℝ) (x u : Coord) : ℝ := u 0-a*(Real.sin (x 2))^2*u 3
def zeta (a : ℝ) (x u : Coord) : ℝ := radialSquare a x*u 3-a*u 0
def beta (M a : ℝ) (x u : Coord) : ℝ :=
  u 1-(delta M a x/sigma a x)/2*alpha a x u

/-- The independently specified ingoing Kerr metric; no Delta denominators. -/
def pairing (M a : ℝ) (x u w : Coord) : ℝ :=
  -(delta M a x/sigma a x)*alpha a x u*alpha a x w+
    alpha a x u*w 1+u 1*alpha a x w+
    sigma a x*u 2*w 2+
    (Real.sin (x 2))^2/sigma a x*zeta a x u*zeta a x w

theorem dimension_four : Module.finrank ℝ Coord=4 := by simp [Coord]
theorem regularSet_open : IsOpen regularSet := C2LorentzTargets.regularSet_open

theorem sigma_positive (a : ℝ) (x : Coord) (hx : x∈regularSet) : 0<sigma a x := by
  have hr := sq_pos_of_pos hx.1
  have hc := mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos (x 2)))
  dsimp [sigma]
  linarith

theorem radial_identity (a : ℝ) (x : Coord) :
    radialSquare a x=sigma a x+a^2*(Real.sin (x 2))^2 := by
  dsimp [radialSquare,sigma]
  linear_combination -(a^2) * (Real.sin_sq_add_cos_sq (x 2))

theorem rootSigma_positive (a : ℝ) (x : Coord) (hx : x∈regularSet) :
    0<rootSigma a x := Real.sqrt_pos.2 (sigma_positive a x hx)

theorem rootSigma_sq (a : ℝ) (x : Coord) (hx : x∈regularSet) :
    rootSigma a x^2=sigma a x := Real.sq_sqrt (sigma_positive a x hx).le

/-- Solves the alpha/zeta 2x2 block and the beta equation explicitly. -/
def fromNull (M a : ℝ) (x : Coord) (A B T Z : ℝ) : Coord :=
  let P := (a*A+Z)/sigma a x
  ![A+a*(Real.sin (x 2))^2*P,
    B+(delta M a x/sigma a x)/2*A,T,P]

theorem alpha_fromNull (M a : ℝ) (x : Coord) (A B T Z : ℝ) :
    alpha a x (fromNull M a x A B T Z)=A := by
  simp [alpha,fromNull]
  <;> ring

theorem beta_fromNull (M a : ℝ) (x : Coord) (A B T Z : ℝ) :
    beta M a x (fromNull M a x A B T Z)=B := by
  unfold beta
  rw [alpha_fromNull]
  simp [fromNull]

theorem theta_fromNull (M a : ℝ) (x : Coord) (A B T Z : ℝ) :
    (fromNull M a x A B T Z) 2=T := rfl

theorem zeta_fromNull (M a : ℝ) (x : Coord) (hx : x∈regularSet)
    (A B T Z : ℝ) : zeta a x (fromNull M a x A B T Z)=Z := by
  simp [zeta,fromNull]
  rw [radial_identity]
  field_simp [ne_of_gt (sigma_positive a x hx)]
  <;> ring

theorem fromNull_coordinates (M a : ℝ) (x u : Coord) (hx : x∈regularSet) :
    fromNull M a x (alpha a x u) (beta M a x u) (u 2) (zeta a x u)=u := by
  ext i
  fin_cases i <;> simp [fromNull,alpha,beta,zeta]
  all_goals rw [radial_identity]
  all_goals field_simp [ne_of_gt (sigma_positive a x hx)] <;> ring

/-- Explicit Minkowski coframe; y0=alpha/2-beta, y1=alpha/2+beta. -/
def unframe (M a : ℝ) (x u : Coord) : Coord :=
  ![alpha a x u/2-beta M a x u,
    alpha a x u/2+beta M a x u,
    rootSigma a x*u 2,
    Real.sin (x 2)/rootSigma a x*zeta a x u]

/-- Its inverse frame has only Sigma, sqrt(Sigma), and sin(theta) denominators. -/
def frame (M a : ℝ) (x y : Coord) : Coord :=
  fromNull M a x (y 0+y 1) ((y 1-y 0)/2)
    (y 2/rootSigma a x) (rootSigma a x/Real.sin (x 2)*y 3)

theorem frame_left_inverse (M a : ℝ) (x y : Coord) (hx : x∈regularSet) :
    unframe M a x (frame M a x y)=y := by
  ext i
  fin_cases i <;>
    simp [unframe,frame,alpha_fromNull,beta_fromNull,zeta_fromNull M a x hx,theta_fromNull]
  all_goals field_simp [ne_of_gt (rootSigma_positive a x hx),ne_of_gt hx.2] <;> ring

theorem frame_right_inverse (M a : ℝ) (x u : Coord) (hx : x∈regularSet) :
    frame M a x (unframe M a x u)=u := by
  have hA : (unframe M a x u) 0+(unframe M a x u) 1=alpha a x u := by
    simp [unframe] <;> ring
  have hB : ((unframe M a x u) 1-(unframe M a x u) 0)/2=beta M a x u := by
    simp [unframe] <;> ring
  have hT : (unframe M a x u) 2/rootSigma a x=u 2 := by
    simp [unframe,ne_of_gt (rootSigma_positive a x hx)]
  have hZ : rootSigma a x/Real.sin (x 2)*(unframe M a x u) 3=zeta a x u := by
    simp [unframe] <;>
      field_simp [ne_of_gt (rootSigma_positive a x hx),ne_of_gt hx.2]
  unfold frame
  rw [hA,hB,hT,hZ]
  exact fromNull_coordinates M a x u hx

def frameEquiv (M a : ℝ) (x : Coord) (hx : x∈regularSet) : Coord ≃ₗ[ℝ] Coord where
  toFun := frame M a x
  invFun := unframe M a x
  left_inv := fun y => frame_left_inverse M a x y hx
  right_inv := fun u => frame_right_inverse M a x u hx
  map_add' := by
    intro y z
    ext i
    fin_cases i <;> simp [frame,fromNull] <;> ring
  map_smul' := by
    intro c y
    ext i
    fin_cases i <;> simp [frame,fromNull,smul_eq_mul] <;> ring

theorem pairing_null (M a : ℝ) (x u w : Coord) :
    pairing M a x u w=alpha a x u*beta M a x w+beta M a x u*alpha a x w+
      sigma a x*u 2*w 2+
      (Real.sin (x 2))^2/sigma a x*zeta a x u*zeta a x w := by
  unfold pairing beta
  ring

/-- Full bilinear return, with independent tangent arguments. -/
theorem frame_pairing (M a : ℝ) (x y z : Coord) (hx : x∈regularSet) :
    pairing M a x (frame M a x y) (frame M a x z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [pairing_null]
  simp only [frame,alpha_fromNull,beta_fromNull,zeta_fromNull M a x hx,
    theta_fromNull,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three]
  rw [←rootSigma_sq a x hx]
  field_simp [ne_of_gt (rootSigma_positive a x hx),ne_of_gt hx.2]
  <;> ring

def frameGram (M a : ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pairing M a x (frame M a x (basisVector i)) (frame M a x (basisVector j))

theorem actual_frame_Gram (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    frameGram M a x=Matrix.diagonal (fun i : Fin 4 => if i=0 then -1 else 1) := by
  ext i j
  rw [frameGram,frame_pairing M a x _ _ hx]
  have h := congrFun (congrFun
    (C2LorentzTargets.actual_frame_Gram (fun _ => M) x hx) i) j
  simpa only [C2LorentzTargets.frameGram,
    C2LorentzTargets.frame_pairing (fun _ => M) x _ _ hx] using h

theorem pairing_symmetric (M a : ℝ) (x u w : Coord) :
    pairing M a x u w=pairing M a x w u := by unfold pairing; ring

theorem pairing_vphi_basepoint_invariant (M a : ℝ) (x u w : Coord) (v phi : ℝ) :
    pairing M a ![v,x 1,x 2,phi] u w=pairing M a x u w := rfl

theorem pairing_nondegenerate (M a : ℝ) (x : Coord) (hx : x∈regularSet)
    (u : Coord) (hu : ∀ w,pairing M a x u w=0) : u=0 := by
  have hy : unframe M a x u=0 := by
    ext i
    have h := hu (frame M a x (basisVector i))
    rw [←frame_right_inverse M a x u hx,frame_pairing M a x _ _ hx] at h
    fin_cases i <;> simpa [basisVector,C2LorentzTargets.basisVector] using h
  rw [←frame_right_inverse M a x u hx,hy]
  ext i
  fin_cases i <;> simp [frame,fromNull]

def orientation (M a : ℝ) (x : Coord) : Coord := frame M a x (basisVector 0)

theorem orientation_unit_timelike (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    pairing M a x (orientation M a x) (orientation M a x)= -1 := by
  simpa [orientation,basisVector,C2LorentzTargets.basisVector] using
    frame_pairing M a x (basisVector 0) (basisVector 0) hx

theorem orientation_nonzero (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    orientation M a x≠0 := by
  intro h
  have ht := orientation_unit_timelike M a x hx
  rw [h] at ht
  norm_num [pairing,alpha,zeta] at ht

def MetricFuture (M a : ℝ) (x u : Coord) : Prop :=
  pairing M a x u u≤0 ∧ pairing M a x u (orientation M a x)≤0

theorem orientation_pairing (M a : ℝ) (x u : Coord) (hx : x∈regularSet) :
    pairing M a x u (orientation M a x)= -unframe M a x u 0 := by
  have h := frame_pairing M a x (unframe M a x u) (basisVector 0) hx
  rw [frame_right_inverse M a x u hx] at h
  simpa [orientation,basisVector,C2LorentzTargets.basisVector] using h

theorem metricFuture_frame_iff (M a : ℝ) (x u : Coord) (hx : x∈regularSet) :
    MetricFuture M a x u ↔ 0≤unframe M a x u 0 ∧ pairing M a x u u≤0 := by
  rw [MetricFuture,orientation_pairing M a x u hx]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

def metricCoefficients (M a : ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pairing M a x (basisVector i) (basisVector j)

/-- Expanded ingoing coefficient matrix, independent of v and phi. -/
def coefficientArray (M a : ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  let S := sigma a x
  let D := delta M a x
  let R := radialSquare a x
  let s := Real.sin (x 2)
  ![![(a^2*s^2-D)/S,1,0,a*s^2*(D-R)/S],
    ![1,0,0,-a*s^2],
    ![0,0,S,0],
    ![a*s^2*(D-R)/S,-a*s^2,0,s^2*(R^2-a^2*D*s^2)/S]]

theorem coefficient_return (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    metricCoefficients M a x=coefficientArray M a x := by
  let S := sigma a x
  let D := delta M a x
  let R := radialSquare a x
  let t := Real.sin (x 2)
  have hS : S≠0 := ne_of_gt (sigma_positive a x hx)
  ext i j
  fin_cases i <;> fin_cases j
  · change -(D/S)*(1-a*t^2*0)*(1-a*t^2*0)+(1-a*t^2*0)*0+0*(1-a*t^2*0)+S*0*0+(t^2/S)*(R*0-a*1)*(R*0-a*1)=(a^2*t^2-D)/S
    field_simp [hS] <;> ring
  · change -(D/S)*(1-a*t^2*0)*(0-a*t^2*0)+(1-a*t^2*0)*1+0*(0-a*t^2*0)+S*0*0+(t^2/S)*(R*0-a*1)*(R*0-a*0)=1
    field_simp [hS] <;> ring
  · change -(D/S)*(1-a*t^2*0)*(0-a*t^2*0)+(1-a*t^2*0)*0+0*(0-a*t^2*0)+S*0*1+(t^2/S)*(R*0-a*1)*(R*0-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(1-a*t^2*0)*(0-a*t^2*1)+(1-a*t^2*0)*0+0*(0-a*t^2*1)+S*0*0+(t^2/S)*(R*0-a*1)*(R*1-a*0)=a*t^2*(D-R)/S
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(1-a*t^2*0)+(0-a*t^2*0)*0+1*(1-a*t^2*0)+S*0*0+(t^2/S)*(R*0-a*0)*(R*0-a*1)=1
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*0)+(0-a*t^2*0)*1+1*(0-a*t^2*0)+S*0*0+(t^2/S)*(R*0-a*0)*(R*0-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*0)+(0-a*t^2*0)*0+1*(0-a*t^2*0)+S*0*1+(t^2/S)*(R*0-a*0)*(R*0-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*1)+(0-a*t^2*0)*0+1*(0-a*t^2*1)+S*0*0+(t^2/S)*(R*0-a*0)*(R*1-a*0)=-a*t^2
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(1-a*t^2*0)+(0-a*t^2*0)*0+0*(1-a*t^2*0)+S*1*0+(t^2/S)*(R*0-a*0)*(R*0-a*1)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*0)+(0-a*t^2*0)*1+0*(0-a*t^2*0)+S*1*0+(t^2/S)*(R*0-a*0)*(R*0-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*0)+(0-a*t^2*0)*0+0*(0-a*t^2*0)+S*1*1+(t^2/S)*(R*0-a*0)*(R*0-a*0)=S
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*0)*(0-a*t^2*1)+(0-a*t^2*0)*0+0*(0-a*t^2*1)+S*1*0+(t^2/S)*(R*0-a*0)*(R*1-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*1)*(1-a*t^2*0)+(0-a*t^2*1)*0+0*(1-a*t^2*0)+S*0*0+(t^2/S)*(R*1-a*0)*(R*0-a*1)=a*t^2*(D-R)/S
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*1)*(0-a*t^2*0)+(0-a*t^2*1)*1+0*(0-a*t^2*0)+S*0*0+(t^2/S)*(R*1-a*0)*(R*0-a*0)=-a*t^2
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*1)*(0-a*t^2*0)+(0-a*t^2*1)*0+0*(0-a*t^2*0)+S*0*1+(t^2/S)*(R*1-a*0)*(R*0-a*0)=0
    field_simp [hS] <;> ring
  · change -(D/S)*(0-a*t^2*1)*(0-a*t^2*1)+(0-a*t^2*1)*0+0*(0-a*t^2*1)+S*0*0+(t^2/S)*(R*1-a*0)*(R*1-a*0)=t^2*(R^2-a^2*D*t^2)/S
    field_simp [hS] <;> ring

theorem determinant_return (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    (metricCoefficients M a x).det= -(sigma a x)^2*(Real.sin (x 2))^2 := by
  let A := (a^2*(Real.sin (x 2))^2-delta M a x)/sigma a x
  let B := a*(Real.sin (x 2))^2*(delta M a x-radialSquare a x)/sigma a x
  let C := -a*(Real.sin (x 2))^2
  let F := (Real.sin (x 2))^2*((radialSquare a x)^2-
    a^2*delta M a x*(Real.sin (x 2))^2)/sigma a x
  have hrow (j : Fin 4) : coefficientArray M a x 2 j=
      if j=2 then sigma a x else 0 := by
    fin_cases j <;> rfl
  have hsign : (-1:ℝ)^((2:Fin 4).val+(2:Fin 4).val)=1 := by norm_num
  rw [coefficient_return M a x hx,Matrix.det_succ_row _ (2:Fin 4)]
  simp_rw [hrow]
  rw [Finset.sum_eq_single (2:Fin 4)]
  · rw [if_pos rfl,hsign,one_mul,Matrix.det_fin_three]
    change sigma a x*(A*0*F-A*C*C-1*1*F+1*C*B+B*1*C-B*0*B)=_
    dsimp [A,B,C,F]
    rw [radial_identity]
    field_simp [ne_of_gt (sigma_positive a x hx)]
    <;> ring
  · intro j _ hne
    rw [if_neg hne,mul_zero,zero_mul]
  · simp

theorem determinant_negative (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    (metricCoefficients M a x).det<0 := by
  rw [determinant_return M a x hx]
  have hS := sq_pos_of_pos (sigma_positive a x hx)
  have hs := sq_pos_of_pos hx.2
  nlinarith

/-- A direct rotating coefficient, rather than renaming an EF lapse. -/
theorem rotation_coefficient (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    metricCoefficients M a x 0 3= -2*M*a*x 1*(Real.sin (x 2))^2/sigma a x := by
  rw [coefficient_return M a x hx]
  change a*(Real.sin (x 2))^2*(delta M a x-radialSquare a x)/sigma a x=_
  unfold delta radialSquare
  field_simp [ne_of_gt (sigma_positive a x hx)]
  <;> ring

theorem rotation_coefficient_nonzero (M a : ℝ) (hM : M≠0) (ha : a≠0)
    (x : Coord) (hx : x∈regularSet) : metricCoefficients M a x 0 3≠0 := by
  rw [rotation_coefficient M a x hx]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hM) ha)
      (ne_of_gt hx.1)) (pow_ne_zero 2 (ne_of_gt hx.2)))
    (ne_of_gt (sigma_positive a x hx))

theorem sigma_smooth (a : ℝ) : ContDiff ℝ ∞ (sigma a) := by unfold sigma; fun_prop
theorem delta_smooth (M a : ℝ) : ContDiff ℝ ∞ (delta M a) := by unfold delta; fun_prop
theorem radialSquare_smooth (a : ℝ) : ContDiff ℝ ∞ (radialSquare a) := by
  unfold radialSquare; fun_prop

theorem rootSigma_smooth (a : ℝ) : ContDiffOn ℝ ∞ (rootSigma a) regularSet :=
  (sigma_smooth a).contDiffOn.sqrt (fun x hx => ne_of_gt (sigma_positive a x hx))

theorem deltaOverSigma_smooth (M a : ℝ) :
    ContDiffOn ℝ ∞ (fun x => delta M a x/sigma a x) regularSet :=
  (delta_smooth M a).contDiffOn.div (sigma_smooth a).contDiffOn
    (fun x hx => ne_of_gt (sigma_positive a x hx))

theorem pairing_smooth (M a : ℝ) (u w : Coord) :
    ContDiffOn ℝ ∞ (fun x => pairing M a x u w) regularSet := by
  have hS : ContDiffOn ℝ ∞ (sigma a) regularSet := (sigma_smooth a).contDiffOn
  have hD := deltaOverSigma_smooth M a
  have hRatio : ContDiffOn ℝ ∞
      (fun x : Coord => (Real.sin (x 2))^2/sigma a x) regularSet :=
    (show ContDiffOn ℝ ∞ (fun x : Coord => (Real.sin (x 2))^2) regularSet from
      (by fun_prop : ContDiff ℝ ∞ (fun x : Coord => (Real.sin (x 2))^2)).contDiffOn).div
        hS (fun x hx => ne_of_gt (sigma_positive a x hx))
  unfold pairing alpha zeta radialSquare
  fun_prop

theorem metricCoefficients_smooth (M a : ℝ) :
    ContDiffOn ℝ ∞ (metricCoefficients M a) regularSet := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact pairing_smooth M a (basisVector i) (basisVector j)

theorem orientation_smooth (M a : ℝ) :
    ContDiffOn ℝ ∞ (orientation M a) regularSet := by
  have hS : ContDiffOn ℝ ∞ (sigma a) regularSet := (sigma_smooth a).contDiffOn
  have hD := deltaOverSigma_smooth M a
  have hI : ContDiffOn ℝ ∞ (fun x : Coord => 1/sigma a x) regularSet :=
    contDiffOn_const.div hS (fun x hx => ne_of_gt (sigma_positive a x hx))
  have hA : ContDiffOn ℝ ∞ (fun x : Coord => a/sigma a x) regularSet :=
    contDiffOn_const.div hS (fun x hx => ne_of_gt (sigma_positive a x hx))
  have hSin : ContDiff ℝ ∞ (fun x : Coord => Real.sin (x 2)) := by fun_prop
  apply contDiffOn_pi.mpr
  intro i
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  fin_cases i <;>
    simp [orientation,frame,fromNull,basisVector,C2LorentzTargets.basisVector,h10,h20,h30]
  all_goals fun_prop

theorem metricCoefficients_smoothAt (M a : ℝ) (x : Coord) (hx : x∈regularSet) :
    ContDiffAt ℝ ∞ (metricCoefficients M a) x :=
  (metricCoefficients_smooth M a).contDiffAt (regularSet_open.mem_nhds hx)

/-- Exact (+---) formula (2.1) from the source, with U renamed Sigma. -/
def publishedBL (M a : ℝ) (x u w : Coord) : ℝ :=
  delta M a x/sigma a x*alpha a x u*alpha a x w-
    sigma a x/delta M a x*u 1*w 1-
    sigma a x*u 2*w 2-
    (Real.sin (x 2))^2/sigma a x*zeta a x u*zeta a x w

/-- Jacobian specified by dv=dt+R/Delta dr, dphi_ing=dphi_BL+a/Delta dr.
This is a tangent-coordinate map; existence of integrated atlas transitions is
not asserted by this definition or by the pullback theorem. -/
def blToIngoing (M a : ℝ) (x u : Coord) : Coord :=
  ![u 0+radialSquare a x/delta M a x*u 1,u 1,u 2,u 3+a/delta M a x*u 1]

def ingoingToBL (M a : ℝ) (x u : Coord) : Coord :=
  ![u 0-radialSquare a x/delta M a x*u 1,u 1,u 2,u 3-a/delta M a x*u 1]

theorem bl_tangent_left_inverse (M a : ℝ) (x u : Coord) :
    ingoingToBL M a x (blToIngoing M a x u)=u := by
  ext i
  fin_cases i <;> simp [ingoingToBL,blToIngoing]

theorem bl_tangent_right_inverse (M a : ℝ) (x u : Coord) :
    blToIngoing M a x (ingoingToBL M a x u)=u := by
  ext i
  fin_cases i <;> simp [ingoingToBL,blToIngoing]

theorem alpha_blToIngoing (M a : ℝ) (x u : Coord) :
    alpha a x (blToIngoing M a x u)=alpha a x u+sigma a x/delta M a x*u 1 := by
  simp [alpha,blToIngoing]
  rw [radial_identity]
  ring

theorem zeta_blToIngoing (M a : ℝ) (x u : Coord) :
    zeta a x (blToIngoing M a x u)=zeta a x u := by
  simp [zeta,blToIngoing]
  ring

/-- Exact source return on every overlap point and every pair of tangents.
Delta nonzero is precisely the extra BL-chart denominator condition. -/
theorem published_BL_pullback (M a : ℝ) (x u w : Coord) (hx : x∈regularSet)
    (hD : delta M a x≠0) :
    pairing M a x (blToIngoing M a x u) (blToIngoing M a x w)=
      -publishedBL M a x u w := by
  simp only [pairing,alpha_blToIngoing,zeta_blToIngoing,publishedBL]
  simp [blToIngoing]
  field_simp [ne_of_gt (sigma_positive a x hx),hD]
  <;> ring

/-- Exact return to the checked static EF metric when a=0. -/
theorem static_EF_return (M : ℝ) (x u w : Coord) (hx : x∈regularSet) :
    pairing M 0 x u w=C2LorentzTargets.pairing (fun _ => M) x u w := by
  simp [pairing,alpha,zeta,sigma,delta,radialSquare,C2LorentzTargets.pairing,
    C2LorentzTargets.lapse]
  field_simp [ne_of_gt hx.1]
  <;> ring

def outerRadius (M a : ℝ) : ℝ := M+Real.sqrt (M^2-a^2)
def innerRadius (M a : ℝ) : ℝ := M-Real.sqrt (M^2-a^2)

/-- The source's exact coordinate ranges (2.3), with no restriction on t. -/
def publishedExterior (M a : ℝ) : Set Coord :=
  {x | outerRadius M a<x 1 ∧ x 2∈Ioo (0:ℝ) Real.pi ∧
    x 3∈Ioo (0:ℝ) (2*Real.pi)}

theorem delta_positive_exterior (M a : ℝ) (hsub : a^2<M^2)
    (x : Coord) (hr : outerRadius M a<x 1) : 0<delta M a x := by
  have hs := Real.sq_sqrt (show 0≤M^2-a^2 by linarith)
  have hn := Real.sqrt_nonneg (M^2-a^2)
  have hdiff : 0<x 1-M-Real.sqrt (M^2-a^2) := by
    dsimp [outerRadius] at hr
    linarith
  have hsum : 0<x 1-M+Real.sqrt (M^2-a^2) := by linarith
  have hp := mul_pos hdiff hsum
  dsimp [delta]
  nlinarith

theorem published_exterior_regular (M a : ℝ) (hM : 0<M)
    (x : Coord) (hx : x∈publishedExterior M a) : x∈regularSet := by
  constructor
  · have hn := Real.sqrt_nonneg (M^2-a^2)
    have hr := hx.1
    dsimp [outerRadius] at hr
    linarith
  · exact Real.sin_pos_of_pos_of_lt_pi hx.2.1.1 hx.2.1.2

/-- The primary source's exterior domain automatically pays every denominator
hypothesis needed by the exact bilinear pullback. M>0 is made explicit. -/
theorem published_exterior_pullback (M a : ℝ) (hM : 0<M) (hsub : a^2<M^2)
    (x u w : Coord) (hx : x∈publishedExterior M a) :
    pairing M a x (blToIngoing M a x u) (blToIngoing M a x w)=
      -publishedBL M a x u w :=
  published_BL_pullback M a x u w (published_exterior_regular M a hM x hx)
    (ne_of_gt (delta_positive_exterior M a hsub x hx.1))

theorem horizon_radius_positive (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) : 0 < innerRadius M a ∧ 0<outerRadius M a := by
  have hlt : Real.sqrt (M^2-a^2)<M :=
    (Real.sqrt_lt' hM).2 (by nlinarith [sq_pos_of_ne_zero ha])
  have hnonneg := Real.sqrt_nonneg (M^2-a^2)
  dsimp [innerRadius,outerRadius]
  constructor <;> linarith

theorem horizon_radii_distinct (M a : ℝ) (hsub : a^2<M^2) :
    innerRadius M a<outerRadius M a := by
  have hs : 0<Real.sqrt (M^2-a^2) := Real.sqrt_pos.2 (sub_pos.2 hsub)
  dsimp [innerRadius,outerRadius]
  linarith

theorem delta_at_horizon_radii (M a : ℝ) (hsub : a^2<M^2)
    (v theta phi : ℝ) :
    delta M a ![v,innerRadius M a,theta,phi]=0 ∧
    delta M a ![v,outerRadius M a,theta,phi]=0 := by
  have hs := Real.sq_sqrt (show 0≤M^2-a^2 by linarith)
  simp [delta,innerRadius,outerRadius]
  constructor <;> nlinarith

/-- Both actual subextreme rotating radii belong to the smooth regular domain.
This is local horizon-coordinate regularity, without global horizon recognition. -/
theorem horizon_points_regular (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (v theta phi : ℝ) (htheta : 0<Real.sin theta) :
    (![v,innerRadius M a,theta,phi]:Coord)∈regularSet ∧
    (![v,outerRadius M a,theta,phi]:Coord)∈regularSet := by
  rcases horizon_radius_positive M a hM ha hsub with ⟨hi,ho⟩
  exact ⟨⟨hi,htheta⟩,⟨ho,htheta⟩⟩

theorem smoothAt_both_horizon_radii (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (v theta phi : ℝ) (htheta : 0<Real.sin theta) :
    ContDiffAt ℝ ∞ (metricCoefficients M a) ![v,innerRadius M a,theta,phi] ∧
    ContDiffAt ℝ ∞ (metricCoefficients M a) ![v,outerRadius M a,theta,phi] := by
  rcases horizon_points_regular M a hM ha hsub v theta phi htheta with ⟨hi,ho⟩
  exact ⟨metricCoefficients_smoothAt M a _ hi,metricCoefficients_smoothAt M a _ ho⟩

theorem determinant_negative_at_both_horizon_radii (M a : ℝ) (hM : 0<M) (ha : a≠0)
    (hsub : a^2<M^2) (v theta phi : ℝ) (htheta : 0<Real.sin theta) :
    (metricCoefficients M a ![v,innerRadius M a,theta,phi]).det<0 ∧
    (metricCoefficients M a ![v,outerRadius M a,theta,phi]).det<0 := by
  rcases horizon_points_regular M a hM ha hsub v theta phi htheta with ⟨hi,ho⟩
  exact ⟨determinant_negative M a _ hi,determinant_negative M a _ ho⟩

def horizonGenerator (a : ℝ) (x : Coord) : Coord := ![radialSquare a x,0,0,a]

theorem horizonGenerator_norm (M a : ℝ) (x : Coord) :
    pairing M a x (horizonGenerator a x) (horizonGenerator a x)=
      -delta M a x*sigma a x := by
  have hA : alpha a x (horizonGenerator a x)=sigma a x := by
    simp [alpha,horizonGenerator,radial_identity] <;> ring
  have hZ : zeta a x (horizonGenerator a x)=0 := by
    simp [zeta,horizonGenerator] <;> ring
  rw [pairing,hA,hZ]
  simp [horizonGenerator]
  by_cases hS : sigma a x=0
  · simp [hS]
  · field_simp [hS] <;> ring <;> simp

theorem horizonGenerator_nonzero (a : ℝ) (x : Coord) (hx : x∈regularSet) :
    horizonGenerator a x≠0 := by
  have hR : 0<radialSquare a x := by
    dsimp [radialSquare]
    nlinarith [sq_pos_of_pos hx.1,sq_nonneg a]
  intro h
  have he := congrFun h 0
  simp [horizonGenerator] at he
  linarith

/-- At Delta=0 this nonzero radial-tangent vector is null and metric-normal
to all radial-tangent vectors, giving a local characteristic hypersurface. -/
theorem horizonGenerator_normal (M a : ℝ) (x u : Coord) (hD : delta M a x=0) :
    pairing M a x (horizonGenerator a x) u=sigma a x*u 1 := by
  have hA : alpha a x (horizonGenerator a x)=sigma a x := by
    simp [alpha,horizonGenerator,radial_identity] <;> ring
  have hZ : zeta a x (horizonGenerator a x)=0 := by
    simp [zeta,horizonGenerator] <;> ring
  rw [pairing,hA,hZ,hD]
  simp [horizonGenerator]

end SixBirdsQGGR.Continuum.C2KerrTarget
