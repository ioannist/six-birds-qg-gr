import Mathlib
import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.AnalyticBorelVolume


/-! P3980 construction SOURCE ONLY. Explicit 4D EF frame and smooth timelike
orientation; no Lorentzian signature or desired return is a supplied field. -/
noncomputable section
open Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Continuum.C2LorentzTargets

abbrev Coord := Fin 4 → ℝ
def regularSet : Set Coord := {x | 0<x 1 ∧ 0<Real.sin (x 2)}
def lapse (m : ℝ → ℝ) (x : Coord) : ℝ := 1-2*m (x 0)/x 1
def pairing (m : ℝ → ℝ) (x u w : Coord) : ℝ :=
  -lapse m x*u 0*w 0+u 0*w 1+u 1*w 0+
    (x 1)^2*u 2*w 2+(x 1)^2*(Real.sin (x 2))^2*u 3*w 3

def frame (m : ℝ → ℝ) (x y : Coord) : Coord :=
  ![y 0+y 1,(lapse m x-1)/2*y 0+(lapse m x+1)/2*y 1,
    y 2/x 1,y 3/(x 1*Real.sin (x 2))]
def unframe (m : ℝ → ℝ) (x u : Coord) : Coord :=
  ![(lapse m x+1)/2*u 0-u 1,u 1-(lapse m x-1)/2*u 0,
    x 1*u 2,x 1*Real.sin (x 2)*u 3]
def basisVector (a : Fin 4) : Coord := fun b => if b=a then 1 else 0

theorem dimension_four : Module.finrank ℝ Coord=4 := by simp [Coord]
theorem regularSet_open : IsOpen regularSet := by
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 2)))

theorem frame_left_inverse (m : ℝ → ℝ) (x y : Coord) (hx : x∈regularSet) :
    unframe m x (frame m x y)=y := by
  ext a
  fin_cases a <;> simp [frame,unframe] <;>
    field_simp [ne_of_gt hx.1,ne_of_gt hx.2] <;> ring
theorem frame_right_inverse (m : ℝ → ℝ) (x u : Coord) (hx : x∈regularSet) :
    frame m x (unframe m x u)=u := by
  ext a
  fin_cases a <;> simp [frame,unframe] <;>
    field_simp [ne_of_gt hx.1,ne_of_gt hx.2] <;> ring

/-- An actual linear equivalence with both explicit inverse equations. -/
def frameEquiv (m : ℝ → ℝ) (x : Coord) (hx : x∈regularSet) : Coord ≃ₗ[ℝ] Coord where
  toFun := frame m x
  invFun := unframe m x
  left_inv := fun y => frame_left_inverse m x y hx
  right_inv := fun u => frame_right_inverse m x u hx
  map_add' := by
    intro y z
    ext a
    fin_cases a <;> simp [frame] <;> ring
  map_smul' := by
    intro c y
    ext a
    fin_cases a <;> simp [frame,smul_eq_mul] <;> ring

/-- Full bilinear pullback to Minkowski form, including mixed arguments. -/
theorem frame_pairing (m : ℝ → ℝ) (x y z : Coord) (hx : x∈regularSet) :
    pairing m x (frame m x y) (frame m x z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  simp [pairing,frame]
  field_simp [ne_of_gt hx.1,ne_of_gt hx.2]
  <;> ring

def frameGram (m : ℝ → ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => pairing m x (frame m x (basisVector a)) (frame m x (basisVector b))

/-- Earned Lorentzian signature (-,+,+,+), not a signature field. -/
theorem actual_frame_Gram (m : ℝ → ℝ) (x : Coord) (hx : x∈regularSet) :
    frameGram m x=Matrix.diagonal (fun a : Fin 4 => if a=0 then -1 else 1) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  ext a b
  rw [frameGram,frame_pairing m x _ _ hx]
  fin_cases a <;> fin_cases b <;>
    simp [basisVector,Matrix.diagonal_apply,h01,h02,h03,h12,h13,h23,
      Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]

theorem pairing_symmetric (m : ℝ → ℝ) (x u w : Coord) :
    pairing m x u w=pairing m x w u := by unfold pairing; ring

/-- Nondegeneracy is derived from the actual frame, rather than supplied as
a caller premise along with an otherwise arbitrary coefficient array. -/
theorem pairing_nondegenerate (m : ℝ → ℝ) (x : Coord) (hx : x∈regularSet)
    (u : Coord) (hu : ∀ w,pairing m x u w=0) : u=0 := by
  have hy : unframe m x u=0 := by
    ext a
    have h := hu (frame m x (basisVector a))
    rw [←frame_right_inverse m x u hx,frame_pairing m x _ _ hx] at h
    fin_cases a <;> simpa [basisVector] using h
  rw [←frame_right_inverse m x u hx,hy]
  ext a
  fin_cases a <;> simp [frame]

/-- The actual unit timelike vector field choosing time orientation. -/
def orientation (m : ℝ → ℝ) (x : Coord) : Coord := ![1,(lapse m x-1)/2,0,0]
theorem orientation_is_frame_column (m : ℝ → ℝ) (x : Coord) :
    orientation m x=frame m x (basisVector 0) := by
  ext a
  fin_cases a <;> simp [orientation,frame,basisVector]

theorem orientation_unit_timelike (m : ℝ → ℝ) (x : Coord) :
    pairing m x (orientation m x) (orientation m x)= -1 := by
  simp [pairing,orientation]
  ring

theorem orientation_nonzero (m : ℝ → ℝ) (x : Coord) : orientation m x≠0 := by
  intro h
  have he := congrFun h 0
  norm_num [orientation] at he

theorem orientation_pairing (m : ℝ → ℝ) (x u : Coord) :
    pairing m x u (orientation m x)= -unframe m x u 0 := by
  simp [pairing,orientation,unframe]
  ring

theorem lapse_smooth (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m) :
    ContDiffOn ℝ ∞ (lapse m) regularSet := by
  have hv : ContDiffOn ℝ ∞ (fun x : Coord => m (x 0)) regularSet :=
    (hm.comp (contDiff_apply ℝ ℝ (0:Fin 4))).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun x : Coord => x 1) regularSet :=
    (contDiff_apply ℝ ℝ (1:Fin 4)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun _ : Coord => (2:ℝ)) regularSet := contDiffOn_const
  have hd := (h2.mul hv).div hr (fun x hx => ne_of_gt hx.1)
  simpa only [lapse] using (contDiffOn_const.sub hd :
    ContDiffOn ℝ ∞ (fun x : Coord => 1-2*m (x 0)/x 1) regularSet)

def metricCoefficients (m : ℝ → ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => pairing m x (basisVector a) (basisVector b)

theorem pairing_smooth (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m) (u w : Coord) :
    ContDiffOn ℝ ∞ (fun x => pairing m x u w) regularSet := by
  have hL := lapse_smooth m hm
  unfold pairing
  fun_prop

/-- Actual smooth metric coefficients on the open four-dimensional domain. -/
theorem metricCoefficients_smooth (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m) :
    ContDiffOn ℝ ∞ (metricCoefficients m) regularSet := by
  apply contDiffOn_pi.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro b
  exact pairing_smooth m hm (basisVector a) (basisVector b)

/-- A smooth, everywhere nonzero, actual unit timelike field. This is time
orientability on the coordinate domain, not a spacetime global time function. -/
theorem orientation_smooth (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m) :
    ContDiffOn ℝ ∞ (orientation m) regularSet := by
  apply contDiffOn_pi.mpr
  intro a
  fin_cases a
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (1:ℝ)) regularSet)
  · simpa [orientation] using ((lapse_smooth m hm).sub contDiffOn_const).div_const 2
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (0:ℝ)) regularSet)
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (0:ℝ)) regularSet)

def MetricFuture (m : ℝ → ℝ) (x u : Coord) : Prop :=
  pairing m x u u≤0 ∧ pairing m x u (orientation m x)≤0

theorem orientation_is_future (m : ℝ → ℝ) (x : Coord) : MetricFuture m x (orientation m x) := by
  constructor <;> rw [orientation_unit_timelike] <;> norm_num

theorem metricFuture_frame_iff (m : ℝ → ℝ) (x u : Coord) :
    MetricFuture m x u ↔ 0≤unframe m x u 0 ∧ pairing m x u u≤0 := by
  rw [MetricFuture,orientation_pairing]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem metricFuture_boundary_is_zero (m : ℝ → ℝ) (x u : Coord) (hx : x∈regularSet)
    (hu : MetricFuture m x u) (hT : pairing m x u (orientation m x)=0) : u=0 := by
  have h0 : unframe m x u 0=0 := by rw [orientation_pairing] at hT; linarith
  have hq := hu.1
  rw [←frame_right_inverse m x u hx,frame_pairing m x _ _ hx] at hq
  have hy : unframe m x u=0 := by
    ext a
    change unframe m x u a = 0
    fin_cases a
    · exact h0
    · change unframe m x u 1 = 0
      nlinarith [sq_nonneg (unframe m x u 2),sq_nonneg (unframe m x u 3)]
    · change unframe m x u 2 = 0
      nlinarith [sq_nonneg (unframe m x u 1),sq_nonneg (unframe m x u 3)]
    · change unframe m x u 3 = 0
      nlinarith [sq_nonneg (unframe m x u 1),sq_nonneg (unframe m x u 2)]
  rw [←frame_right_inverse m x u hx,hy]
  ext a
  fin_cases a <;> simp [frame]

theorem nonzero_future_strict_orientation (m : ℝ → ℝ) (x u : Coord) (hx : x∈regularSet)
    (hu : MetricFuture m x u) (hne : u≠0) : pairing m x u (orientation m x)<0 := by
  rcases lt_or_eq_of_le hu.2 with hlt | he
  · exact hlt
  · exact False.elim (hne (metricFuture_boundary_is_zero m x u hx hu he))

end SixBirdsQGGR.Continuum.C2LorentzTargets


/-! P3980 SOURCE ONLY. Two actual local Lorentzian coefficient targets. The
moving mass is target data, not a proved Hawking/Einstein evaporation model. -/
noncomputable section
open Set
open scoped Topology ContDiff
namespace SixBirdsQGGR.Continuum.C2LorentzTargets

def openBox : Set Coord := {x | x 0∈Ioo (0:ℝ) 1 ∧ x 1∈Ioo (1:ℝ) 2 ∧
  x 2∈Ioo (Real.pi/3) (2*Real.pi/3) ∧ x 3∈Ioo (-2:ℝ) 2}

theorem openBox_open : IsOpen openBox := by
  exact ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).inter
      ((isOpen_Ioo.preimage (continuous_apply 2)).inter
        (isOpen_Ioo.preimage (continuous_apply 3)))))

theorem box_regular {x : Coord} (hx : x∈openBox) : x∈regularSet := by
  refine ⟨by linarith [hx.2.1.1],?_⟩
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [hx.2.2.1.1,Real.pi_pos]
  · linarith [hx.2.2.1.2,Real.pi_pos]

def staticMass : ℝ → ℝ := fun _ => 3/4
def movingMass : ℝ → ℝ := fun v => 3/4-v/8
def horizonRadius (m : ℝ → ℝ) (v : ℝ) : ℝ := 2*m v
def horizonPoint (m : ℝ → ℝ) (v : ℝ) : Coord := ![v,horizonRadius m v,Real.pi/2,0]

theorem staticMass_smooth : ContDiff ℝ ∞ staticMass := by unfold staticMass; fun_prop
theorem movingMass_smooth : ContDiff ℝ ∞ movingMass := by unfold movingMass; fun_prop

theorem staticMass_positive (v : ℝ) : 0<staticMass v := by norm_num [staticMass]
theorem movingMass_range {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    (5/8:ℝ)< movingMass v ∧ movingMass v<(3/4:ℝ) := by
  dsimp [movingMass]
  constructor <;> linarith [hv.1,hv.2]
theorem movingMass_positive {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) : 0< movingMass v := by
  linarith [(movingMass_range hv).1]
theorem targets_distinct_on_box {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) : movingMass v<staticMass v := by
  simpa [staticMass] using (movingMass_range hv).2

theorem static_horizon_inside (v : ℝ) : horizonRadius staticMass v∈Ioo (1:ℝ) 2 := by
  norm_num [horizonRadius,staticMass]
theorem moving_horizon_range {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    (5/4:ℝ)<horizonRadius movingMass v ∧ horizonRadius movingMass v<(3/2:ℝ) := by
  dsimp [horizonRadius]
  constructor <;> linarith [(movingMass_range hv).1,(movingMass_range hv).2]
theorem moving_horizon_inside {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    horizonRadius movingMass v∈Ioo (1:ℝ) 2 := by
  constructor <;> linarith [(moving_horizon_range hv).1,(moving_horizon_range hv).2]

theorem horizonPoint_inside {m : ℝ → ℝ} {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hr : horizonRadius m v∈Ioo (1:ℝ) 2) :
    horizonPoint m v∈openBox := by
  change v∈Ioo (0:ℝ) 1 ∧ horizonRadius m v∈Ioo (1:ℝ) 2 ∧
    Real.pi/2∈Ioo (Real.pi/3) (2*Real.pi/3) ∧ (0:ℝ)∈Ioo (-2:ℝ) 2
  refine ⟨hv,hr,?_,?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · norm_num

theorem static_horizon_point_inside {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    horizonPoint staticMass v∈openBox := horizonPoint_inside hv (static_horizon_inside v)
theorem moving_horizon_point_inside {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    horizonPoint movingMass v∈openBox := horizonPoint_inside hv (moving_horizon_inside hv)

theorem static_orientation_smooth : ContDiffOn ℝ ∞ (orientation staticMass) openBox :=
  (orientation_smooth staticMass staticMass_smooth).mono (fun _ hx => box_regular hx)
theorem moving_orientation_smooth : ContDiffOn ℝ ∞ (orientation movingMass) openBox :=
  (orientation_smooth movingMass movingMass_smooth).mono (fun _ hx => box_regular hx)

theorem static_mass_hasDerivAt (v : ℝ) : HasDerivAt staticMass 0 v := by
  simpa [staticMass] using hasDerivAt_const v (3/4:ℝ)
theorem moving_mass_hasDerivAt (v : ℝ) : HasDerivAt movingMass (-1/8) v := by
  convert (hasDerivAt_const v (3/4:ℝ)).sub ((hasDerivAt_id v).div_const 8) using 1 <;>
    norm_num [movingMass,Pi.sub_apply]
theorem static_horizon_hasDerivAt (v : ℝ) : HasDerivAt (horizonRadius staticMass) 0 v := by
  simpa [horizonRadius] using (static_mass_hasDerivAt v).const_mul 2
theorem moving_horizon_hasDerivAt (v : ℝ) : HasDerivAt (horizonRadius movingMass) (-1/4) v := by
  simpa only [horizonRadius,show (2:ℝ)*(-1/8)=(-1/4:ℝ) by norm_num] using
    (moving_mass_hasDerivAt v).const_mul 2

theorem horizonPoint_hasDerivAt (m : ℝ → ℝ) (v μ : ℝ) (hm : HasDerivAt m μ v) :
    HasDerivAt (horizonPoint m) ![1,2*μ,0,0] v := by
  apply hasDerivAt_pi.mpr
  intro a
  fin_cases a
  · simpa [horizonPoint] using hasDerivAt_id v
  · simpa [horizonPoint,horizonRadius] using hm.const_mul 2
  · simpa [horizonPoint] using hasDerivAt_const v (Real.pi/2)
  · simpa [horizonPoint] using hasDerivAt_const v (0:ℝ)

theorem static_horizon_curve_derivative (v : ℝ) :
    HasDerivAt (horizonPoint staticMass) ![1,0,0,0] v := by
  simpa using horizonPoint_hasDerivAt staticMass v 0 (static_mass_hasDerivAt v)
theorem moving_horizon_curve_derivative (v : ℝ) :
    HasDerivAt (horizonPoint movingMass) ![1,-1/4,0,0] v := by
  simpa only [show (2:ℝ)*(-1/8)=(-1/4:ℝ) by norm_num] using
    horizonPoint_hasDerivAt movingMass v (-1/8) (moving_mass_hasDerivAt v)

/-- The actual metric coefficient on the coordinate vector partial_v. -/
def vvCoefficient (m : ℝ → ℝ) (r : ℝ) (v : ℝ) : ℝ := -1+2*m v/r
theorem actual_vv_coefficient (m : ℝ → ℝ) (v r θ φ : ℝ) :
    pairing m ![v,r,θ,φ] (basisVector 0) (basisVector 0)=vvCoefficient m r v := by
  simp [pairing,lapse,basisVector,vvCoefficient]
  ring

theorem static_metric_hasDerivAt (v r : ℝ) :
    HasDerivAt (vvCoefficient staticMass r) 0 v := by
  exact hasDerivAt_const v (-1+2*(3/4:ℝ)/r)
theorem moving_metric_hasDerivAt (v r : ℝ) (hr : r≠0) :
    HasDerivAt (vvCoefficient movingMass r) (-1/(4*r)) v := by
  have h := (hasDerivAt_const v (-1:ℝ)).add (((moving_mass_hasDerivAt v).const_mul 2).div_const r)
  convert h using 1 <;> field_simp [hr] <;> ring

theorem static_pairing_time_constant (v t r θ φ : ℝ) (u w : Coord) :
    pairing staticMass ![v,r,θ,φ] u w=pairing staticMass ![t,r,θ,φ] u w := by
  simp [pairing,lapse,staticMass]

theorem static_actual_metric_derivative (v r θ φ : ℝ) :
    HasDerivAt (fun t => pairing staticMass ![t,r,θ,φ] (basisVector 0) (basisVector 0)) 0 v := by
  simpa only [actual_vv_coefficient] using static_metric_hasDerivAt v r

theorem moving_actual_metric_derivative (v r θ φ : ℝ) (hr : r≠0) :
    HasDerivAt (fun t => pairing movingMass ![t,r,θ,φ] (basisVector 0) (basisVector 0))
      (-1/(4*r)) v := by
  simpa only [actual_vv_coefficient] using moving_metric_hasDerivAt v r hr

theorem moving_metric_derivative_nonzero {r : ℝ} (hr : r∈Ioo (1:ℝ) 2) :
    (-1/(4*r):ℝ)≠0 := by
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (by linarith [hr.1]))

/-- The zero-of-lapse surface lies inside the regular chart; no coordinate
singularity is introduced there. Event-horizon recognition is not asserted. -/
theorem horizon_lapse_zero (m : ℝ → ℝ) (v : ℝ) (hm : m v≠0) :
    lapse m (horizonPoint m v)=0 := by
  dsimp [lapse,horizonPoint,horizonRadius]
  field_simp [hm]
  <;> ring

theorem static_horizon_tangent_null (v : ℝ) :
    pairing staticMass (horizonPoint staticMass v) ![1,0,0,0] ![1,0,0,0]=0 := by
  have hl := horizon_lapse_zero staticMass v (ne_of_gt (staticMass_positive v))
  simp [pairing,hl]

/-- Useful distinction: the moving r=2m(v) surface is TIMELIKE in this
decreasing ingoing-mass chart. It must not be called a proved null event horizon. -/
theorem moving_horizon_tangent_timelike {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    pairing movingMass (horizonPoint movingMass v) ![1,-1/4,0,0] ![1,-1/4,0,0]= -1/2 := by
  have hl := horizon_lapse_zero movingMass v (ne_of_gt (movingMass_positive hv))
  simp [pairing,hl] <;> norm_num

theorem moving_horizon_tangent_future {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    MetricFuture movingMass (horizonPoint movingMass v) ![1,-1/4,0,0] := by
  have hl := horizon_lapse_zero movingMass v (ne_of_gt (movingMass_positive hv))
  constructor
  · rw [moving_horizon_tangent_timelike hv]
    norm_num
  · rw [orientation_pairing]
    norm_num [unframe,hl]

/-- Both actual target metrics have the earned Lorentzian frame at EVERY
point in the declared box, including their respective zero-of-lapse surfaces. -/
theorem both_target_Gram (x : Coord) (hx : x∈openBox) :
    frameGram staticMass x=Matrix.diagonal (fun a : Fin 4 => if a=0 then -1 else 1) ∧
    frameGram movingMass x=Matrix.diagonal (fun a : Fin 4 => if a=0 then -1 else 1) :=
  ⟨actual_frame_Gram staticMass x (box_regular hx),actual_frame_Gram movingMass x (box_regular hx)⟩

theorem both_target_metrics_smooth :
    ContDiffOn ℝ ∞ (metricCoefficients staticMass) openBox ∧
    ContDiffOn ℝ ∞ (metricCoefficients movingMass) openBox :=
  ⟨(metricCoefficients_smooth staticMass staticMass_smooth).mono (fun _ hx => box_regular hx),
    (metricCoefficients_smooth movingMass movingMass_smooth).mono (fun _ hx => box_regular hx)⟩

end SixBirdsQGGR.Continuum.C2LorentzTargets

namespace SixBirdsQGGR.Continuum.C2LorentzTargets

/-- The earned Lorentzian coefficients are the actual determinant-volume
coefficients, including the degenerate points outside the regular chart. -/
theorem actual_volume_metric_return (m : ℝ → ℝ) (x : Coord) :
    metricCoefficients m x = C2EFVolumeCells.metric m x := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [metricCoefficients,pairing,lapse,basisVector,C2EFVolumeCells.metric,
      h01,h02,h03,h12,h13,h23,
      Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23] <;> ring

theorem borel_density_is_actual_metric (m : ℝ → ℝ) (y : C2BorelVolume.Four) :
    C2BorelVolume.density m y = ENNReal.ofReal
      (Real.sqrt |Matrix.det (metricCoefficients m (C2BorelVolume.pack y))|) := by
  rw [actual_volume_metric_return]
  rfl

/-- Exact equality of the full coordinate measures, not just total volume. -/
theorem coordinate_volume_mass_independent (m n : ℝ → ℝ) :
    C2BorelVolume.coordinateVolume m = C2BorelVolume.coordinateVolume n := by
  simp only [C2BorelVolume.coordinateVolume,C2BorelVolume.borelVolume,
    C2BorelVolume.density_formula]

def contrastPoint : Coord := ![1/2,3/2,Real.pi/2,0]
def contrastDirection : Coord := ![1,1/48,0,0]

theorem contrastPoint_inside : contrastPoint ∈ openBox := by
  change (1/2:ℝ)∈Ioo (0:ℝ) 1 ∧ (3/2:ℝ)∈Ioo (1:ℝ) 2 ∧
    Real.pi/2∈Ioo (Real.pi/3) (2*Real.pi/3) ∧ (0:ℝ)∈Ioo (-2:ℝ) 2
  refine ⟨by norm_num,by norm_num,?_,by norm_num⟩
  constructor <;> linarith [Real.pi_pos]

theorem contrast_static_norm :
    pairing staticMass contrastPoint contrastDirection contrastDirection = (1/24:ℝ) := by
  simp [pairing,lapse,staticMass,contrastPoint,contrastDirection] <;> norm_num

theorem contrast_moving_norm :
    pairing movingMass contrastPoint contrastDirection contrastDirection = (-1/24:ℝ) := by
  simp [pairing,lapse,movingMass,contrastPoint,contrastDirection] <;> norm_num

theorem contrast_moving_future : MetricFuture movingMass contrastPoint contrastDirection := by
  constructor
  · rw [contrast_moving_norm]
    norm_num
  · simp [pairing,orientation,lapse,movingMass,contrastPoint,contrastDirection] <;> norm_num

theorem contrast_static_not_future : ¬ MetricFuture staticMass contrastPoint contrastDirection := by
  intro h
  have hh := h.1
  rw [contrast_static_norm] at hh
  norm_num at hh

theorem contrast_metrics_distinct :
    metricCoefficients staticMass contrastPoint ≠ metricCoefficients movingMass contrastPoint := by
  intro h
  rw [actual_volume_metric_return,actual_volume_metric_return] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [C2EFVolumeCells.metric,contrastPoint,staticMass,movingMass] at h00

/-- A constructed readout control: equal actual Borel volume does not
reconstruct the metric or future cone, even on this same regular 4D box. -/
theorem volume_readout_misses_causal_geometry :
    ∃ m n : ℝ → ℝ,
      ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ n ∧
      C2BorelVolume.coordinateVolume m = C2BorelVolume.coordinateVolume n ∧
      metricCoefficients m contrastPoint ≠ metricCoefficients n contrastPoint ∧
      contrastPoint ∈ openBox ∧ MetricFuture n contrastPoint contrastDirection ∧
        ¬ MetricFuture m contrastPoint contrastDirection :=
  ⟨staticMass,movingMass,staticMass_smooth,movingMass_smooth,
    coordinate_volume_mass_independent _ _,
    contrast_metrics_distinct,contrastPoint_inside,contrast_moving_future,contrast_static_not_future⟩

end SixBirdsQGGR.Continuum.C2LorentzTargets

#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.dimension_four
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.regularSet_open
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.frame_left_inverse
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.frame_right_inverse
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.frame_pairing
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.actual_frame_Gram
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.pairing_symmetric
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.pairing_nondegenerate
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_is_frame_column
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_unit_timelike
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_nonzero
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_pairing
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.lapse_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.pairing_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.metricCoefficients_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.orientation_is_future
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.metricFuture_frame_iff
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.metricFuture_boundary_is_zero
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.nonzero_future_strict_orientation
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.openBox_open
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.box_regular
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.staticMass_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.movingMass_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.staticMass_positive
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.movingMass_range
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.movingMass_positive
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.targets_distinct_on_box
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_horizon_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_range
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.horizonPoint_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_horizon_point_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_point_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_orientation_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_orientation_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_mass_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_mass_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_horizon_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.horizonPoint_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_horizon_curve_derivative
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_curve_derivative
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.actual_vv_coefficient
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_metric_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_metric_hasDerivAt
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_pairing_time_constant
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_actual_metric_derivative
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_actual_metric_derivative
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_metric_derivative_nonzero
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.horizon_lapse_zero
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.static_horizon_tangent_null
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_tangent_timelike
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.moving_horizon_tangent_future
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.both_target_Gram
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.both_target_metrics_smooth
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.actual_volume_metric_return
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.borel_density_is_actual_metric
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.coordinate_volume_mass_independent
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrastPoint_inside
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrast_static_norm
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrast_moving_norm
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrast_moving_future
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrast_static_not_future
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.contrast_metrics_distinct
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.volume_readout_misses_causal_geometry
