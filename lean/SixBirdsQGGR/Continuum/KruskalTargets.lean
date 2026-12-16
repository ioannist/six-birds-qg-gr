import Mathlib
import SixBirdsQGGR.Continuum.LorentzianTargets
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Continuum.C2Kruskal

/- P4019 SOURCE ONLY. The positive radius is earned by strict decrease and
the real intermediate value theorem; it is not supplied as a record field. -/

def radialF (M r : ℝ) : ℝ := (1-r/(2*M))*Real.exp (r/(2*M))
def radialFPrime (M r : ℝ) : ℝ := -r/(4*M^2)*Real.exp (r/(2*M))

theorem radialF_analytic (M r : ℝ) : AnalyticAt ℝ (radialF M) r := by
  unfold radialF
  fun_prop

theorem radialF_smooth (M : ℝ) : ContDiff ℝ ∞ (radialF M) := by
  exact contDiff_iff_contDiffAt.mpr (fun r => (radialF_analytic M r).contDiffAt)

theorem radialF_hasDerivAt (M r : ℝ) (hM : 0< M) :
    HasDerivAt (radialF M) (radialFPrime M r) r := by
  have hq : HasDerivAt (fun t : ℝ => t/(2*M)) (1/(2*M)) r :=
    (hasDerivAt_id r).div_const (2*M)
  have h := ((hasDerivAt_const r (1:ℝ)).sub hq).mul hq.exp
  convert h using 1 <;> dsimp [radialF,radialFPrime] <;>
    field_simp [ne_of_gt hM] <;> ring

theorem radialFPrime_negative (M r : ℝ) (hM : 0< M) (hr : 0< r) :
    radialFPrime M r<0 := by
  have hp : 0< r/(4*M^2)*Real.exp (r/(2*M)) :=
    mul_pos (div_pos hr (by positivity)) (Real.exp_pos _)
  simpa only [radialFPrime,neg_div,neg_mul] using neg_lt_zero.mpr hp

theorem radialF_strictAntiOn_nonnegative (M : ℝ) (hM : 0< M) :
    StrictAntiOn (radialF M) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (radialF_smooth M).continuous.continuousOn
  intro r hr
  have hr' : 0< r := by simpa using hr
  rw [(radialF_hasDerivAt M r hM).deriv]
  exact radialFPrime_negative M r hM hr'

theorem radialF_strictAntiOn (M : ℝ) (hM : 0< M) : StrictAntiOn (radialF M) (Ioi 0) :=
  (radialF_strictAntiOn_nonnegative M hM).mono (fun r hr => (show 0 < r from hr).le)

@[simp] theorem radialF_zero (M : ℝ) : radialF M 0=1 := by simp [radialF]
theorem radialF_lt_one (M r : ℝ) (hM : 0< M) (hr : 0< r) : radialF M r<1 := by
  have h := radialF_strictAntiOn_nonnegative M hM (show 0∈Ici (0:ℝ) by simp) hr.le hr
  simpa using h

@[simp] theorem radialF_horizon (M : ℝ) (hM : 0< M) : radialF M (2*M)=0 := by
  simp [radialF,ne_of_gt hM]

/-- An explicit finite bracket below EVERY real s; no asymptotic theorem or
unproved surjectivity premise is used to choose the inverse. -/
theorem radialF_bracket (M s : ℝ) (hM : 0< M) :
    0<2*M*(|s|+2) ∧ radialF M (2*M*(|s|+2))< s := by
  have h2 : 0<2*M := mul_pos (by norm_num) hM
  have ht : 0 < |s|+2 := by positivity
  constructor
  · exact mul_pos h2 ht
  · have hcancel : 2*M*(|s|+2)/(2*M)=|s|+2 := by field_simp
    rw [radialF,hcancel]
    have he : 1≤ Real.exp (|s|+2) := Real.one_le_exp ht.le
    have hn : 1-(|s|+2)≤0 := by linarith [abs_nonneg s]
    have hm := mul_le_mul_of_nonpos_left he hn
    have habs := neg_abs_le s
    nlinarith

theorem positive_radius_exists_unique (M s : ℝ) (hM : 0< M) (hs : s<1) :
    ∃! r : ℝ, 0< r ∧ radialF M r=s := by
  let b := 2*M*(|s|+2)
  have hb : 0< b ∧ radialF M b< s := radialF_bracket M s hM
  have hc := intermediate_value_Icc' hb.1.le
    ((radialF_smooth M).continuous.continuousOn : ContinuousOn (radialF M) (Icc 0 b))
  have himg : s∈radialF M '' Icc 0 b := hc ⟨hb.2.le,by simpa using hs.le⟩
  rcases himg with ⟨r,hr,hFr⟩
  have hrpos : 0< r := by
    rcases lt_or_eq_of_le hr.1 with h | h
    · exact h
    · subst r
      have : (1:ℝ)=s := by simpa using hFr
      linarith
  refine ⟨r,⟨hrpos,hFr⟩,?_⟩
  intro t ht
  exact (radialF_strictAntiOn M hM).injOn ht.1 hrpos (ht.2.trans hFr.symm)

/-- Exact image/range of the positive radius branch: (-infinity,1). -/
theorem radialF_image_positive (M : ℝ) (hM : 0< M) : radialF M '' Ioi 0=Iio 1 := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact radialF_lt_one M r hM hr
  · intro hs
    rcases (positive_radius_exists_unique M s hM hs).exists with ⟨r,hr,hFr⟩
    exact ⟨r,hr,hFr⟩

def radius (M : ℝ) (hM : 0< M) (s : ℝ) : ℝ :=
  if hs : s<1 then Classical.choose (positive_radius_exists_unique M s hM hs).exists else 2*M

theorem radius_spec (M : ℝ) (hM : 0< M) {s : ℝ} (hs : s<1) :
    0< radius M hM s ∧ radialF M (radius M hM s)=s := by
  simpa only [radius,dif_pos hs] using
    Classical.choose_spec (positive_radius_exists_unique M s hM hs).exists

theorem radius_unique (M : ℝ) (hM : 0< M) {s r : ℝ} (hs : s<1)
    (hr : 0< r) (hFr : radialF M r=s) : radius M hM s=r :=
  (radialF_strictAntiOn M hM).injOn (radius_spec M hM hs).1 hr
    ((radius_spec M hM hs).2.trans hFr.symm)

theorem radius_radialF (M : ℝ) (hM : 0< M) {r : ℝ} (hr : 0< r) :
    radius M hM (radialF M r)=r :=
  radius_unique M hM (radialF_lt_one M r hM hr) hr rfl

@[simp] theorem radius_zero (M : ℝ) (hM : 0< M) : radius M hM 0=2*M :=
  radius_unique M hM (by norm_num) (by positivity) (radialF_horizon M hM)

theorem radius_local_left_inverse (M : ℝ) (hM : 0< M) {r : ℝ} (hr : 0< r) :
    (radius M hM) ∘ radialF M =ᶠ[𝓝 r] id := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact radius_radialF M hM ht

/-- The actual analytic inverse theorem is applied after earning the inverse
equations and proving the radial derivative is nonzero. No smooth-inverse
assumption is attached to radius. -/
theorem radius_analyticAt (M : ℝ) (hM : 0< M) {s : ℝ} (hs : s<1) :
    AnalyticAt ℝ (radius M hM) s := by
  let r := radius M hM s
  have hr : 0< r := (radius_spec M hM hs).1
  have hFr : radialF M r=s := (radius_spec M hM hs).2
  have hn : deriv (radialF M) r≠0 := by
    rw [(radialF_hasDerivAt M r hM).deriv]
    exact ne_of_lt (radialFPrime_negative M r hM hr)
  have hid : AnalyticAt ℝ ((radius M hM) ∘ radialF M) r :=
    analyticAt_id.congr (radius_local_left_inverse M hM hr).symm
  have hi := (analyticAt_comp_iff_of_deriv_ne_zero (radialF_analytic M r) hn).mp hid
  simpa only [hFr] using hi

theorem radius_smooth (M : ℝ) (hM : 0< M) : ContDiffOn ℝ ∞ (radius M hM) (Iio 1) :=
  fun _ hs => (radius_analyticAt M hM hs).contDiffAt.contDiffWithinAt

theorem radius_hasDerivAt (M : ℝ) (hM : 0< M) {s : ℝ} (hs : s<1) :
    HasDerivAt (radius M hM) (radialFPrime M (radius M hM s))⁻¹ s := by
  let r := radius M hM s
  have hr : 0< r := (radius_spec M hM hs).1
  have hFr : radialF M r=s := (radius_spec M hM hs).2
  have hd := (radialF_smooth M).contDiffAt.hasStrictDerivAt'
    (radialF_hasDerivAt M r hM) (by simp)
  have hi := hd.to_local_left_inverse (ne_of_lt (radialFPrime_negative M r hM hr))
    (radius_local_left_inverse M hM hr)
  simpa only [hFr] using hi.hasDerivAt

theorem radius_derivative_formula (M : ℝ) (hM : 0< M) {s : ℝ} (hs : s<1) :
    deriv (radius M hM) s= -4*M^2/radius M hM s*Real.exp (-radius M hM s/(2*M)) := by
  rw [(radius_hasDerivAt M hM hs).deriv,radialFPrime]
  rw [show -radius M hM s/(2*M)= -(radius M hM s/(2*M)) by ring,Real.exp_neg]
  field_simp [ne_of_gt hM,ne_of_gt (radius_spec M hM hs).1,ne_of_gt (Real.exp_pos _)]
  <;> ring

/- P4019 SOURCE ONLY. Coordinates are (U,V,theta,phi). The fixed angular
chart omits the poles and one meridian; no global sphere atlas is claimed. -/

abbrev Coord := Fin 4 → ℝ
def angularChart : Set Coord := {x | x 2∈Ioo (0:ℝ) Real.pi ∧ x 3∈Ioo (-Real.pi) Real.pi}
def targetDomain : Set Coord := {x | x 0*x 1<1 ∧ x∈angularChart}
def radiusCoord (M : ℝ) (hM : 0< M) (x : Coord) : ℝ := radius M hM (x 0*x 1)
def coefficient (M : ℝ) (hM : 0< M) (x : Coord) : ℝ :=
  16*M^3/radiusCoord M hM x*Real.exp (-radiusCoord M hM x/(2*M))
def pairing (M : ℝ) (hM : 0< M) (x u w : Coord) : ℝ :=
  -coefficient M hM x*(u 0*w 1+u 1*w 0)+
    (radiusCoord M hM x)^2*u 2*w 2+
    (radiusCoord M hM x)^2*(Real.sin (x 2))^2*u 3*w 3

theorem dimension_four : Module.finrank ℝ Coord=4 := by simp [Coord]
theorem angularChart_open : IsOpen angularChart :=
  (isOpen_Ioo.preimage (continuous_apply 2)).inter
    (isOpen_Ioo.preimage (continuous_apply 3))
theorem targetDomain_open : IsOpen targetDomain :=
  (isOpen_lt ((continuous_apply 0).mul (continuous_apply 1)) continuous_const).inter angularChart_open
theorem radiusCoord_positive (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    0< radiusCoord M hM x := (radius_spec M hM hx.1).1
theorem radial_equation (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    radialF M (radiusCoord M hM x)=x 0*x 1 := (radius_spec M hM hx.1).2
theorem angular_sin_positive {x : Coord} (hx : x∈angularChart) : 0< Real.sin (x 2) :=
  Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
theorem coefficient_positive (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    0< coefficient M hM x := by
  unfold coefficient
  exact mul_pos (div_pos (by positivity) (radiusCoord_positive M hM hx)) (Real.exp_pos _)

/-- An explicit frame avoiding any square-root branch: the null-plane columns
are (1,+1/(2C)) and (1,-1/(2C)). It works at both horizon axes and their crossing. -/
def frame (M : ℝ) (hM : 0< M) (x y : Coord) : Coord :=
  ![y 0+y 1,(y 0-y 1)/(2*coefficient M hM x),
    y 2/radiusCoord M hM x,y 3/(radiusCoord M hM x*Real.sin (x 2))]
def unframe (M : ℝ) (hM : 0< M) (x u : Coord) : Coord :=
  ![(u 0+2*coefficient M hM x*u 1)/2,(u 0-2*coefficient M hM x*u 1)/2,
    radiusCoord M hM x*u 2,radiusCoord M hM x*Real.sin (x 2)*u 3]
def basisVector (a : Fin 4) : Coord := fun b => if b=a then 1 else 0

theorem frame_left_inverse (M : ℝ) (hM : 0< M) (x y : Coord) (hx : x∈targetDomain) :
    unframe M hM x (frame M hM x y)=y := by
  have hr := ne_of_gt (radiusCoord_positive M hM hx)
  have hC := ne_of_gt (coefficient_positive M hM hx)
  have hs := ne_of_gt (angular_sin_positive hx.2)
  ext a
  fin_cases a <;> simp [frame,unframe] <;> field_simp [hr,hC,hs] <;> ring
theorem frame_right_inverse (M : ℝ) (hM : 0< M) (x u : Coord) (hx : x∈targetDomain) :
    frame M hM x (unframe M hM x u)=u := by
  have hr := ne_of_gt (radiusCoord_positive M hM hx)
  have hC := ne_of_gt (coefficient_positive M hM hx)
  have hs := ne_of_gt (angular_sin_positive hx.2)
  ext a
  fin_cases a <;> simp [frame,unframe] <;> field_simp [hr,hC,hs] <;> ring

def frameEquiv (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈targetDomain) : Coord ≃ₗ[ℝ] Coord where
  toFun := frame M hM x
  invFun := unframe M hM x
  left_inv := fun y => frame_left_inverse M hM x y hx
  right_inv := fun u => frame_right_inverse M hM x u hx
  map_add' := by intro y z; ext a; fin_cases a <;> simp [frame] <;> ring
  map_smul' := by intro c y; ext a; fin_cases a <;> simp [frame,smul_eq_mul] <;> ring

theorem frame_pairing (M : ℝ) (hM : 0< M) (x y z : Coord) (hx : x∈targetDomain) :
    pairing M hM x (frame M hM x y) (frame M hM x z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  have hr := ne_of_gt (radiusCoord_positive M hM hx)
  have hC := ne_of_gt (coefficient_positive M hM hx)
  have hs := ne_of_gt (angular_sin_positive hx.2)
  simp [pairing,frame]
  field_simp [hr,hC,hs]
  <;> ring

def frameGram (M : ℝ) (hM : 0< M) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => pairing M hM x (frame M hM x (basisVector a)) (frame M hM x (basisVector b))

theorem actual_frame_Gram (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈targetDomain) :
    frameGram M hM x=Matrix.diagonal (fun a : Fin 4 => if a=0 then -1 else 1) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  ext a b
  rw [frameGram,frame_pairing M hM x _ _ hx]
  fin_cases a <;> fin_cases b <;>
    simp [basisVector,Matrix.diagonal_apply,h01,h02,h03,h12,h13,h23,
      Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]

theorem pairing_symmetric (M : ℝ) (hM : 0< M) (x u w : Coord) :
    pairing M hM x u w=pairing M hM x w u := by unfold pairing; ring

theorem pairing_nondegenerate (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈targetDomain)
    (u : Coord) (hu : ∀ w,pairing M hM x u w=0) : u=0 := by
  have hy : unframe M hM x u=0 := by
    ext a
    have h := hu (frame M hM x (basisVector a))
    rw [←frame_right_inverse M hM x u hx,frame_pairing M hM x _ _ hx] at h
    fin_cases a <;> simpa [basisVector] using h
  rw [←frame_right_inverse M hM x u hx,hy]
  ext a
  fin_cases a <;> simp [frame]

theorem radiusCoord_smooth (M : ℝ) (hM : 0< M) : ContDiffOn ℝ ∞ (radiusCoord M hM) targetDomain := by
  intro x hx
  have huv : ContDiffAt ℝ ∞ (fun y : Coord => y 0*y 1) x := by fun_prop
  exact ((radius_analyticAt M hM hx.1).contDiffAt.comp x huv).contDiffWithinAt

theorem radiusCoord_analyticAt (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    AnalyticAt ℝ (radiusCoord M hM) x := by
  have h0 : AnalyticAt ℝ (fun y : Coord => y 0) x :=
    (ContinuousLinearMap.proj (0 : Fin 4) : Coord →L[ℝ] ℝ).analyticAt x
  have h1 : AnalyticAt ℝ (fun y : Coord => y 1) x :=
    (ContinuousLinearMap.proj (1 : Fin 4) : Coord →L[ℝ] ℝ).analyticAt x
  exact (radius_analyticAt M hM hx.1).comp (f := fun y : Coord => y 0*y 1) (h0.mul h1)

theorem coefficient_analyticAt (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    AnalyticAt ℝ (coefficient M hM) x := by
  have hr := radiusCoord_analyticAt M hM hx
  have hquot : AnalyticAt ℝ (fun x => 16*M^3/radiusCoord M hM x) x :=
    analyticAt_const.div hr (ne_of_gt (radiusCoord_positive M hM hx))
  exact hquot.mul ((hr.neg.div_const).rexp')

theorem coefficient_smooth (M : ℝ) (hM : 0< M) : ContDiffOn ℝ ∞ (coefficient M hM) targetDomain := by
  have hr := radiusCoord_smooth M hM
  have hquot : ContDiffOn ℝ ∞ (fun x => 16*M^3/radiusCoord M hM x) targetDomain :=
    contDiffOn_const.div hr (fun x hx => ne_of_gt (radiusCoord_positive M hM hx))
  exact hquot.mul ((hr.neg.div_const (2*M)).exp)

def metricCoefficients (M : ℝ) (hM : 0< M) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => pairing M hM x (basisVector a) (basisVector b)

theorem pairing_analyticAt (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) (u w : Coord) :
    AnalyticAt ℝ (fun y => pairing M hM y u w) x := by
  have hr := radiusCoord_analyticAt M hM hx
  have hC := coefficient_analyticAt M hM hx
  have h2 : AnalyticAt ℝ (fun y : Coord => y 2) x :=
    (ContinuousLinearMap.proj (2 : Fin 4) : Coord →L[ℝ] ℝ).analyticAt x
  have hs : AnalyticAt ℝ (fun y : Coord => Real.sin (y 2)) x :=
    Real.analyticAt_sin.comp (f := fun y : Coord => y 2) h2
  exact ((hC.neg.mul analyticAt_const).add (((hr.pow 2).mul analyticAt_const).mul analyticAt_const)).add
    (((((hr.pow 2).mul (hs.pow 2)).mul analyticAt_const).mul analyticAt_const))

theorem metricCoefficients_analyticAt (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    AnalyticAt ℝ (metricCoefficients M hM) x := by
  apply AnalyticAt.pi
  intro a
  apply AnalyticAt.pi
  intro b
  exact pairing_analyticAt M hM hx (basisVector a) (basisVector b)
theorem metric_UV (M : ℝ) (hM : 0< M) (x : Coord) :
    metricCoefficients M hM x 0 1= -16*M^3/radiusCoord M hM x*
      Real.exp (-radiusCoord M hM x/(2*M)) := by
  simp [metricCoefficients,pairing,basisVector,coefficient]
  ring
theorem metricCoefficients_smooth (M : ℝ) (hM : 0< M) :
    ContDiffOn ℝ ∞ (metricCoefficients M hM) targetDomain := by
  have hr := radiusCoord_smooth M hM
  have hC := coefficient_smooth M hM
  apply contDiffOn_pi.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro b
  unfold metricCoefficients pairing
  fun_prop

def orientation (M : ℝ) (hM : 0< M) (x : Coord) : Coord := ![1,1/(2*coefficient M hM x),0,0]
theorem orientation_unit_timelike (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈targetDomain) :
    pairing M hM x (orientation M hM x) (orientation M hM x)= -1 := by
  simp [pairing,orientation]
  field_simp [ne_of_gt (coefficient_positive M hM hx)]
  <;> ring
theorem orientation_nonzero (M : ℝ) (hM : 0< M) (x : Coord) : orientation M hM x≠0 := by
  intro h
  have he := congrFun h 0
  norm_num [orientation] at he
theorem orientation_smooth (M : ℝ) (hM : 0< M) : ContDiffOn ℝ ∞ (orientation M hM) targetDomain := by
  have hC := coefficient_smooth M hM
  have hV : ContDiffOn ℝ ∞ (fun x => 1/(2*coefficient M hM x)) targetDomain :=
    contDiffOn_const.div (contDiffOn_const.mul hC) (fun x hx => by
      exact mul_ne_zero (by norm_num) (ne_of_gt (coefficient_positive M hM hx)))
  apply contDiffOn_pi.mpr
  intro a
  fin_cases a
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (1:ℝ)) targetDomain)
  · simpa [orientation] using hV
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (0:ℝ)) targetDomain)
  · simpa [orientation] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coord => (0:ℝ)) targetDomain)

def MetricFuture (M : ℝ) (hM : 0< M) (x u : Coord) : Prop :=
  pairing M hM x u u≤0 ∧ pairing M hM x u (orientation M hM x)≤0
theorem orientation_future (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈targetDomain) :
    MetricFuture M hM x (orientation M hM x) := by
  constructor <;> rw [orientation_unit_timelike M hM x hx] <;> norm_num

/-- Both complete null-coordinate axes lie in this same open metric domain,
including U=V=0. These are regular horizon coordinate slices; event-horizon
recognition is a separate global causal theorem. -/
theorem horizon_axes_in_domain (U V θ φ : ℝ) (hθ : θ∈Ioo (0:ℝ) Real.pi)
    (hφ : φ∈Ioo (-Real.pi) Real.pi) :
    (![0,V,θ,φ]:Coord)∈targetDomain ∧ (![U,0,θ,φ]:Coord)∈targetDomain := by
  constructor <;> exact ⟨by norm_num,by simpa [angularChart] using And.intro hθ hφ⟩

theorem horizon_radius (M : ℝ) (hM : 0< M) (x : Coord) (hx : x 0=0 ∨ x 1=0) :
    radiusCoord M hM x=2*M := by
  rcases hx with hx | hx <;> simp [radiusCoord,hx]

theorem horizon_coefficient (M : ℝ) (hM : 0< M) (x : Coord) (hx : x 0=0 ∨ x 1=0) :
    coefficient M hM x=8*M^2*Real.exp (-1) := by
  unfold coefficient
  rw [horizon_radius M hM x hx]
  have harg : -(2*M)/(2*M)=(-1:ℝ) := by field_simp [ne_of_gt hM]
  rw [harg]
  field_simp [ne_of_gt hM]
  <;> ring

theorem radius_horizon_iff (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    radiusCoord M hM x=2*M ↔ x 0*x 1=0 := by
  constructor
  · intro hr
    have h := radial_equation M hM hx
    rw [hr,radialF_horizon M hM] at h
    exact h.symm
  · intro hp
    simp [radiusCoord,hp]

theorem coordinate_null_directions (M : ℝ) (hM : 0< M) (x : Coord) :
    pairing M hM x (basisVector 0) (basisVector 0)=0 ∧
      pairing M hM x (basisVector 1) (basisVector 1)=0 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  constructor <;> simp [pairing,basisVector,h01,h02,h03,h12,h13,h23,
    Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]

def bifurcationPoint (θ φ : ℝ) : Coord := ![0,0,θ,φ]
theorem bifurcation_patch_regular (M : ℝ) (hM : 0< M) (θ φ : ℝ)
    (hθ : θ∈Ioo (0:ℝ) Real.pi) (hφ : φ∈Ioo (-Real.pi) Real.pi) :
    bifurcationPoint θ φ∈targetDomain ∧ radiusCoord M hM (bifurcationPoint θ φ)=2*M ∧
      pairing M hM (bifurcationPoint θ φ) (orientation M hM (bifurcationPoint θ φ))
        (orientation M hM (bifurcationPoint θ φ))= -1 := by
  have hx := (horizon_axes_in_domain 0 0 θ φ hθ hφ).1
  exact ⟨hx,horizon_radius M hM _ (Or.inl rfl),orientation_unit_timelike M hM _ hx⟩

/- P4019 SOURCE ONLY. Exact overlap with the existing static EF metric.
The derivative below is proved to be the ACTUAL Frechet derivative of the
coordinate transition; a declared tangent map alone would not pay this return. -/

def efDomain : Set Coord := {x | 0< x 1 ∧ x∈angularChart}
def efToK (M : ℝ) (x : Coord) : Coord :=
  ![radialF M (x 1)*Real.exp (-(x 0/(4*M))),Real.exp (x 0/(4*M)),x 2,x 3]
def kToEF (M : ℝ) (hM : 0< M) (x : Coord) : Coord :=
  ![4*M*Real.log (x 1),radiusCoord M hM x,x 2,x 3]

theorem efDomain_open : IsOpen efDomain :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter angularChart_open
theorem efDomain_regular {x : Coord} (hx : x∈efDomain) : x∈C2LorentzTargets.regularSet :=
  ⟨hx.1,angular_sin_positive hx.2⟩
theorem efToK_smooth (M : ℝ) : ContDiff ℝ ∞ (efToK M) := by
  have hF := radialF_smooth M
  apply contDiff_pi.mpr
  intro a
  fin_cases a
  · change ContDiff ℝ ∞ (fun x : Coord => radialF M (x 1)*Real.exp (-(x 0/(4*M))))
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Coord => Real.exp (x 0/(4*M)))
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Coord => x 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Coord => x 3)
    fun_prop

theorem efToK_V_positive (M : ℝ) (x : Coord) : 0< efToK M x 1 := Real.exp_pos _
theorem efToK_U_formula (M : ℝ) (x : Coord) :
    efToK M x 0=radialF M (x 1)/efToK M x 1 := by
  simp [efToK,Real.exp_neg,div_eq_mul_inv]
theorem efToK_product (M : ℝ) (x : Coord) : efToK M x 0*efToK M x 1=radialF M (x 1) := by
  rw [efToK_U_formula]
  exact div_mul_cancel₀ _ (ne_of_gt (efToK_V_positive M x))

theorem efToK_in_domain (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈efDomain) :
    efToK M x∈targetDomain := by
  refine ⟨?_,?_⟩
  · rw [efToK_product]
    exact radialF_lt_one M (x 1) hM hx.1
  · simpa [efToK,angularChart] using hx.2
theorem efToK_radius (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈efDomain) :
    radiusCoord M hM (efToK M x)=x 1 := by
  unfold radiusCoord
  rw [efToK_product,radius_radialF M hM hx.1]

theorem kToEF_in_domain (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) :
    kToEF M hM x∈efDomain := by
  exact ⟨radiusCoord_positive M hM hx,by simpa [kToEF,angularChart] using hx.2⟩

theorem ef_left_inverse (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈efDomain) :
    kToEF M hM (efToK M x)=x := by
  have hr := efToK_radius M hM hx
  ext a
  fin_cases a
  · simp [kToEF,efToK,Real.log_exp]
    field_simp [ne_of_gt hM]
  · simpa [kToEF] using hr
  · simp [kToEF,efToK]
  · simp [kToEF,efToK]

theorem ef_right_inverse (M : ℝ) (hM : 0< M) {x : Coord} (hx : x∈targetDomain) (hV : 0< x 1) :
    efToK M (kToEF M hM x)=x := by
  have hlog : 4*M*Real.log (x 1)/(4*M)=Real.log (x 1) := by field_simp [ne_of_gt hM]
  have hF := radial_equation M hM hx
  ext a
  fin_cases a
  · change radialF M (radiusCoord M hM x)*Real.exp (-(4*M*Real.log (x 1)/(4*M)))=x 0
    rw [hlog,hF,Real.exp_neg,Real.exp_log hV]
    field_simp [ne_of_gt hV]
  · change Real.exp (4*M*Real.log (x 1)/(4*M))=x 1
    rw [hlog,Real.exp_log hV]
  · rfl
  · rfl

/-- The old EF domain is exactly the V>0 overlap of this target. In particular
the new target genuinely contains points beyond the old ingoing EF chart. -/
theorem ef_overlap_image (M : ℝ) (hM : 0< M) :
    efToK M '' efDomain={x | x∈targetDomain ∧ 0< x 1} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨efToK_in_domain M hM hy,efToK_V_positive M y⟩
  · rintro ⟨hx,hV⟩
    exact ⟨kToEF M hM x,kToEF_in_domain M hM hx,ef_right_inverse M hM hx hV⟩

theorem kToEF_smooth (M : ℝ) (hM : 0< M) :
    ContDiffOn ℝ ∞ (kToEF M hM) {x | x∈targetDomain ∧ 0< x 1} := by
  have hr : ContDiffOn ℝ ∞ (radiusCoord M hM) {x : Coord | x∈targetDomain ∧ 0<x 1} :=
    (radiusCoord_smooth M hM).mono (fun _ hx => hx.1)
  have hlog : ContDiffOn ℝ ∞ (fun x : Coord => Real.log (x 1))
      {x | x∈targetDomain ∧ 0<x 1} :=
    (contDiff_apply ℝ ℝ (1:Fin 4)).contDiffOn.log (fun _ hx => ne_of_gt hx.2)
  apply contDiffOn_pi.mpr
  intro a
  fin_cases a
  · change ContDiffOn ℝ ∞ (fun x : Coord => 4*M*Real.log (x 1)) _
    exact contDiffOn_const.mul hlog
  · exact hr
  · change ContDiffOn ℝ ∞ (fun x : Coord => x 2) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun x : Coord => x 3) _
    fun_prop

theorem efToK_injective (M : ℝ) (hM : 0< M) : Set.InjOn (efToK M) efDomain := by
  intro x hx y hy hxy
  have h := congrArg (kToEF M hM) hxy
  simpa only [ef_left_inverse M hM hx,ef_left_inverse M hM hy] using h

/-- The angular patch of the horizon intersection is a concrete point family
in the target but outside the entire positive-V EF overlap. -/
theorem bifurcation_not_in_EF_image (M : ℝ) (hM : 0< M) (θ φ : ℝ) :
    bifurcationPoint θ φ∉efToK M '' efDomain := by
  intro hx
  rw [ef_overlap_image M hM] at hx
  have hV := hx.2
  norm_num [bifurcationPoint] at hV

abbrev coordProj (a : Fin 4) : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj a
def efDerivative (M : ℝ) (x : Coord) : Coord →L[ℝ] Coord :=
  ContinuousLinearMap.pi (fun a =>
    ![radialF M (x 1) • (Real.exp (-(x 0/(4*M))) • (-((4*M)⁻¹) • coordProj 0))+
        Real.exp (-(x 0/(4*M))) • (radialFPrime M (x 1) • coordProj 1),
      Real.exp (x 0/(4*M)) • ((4*M)⁻¹ • coordProj 0),coordProj 2,coordProj 3] a)

theorem ef_hasFDerivAt (M : ℝ) (hM : 0< M) (x : Coord) :
    HasFDerivAt (efToK M) (efDerivative M x) x := by
  have hq : HasFDerivAt (fun y : Coord => y 0/(4*M)) ((4*M)⁻¹ • coordProj 0) x := by
    simpa [div_eq_mul_inv] using (hasFDerivAt_apply (0:Fin 4) x).mul_const ((4*M)⁻¹)
  have hF : HasFDerivAt (fun y : Coord => radialF M (y 1))
      (radialFPrime M (x 1) • coordProj 1) x :=
    (radialF_hasDerivAt M (x 1) hM).comp_hasFDerivAt
      (f := fun y : Coord => y 1) (f' := coordProj 1) x (hasFDerivAt_apply (1:Fin 4) x)
  have hU := hF.mul hq.neg.exp
  have hV := hq.exp
  unfold efToK efDerivative
  apply hasFDerivAt_pi.mpr
  intro a
  fin_cases a
  · change HasFDerivAt (fun y : Coord => radialF M (y 1)*Real.exp (-(y 0/(4*M))))
      (radialF M (x 1) • (Real.exp (-(x 0/(4*M))) • (-((4*M)⁻¹) • coordProj 0))+
        Real.exp (-(x 0/(4*M))) • (radialFPrime M (x 1) • coordProj 1)) x
    convert hU using 1
    ext u
    simp [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul]
    <;> ring
  · simpa using hV
  · simpa using (hasFDerivAt_apply (2:Fin 4) x)
  · simpa using (hasFDerivAt_apply (3:Fin 4) x)

theorem efDerivative_apply (M : ℝ) (x u : Coord) :
    efDerivative M x u=
      ![Real.exp (-(x 0/(4*M)))*radialFPrime M (x 1)*u 1-
          (radialF M (x 1)*Real.exp (-(x 0/(4*M))))/(4*M)*u 0,
        Real.exp (x 0/(4*M))/(4*M)*u 0,u 2,u 3] := by
  ext a
  fin_cases a <;> simp [efDerivative,coordProj,smul_eq_mul,div_eq_mul_inv] <;> ring

/-- Full mixed bilinear metric return, with no r>2M restriction. The same
identity holds on r=2M, so it is an actual horizon-crossing EF overlap. -/
theorem efDerivative_pullback (M : ℝ) (hM : 0< M) (x u w : Coord) (hx : x∈efDomain) :
    pairing M hM (efToK M x) (efDerivative M x u) (efDerivative M x w)=
      C2LorentzTargets.pairing (fun _ => M) x u w := by
  have hr := efToK_radius M hM hx
  let C := coefficient M hM (efToK M x)
  let P := Real.exp (-(x 0/(4*M)))*radialFPrime M (x 1)
  let Q := (radialF M (x 1)*Real.exp (-(x 0/(4*M))))/(4*M)
  let R := Real.exp (x 0/(4*M))/(4*M)
  have hC : C=16*M^3/(x 1)*Real.exp (-(x 1)/(2*M)) := by
    dsimp only [C,coefficient]
    rw [hr]
  have h1 : C*P*R= -1 := by
    dsimp only [P,R]
    rw [hC]
    unfold radialFPrime
    simp only [neg_div,Real.exp_neg]
    field_simp [ne_of_gt hM,ne_of_gt hx.1,ne_of_gt (Real.exp_pos (x 0/(4*M))),
      ne_of_gt (Real.exp_pos (x 1/(2*M)))]
    <;> ring
  have h2 : 2*C*Q*R= -C2LorentzTargets.lapse (fun _ => M) x := by
    dsimp only [Q,R]
    rw [hC]
    unfold radialF C2LorentzTargets.lapse
    simp only [neg_div,Real.exp_neg]
    field_simp [ne_of_gt hM,ne_of_gt hx.1,ne_of_gt (Real.exp_pos (x 0/(4*M))),
      ne_of_gt (Real.exp_pos (x 1/(2*M)))]
    <;> ring
  rw [efDerivative_apply,efDerivative_apply]
  change -C*((P*u 1-Q*u 0)*(R*w 0)+(R*u 0)*(P*w 1-Q*w 0))+
    (radiusCoord M hM (efToK M x))^2*u 2*w 2+
    (radiusCoord M hM (efToK M x))^2*(Real.sin (x 2))^2*u 3*w 3=
      -C2LorentzTargets.lapse (fun _ => M) x*u 0*w 0+u 0*w 1+u 1*w 0+
        (x 1)^2*u 2*w 2+(x 1)^2*(Real.sin (x 2))^2*u 3*w 3
  rw [hr]
  calc
    _ = -(C*P*R)*(u 1*w 0+u 0*w 1)+(2*C*Q*R)*u 0*w 0+
      (x 1)^2*u 2*w 2+(x 1)^2*(Real.sin (x 2))^2*u 3*w 3 := by ring
    _ = _ := by rw [h1,h2]; ring

/-- Pullback by the ACTUAL Frechet derivative, not a supplied Jacobian. -/
theorem actual_EF_metric_pullback (M : ℝ) (hM : 0< M) (x u w : Coord) (hx : x∈efDomain) :
    pairing M hM (efToK M x) (fderiv ℝ (efToK M) x u) (fderiv ℝ (efToK M) x w)=
      C2LorentzTargets.pairing (fun _ => M) x u w := by
  rw [(ef_hasFDerivAt M hM x).fderiv]
  exact efDerivative_pullback M hM x u w hx

/-- Literal return to the already constructed named stationary EF target. -/
theorem named_static_EF_return (x u w : Coord) (hx : x∈efDomain) :
    pairing (3/4) (by norm_num) (efToK (3/4) x)
      (fderiv ℝ (efToK (3/4)) x u) (fderiv ℝ (efToK (3/4)) x w)=
      C2LorentzTargets.pairing C2LorentzTargets.staticMass x u w := by
  simpa only [C2LorentzTargets.staticMass] using actual_EF_metric_pullback (3/4) (by norm_num) x u w hx

theorem EF_orientation_components (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈efDomain) :
    efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 0=
      x 1/(8*M^2)*Real.exp (x 1/(2*M))*Real.exp (-(x 0/(4*M))) ∧
      0< efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 1 := by
  rw [efDerivative_apply]
  constructor
  · simp [C2LorentzTargets.orientation,C2LorentzTargets.lapse,radialF,radialFPrime]
    field_simp [ne_of_gt hM,ne_of_gt hx.1]
    <;> ring
  · simpa [C2LorentzTargets.orientation] using
      (div_pos (Real.exp_pos (x 0/(4*M))) (show 0<4*M by positivity))

/-- The chosen smooth target orientation agrees with the old static EF
orientation on the overlap: its pushforward is unit timelike and future. -/
theorem actual_EF_orientation_future (M : ℝ) (hM : 0< M) (x : Coord) (hx : x∈efDomain) :
    MetricFuture M hM (efToK M x)
      (fderiv ℝ (efToK M) x (C2LorentzTargets.orientation (fun _ => M) x)) := by
  rw [(ef_hasFDerivAt M hM x).fderiv]
  have hy := efToK_in_domain M hM hx
  have hC := coefficient_positive M hM hy
  have hcomp := EF_orientation_components M hM x hx
  have hU : 0< efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 0 := by
    rw [hcomp.1]
    exact mul_pos (mul_pos (div_pos hx.1 (by positivity)) (Real.exp_pos _)) (Real.exp_pos _)
  constructor
  · rw [efDerivative_pullback M hM x _ _ hx,C2LorentzTargets.orientation_unit_timelike]
    norm_num
  · change -coefficient M hM (efToK M x)*
      (efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 0*(1/(2*coefficient M hM (efToK M x)))+
       efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 1*1)+
      (radiusCoord M hM (efToK M x))^2*efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 2*0+
      (radiusCoord M hM (efToK M x))^2*(Real.sin (efToK M x 2))^2*
        efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 3*0≤0
    simp only [mul_zero,add_zero]
    have hCn : coefficient M hM (efToK M x)≠0 := ne_of_gt hC
    have heq : -coefficient M hM (efToK M x)*
        (efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 0*
          (1/(2*coefficient M hM (efToK M x)))+
        efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 1*1)=
        -efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 0/2-
          coefficient M hM (efToK M x)*efDerivative M x (C2LorentzTargets.orientation (fun _ => M) x) 1 := by
      field_simp [hCn]
      <;> ring
    rw [heq]
    nlinarith [mul_pos hC hcomp.2]

end SixBirdsQGGR.Continuum.C2Kruskal
