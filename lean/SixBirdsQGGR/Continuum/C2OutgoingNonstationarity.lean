import SixBirdsQGGR.Continuum.C2KerrVaidya
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue


/-! SOURCE ONLY: deliberately uncompiled in the agent's lane.

This is the algebra/actual-coordinate-differentiation part of the direct
Killing-PDE proof in PROOF.md. `KillingRadialNormalForm` is an explicit
intermediate PDE system, NOT a definition of a geometric Killing field.
The geometric Killing -> normal-form constructor is not supplied here.
Consequently these theorems do not yet mechanically prove nonstationarity.
No curvature or scalar-readout invariance premise is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped ContDiff Classical BigOperators RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity
open C2GlobalSphere

def coordinateVector (i : Fin 2) : E2 :=
  if i = 0 then angles 1 0 else angles 0 1

def coordinateDerivative (F : E2 → ℝ) (z : E2) (i : Fin 2) : ℝ :=
  fderiv ℝ F z (coordinateVector i)

def timeDerivative (A : ℝ → E2 → ℝ) (u : ℝ) (z : E2) : ℝ :=
  deriv (fun v => A v z) u

def secondTimeDerivative (A : ℝ → E2 → ℝ) (u : ℝ) (z : E2) : ℝ :=
  deriv (fun v => timeDerivative A v z) u

/-- Actual scalar Hessian's 00 component when `Γ` is the angular
Levi-Civita connection's Γ^i_00; the vanishing argument works for any Γ. -/
def hessian00 (A : ℝ → E2 → ℝ) (Γ : E2 → Fin 2 → ℝ)
    (u : ℝ) (z : E2) : ℝ :=
  coordinateDerivative (fun y => coordinateDerivative (A u) y 0) z 0 -
    ∑ i : Fin 2, Γ z i * coordinateDerivative (A u) z i

theorem coordinateDerivative_zero (z : E2) (i : Fin 2) :
    coordinateDerivative (fun _ : E2 => (0 : ℝ)) z i = 0 := by
  simp (config := {congrConsts := false}) [coordinateDerivative]

/-- Three exact positive radii extract the mixed Killing equation's
coefficients. This is not a sampled approximation. -/
theorem mixed_radial_coefficients (m a b c : ℝ) (hm : m ≠ 0)
    (h : ∀ r : ℝ, 0 < r → r^3*c-r*b+2*m*a=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  norm_num at h1 h2 h3
  have hc : c=0 := by linarith
  have hb : b=0 := by linarith
  have hma : m*a=0 := by nlinarith
  exact ⟨(mul_eq_zero.mp hma).resolve_left hm, hb, hc⟩

theorem quadratic_radial_coefficients (a b c : ℝ)
    (h : ∀ r : ℝ, 0 < r → r^2*c-r*b+a=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  norm_num at h1 h2 h3
  constructor
  · linarith
  constructor <;> linarith

/-- Obtained mathematically by integrating rr, ur, r-angular components
and splitting angular / u-angular equations; see PROOF.md. `Zt` is the
angular metric lowered u derivative of the r-independent angular field Z.
The metric coefficient is the ACTUAL scale-2 stereographic sphere metric.
No field here assumes vanishing time/radial components or invariant readouts.
This system must still be constructed from the actual smooth Killing field.
-/
structure KillingRadialNormalForm (m0 k : ℝ) where
  A : ℝ → E2 → ℝ
  D : ℝ → E2 → ℝ
  Zt : ℝ → E2 → Fin 2 → ℝ
  Γ : E2 → Fin 2 → ℝ
  mixed : ∀ (u : ℝ) (z : E2) (i : Fin 2) (r : ℝ), 0 < r →
    r^3*Zt u z i-r*(coordinateDerivative (A u) z i+
      coordinateDerivative (D u) z i)+
      2*expMass m0 k u*coordinateDerivative (A u) z i=0
  angular00 : ∀ (u : ℝ) (z : E2),
    hessian00 A Γ u z=D u z*C2GlobalSphereVolume.lambda z
  timeTime : ∀ (u : ℝ) (z : E2) (r : ℝ), 0 < r →
    r^3*secondTimeDerivative A u z-
      r^2*(timeDerivative A u z+timeDerivative D u z)+
      r*(A u z*(-k*expMass m0 k u)+
        3*expMass m0 k u*timeDerivative A u z)-expMass m0 k u*D u z=0

theorem normalForm_angular_derivative_zero (m0 k : ℝ) (hm : 0 < m0)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) (i : Fin 2) :
    coordinateDerivative (F.A u) z i=0 := by
  exact (mixed_radial_coefficients _ _ _ _
    (ne_of_gt (expMass_positive m0 k hm u)) (F.mixed u z i)).1

theorem normalForm_D_zero (m0 k : ℝ) (hm : 0 < m0)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) : F.D u z=0 := by
  have hd := normalForm_angular_derivative_zero m0 k hm F
  have hz : (fun y => coordinateDerivative (F.A u) y 0) =
      (fun _ : E2 => (0 : ℝ)) := by funext y; exact hd u y 0
  have hH : hessian00 F.A F.Γ u z=0 := by
    simp (config := {congrConsts := false}) [hessian00, hz, hd, coordinateDerivative_zero]
  have hprod : F.D u z*C2GlobalSphereVolume.lambda z=0 := by
    simpa (config := {congrConsts := false}) only [hH] using (F.angular00 u z).symm
  exact (mul_eq_zero.mp hprod).resolve_right
    (ne_of_gt (C2GlobalSphereVolume.lambda_pos z))

theorem normalForm_D_timeDerivative_zero (m0 k : ℝ) (hm : 0 < m0)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) :
    timeDerivative F.D u z=0 := by
  have hz : (fun v => F.D v z) = (fun _ : ℝ => (0 : ℝ)) := by
    funext v
    exact normalForm_D_zero m0 k hm F v z
  simp (config := {congrConsts := false}) [timeDerivative, hz]

theorem normalForm_A_timeDerivative_zero (m0 k : ℝ) (hm : 0 < m0)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) :
    timeDerivative F.A u z=0 := by
  have hD := normalForm_D_zero m0 k hm F u z
  have hDu := normalForm_D_timeDerivative_zero m0 k hm F u z
  apply (quadratic_radial_coefficients
    (F.A u z*(-k*expMass m0 k u)+
      3*expMass m0 k u*timeDerivative F.A u z)
    (timeDerivative F.A u z) (secondTimeDerivative F.A u z) ?_).2.1
  intro r hr
  have h := F.timeTime u z r hr
  rw [hD, hDu] at h
  have hr0 : r ≠ 0 := ne_of_gt hr
  apply (mul_eq_zero.mp (show r*(r^2*secondTimeDerivative F.A u z-
    r*timeDerivative F.A u z+(F.A u z*(-k*expMass m0 k u)+
      3*expMass m0 k u*timeDerivative F.A u z))=0 by
    nlinarith [h])).resolve_left hr0

theorem normalForm_A_zero (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) : F.A u z=0 := by
  have hAu := normalForm_A_timeDerivative_zero m0 k hm F u z
  have hD := normalForm_D_zero m0 k hm F u z
  have hDu := normalForm_D_timeDerivative_zero m0 k hm F u z
  have h2 : secondTimeDerivative F.A u z=0 := by
    have hf : (fun v => timeDerivative F.A v z) =
        (fun _ : ℝ => (0 : ℝ)) := by
      funext v
      exact normalForm_A_timeDerivative_zero m0 k hm F v z
    simp (config := {congrConsts := false}) [secondTimeDerivative, hf]
  have h := F.timeTime u z 1 (by norm_num)
  rw [hAu, hD, hDu, h2] at h
  have hprod : F.A u z*(-k*expMass m0 k u)=0 := by nlinarith [h]
  exact (mul_eq_zero.mp hprod).resolve_right
    (ne_of_lt (expMass_derivative_negative m0 k hm hk u))

theorem normalForm_radial_zero (m0 k : ℝ) (hm : 0 < m0)
    (F : KillingRadialNormalForm m0 k) (u : ℝ) (z : E2) (r : ℝ) :
    -r*timeDerivative F.A u z+F.D u z=0 := by
  rw [normalForm_A_timeDerivative_zero m0 k hm F u z,
    normalForm_D_zero m0 k hm F u z]
  ring

/-- Native actual-S² metric endpoint for a vector with the normal-form
base components. It requires the unpaid geometric adapter to apply to K. -/
theorem normalForm_outgoing_nonnegative (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (F : KillingRadialNormalForm m0 k) (u r : ℝ) (z : E2) (p : Sphere)
    (Y : Tangent p) :
    0 ≤ outgoing (expMass m0 k) (angles u r,p)
      (angles (F.A u z) (-r*timeDerivative F.A u z+F.D u z),Y)
      (angles (F.A u z) (-r*timeDerivative F.A u z+F.D u z),Y) := by
  rw [normalForm_A_zero m0 k hm hk F u z,
    normalForm_radial_zero m0 k hm F u z r]
  simp (config := {congrConsts := false}) only [outgoing, angles, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, mul_zero, sub_zero, zero_add]
  rw [round_positive]
  positivity

end SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity

end


/-! NEW P5047 CONTINUATION, SOURCE ONLY. The three original delivery files
are immutable. This file begins with the ACTUAL sphere-chart pullback metric
and its standard coordinate Lie derivative, not with the radial normal form.
No compiler/checker invocation has been made by this agent.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped ContDiff Classical BigOperators Topology RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity.Actual
open C2GlobalSphere

abbrev Scalar := ℝ → ℝ → E2 → ℝ
def U (F : Scalar) (u r : ℝ) (z : E2) := deriv (fun t => F t r z) u
def R (F : Scalar) (u r : ℝ) (z : E2) := deriv (fun t => F u t z) r
def S (F : Scalar) (i : Fin 2) (u r : ℝ) (z : E2) :=
  coordinateDerivative (F u r) z i
def coordinatePartial (F : Scalar) (i : Fin 4) (u r : ℝ) (z : E2) : ℝ :=
  ![U F u r z, R F u r z, S F 0 u r z, S F 1 u r z] i
def angularIndex (a : Fin 2) : Fin 4 := a.addNat 2

def positiveDomain : Set (ℝ × (ℝ × E2)) := {x | 0 < x.2.1}
theorem positiveDomain_open : IsOpen positiveDomain :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
def Smooth (F : Scalar) : Prop :=
  ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × E2) => F x.1 x.2.1 x.2.2) positiveDomain

structure Field where
  A : Scalar
  B : Scalar
  Y : Fin 2 → Scalar
  smoothA : Smooth A
  smoothB : Smooth B
  smoothY : ∀ i, Smooth (Y i)

def component (X : Field) (i : Fin 4) : Scalar :=
  fun u r z => ![X.A u r z, X.B u r z, X.Y 0 u r z, X.Y 1 u r z] i

/-- Exact actual stereographic metric coefficients, scale-2 chart.
The subsequent `metric_return` earns the link to the actual S² metric. -/
def metric (m0 k : ℝ) (i j : Fin 4) : Scalar := fun u r z =>
  ![![2*expMass m0 k u/r-1, -1, 0, 0],
    ![-1, 0, 0, 0],
    ![0, 0, r^2*C2GlobalSphereVolume.lambda z, 0],
    ![0, 0, 0, r^2*C2GlobalSphereVolume.lambda z]] i j

theorem metric_return (m0 k : ℝ) (pole : Sphere) (u r : ℝ) (z : E2)
    (i j : Fin 4) :
    metric m0 k i j u r z =
      outgoing (expMass m0 k) (angles u r,(chart pole).symm z)
        (Null.stereoBasis pole z i) (Null.stereoBasis pole z j) := by
  rw [outgoing_null_return]
  change _ = Null.stereoMetricMatrix pole z 0
    (sphericalH (expMass m0 k) (angles u r,(chart pole).symm z)) r (-1) i j
  rw [Null.stereoMetricMatrix_formula]
  have hH : sphericalH (expMass m0 k) (angles u r,(chart pole).symm z)=
      2*expMass m0 k u/r := rfl
  rw [hH]
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric, Null.coefficientArrayQ, angles]

/-- The standard coordinate formula (L_X g)_ij. All derivatives here are
ordinary ACTUAL derivatives of the actual coefficient functions. -/
def lie (m0 k : ℝ) (X : Field) (i j : Fin 4)
    (u r : ℝ) (z : E2) : ℝ :=
  ∑ l : Fin 4, (component X l u r z * coordinatePartial (metric m0 k i j) l u r z +
    metric m0 k l j u r z * coordinatePartial (component X l) i u r z +
    metric m0 k i l u r z * coordinatePartial (component X l) j u r z)

/-- Coordinate characterization of the actual metric Killing equation.
It is not a definition by the desired normal-form identities. -/
def IsKilling (m0 k : ℝ) (X : Field) : Prop :=
  ∀ (u r : ℝ) (z : E2), 0 < r → ∀ i j, lie m0 k X i j u r z=0

theorem partial_const (c : ℝ) (i : Fin 4) (u r : ℝ) (z : E2) :
    coordinatePartial (fun _ _ _ => c) i u r z=0 := by
  fin_cases i <;> simp (config := {congrConsts := false}) [coordinatePartial, U, R, S, coordinateDerivative]

theorem partial_massCoefficient (m0 k : ℝ) (i : Fin 4) (u r : ℝ)
    (hr : 0 < r) (z : E2) :
    coordinatePartial (fun v s _ => 2*expMass m0 k v/s-1) i u r z =
      ![2*(-k*expMass m0 k u)/r, -2*expMass m0 k u/r^2, 0, 0] i := by
  have hu := ((((expMass_derivative m0 k u).const_mul 2).div_const r).sub_const 1).deriv
  have hr' := ((((hasDerivAt_const r (2*expMass m0 k u)).div
    (hasDerivAt_id r) (ne_of_gt hr)).sub_const 1)).deriv
  fin_cases i
  · simpa (config := {congrConsts := false}) [coordinatePartial, U] using hu
  · simpa (config := {congrConsts := false}) [coordinatePartial, R] using hr'
  · simp (config := {congrConsts := false}) [coordinatePartial, S, coordinateDerivative]
  · simp (config := {congrConsts := false}) [coordinatePartial, S, coordinateDerivative]

theorem lambda_differentiable (z : E2) :
    DifferentiableAt ℝ C2GlobalSphereVolume.lambda z := by
  exact stereo_round_coefficient_smooth.differentiable (by simp) z

theorem partial_angularCoefficient (i : Fin 4) (u r : ℝ) (z : E2) :
    coordinatePartial (fun _ s w => s^2*C2GlobalSphereVolume.lambda w) i u r z =
      ![0, 2*r*C2GlobalSphereVolume.lambda z,
        r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 0,
        r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 1] i := by
  fin_cases i
  · simp (config := {congrConsts := false}) [coordinatePartial, U]
  · simpa (config := {congrConsts := false}) [coordinatePartial, R] using (((hasDerivAt_id r).pow 2).mul_const
      (C2GlobalSphereVolume.lambda z)).deriv
  · simp (config := {congrConsts := false}) [coordinatePartial, S, coordinateDerivative,
      fderiv_const_mul (lambda_differentiable z)]
  · simp (config := {congrConsts := false}) [coordinatePartial, S, coordinateDerivative,
      fderiv_const_mul (lambda_differentiable z)]

/-- Matrix of the actual derivative coefficients in each coordinate. -/
def metricPartial (m0 k : ℝ) (l i j : Fin 4) (u r : ℝ) (z : E2) : ℝ :=
  ![![![2*(-k*expMass m0 k u)/r, 0, 0, 0],
        ![0,0,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![-2*expMass m0 k u/r^2,0,0,0], ![0,0,0,0],
        ![0,0,2*r*C2GlobalSphereVolume.lambda z,0],
        ![0,0,0,2*r*C2GlobalSphereVolume.lambda z]],
    ![![0,0,0,0], ![0,0,0,0],
        ![0,0,r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 0,0],
        ![0,0,0,r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 0]],
    ![![0,0,0,0], ![0,0,0,0],
        ![0,0,r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 1,0],
        ![0,0,0,r^2*coordinateDerivative C2GlobalSphereVolume.lambda z 1]]] l i j

theorem metricPartial_return (m0 k : ℝ) (l i j : Fin 4)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    coordinatePartial (metric m0 k i j) l u r z=metricPartial m0 k l i j u r z := by
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) only [metric, metricPartial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
    | exact partial_const (0:ℝ) _ u r z
    | exact partial_const (-1:ℝ) _ u r z
    | exact partial_massCoefficient m0 k _ u r hr z
    | exact partial_angularCoefficient _ u r z

theorem lie_rr (m0 k : ℝ) (X : Field) (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X 1 1 u r z = -2*R X.A u r z := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem lie_ur (m0 k : ℝ) (X : Field) (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X 0 1 u r z =
      -U X.A u r z+(2*expMass m0 k u/r-1)*R X.A u r z-R X.B u r z := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem lie_rS (m0 k : ℝ) (X : Field) (a : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X 1 (angularIndex a) u r z =
      r^2*C2GlobalSphereVolume.lambda z*R (X.Y a) u r z-S X.A a u r z := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  fin_cases a <;> simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem lie_uS (m0 k : ℝ) (X : Field) (a : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X 0 (angularIndex a) u r z =
      r^2*C2GlobalSphereVolume.lambda z*U (X.Y a) u r z+
      (2*expMass m0 k u/r-1)*S X.A a u r z-S X.B a u r z := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  fin_cases a <;> simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem lie_uu (m0 k : ℝ) (X : Field) (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X 0 0 u r z =
      2*X.A u r z*(-k*expMass m0 k u)/r-
      2*expMass m0 k u*X.B u r z/r^2+
      2*(2*expMass m0 k u/r-1)*U X.A u r z-2*U X.B u r z := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem lie_SS (m0 k : ℝ) (X : Field) (a b : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie m0 k X (angularIndex a) (angularIndex b) u r z =
      (if a=b then 2*r*X.B u r z*C2GlobalSphereVolume.lambda z+
        r^2*∑ c : Fin 2, X.Y c u r z*
          coordinateDerivative C2GlobalSphereVolume.lambda z c else 0)+
      r^2*C2GlobalSphereVolume.lambda z*
        (S (X.Y b) a u r z+S (X.Y a) b u r z) := by
  have hA : component X 0 = X.A := rfl
  have hB : component X 1 = X.B := rfl
  have hY0 : component X 2 = X.Y 0 := rfl
  have hY1 : component X 3 = X.Y 1 := rfl
  have hDer (l i j : Fin 4) := metricPartial_return m0 k l i j u r z hr
  unfold lie
  simp_rw (config := {congrConsts := false}) [hDer]
  fin_cases a <;> fin_cases b <;> simp (config := {congrConsts := true})
    [hA, hB, hY0, hY1, component, metricPartial, metric, coordinatePartial, S, angularIndex, Fin.sum_univ_succ]
  <;> ring

theorem smooth_radial_differentiable (F : Scalar) (hF : Smooth F)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => F u t z) r := by
  have h := hF.contDiffAt (positiveDomain_open.mem_nhds (show (u,r,z) ∈ positiveDomain from hr))
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => (u,t,z)) r :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  exact (h.comp r hs).differentiableAt (by simp)

theorem radial_constancy (F : Scalar) (hF : Smooth F)
    (hR : ∀ (u r : ℝ) (z : E2), 0 < r → R F u r z=0)
    (u r : ℝ) (z : E2) (hr : 0 < r) : F u r z=F u 1 z := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (smooth_radial_differentiable F hF u t z ht).differentiableWithinAt)
    (fun t ht => hR u t z ht) hr (by norm_num)

theorem killing_A_radial_derivative_zero (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    R X.A u r z=0 := by
  have h := hK u r z hr 1 1
  rw [lie_rr m0 k X u r z hr] at h
  linarith

theorem killing_A_radially_constant (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    X.A u r z=X.A u 1 z :=
  radial_constancy X.A X.smoothA
    (killing_A_radial_derivative_zero m0 k X hK) u r z hr

theorem killing_A_U_return (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    U X.A u r z=U X.A u 1 z := by
  have hf : (fun t => X.A t r z) = (fun t => X.A t 1 z) := by
    funext t
    exact killing_A_radially_constant m0 k X hK t r z hr
  exact congrArg (fun f : ℝ → ℝ => deriv f u) hf

theorem killing_A_S_return (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (i : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    S X.A i u r z=S X.A i u 1 z := by
  have hf : X.A u r=X.A u 1 := by
    funext w
    exact killing_A_radially_constant m0 k X hK u r w hr
  simp (config := {congrConsts := false}) only [S, hf]

theorem const_on_positive (F : ℝ → ℝ)
    (hF : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ F r)
    (hR : ∀ r : ℝ, 0 < r → deriv F r=0)
    (r : ℝ) (hr : 0 < r) : F r=F 1 := by
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hF t ht).differentiableWithinAt)
    (fun t ht => hR t ht) hr (by norm_num)

def reducedA (X : Field) (u : ℝ) (z : E2) := X.A u 1 z
def reducedD (X : Field) (u : ℝ) (z : E2) := X.B u 1 z+U X.A u 1 z
def reducedZ (X : Field) (i : Fin 2) (u : ℝ) (z : E2) :=
  X.Y i u 1 z+S X.A i u 1 z/C2GlobalSphereVolume.lambda z

theorem killing_B_radial_derivative (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    R X.B u r z = -U X.A u 1 z := by
  have h := hK u r z hr 0 1
  rw [lie_ur m0 k X u r z hr,
    killing_A_radial_derivative_zero m0 k X hK u r z hr,
    killing_A_U_return m0 k X hK u r z hr] at h
  linarith

theorem killing_B_normalForm (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    X.B u r z = -r*timeDerivative (reducedA X) u z+reducedD X u z := by
  let c := U X.A u 1 z
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => X.B u s z+s*c) (R X.B u t z+c) t := by
    simpa (config := {congrConsts := false}) only [one_mul] using
      (smooth_radial_differentiable X.B X.smoothB u t z ht).hasDerivAt.add
        ((hasDerivAt_id t).mul_const c)
  have hc := const_on_positive (fun t => X.B u t z+t*c)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv, killing_B_radial_derivative m0 k X hK u t z ht]; ring)
    r hr
  change X.B u r z = -r*c+(X.B u 1 z+c)
  dsimp at hc
  linarith

theorem killing_Y_radial_derivative (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (i : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    R (X.Y i) u r z = S X.A i u 1 z/(r^2*C2GlobalSphereVolume.lambda z) := by
  have h := hK u r z hr 1 (angularIndex i)
  rw [lie_rS m0 k X i u r z hr,
    killing_A_S_return m0 k X hK i u r z hr] at h
  have hn : r^2*C2GlobalSphereVolume.lambda z ≠ 0 :=
    ne_of_gt (mul_pos (sq_pos_of_pos hr) (C2GlobalSphereVolume.lambda_pos z))
  apply (eq_div_iff hn).mpr
  nlinarith [h]

theorem killing_Y_normalForm (m0 k : ℝ) (X : Field)
    (hK : IsKilling m0 k X) (i : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    X.Y i u r z = reducedZ X i u z-
      coordinateDerivative (reducedA X u) z i/(r*C2GlobalSphereVolume.lambda z) := by
  let c := S X.A i u 1 z/C2GlobalSphereVolume.lambda z
  have hl : C2GlobalSphereVolume.lambda z ≠ 0 :=
    ne_of_gt (C2GlobalSphereVolume.lambda_pos z)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => X.Y i u s z+c/s)
        (R (X.Y i) u t z-c/t^2) t := by
    convert (smooth_radial_differentiable (X.Y i) (X.smoothY i) u t z ht).hasDerivAt.add
      ((hasDerivAt_const t c).div (hasDerivAt_id t) (ne_of_gt ht)) using 1 <;>
      dsimp only [R, id_eq] <;> field_simp [ne_of_gt ht] <;> ring
  have hc := const_on_positive (fun t => X.Y i u t z+c/t)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by
      rw [(hd t ht).deriv, killing_Y_radial_derivative m0 k X hK i u t z ht]
      dsimp [c]
      field_simp [ne_of_gt ht, hl]
      <;> ring)
    r hr
  change X.Y i u r z = X.Y i u 1 z+S X.A i u 1 z/C2GlobalSphereVolume.lambda z-
    S X.A i u 1 z/(r*C2GlobalSphereVolume.lambda z)
  dsimp only [c] at hc
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hr0, hl] at hc ⊢
  <;> nlinarith [hc]

theorem smooth_fixed_radius (F : Scalar) (hF : Smooth F) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x : ℝ × E2 => F x.1 r x.2) := by
  have hm : ContDiff ℝ ∞ (fun x : ℝ × E2 => (x.1,r,x.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  exact hF.comp_contDiff hm (fun _ => hr)

theorem reducedA_smooth (X : Field) :
    ContDiff ℝ ∞ (fun x : ℝ × E2 => reducedA X x.1 x.2) :=
  smooth_fixed_radius X.A X.smoothA 1 (by norm_num)

/- Generic scalar calculus, independent of the metric or Killing target. -/
abbrev Joint := ℝ × E2
def vU : Joint := (1,0)
def vS (i : Fin 2) : Joint := (0,coordinateVector i)
def JD (F : Joint → ℝ) (v : Joint) (x : Joint) := fderiv ℝ F x v

theorem JD_smooth (F : Joint → ℝ) (hF : ContDiff ℝ ∞ F) (v : Joint) :
    ContDiff ℝ ∞ (JD F v) :=
  (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem timeSlice_JD (F : Joint → ℝ) (u : ℝ) (z : E2)
    (hF : DifferentiableAt ℝ F (u,z)) :
    deriv (fun t => F (t,z)) u=JD F vU (u,z) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u z))).deriv

theorem sphereSlice_JD (F : Joint → ℝ) (u : ℝ) (z : E2)
    (hF : DifferentiableAt ℝ F (u,z)) (i : Fin 2) :
    coordinateDerivative (fun w => F (u,w)) z i=JD F (vS i) (u,z) := by
  have h := hF.hasFDerivAt.comp z
    ((hasFDerivAt_const u z).prodMk (hasFDerivAt_id z))
  exact congrArg (fun L : E2 →L[ℝ] ℝ => L (coordinateVector i)) h.fderiv

theorem JD_iterated (F : Joint → ℝ) (hF : ContDiff ℝ ∞ F)
    (v w : Joint) (x : Joint) :
    JD (JD F v) w x=fderiv ℝ (fderiv ℝ F) x w v := by
  unfold JD
  rw [fderiv_clm_apply
    ((hF.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp (config := {congrConsts := false})

theorem JD_commute (F : Joint → ℝ) (hF : ContDiff ℝ ∞ F)
    (v w : Joint) (x : Joint) : JD (JD F v) w x=JD (JD F w) v x := by
  rw [JD_iterated F hF v w x, JD_iterated F hF w v x]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))) w v

theorem timeDerivative_smooth (a : ℝ → E2 → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) :
    ContDiff ℝ ∞ (Function.uncurry (timeDerivative a)) := by
  have he : Function.uncurry (timeDerivative a)=JD (Function.uncurry a) vU := by
    funext x
    exact timeSlice_JD (Function.uncurry a) x.1 x.2 (ha.differentiable (by simp) x)
  rw [he]
  exact JD_smooth _ ha _

theorem sphereDerivative_smooth (a : ℝ → E2 → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : Joint => coordinateDerivative (a x.1) x.2 i) := by
  have he : (fun x : Joint => coordinateDerivative (a x.1) x.2 i)=
      JD (Function.uncurry a) (vS i) := by
    funext x
    exact sphereSlice_JD (Function.uncurry a) x.1 x.2
      (ha.differentiable (by simp) x) i
  rw [he]
  exact JD_smooth _ ha _

/-- Schwarz equality is earned from ordinary smoothness, not supplied
as a Killing-specific identity. -/
theorem mixed_time_sphere (a : ℝ → E2 → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (u : ℝ) (z : E2) (i : Fin 2) :
    coordinateDerivative (timeDerivative a u) z i=
      deriv (fun t => coordinateDerivative (a t) z i) u := by
  have hu : timeDerivative a u=
      (fun w => JD (Function.uncurry a) vU (u,w)) := by
    funext w
    exact timeSlice_JD (Function.uncurry a) u w
      (ha.differentiable (by simp) (u,w))
  have hs : (fun t => coordinateDerivative (a t) z i)=
      (fun t => JD (Function.uncurry a) (vS i) (t,z)) := by
    funext t
    exact sphereSlice_JD (Function.uncurry a) t z
      (ha.differentiable (by simp) (t,z)) i
  rw [hu, hs,
    sphereSlice_JD _ u z ((JD_smooth _ ha vU).differentiable (by simp) (u,z)) i,
    timeSlice_JD _ u z ((JD_smooth _ ha (vS i)).differentiable (by simp) (u,z))]
  exact JD_commute _ ha vU (vS i) (u,z)

theorem slice_time_differentiable (a : ℝ → E2 → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (u : ℝ) (z : E2) :
    DifferentiableAt ℝ (fun t => a t z) u := by
  exact ((ha.contDiffAt).comp u
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

theorem slice_sphere_differentiable (a : ℝ → E2 → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (u : ℝ) (z : E2) :
    DifferentiableAt ℝ (a u) z := by
  exact ((ha.contDiffAt).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

theorem reducedD_smooth (X : Field) :
    ContDiff ℝ ∞ (Function.uncurry (reducedD X)) := by
  exact (smooth_fixed_radius X.B X.smoothB 1 (by norm_num)).add
    (timeDerivative_smooth (reducedA X) (reducedA_smooth X))

theorem reducedZ_smooth (X : Field) (i : Fin 2) :
    ContDiff ℝ ∞ (Function.uncurry (reducedZ X i)) := by
  have hl : ContDiff ℝ ∞ (fun x : Joint => C2GlobalSphereVolume.lambda x.2) :=
    stereo_round_coefficient_smooth.comp contDiff_snd
  exact (smooth_fixed_radius (X.Y i) (X.smoothY i) 1 (by norm_num)).add
    ((sphereDerivative_smooth (reducedA X) (reducedA_smooth X) i).div hl
      (fun x => ne_of_gt (C2GlobalSphereVolume.lambda_pos x.2)))

theorem killing_B_S_return (m0 k : ℝ) (X : Field) (hK : IsKilling m0 k X)
    (i : Fin 2) (u r : ℝ) (z : E2) (hr : 0 < r) :
    S X.B i u r z = -r*coordinateDerivative (timeDerivative (reducedA X) u) z i+
      coordinateDerivative (reducedD X u) z i := by
  have hf : X.B u r = (fun w => -r*timeDerivative (reducedA X) u w+reducedD X u w) := by
    funext w
    exact killing_B_normalForm m0 k X hK u r w hr
  have ha := slice_sphere_differentiable (timeDerivative (reducedA X))
    (timeDerivative_smooth _ (reducedA_smooth X)) u z
  have hd := slice_sphere_differentiable (reducedD X) (reducedD_smooth X) u z
  rw [S, hf, coordinateDerivative, fderiv_fun_add (ha.const_mul (-r)) hd,
    fderiv_const_mul ha (-r)]
  simp (config := {congrConsts := false}) [coordinateDerivative, smul_eq_mul]

theorem killing_B_U_return (m0 k : ℝ) (X : Field) (hK : IsKilling m0 k X)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    U X.B u r z = -r*secondTimeDerivative (reducedA X) u z+
      timeDerivative (reducedD X) u z := by
  have hf : (fun t => X.B t r z) =
      (fun t => -r*timeDerivative (reducedA X) t z+reducedD X t z) := by
    funext t
    exact killing_B_normalForm m0 k X hK t r z hr
  have ha := slice_time_differentiable (timeDerivative (reducedA X))
    (timeDerivative_smooth _ (reducedA_smooth X)) u z
  have hd := slice_time_differentiable (reducedD X) (reducedD_smooth X) u z
  rw [U, hf]
  exact ((ha.hasDerivAt.const_mul (-r)).add hd.hasDerivAt).deriv

theorem killing_Y_U_return (m0 k : ℝ) (X : Field) (hK : IsKilling m0 k X)
    (i : Fin 2) (u r : ℝ) (z : E2) (hr : 0 < r) :
    U (X.Y i) u r z = timeDerivative (reducedZ X i) u z-
      coordinateDerivative (timeDerivative (reducedA X) u) z i/
        (r*C2GlobalSphereVolume.lambda z) := by
  have hf : (fun t => X.Y i t r z) = (fun t => reducedZ X i t z-
      coordinateDerivative (reducedA X t) z i/(r*C2GlobalSphereVolume.lambda z)) := by
    funext t
    exact killing_Y_normalForm m0 k X hK i t r z hr
  have hz := slice_time_differentiable (reducedZ X i) (reducedZ_smooth X i) u z
  have ha := slice_time_differentiable
    (fun t w => coordinateDerivative (reducedA X t) w i)
    (sphereDerivative_smooth (reducedA X) (reducedA_smooth X) i) u z
  rw [U, hf]
  have hd := (hz.hasDerivAt.sub (ha.hasDerivAt.div_const
    (r*C2GlobalSphereVolume.lambda z))).deriv
  rw [← mixed_time_sphere (reducedA X) (reducedA_smooth X) u z i] at hd
  exact hd

theorem killing_mixed_polynomial (m0 k : ℝ) (X : Field) (hK : IsKilling m0 k X)
    (u : ℝ) (z : E2) (i : Fin 2) (r : ℝ) (hr : 0 < r) :
    r^3*(C2GlobalSphereVolume.lambda z*timeDerivative (reducedZ X i) u z)-
      r*(coordinateDerivative (reducedA X u) z i+coordinateDerivative (reducedD X u) z i)+
      2*expMass m0 k u*coordinateDerivative (reducedA X u) z i=0 := by
  have h := hK u r z hr 0 (angularIndex i)
  rw [lie_uS m0 k X i u r z hr,
    killing_Y_U_return m0 k X hK i u r z hr,
    killing_A_S_return m0 k X hK i u r z hr,
    killing_B_S_return m0 k X hK i u r z hr] at h
  change r^2*C2GlobalSphereVolume.lambda z*
    (timeDerivative (reducedZ X i) u z-
      coordinateDerivative (timeDerivative (reducedA X) u) z i/(r*C2GlobalSphereVolume.lambda z))+
    (2*expMass m0 k u/r-1)*coordinateDerivative (reducedA X u) z i-
    (-r*coordinateDerivative (timeDerivative (reducedA X) u) z i+
      coordinateDerivative (reducedD X u) z i)=0 at h
  calc
    _ = r*(r^2*C2GlobalSphereVolume.lambda z*
      (timeDerivative (reducedZ X i) u z-
        coordinateDerivative (timeDerivative (reducedA X) u) z i/(r*C2GlobalSphereVolume.lambda z))+
      (2*expMass m0 k u/r-1)*coordinateDerivative (reducedA X u) z i-
      (-r*coordinateDerivative (timeDerivative (reducedA X) u) z i+
        coordinateDerivative (reducedD X u) z i)) := by
          field_simp [ne_of_gt hr, ne_of_gt (C2GlobalSphereVolume.lambda_pos z)]
          <;> ring
    _ = 0 := by rw [h, mul_zero]

theorem killing_A_S_zero (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) (i : Fin 2) :
    coordinateDerivative (reducedA X u) z i=0 := by
  exact (mixed_radial_coefficients _ _ _ _
    (ne_of_gt (expMass_positive m0 k hm u))
    (killing_mixed_polynomial m0 k X hK u z i)).1

theorem killing_Y_radially_constant (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (i : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) : X.Y i u r z=X.Y i u 1 z := by
  rw [killing_Y_normalForm m0 k X hK i u r z hr,
    killing_A_S_zero m0 k hm X hK u z i]
  have ha : S X.A i u 1 z=0 := killing_A_S_zero m0 k hm X hK u z i
  simp (config := {congrConsts := false}) [reducedZ, ha]

theorem killing_Y_S_radial_return (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (i j : Fin 2)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    S (X.Y i) j u r z=S (X.Y i) j u 1 z := by
  have hf : X.Y i u r=X.Y i u 1 := by
    funext w
    exact killing_Y_radially_constant m0 k hm X hK i u r w hr
  simp (config := {congrConsts := false}) only [S, hf]

theorem killing_D_zero (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) : reducedD X u z=0 := by
  have h (r : ℝ) (hr : 0 < r) := hK u r z hr (angularIndex 0) (angularIndex 0)
  have he (r : ℝ) (hr : 0 < r) :
      2*r*(-r*timeDerivative (reducedA X) u z+reducedD X u z)*C2GlobalSphereVolume.lambda z+
      r^2*(∑ c : Fin 2, X.Y c u 1 z*coordinateDerivative C2GlobalSphereVolume.lambda z c)+
      r^2*C2GlobalSphereVolume.lambda z*(2*S (X.Y 0) 0 u 1 z)=0 := by
    have hh := h r hr
    rw [lie_SS m0 k X 0 0 u r z hr,
      killing_B_normalForm m0 k X hK u r z hr] at hh
    simp (config := {congrConsts := false}) only [ite_true] at hh
    have hy (c : Fin 2) := killing_Y_radially_constant m0 k hm X hK c u r z hr
    simpa (config := {congrConsts := false}) only [hy,
      killing_Y_S_radial_return m0 k hm X hK 0 0 u r z hr, two_mul] using hh
  have h1 := he 1 (by norm_num)
  have h2 := he 2 (by norm_num)
  have hd : reducedD X u z*C2GlobalSphereVolume.lambda z=0 := by
    norm_num at h1 h2
    nlinarith [h1,h2]
  exact (mul_eq_zero.mp hd).resolve_right (ne_of_gt (C2GlobalSphereVolume.lambda_pos z))

theorem killing_D_U_zero (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) :
    timeDerivative (reducedD X) u z=0 := by
  have hf : (fun t => reducedD X t z)=(fun _ : ℝ => (0:ℝ)) := by
    funext t
    exact killing_D_zero m0 k hm X hK t z
  simp (config := {congrConsts := false}) [timeDerivative, hf]

theorem killing_time_polynomial (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) (r : ℝ) (hr : 0 < r) :
    r^2*secondTimeDerivative (reducedA X) u z-r*timeDerivative (reducedA X) u z+
      (reducedA X u z*(-k*expMass m0 k u)+
        3*expMass m0 k u*timeDerivative (reducedA X) u z)=0 := by
  have h := hK u r z hr 0 0
  rw [lie_uu m0 k X u r z hr,
    killing_A_radially_constant m0 k X hK u r z hr,
    killing_A_U_return m0 k X hK u r z hr,
    killing_B_normalForm m0 k X hK u r z hr,
    killing_B_U_return m0 k X hK u r z hr,
    killing_D_zero m0 k hm X hK u z,
    killing_D_U_zero m0 k hm X hK u z] at h
  change 2*reducedA X u z*(-k*expMass m0 k u)/r-
    2*expMass m0 k u*(-r*timeDerivative (reducedA X) u z+0)/r^2+
    2*(2*expMass m0 k u/r-1)*timeDerivative (reducedA X) u z-
    2*(-r*secondTimeDerivative (reducedA X) u z+0)=0 at h
  calc
    _ = (r/2)*(2*reducedA X u z*(-k*expMass m0 k u)/r-
      2*expMass m0 k u*(-r*timeDerivative (reducedA X) u z+0)/r^2+
      2*(2*expMass m0 k u/r-1)*timeDerivative (reducedA X) u z-
      2*(-r*secondTimeDerivative (reducedA X) u z+0)) := by
        field_simp [ne_of_gt hr]
        <;> ring
    _ = 0 := by rw [h, mul_zero]

theorem killing_A_U_zero (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) :
    timeDerivative (reducedA X) u z=0 :=
  (quadratic_radial_coefficients _ _ _ (killing_time_polynomial m0 k hm X hK u z)).2.1

theorem killing_A_zero (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) : reducedA X u z=0 := by
  have h := (quadratic_radial_coefficients _ _ _
    (killing_time_polynomial m0 k hm X hK u z)).1
  rw [killing_A_U_zero m0 k hm X hK u z] at h
  have hp : reducedA X u z*(-k*expMass m0 k u)=0 := by simpa (config := {congrConsts := false}) using h
  exact (mul_eq_zero.mp hp).resolve_right
    (ne_of_lt (expMass_derivative_negative m0 k hm hk u))

/-- Every actual coordinate Killing field has vanishing u/r components.
Only the standard smooth-field Killing equation is supplied as input. -/
theorem killing_base_components_zero (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (X : Field) (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    X.A u r z=0 ∧ X.B u r z=0 := by
  constructor
  · rw [killing_A_radially_constant m0 k X hK u r z hr]
    exact killing_A_zero m0 k hm hk X hK u z
  · rw [killing_B_normalForm m0 k X hK u r z hr,
      killing_A_U_zero m0 k hm X hK u z,
      killing_D_zero m0 k hm X hK u z]
    ring

/-- The usual conformal Γ^i_00 coordinate formula. Its identification
with a connection is not consumed: the derived gradient is already zero,
so the constructor's Hessian identity holds for every choice of Γ. -/
def sphereGamma00 (z : E2) (i : Fin 2) : ℝ :=
  if i=0 then coordinateDerivative C2GlobalSphereVolume.lambda z 0/
      (2*C2GlobalSphereVolume.lambda z)
  else -coordinateDerivative C2GlobalSphereVolume.lambda z 1/
      (2*C2GlobalSphereVolume.lambda z)

/-- The previously unpaid constructor, now based on the actual metric
Killing equation; global r>0 fields are the exact scope of this source. -/
def normalFormOfActualKilling (m0 k : ℝ) (hm : 0 < m0)
    (X : Field) (hK : IsKilling m0 k X) : KillingRadialNormalForm m0 k where
  A := reducedA X
  D := reducedD X
  Zt := fun u z i => C2GlobalSphereVolume.lambda z*timeDerivative (reducedZ X i) u z
  Γ := sphereGamma00
  mixed := killing_mixed_polynomial m0 k X hK
  angular00 := by
    intro u z
    have hz : (fun w => coordinateDerivative (reducedA X u) w 0)=
        (fun _ : E2 => (0:ℝ)) := by
      funext w
      exact killing_A_S_zero m0 k hm X hK u w 0
    simp (config := {congrConsts := false}) [hessian00, hz, coordinateDerivative_zero,
      killing_A_S_zero m0 k hm X hK, killing_D_zero m0 k hm X hK]
  timeTime := by
    intro u z r hr
    have h := killing_time_polynomial m0 k hm X hK u z r hr
    rw [killing_D_zero m0 k hm X hK u z,
      killing_D_U_zero m0 k hm X hK u z]
    linear_combination r*h

/-- A native field, with the actual product and full-sphere tangent carrier.
No regularity is demanded outside r>0. -/
abbrev NativeField := (x : Space) → C2GlobalSphere.Fiber x

def nativeA (K : NativeField) (pole : Sphere) : Scalar := fun u r z =>
  (K (angles u r,(chart pole).symm z)).1 0
def nativeB (K : NativeField) (pole : Sphere) : Scalar := fun u r z =>
  (K (angles u r,(chart pole).symm z)).1 1
def nativeY (K : NativeField) (pole : Sphere) (i : Fin 2) : Scalar := fun u r z =>
  ((inverseTangentEquiv pole z).symm (K (angles u r,(chart pole).symm z)).2) i

/-- Native coordinate components reconstruct the SAME actual field via
the actual inverse sphere-chart derivative, not a replacement vector. -/
theorem native_chart_return (K : NativeField) (pole : Sphere)
    (u r : ℝ) (z : E2) :
    (angles (nativeA K pole u r z) (nativeB K pole u r z),
      inverseTangentMap pole z
        (angles (nativeY K pole 0 u r z) (nativeY K pole 1 u r z)))=
      K (angles u r,(chart pole).symm z) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · change inverseTangentEquiv pole z
      (angles (((inverseTangentEquiv pole z).symm
        (K (angles u r,(chart pole).symm z)).2) 0)
        (((inverseTangentEquiv pole z).symm
          (K (angles u r,(chart pole).symm z)).2) 1)) = _
    have he (w : E2) : angles (w 0) (w 1)=w := by
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact (inverseTangentEquiv pole z).apply_symm_apply _

/-- Standard coordinate smoothness in the actual sphere atlas, computed
from K via the actual inverse chart tangent equivalence. It is an ordinary
smoothness condition; it contains no Killing or nonstationarity conclusion. -/
structure NativeSmooth (K : NativeField) : Prop where
  A : ∀ pole : Sphere, Smooth (nativeA K pole)
  B : ∀ pole : Sphere, Smooth (nativeB K pole)
  Y : ∀ (pole : Sphere) (i : Fin 2), Smooth (nativeY K pole i)

def nativeChartField (K : NativeField) (h : NativeSmooth K) (pole : Sphere) : Field where
  A := nativeA K pole
  B := nativeB K pole
  Y := nativeY K pole
  smoothA := h.A pole
  smoothB := h.B pole
  smoothY := h.Y pole

/-- Coordinate definition of the actual native Killing equation. The
metric is earned by metric_return; components are computed from K itself.
No radius/mass invariance or radial-normal-form equation is assumed. -/
def NativeKilling (m0 k : ℝ) (K : NativeField) (h : NativeSmooth K) : Prop :=
  ∀ pole : Sphere, IsKilling m0 k (nativeChartField K h pole)

theorem native_base_zero_in_chart (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeKilling m0 k K hS)
    (x : Space) (hx : x∈domain) (pole : Sphere) (hp : x.2∈(chart pole).source) :
    (K x).1 0=0 ∧ (K x).1 1=0 := by
  let z := chart pole x.2
  have hs : (chart pole).symm z=x.2 := (chart pole).left_inv hp
  have he : (angles (x.1 0) (x.1 1),(chart pole).symm z)=x := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · exact hs
  have h := killing_base_components_zero m0 k hm hk
    (nativeChartField K hS pole) (hK pole) (x.1 0) (x.1 1) z hx
  change (K (angles (x.1 0) (x.1 1),(chart pole).symm z)).1 0=0 ∧
    (K (angles (x.1 0) (x.1 1),(chart pole).symm z)).1 1=0 at h
  rwa [he] at h

/-- Actual entire-S² application, including both poles. -/
theorem native_base_components_zero (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeKilling m0 k K hS)
    (x : Space) (hx : x∈domain) : (K x).1 0=0 ∧ (K x).1 1=0 := by
  rcases two_chart_cover x.2 with hn | hs
  · exact native_base_zero_in_chart m0 k hm hk K hS hK x hx north hn
  · exact native_base_zero_in_chart m0 k hm hk K hS hK x hx south hs

theorem native_killing_nonnegative (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeKilling m0 k K hS)
    (x : Space) (hx : x∈domain) :
    0 ≤ outgoing (expMass m0 k) x (K x) (K x) := by
  obtain ⟨h0,h1⟩ := native_base_components_zero m0 k hm hk K hS hK x hx
  simp (config := {congrConsts := false}) only [outgoing, h0, h1, zero_mul, mul_zero, sub_zero, zero_add]
  rw [round_positive]
  positivity

/-- Every field on the ACTUAL positive-r target has an arbitrary zero
extension; its values or smoothness at nonpositive r are never consumed. -/
def extendTargetField (K : (x : Target) → C2GlobalSphere.Fiber (x : Space)) : NativeField :=
  fun x => if hx : x∈domain then K ⟨x,hx⟩ else 0

theorem extendTargetField_return (K : (x : Target) → C2GlobalSphere.Fiber (x : Space)) (x : Target) :
    extendTargetField K (x : Space)=K x := by
  simp (config := {congrConsts := false}) [extendTargetField, x.property]

theorem target_killing_base_components_zero (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (K : (x : Target) → C2GlobalSphere.Fiber (x : Space))
    (hS : NativeSmooth (extendTargetField K))
    (hK : NativeKilling m0 k (extendTargetField K) hS) (x : Target) :
    (K x).1 0=0 ∧ (K x).1 1=0 := by
  have h := native_base_components_zero m0 k hm hk (extendTargetField K) hS hK
    (x : Space) x.property
  rwa [extendTargetField_return] at h

/-- Final global actual-carrier endpoint. These are standard smoothness
and Killing conditions in the actual coordinate atlas, not a supplied
normal form. SOURCE ONLY, pending root compiler and axiom qualification. -/
theorem target_killing_never_timelike (m0 k : ℝ) (hm : 0 < m0) (hk : 0 < k)
    (K : (x : Target) → C2GlobalSphere.Fiber (x : Space))
    (hS : NativeSmooth (extendTargetField K))
    (hK : NativeKilling m0 k (extendTargetField K) hS) (x : Target) :
    ¬ outgoing (expMass m0 k) (x : Space) (K x) (K x)<0 := by
  have h := native_killing_nonnegative m0 k hm hk (extendTargetField K) hS hK
    (x : Space) x.property
  rw [extendTargetField_return] at h
  exact not_lt.mpr h

end SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity.Actual

end
