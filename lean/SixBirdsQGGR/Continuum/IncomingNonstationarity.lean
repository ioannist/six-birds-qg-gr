import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.C2OutgoingNonstationarity
import SixBirdsQGGR.Continuum.EvaporatingConformalEnd

/-! P6039 SOURCE ONLY / UNCOMPILED / UNACCEPTED.

Original V2.C2.FAMILY, incoming native physicalMetric, all real v, r>0,
entire S². The input is the usual coordinate Lie derivative of the SAME
metric in its actual atlas. No radial normal form, curvature preservation,
area preservation, spherical symmetry of K, or target conclusion is assumed.

Time reflection changes BOTH the cross sign and the exponential rate.
The accepted outgoing radial elimination is reused at rate -κ; its last
cancellation is extended here from positive rate to nonzero rate.
ROOT owns the only compiler lane. No compiler was run for this delivery.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped ContDiff Classical BigOperators Topology RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity.Actual.Incoming
open C2GlobalSphere

/-! The accepted outgoing proof needs no sign of k before its final
nonzero-factor cancellation. Reuse its actual-PDE polynomial, not a
normal-form hypothesis and not its positive-rate endpoint across signs. -/
theorem killing_A_zero_nonzero_rate (m0 k : ℝ) (hm : 0 < m0) (hk : k ≠ 0)
    (X : Field) (hK : IsKilling m0 k X) (u : ℝ) (z : E2) :
    reducedA X u z = 0 := by
  have h := (quadratic_radial_coefficients _ _ _
    (killing_time_polynomial m0 k hm X hK u z)).1
  rw [killing_A_U_zero m0 k hm X hK u z] at h
  have hp : reducedA X u z * (-k * expMass m0 k u) = 0 := by
    simpa (config := {congrConsts := false}) using h
  exact (mul_eq_zero.mp hp).resolve_right
    (mul_ne_zero (neg_ne_zero.mpr hk) (ne_of_gt (expMass_positive m0 k hm u)))

theorem killing_base_zero_nonzero_rate (m0 k : ℝ) (hm : 0 < m0) (hk : k ≠ 0)
    (X : Field) (hK : IsKilling m0 k X) (u r : ℝ) (z : E2) (hr : 0 < r) :
    X.A u r z = 0 ∧ X.B u r z = 0 := by
  constructor
  · rw [killing_A_radially_constant m0 k X hK u r z hr]
    exact killing_A_zero_nonzero_rate m0 k hm hk X hK u z
  · rw [killing_B_normalForm m0 k X hK u r z hr,
      killing_A_U_zero m0 k hm X hK u z, killing_D_zero m0 k hm X hK u z]
    ring

def reflectionSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem reflectionSign_mul_self (i : Fin 4) : reflectionSign i * reflectionSign i = 1 := by
  unfold reflectionSign
  split <;> norm_num

def reflectScalar (c : ℝ) (F : Scalar) : Scalar := fun u r z => c * F (-u) r z

theorem reflectScalar_smooth (c : ℝ) (F : Scalar) (hF : Smooth F) :
    Smooth (reflectScalar c F) := by
  have hm : ContDiff ℝ ∞ (fun x : ℝ × (ℝ × E2) => (-x.1, x.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  have hc := hF.comp hm.contDiffOn (show MapsTo (fun x : ℝ × (ℝ × E2) =>
    (-x.1, x.2)) positiveDomain positiveDomain from fun _ hx => hx)
  exact contDiffOn_const.mul hc

theorem smooth_time_differentiable (F : Scalar) (hF : Smooth F)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => F t r z) u := by
  have h := hF.contDiffAt (positiveDomain_open.mem_nhds
    (show (u,r,z) ∈ positiveDomain from hr))
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => (t,r,z)) u :=
    contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  exact (h.comp u hs).differentiableAt (by simp)

theorem smooth_sphere_differentiable (F : Scalar) (hF : Smooth F)
    (u r : ℝ) (z : E2) (hr : 0 < r) : DifferentiableAt ℝ (F u r) z := by
  have h := hF.contDiffAt (positiveDomain_open.mem_nhds
    (show (u,r,z) ∈ positiveDomain from hr))
  have hs : ContDiffAt ℝ ∞ (fun w : E2 => (u,r,w)) z :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.comp z hs).differentiableAt (by simp)

/-- Ordinary chain rule for ALL actual coordinate derivatives.
The factor c is the transformed vector-component sign; reflectionSign i
is the derivative-coordinate sign. Regularity is only used at r>0. -/
theorem coordinatePartial_reflect (c : ℝ) (F : Scalar) (hF : Smooth F)
    (i : Fin 4) (u r : ℝ) (z : E2) (hr : 0 < r) :
    coordinatePartial (reflectScalar c F) i u r z =
      c * reflectionSign i * coordinatePartial F i (-u) r z := by
  fin_cases i
  · have hd := ((smooth_time_differentiable F hF (-u) r z hr).hasDerivAt.comp u
      (hasDerivAt_id u).neg).const_mul c
    simpa (config := {congrConsts := false}) [coordinatePartial, reflectScalar, U,
      reflectionSign, Function.comp_def, mul_assoc] using hd.deriv
  · have hd := (smooth_radial_differentiable F hF (-u) r z hr).hasDerivAt.const_mul c
    simpa (config := {congrConsts := false}) [coordinatePartial, reflectScalar, R,
      reflectionSign] using hd.deriv
  · simp (config := {congrConsts := false}) [coordinatePartial, reflectScalar, S,
      reflectionSign, coordinateDerivative,
      fderiv_const_mul (smooth_sphere_differentiable F hF (-u) r z hr), smul_eq_mul]
    change (fderiv ℝ (fun w : E2 => c * F (-u) r w) z) (coordinateVector 0) =
      c * (fderiv ℝ (F (-u) r) z) (coordinateVector 0)
    rw [fderiv_const_mul (smooth_sphere_differentiable F hF (-u) r z hr)]
    rfl
  · simp (config := {congrConsts := false}) [coordinatePartial, reflectScalar, S,
      reflectionSign, coordinateDerivative,
      fderiv_const_mul (smooth_sphere_differentiable F hF (-u) r z hr), smul_eq_mul]
    change (fderiv ℝ (fun w : E2 => c * F (-u) r w) z) (coordinateVector 1) =
      c * (fderiv ℝ (F (-u) r) z) (coordinateVector 1)
    rw [fderiv_const_mul (smooth_sphere_differentiable F hF (-u) r z hr)]
    rfl

def reflectField (X : Field) : Field where
  A := reflectScalar (-1) X.A
  B := reflectScalar 1 X.B
  Y := fun i => reflectScalar 1 (X.Y i)
  smoothA := reflectScalar_smooth (-1) X.A X.smoothA
  smoothB := reflectScalar_smooth 1 X.B X.smoothB
  smoothY := fun i => reflectScalar_smooth 1 (X.Y i) (X.smoothY i)

theorem component_smooth (X : Field) (i : Fin 4) : Smooth (component X i) := by
  fin_cases i
  · exact X.smoothA
  · exact X.smoothB
  · exact X.smoothY 0
  · exact X.smoothY 1

theorem component_reflect (X : Field) (i : Fin 4) :
    component (reflectField X) i = reflectScalar (reflectionSign i) (component X i) := by
  fin_cases i <;> rfl

theorem component_reflect_value (X : Field) (i : Fin 4) (u r : ℝ) (z : E2) :
    component (reflectField X) i u r z = reflectionSign i * component X i (-u) r z := by
  rw [component_reflect]
  rfl

theorem coordinatePartial_reflect_component (X : Field) (l i : Fin 4)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    coordinatePartial (component (reflectField X) l) i u r z =
      reflectionSign l * reflectionSign i * coordinatePartial (component X l) i (-u) r z := by
  rw [component_reflect]
  exact coordinatePartial_reflect (reflectionSign l) (component X l)
    (component_smooth X l) i u r z hr

/-- Literal incoming(+1) stereographic coefficient matrix. -/
def incomingMetric (μ κ : ℝ) (i j : Fin 4) : Scalar := fun v r z =>
  ![![2*expMass μ κ v/r-1, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, r^2*C2GlobalSphereVolume.lambda z, 0],
    ![0, 0, 0, r^2*C2GlobalSphereVolume.lambda z]] i j

/-- The +1 matrix is the SAME actual native physicalMetric, with its
actual sphere-chart derivative and its ORIGINAL mass history. -/
theorem incomingMetric_return (μ κ : ℝ) (pole : Sphere) (v r : ℝ) (z : E2)
    (i j : Fin 4) :
    incomingMetric μ κ i j v r z =
      C2EvaporatingConformalEnd.physicalMetric μ κ (angles v r,(chart pole).symm z)
        (Null.stereoBasis pole z i) (Null.stereoBasis pole z j) := by
  rw [C2EvaporatingConformalEnd.physicalMetric_signedNative]
  change _ = Null.stereoMetricMatrix pole z 0
    (sphericalH (C2EvaporatingConformalEnd.mass μ κ) (angles v r,(chart pole).symm z)) r 1 i j
  rw [Null.stereoMetricMatrix_formula]
  have hH : sphericalH (C2EvaporatingConformalEnd.mass μ κ) (angles v r,(chart pole).symm z) =
      2*expMass μ κ v/r := rfl
  rw [hH]
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [incomingMetric, Null.coefficientArrayQ, angles]

def incomingLie (μ κ : ℝ) (X : Field) (i j : Fin 4)
    (v r : ℝ) (z : E2) : ℝ :=
  ∑ l : Fin 4, (component X l v r z * coordinatePartial (incomingMetric μ κ i j) l v r z +
    incomingMetric μ κ l j v r z * coordinatePartial (component X l) i v r z +
    incomingMetric μ κ i l v r z * coordinatePartial (component X l) j v r z)

/-- Standard coordinate Killing equation for the actual incoming metric.
In particular this does not ask for a normal form or any preserved scalar. -/
def IncomingKilling (μ κ : ℝ) (X : Field) : Prop :=
  ∀ (v r : ℝ) (z : E2), 0 < r → ∀ i j, incomingLie μ κ X i j v r z = 0

/-- Cross coefficients are constant, so their derivatives agree for either
cross sign. The existing derivative matrix is valid for incoming as well. -/
theorem incomingMetricPartial_return (μ κ : ℝ) (l i j : Fin 4)
    (v r : ℝ) (z : E2) (hr : 0 < r) :
    coordinatePartial (incomingMetric μ κ i j) l v r z = metricPartial μ κ l i j v r z := by
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) only [incomingMetric, metricPartial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
    | exact partial_const (0:ℝ) _ v r z
    | exact partial_const (1:ℝ) _ v r z
    | exact partial_massCoefficient μ κ _ v r hr z
    | exact partial_angularCoefficient _ v r z

theorem expMass_reflect (μ κ u : ℝ) : expMass μ (-κ) u = expMass μ κ (-u) := by
  unfold expMass
  congr 2 <;> ring

/-- Pullback metric under (u,r,p) ↦ (-u,r,p). BOTH cross sign and
exponential rate change; the original incoming physical model is retained. -/
theorem metric_reflect (μ κ : ℝ) (i j : Fin 4) (u r : ℝ) (z : E2) :
    metric μ (-κ) i j u r z =
      reflectionSign i * reflectionSign j * incomingMetric μ κ i j (-u) r z := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric, incomingMetric, reflectionSign, expMass_reflect]

theorem metricDerivative_reflect (μ κ : ℝ) (l i j : Fin 4)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    coordinatePartial (metric μ (-κ) i j) l u r z =
      reflectionSign l * reflectionSign i * reflectionSign j *
        coordinatePartial (incomingMetric μ κ i j) l (-u) r z := by
  rw [metricPartial_return μ (-κ) l i j u r z hr,
    incomingMetricPartial_return μ κ l i j (-u) r z hr]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metricPartial, reflectionSign, expMass_reflect] <;> ring

/-- Full Lie-derivative covariance proved by the actual coefficient and
component chain rules. No general covariance oracle is an input. -/
theorem lie_reflect (μ κ : ℝ) (X : Field) (i j : Fin 4)
    (u r : ℝ) (z : E2) (hr : 0 < r) :
    lie μ (-κ) (reflectField X) i j u r z =
      reflectionSign i * reflectionSign j * incomingLie μ κ X i j (-u) r z := by
  unfold lie incomingLie
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [component_reflect_value,
    metricDerivative_reflect μ κ l i j u r z hr,
    metric_reflect μ κ l j u r z,
    metric_reflect μ κ i l u r z,
    coordinatePartial_reflect_component X l i u r z hr,
    coordinatePartial_reflect_component X l j u r z hr]
  calc
    _ = (reflectionSign l * reflectionSign l) *
      (reflectionSign i * reflectionSign j *
        (component X l (-u) r z * coordinatePartial (incomingMetric μ κ i j) l (-u) r z +
        incomingMetric μ κ l j (-u) r z * coordinatePartial (component X l) i (-u) r z +
        incomingMetric μ κ i l (-u) r z * coordinatePartial (component X l) j (-u) r z)) := by ring
    _ = _ := by rw [reflectionSign_mul_self, one_mul]

theorem incomingKilling_reflect (μ κ : ℝ) (X : Field) (hK : IncomingKilling μ κ X) :
    IsKilling μ (-κ) (reflectField X) := by
  intro u r z hr i j
  rw [lie_reflect μ κ X i j u r z hr, hK (-u) r z hr i j, mul_zero]

/-- Direct incoming endpoint, with no symmetry restriction on X. -/
theorem incoming_base_components_zero (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (X : Field) (hK : IncomingKilling μ κ X) (v r : ℝ) (z : E2) (hr : 0 < r) :
    X.A v r z = 0 ∧ X.B v r z = 0 := by
  have h := killing_base_zero_nonzero_rate μ (-κ) hμ
    (neg_ne_zero.mpr (ne_of_gt hκ)) (reflectField X) (incomingKilling_reflect μ κ X hK)
    (-v) r z hr
  simpa (config := {congrConsts := false}) [reflectField, reflectScalar] using h

/-- SAME native atlas smoothness and SAME coordinate components as the
accepted outgoing adapter, but with the incoming(+1) actual metric. -/
def NativeIncomingKilling (μ κ : ℝ) (K : NativeField) (h : NativeSmooth K) : Prop :=
  ∀ pole : Sphere, IncomingKilling μ κ (nativeChartField K h pole)

theorem native_base_zero_in_chart (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeIncomingKilling μ κ K hS)
    (x : Space) (hx : x ∈ C2EvaporatingConformalEnd.physicalDomain)
    (pole : Sphere) (hp : x.2 ∈ (chart pole).source) :
    (K x).1 0 = 0 ∧ (K x).1 1 = 0 := by
  let z := chart pole x.2
  have hs : (chart pole).symm z = x.2 := (chart pole).left_inv hp
  have he : (angles (x.1 0) (x.1 1),(chart pole).symm z) = x := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · exact hs
  have h := incoming_base_components_zero μ κ hμ hκ
    (nativeChartField K hS pole) (hK pole) (x.1 0) (x.1 1) z hx
  change (K (angles (x.1 0) (x.1 1),(chart pole).symm z)).1 0 = 0 ∧
    (K (angles (x.1 0) (x.1 1),(chart pole).symm z)).1 1 = 0 at h
  rwa [he] at h

/-- Global r>0 and entire S², including both stereographic poles. -/
theorem native_base_components_zero (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeIncomingKilling μ κ K hS)
    (x : Space) (hx : x ∈ C2EvaporatingConformalEnd.physicalDomain) :
    (K x).1 0 = 0 ∧ (K x).1 1 = 0 := by
  rcases two_chart_cover x.2 with hn | hs
  · exact native_base_zero_in_chart μ κ hμ hκ K hS hK x hx north hn
  · exact native_base_zero_in_chart μ κ hμ hκ K hS hK x hx south hs

/-- Invariant sign conclusion on the SAME incoming native physical metric.
Every smooth global Killing field is nowhere timelike. -/
theorem native_killing_nonnegative (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeIncomingKilling μ κ K hS)
    (x : Space) (hx : x ∈ C2EvaporatingConformalEnd.physicalDomain) :
    0 ≤ C2EvaporatingConformalEnd.physicalMetric μ κ x (K x) (K x) := by
  obtain ⟨h0,h1⟩ := native_base_components_zero μ κ hμ hκ K hS hK x hx
  simp (config := {congrConsts := false}) only [C2EvaporatingConformalEnd.physicalMetric,
    h0, h1, zero_mul, mul_zero, zero_add]
  rw [round_positive]
  positivity

theorem native_killing_never_timelike (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : NativeField) (hS : NativeSmooth K) (hK : NativeIncomingKilling μ κ K hS)
    (x : Space) (hx : x ∈ C2EvaporatingConformalEnd.physicalDomain) :
    ¬ C2EvaporatingConformalEnd.physicalMetric μ κ x (K x) (K x) < 0 :=
  not_lt.mpr (native_killing_nonnegative μ κ hμ hκ K hS hK x hx)

/-- The source's actual tangent-space metric, through the already accepted
actualProductTangentEquiv, has the identical nonstationarity consequence. -/
theorem actual_tangent_killing_never_timelike (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : (x : Space) → C2EvaporatingConformalEnd.Native x)
    (hS : NativeSmooth (fun x => actualProductTangentEquiv x (K x)))
    (hK : NativeIncomingKilling μ κ (fun x => actualProductTangentEquiv x (K x)) hS)
    (x : Space) (hx : x ∈ C2EvaporatingConformalEnd.physicalDomain) :
    ¬ C2EvaporatingConformalEnd.physicalNativeMetric μ κ x (K x) (K x) < 0 :=
  native_killing_never_timelike μ κ hμ hκ _ hS hK x hx

/-- A field defined only on the original positive-radius target is covered;
the arbitrary zero extension imposes no exterior smoothness requirement. -/
theorem target_killing_never_timelike (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K : (x : Target) → C2GlobalSphere.Fiber (x : Space))
    (hS : NativeSmooth (extendTargetField K))
    (hK : NativeIncomingKilling μ κ (extendTargetField K) hS) (x : Target) :
    ¬ C2EvaporatingConformalEnd.physicalMetric μ κ (x : Space) (K x) (K x) < 0 := by
  have h := native_killing_never_timelike μ κ hμ hκ (extendTargetField K) hS hK
    (x : Space) x.property
  rwa [extendTargetField_return] at h

/-- Exact pointwise form matching the accepted outgoing consumer wrapper. -/
theorem actual_incoming_has_no_timelike_killing (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Target) :
    ¬ ∃ K : (y : Target) → C2GlobalSphere.Fiber (y : Space),
      ∃ hS : NativeSmooth (extendTargetField K),
        NativeIncomingKilling μ κ (extendTargetField K) hS ∧
          C2EvaporatingConformalEnd.physicalMetric μ κ (x : Space) (K x) (K x) < 0 := by
  rintro ⟨K,hS,hK,hT⟩
  exact target_killing_never_timelike μ κ hμ hκ K hS hK x hT

/-- Explicit original-target formulation: no global smooth Killing field
can be timelike everywhere on this incoming evaporating spacetime. -/
theorem no_globally_timelike_killing (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) :
    ¬ ∃ (K : (x : Target) → C2GlobalSphere.Fiber (x : Space))
      (hS : NativeSmooth (extendTargetField K)),
      NativeIncomingKilling μ κ (extendTargetField K) hS ∧
        ∀ x : Target, C2EvaporatingConformalEnd.physicalMetric μ κ (x : Space) (K x) (K x) < 0 := by
  rintro ⟨K,hS,hK,hT⟩
  let x : Target := ⟨(angles 0 1,north), by change (0:ℝ) < (angles 0 1) 1; norm_num [angles]⟩
  exact target_killing_never_timelike μ κ hμ hκ K hS hK x (hT x)

end SixBirdsQGGR.Continuum.C2KerrVaidya.OutgoingNonstationarity.Actual.Incoming
end
