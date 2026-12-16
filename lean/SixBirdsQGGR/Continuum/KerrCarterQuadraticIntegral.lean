import SixBirdsQGGR.Continuum.KerrCyclicFirstIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
P5344 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Actual Carter Q of the SAME literal full Kerr EF metric, both s^2=1
signs/all real radii on regularDomain. Actual Gamma_pairing earns polar
momentum acceleration; actual full-theta calculus and literal algebra earn
the cancellation. No Killing tensor, theta equation, inverse metric,
normalization, conserved Q or separation endpoint is supplied as input.
P5330 cyclic6 is ACCEPTED at P5341; its raw packet remains historical. No native/global Q,
pole/corner gluing, separated potentials, endpoints or maximality claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrCarterQuadraticIntegral
open C2AmbientLorentzChartConnection (E4 Metric Gamma metricDerivative)
open C2KerrCyclicFirstIntegrals (kerrMetric regularDomain energy angularMomentum)
open C2KerrEquatorialDerivativeBridges (Sigma)
open C2KerrNativeEulerCoordinates (coordinateVector)

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- Actual squared-mass readout. No free mass or affine normalization. -/
def massSquared (s M a : ℝ) (x v : E4) : ℝ := -kerrMetric s M a x v v
def polarMomentum (s M a : ℝ) (x v : E4) : ℝ := kerrMetric s M a x v (coordinateVector 2)

/-- Actual mass-free hidden quadratic readout from the SAME metric/E/Phi. -/
def carterQ (s M a : ℝ) (x v : E4) : ℝ :=
  (polarMomentum s M a x v)^2 + (Real.cos (x 2))^2 *
    (a^2 * (massSquared s M a x v - (energy s M a x v)^2) +
      (angularMomentum s M a x v)^2 / (Real.sin (x 2))^2)

/-- Derived angular K expression, only to fix Carter's eq49/56 convention. -/
def carterK (s M a : ℝ) (x v : E4) : ℝ :=
  (polarMomentum s M a x v)^2 +
    (a * energy s M a x v * Real.sin (x 2) -
      angularMomentum s M a x v / Real.sin (x 2))^2 +
    a^2 * massSquared s M a x v * (Real.cos (x 2))^2

private theorem metric_pairing (s M a : ℝ) (x v w : E4) :
    kerrMetric s M a x v w = C2KerrRingCurvature.coordinatePairing s M a x v w := by
  have he : kerrMetric s M a x v w =
      ∑ i, ∑ j, C2KerrRingCurvature.fullMetric s M a x i j * v i * w j := by
    simp (config := {congrConsts := false}) only [kerrMetric, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact he.trans (C2KerrRingCurvature.fullMetric_pairing s M a x v w)

private theorem polarMomentum_formula (s M a : ℝ) (x v : E4) :
    polarMomentum s M a x v = Sigma a x * v 2 := by
  simp (config := {congrConsts := false}) [polarMomentum, metric_pairing, C2KerrRingCurvature.coordinatePairing,
    coordinateVector, C2KerrEquatorialDerivativeBridges.Sigma]

/-- Literal requested Sigma^2 formula and exact Carter K/Q sign relation.
The mass readout remains -g(v,v), with no arbitrary mu normalization. -/
theorem carterQ_formula (s M a : ℝ) (x v : E4) (hθ : Real.sin (x 2) ≠ 0) :
    carterQ s M a x v = (Sigma a x)^2 * (v 2)^2 + (Real.cos (x 2))^2 *
      (a^2 * (massSquared s M a x v - (energy s M a x v)^2) +
        (angularMomentum s M a x v)^2 / (Real.sin (x 2))^2) ∧
    carterQ s M a x v = carterK s M a x v -
      (angularMomentum s M a x v - a * energy s M a x v)^2 := by
  constructor
  · rw [carterQ, polarMomentum_formula]
    ring
  · have hu : 1 - (Real.sin (x 2))^2 - (Real.cos (x 2))^2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (x 2)]
    calc
      carterQ s M a x v = carterK s M a x v -
          (angularMomentum s M a x v - a * energy s M a x v)^2 +
          (a^2 * (energy s M a x v)^2 -
            (angularMomentum s M a x v)^2 / (Real.sin (x 2))^2) *
          (1 - (Real.sin (x 2))^2 - (Real.cos (x 2))^2) := by
        unfold carterQ carterK
        field_simp [hθ]
        ring
      _ = _ := by rw [hu]; ring

-- A literal full-theta profile of g(v,v), with v and r fixed. Its equality
-- to the ACTUAL metric is proved for EVERY theta BEFORE differentiation.
private def thetaProfile (s M a r : ℝ) (v : E4) (z : ℝ) : ℝ :=
  let S := r^2 + a^2 * (Real.cos z)^2
  let B := (Real.sin z)^2
  let H := 2*M*r/S
  let A := v 0 - a*B*v 3
  H*A^2 + (-(v 0)^2 + 2*s*v 0*v 1) +
    (-2*s*a*v 1*v 3)*B + (v 2)^2*S + (v 3)^2*(S*B+a^2*B^2)

private def polarForce (s M a : ℝ) (x v : E4) : ℝ :=
  let S := Sigma a x
  let B := (Real.sin (x 2))^2
  let H := 2*M*x 1/S
  let A := v 0-a*B*v 3
  Real.sin (x 2)*Real.cos (x 2) *
    (a^2*H/S*A^2 - 2*a*H*A*v 3 - 2*s*a*v 1*v 3 - a^2*(v 2)^2 +
      (S+a^2*B)*(v 3)^2)

private theorem thetaProfile_eq_actual (s M a : ℝ) (x v : E4) :
    (fun z : ℝ => kerrMetric s M a (Function.update x 2 z) v v) =
      thetaProfile s M a (x 1) v := by
  funext z
  rw [metric_pairing]
  simp (config := {congrConsts := false}) [thetaProfile, C2KerrRingCurvature.coordinatePairing, Function.update_of_ne]
  ring

private theorem thetaProfile_hasDerivAt (s M a : ℝ) (x v : E4) (hS : Sigma a x ≠ 0) :
    HasDerivAt (thetaProfile s M a (x 1) v) (2 * polarForce s M a x v) (x 2) := by
  let S : ℝ → ℝ := fun z => (x 1)^2 + a^2*(Real.cos z)^2
  let B : ℝ → ℝ := fun z => (Real.sin z)^2
  let H : ℝ → ℝ := fun z => 2*M*x 1 / S z
  let A : ℝ → ℝ := fun z => v 0-a*B z*v 3
  have hSn : S (x 2) ≠ 0 := hS
  have hSd : HasDerivAt S (-2*a^2*Real.sin (x 2)*Real.cos (x 2)) (x 2) := by
    have hh := (((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a^2)).const_add ((x 1)^2)
    apply hh.congr_deriv
    norm_num only [pow_one] <;> ring
  have hBd : HasDerivAt B (2*Real.sin (x 2)*Real.cos (x 2)) (x 2) := by
    apply ((Real.hasDerivAt_sin (x 2)).pow 2).congr_deriv
    norm_num only [pow_one] <;> ring
  have hHd : HasDerivAt H
      (2*a^2*Real.sin (x 2)*Real.cos (x 2)*H (x 2)/S (x 2)) (x 2) := by
    apply ((hasDerivAt_const (x 2) (2*M*x 1)).div hSd hSn).congr_deriv
    dsimp only [H]
    field_simp [hSn]
    ring
  have hAd : HasDerivAt A (-2*a*Real.sin (x 2)*Real.cos (x 2)*v 3) (x 2) := by
    have hh := (hasDerivAt_const (x 2) (v 0)).sub ((hBd.const_mul a).mul_const (v 3))
    apply hh.congr_deriv
    ring
  have hn := ((((hHd.mul (hAd.pow 2)).add
    (hasDerivAt_const (x 2) (-(v 0)^2+2*s*v 0*v 1))).add
      (hBd.const_mul (-2*s*a*v 1*v 3))).add (hSd.const_mul ((v 2)^2))).add
        (((hSd.mul hBd).add ((hBd.pow 2).const_mul (a^2))).const_mul ((v 3)^2))
  apply hn.congr_deriv
  dsimp only [polarForce, S, B, H, A, C2KerrEquatorialDerivativeBridges.Sigma,
    Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  norm_num only [pow_one]
  change (x 1)^2 + a^2 * (Real.cos (x 2))^2 ≠ 0 at hS
  generalize hSigma0 : (x 1)^2 + a^2 * (Real.cos (x 2))^2 = Sigma0 at hS ⊢
  field_simp [hS]
  ring

private theorem actual_theta_metric_derivative (s M a : ℝ) (x v : E4)
    (hx : x ∈ regularDomain a) :
    fderiv ℝ (kerrMetric s M a) x (coordinateVector 2) v v = 2 * polarForce s M a x v := by
  have hg := C2KerrEquatorialDerivativeBridges.fullMetric_analyticAt
  -- Actual CLM field regularity is earned independently in P5330.
  have hmetric : ContDiffAt ℝ ω (kerrMetric s M a) x := by
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.sum
    intro j hj
    exact contDiffAt_const.smulRight
      (contDiffAt_const.smulRight ((hg s M a x i j hx.1).contDiffAt))
  have hunit : Pi.single (2 : Fin 4) (1 : ℝ) = coordinateVector 2 := by
    ext j
    by_cases h : j = (2 : Fin 4)
    · subst j
      simp (config := {congrConsts := false}) [coordinateVector]
    · simp (config := {congrConsts := false}) [coordinateVector, Pi.single_apply, h, Ne.symm h]
  have hup : HasDerivAt (Function.update x (2 : Fin 4)) (coordinateVector 2) (x 2) := by
    rw [←hunit]
    exact hasDerivAt_update x (2 : Fin 4) (x 2)
  have hline := ((hmetric.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (x 2) hup (by simp))
  have hd := (hline.clm_apply (hasDerivAt_const (x 2) v)).clm_apply (hasDerivAt_const (x 2) v)
  have hd' : HasDerivAt (thetaProfile s M a (x 1) v)
      (fderiv ℝ (kerrMetric s M a) x (coordinateVector 2) v v) (x 2) := by
    dsimp only [Function.comp_apply] at hd
    rw [thetaProfile_eq_actual s M a x v] at hd
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply, map_zero, ContinuousLinearMap.zero_apply,
      add_zero, zero_add] using hd
  exact hd'.unique (thetaProfile_hasDerivAt s M a x v hx.1)

private theorem polarForce_readout (s M a : ℝ) (x v : E4) (hx : x ∈ regularDomain a) :
    polarForce s M a x v = Real.sin (x 2)*Real.cos (x 2)/Sigma a x *
      (a^2*(massSquared s M a x v-(energy s M a x v)^2) +
        (angularMomentum s M a x v)^2/(Real.sin (x 2))^4) := by
  have hSigma : (x 1)^2 + a^2 * (Real.cos (x 2))^2 ≠ 0 := hx.1
  obtain ⟨hE,hL⟩ := C2KerrCyclicFirstIntegrals.energy_angular_formulas s M a x v
  rw [hE,hL]
  dsimp only [polarForce, massSquared]
  rw [metric_pairing]
  dsimp only [C2KerrRingCurvature.coordinatePairing, C2KerrEquatorialDerivativeBridges.Sigma]
  generalize hSigma0 : (x 1)^2 + a^2 * (Real.cos (x 2))^2 = Sigma0 at hSigma ⊢
  field_simp [hSigma, hx.2]
  ring

/-- Canonical polar momentum law EARNED from actual Gamma_pairing and the
actual full-theta derivative. No theta equation is a trajectory input. -/
theorem polarMomentum_hasDerivAt (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun τ => polarMomentum s M a (q τ) (v τ))
      (Real.sin (q t 2)*Real.cos (q t 2)/Sigma a (q t) *
        (a^2*(massSquared s M a (q t) (v t)-(energy s M a (q t) (v t))^2) +
          (angularMomentum s M a (q t) (v t))^2/(Real.sin (q t 2))^4)) t := by
  obtain ⟨hU,hg,hsym,hnd,hcyc⟩ := C2KerrCyclicFirstIntegrals.kerrMetric_applicability s M a hs
  have hG := ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hd := (hG.clm_apply hv).clm_apply (hasDerivAt_const t (coordinateVector 2))
  have hz : (fderiv ℝ (kerrMetric s M a) (q t) (v t) (v t) +
      kerrMetric s M a (q t) (-Gamma (kerrMetric s M a) (q t) (v t) (v t)))
      (coordinateVector 2) + kerrMetric s M a (q t) (v t) 0 = polarForce s M a (q t) (v t) := by
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply, map_neg, ContinuousLinearMap.neg_apply, map_zero, add_zero]
    rw [C2AmbientLorentzChartConnection.Gamma_pairing (kerrMetric s M a) hnd
      (q t) ht (v t) (v t) (coordinateVector 2)]
    change metricDerivative (kerrMetric s M a) (q t) (v t) (v t) (coordinateVector 2) +
      -((metricDerivative (kerrMetric s M a) (q t) (v t) (v t) (coordinateVector 2) +
        metricDerivative (kerrMetric s M a) (q t) (v t) (v t) (coordinateVector 2) -
        fderiv ℝ (kerrMetric s M a) (q t) (coordinateVector 2) (v t) (v t))/2) = _
    rw [actual_theta_metric_derivative s M a (q t) (v t) ht]
    ring
  rw [←polarForce_readout s M a (q t) (v t) ht]
  exact hd.congr_deriv hz

private theorem basic_readouts_zero (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun τ => massSquared s M a (q τ) (v τ)) 0 t ∧
      HasDerivAt (fun τ => energy s M a (q τ) (v τ)) 0 t ∧
      HasDerivAt (fun τ => angularMomentum s M a (q τ) (v τ)) 0 t := by
  obtain ⟨hU,hg,hsym,hnd,hcyc⟩ := C2KerrCyclicFirstIntegrals.kerrMetric_applicability s M a hs
  have hD := ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hd := (hD.clm_apply hv).clm_apply hv
  have hz : (fderiv ℝ (kerrMetric s M a) (q t) (v t) (v t) +
      kerrMetric s M a (q t) (-Gamma (kerrMetric s M a) (q t) (v t) (v t))) (v t) +
      kerrMetric s M a (q t) (v t) (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) = 0 := by
    rw [ContinuousLinearMap.add_apply,
      show fderiv ℝ (kerrMetric s M a) (q t) (v t) (v t) (v t) =
        kerrMetric s M a (q t) (Gamma (kerrMetric s M a) (q t) (v t) (v t)) (v t) +
        kerrMetric s M a (q t) (v t) (Gamma (kerrMetric s M a) (q t) (v t) (v t)) from
        C2AmbientLorentzChartConnection.Gamma_metric_compatible
          (kerrMetric s M a) hU hg hsym hnd (q t) ht (v t) (v t) (v t)]
    simp (config := {congrConsts := false}) only [map_neg, ContinuousLinearMap.neg_apply]
    ring
  have hN := hd.congr_deriv hz
  have hE := C2KerrCyclicFirstIntegrals.cyclicMomentum_hasDerivAt_zero
    (kerrMetric s M a) hU hg hnd (coordinateVector 0) (hcyc 0 (Or.inl rfl)) q v t ht hq hv
  have hL := C2KerrCyclicFirstIntegrals.cyclicMomentum_hasDerivAt_zero
    (kerrMetric s M a) hU hg hnd (coordinateVector 3) (hcyc 3 (Or.inr rfl)) q v t ht hq hv
  refine ⟨?_, ?_, hL⟩
  · simpa (config := {congrConsts := false}) only [neg_zero] using hN.neg
  · simpa (config := {congrConsts := false}) only [neg_zero] using hE.neg

private theorem quadratic_cancellation (S C A L V Z : ℝ) (hS : S ≠ 0) (hZ : Z ≠ 0)
    (hu : S^2+C^2=1) :
    2*(Z*V)*((S*C/Z)*(A+L^2/S^4)) +
      ((2*C*(-S*V))*(A+L^2/S^2) +
        C^2*((0*S^2-L^2*(2*S*(C*V)))/(S^2)^2)) = 0 := by
  calc
    _ = (2*C*L^2*V/S^3)*(1-S^2-C^2) := by field_simp [hS,hZ]; ring
    _ = 0 := by rw [show 1-S^2-C^2=0 by linarith [hu]]; ring

/-- Actual ZERO derivative of the literal mass-free Q. All mass/E/Phi
derivative zeros and the polar momentum law are earned from actual Gamma.
No normalization, theta equation, Killing tensor or Q-conservation premise. -/
theorem carterQ_hasDerivAt_zero (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun τ => carterQ s M a (q τ) (v τ)) 0 t := by
  obtain ⟨hm,hE,hL⟩ := basic_readouts_zero s M a hs q v t ht hq hv
  have hp := polarMomentum_hasDerivAt s M a hs q v t ht hq hv
  have hθ : HasDerivAt (fun τ => q τ 2) (v t 2) t := by
    simpa (config := {congrConsts := false}) only [Function.comp_apply, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hq)
  have hSin := hθ.sin
  have hCos := hθ.cos
  have hE2 : HasDerivAt (fun τ => (energy s M a (q τ) (v τ))^2) 0 t := by
    simpa (config := {congrConsts := false}) only [mul_zero] using hE.pow 2
  have hL2 : HasDerivAt (fun τ => (angularMomentum s M a (q τ) (v τ))^2) 0 t := by
    simpa (config := {congrConsts := false}) only [mul_zero] using hL.pow 2
  have hA : HasDerivAt
      (fun τ => a^2*(massSquared s M a (q τ) (v τ)-(energy s M a (q τ) (v τ))^2)) 0 t := by
    simpa (config := {congrConsts := false}) only [sub_self, mul_zero] using (hm.sub hE2).const_mul (a^2)
  have hd := (hp.pow 2).add ((hCos.pow 2).mul
    (hA.add (hL2.div (hSin.pow 2) (pow_ne_zero 2 ht.2))))
  apply hd.congr_deriv
  have hc := quadratic_cancellation (Real.sin (q t 2)) (Real.cos (q t 2))
    (a^2*(massSquared s M a (q t) (v t)-(energy s M a (q t) (v t))^2))
    (angularMomentum s M a (q t) (v t)) (v t 2) (Sigma a (q t)) ht.2 ht.1
    (Real.sin_sq_add_cos_sq (q t 2))
  simpa (config := {congrConsts := false}) only [Pi.add_apply, Pi.div_apply, Pi.pow_apply,
    Nat.reduceSub, pow_one, zero_add, polarMomentum_formula] using hc

/-- Closed-interval conservation of actual Q, including both endpoints,
for SAME actual full-metric Gamma affine solutions on regularDomain.
Both EF signs/all real regular radii; no division by theta velocity/Delta/r. -/
theorem carterQ_conserved (s M a : ℝ) (hs : s^2=1) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r, q t ∈ regularDomain a)
    (hq : ∀ t ∈ Icc l r, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r, HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r, carterQ s M a (q t) (v t) = carterQ s M a (q t₀) (v t₀) := by
  have hc : ∀ t ∈ Icc l r, carterQ s M a (q t) (v t) = carterQ s M a (q l) (v l) := by
    apply constant_of_has_deriv_right_zero
    · intro t ht
      exact (carterQ_hasDerivAt_zero s M a hs q v t (hQ t ht) (hq t ht) (hv t ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact (carterQ_hasDerivAt_zero s M a hs q v t (hQ t (mem_Icc_of_Ico ht))
        (hq t (mem_Icc_of_Ico ht)) (hv t (mem_Icc_of_Ico ht))).hasDerivWithinAt
  exact fun t ht => (hc t ht).trans (hc t₀ ht₀).symm

end SixBirdsQGGR.Continuum.C2KerrCarterQuadraticIntegral

end
