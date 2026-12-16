import SixBirdsQGGR.Continuum.LorentzChartConnection
import SixBirdsQGGR.Continuum.KerrNativeEulerCoordinates
import SixBirdsQGGR.Continuum.KerrEquatorialDerivativeBridges
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
P5330 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Actual signed cyclic momenta for the FULL four-dimensional trigonometric
Kerr EF metric and its ACTUAL metric-derived Gamma affine equation.
Both EF signs, every real radius, Sigma != 0 and sin(theta) != 0.
Actual native metric/velocity return is restricted to earned Euler domains.
No Carter Q, separated potentials, endpoint classification, pole/global
native conservation, affine normalization or maximality is claimed.
Root owns sole compiler/axiom qualification; this packet is SOURCE ONLY.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrCyclicFirstIntegrals
open C2AmbientLorentzChartConnection (E4 Metric Gamma metricDerivative)
open C2KerrRingCurvature (fullMetric coordinatePairing)
open C2KerrEquatorialDerivativeBridges (Sigma fullMetric_analyticAt)
open C2KerrNativeEulerCoordinates
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedMetric
open C2CarterRegularEF.Patches (Chart)

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- The literal signed cyclic momentum of a constant model direction. -/
def cyclicMomentum (g : E4 → Metric) (q v : ℝ → E4) (K : E4) (t : ℝ) : ℝ :=
  g (q t) (v t) K

/-- Analytic metric calculus and the actual Koszul pairing earn zero
derivative. The actual Dg[K]=0 condition is ordinary coefficient stationarity;
the concrete Kerr instance below EARNS it from the full literal formulas.
The generic identity needs no positivity, or supplied Killing equation. -/
theorem cyclicMomentum_hasDerivAt_zero (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U, ∀ u : E4, (∀ w : E4, g x u w = 0) → u = 0)
    (K : E4) (hK : ∀ x ∈ U, fderiv ℝ g x K = 0)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ U)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    HasDerivAt (cyclicMomentum g q v K) 0 t := by
  have hG := ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hd := (hG.clm_apply hv).clm_apply (hasDerivAt_const t K)
  have hzero : metricDerivative g (q t) K (v t) (v t) = 0 := by
    change fderiv ℝ g (q t) K (v t) (v t) = 0
    rw [hK (q t) ht]
    rfl
  have hz :
      (fderiv ℝ g (q t) (v t) (v t) +
        g (q t) (-Gamma g (q t) (v t) (v t))) K + g (q t) (v t) 0 = 0 := by
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply, map_neg, ContinuousLinearMap.neg_apply,
      map_zero, add_zero]
    rw [C2AmbientLorentzChartConnection.Gamma_pairing g hnd (q t) ht (v t) (v t) K]
    change metricDerivative g (q t) (v t) (v t) K +
      -( (metricDerivative g (q t) (v t) (v t) K +
        metricDerivative g (q t) (v t) (v t) K -
        metricDerivative g (q t) K (v t) (v t)) / 2) = 0
    rw [hzero]
    ring
  exact hd.congr_deriv hz

private theorem constant_on_interval (F : ℝ → ℝ) (l r : ℝ)
    (hF : ∀ t ∈ Icc l r, HasDerivAt F 0 t) : ∀ t ∈ Icc l r, F t = F l := by
  apply constant_of_has_deriv_right_zero
  · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hF t (mem_Icc_of_Ico ht)).hasDerivWithinAt

/-- Conservation for actual affine geodesics on a closed interval, including
both endpoints. The velocity is actual q' by hq, and hv is the literal
actual Gamma acceleration equation; conservation is not a trajectory input. -/
theorem cyclicMomentum_conserved (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U, ∀ u : E4, (∀ w : E4, g x u w = 0) → u = 0)
    (K : E4) (hK : ∀ x ∈ U, fderiv ℝ g x K = 0)
    (q v : ℝ → E4) (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r, q t ∈ U)
    (hq : ∀ t ∈ Icc l r, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r, HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r, cyclicMomentum g q v K t = cyclicMomentum g q v K t₀ := by
  have hc := constant_on_interval (cyclicMomentum g q v K) l r
    (fun t ht => cyclicMomentum_hasDerivAt_zero g hU hg hnd K hK q v t
      (hQ t ht) (hq t ht) (hv t ht))
  exact fun t ht => (hc t ht).trans (hc t₀ ht₀).symm

/-- SAME full trigonometric coefficient matrix, bundled as actual nested CLMs. -/
def kerrMetric (s M a : ℝ) (x : E4) : Metric :=
  ∑ i, ∑ j, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) j).smulRight (fullMetric s M a x i j))

def regularDomain (a : ℝ) : Set E4 := {x | Sigma a x ≠ 0 ∧ Real.sin (x 2) ≠ 0}

private theorem kerrMetric_apply (s M a : ℝ) (x u v : E4) :
    kerrMetric s M a x u v = coordinatePairing s M a x u v := by
  have he : kerrMetric s M a x u v = ∑ i, ∑ j, fullMetric s M a x i j * u i * v j := by
    simp (config := {congrConsts := false}) only [kerrMetric, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact he.trans (C2KerrRingCurvature.fullMetric_pairing s M a x u v)

private theorem regularDomain_open (a : ℝ) : IsOpen (regularDomain a) := by
  have hS : Continuous (Sigma a) :=
    ((continuous_apply 1).pow 2).add
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_apply 2)).pow 2))
  exact (isOpen_ne_fun hS continuous_const).inter
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const)

private theorem kerrMetric_contDiffAt (s M a : ℝ) (x : E4) (hS : Sigma a x ≠ 0) :
    ContDiffAt ℝ ω (kerrMetric s M a) x := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact contDiffAt_const.smulRight
    (contDiffAt_const.smulRight ((fullMetric_analyticAt s M a x i j hS).contDiffAt))

private theorem kerrMetric_nondegenerate (s M a : ℝ) (hs : s ^ 2 = 1)
    (x : E4) (hx : x ∈ regularDomain a) (v : E4)
    (hv : ∀ w : E4, kerrMetric s M a x v w = 0) : v = 0 := by
  let S := Sigma a x
  let Q := (Real.sin (x 2)) ^ 2
  let H := 2 * M * x 1 / S
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h0 : -(1-H)*v 0 + s*v 1 - a*H*Q*v 3 = 0 := by
    simpa (config := {congrConsts := false}) [kerrMetric_apply, C2KerrRingCurvature.coordinatePairing, coordinateVector, S, Q, H, C2KerrEquatorialDerivativeBridges.Sigma]
      using hv (coordinateVector 0)
  have h1 : s*v 0 - s*a*Q*v 3 = 0 := by
    simpa (config := {congrConsts := false}) [kerrMetric_apply, C2KerrRingCurvature.coordinatePairing, coordinateVector, S, Q, H, C2KerrEquatorialDerivativeBridges.Sigma]
      using hv (coordinateVector 1)
  have h2 : S*v 2 = 0 := by
    simpa (config := {congrConsts := false}) [kerrMetric_apply, C2KerrRingCurvature.coordinatePairing, coordinateVector, S, Q, H, C2KerrEquatorialDerivativeBridges.Sigma]
      using hv (coordinateVector 2)
  have h3 : -(s*a*Q*v 1) - a*H*Q*v 0 + S*(Q*v 3) +
      a^2*(1+H)*Q^2*v 3 = 0 := by
    simpa (config := {congrConsts := false}) [kerrMetric_apply, C2KerrRingCurvature.coordinatePairing, coordinateVector, S, Q, H, C2KerrEquatorialDerivativeBridges.Sigma]
      using hv (coordinateVector 3)
  have hv0 : v 0 = a*Q*v 3 := by
    have he : s*(v 0-a*Q*v 3) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs0)
  have h01 : s*v 1 = a*Q*v 3 := by
    rw [hv0] at h0
    linear_combination h0
  have hv1 : v 1 = s*a*Q*v 3 := by
    calc
      v 1 = s*(s*v 1) := by linear_combination -(v 1) * hs
      _ = s*(a*Q*v 3) := by rw [h01]
      _ = _ := by ring
  have hv3 : v 3 = 0 := by
    have he : S*Q*v 3 = 0 := by
      rw [hv0, hv1] at h3
      linear_combination h3 + (a^2*Q^2*v 3) * hs
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hx.1 (pow_ne_zero 2 hx.2))
  have hv2 : v 2 = 0 := (mul_eq_zero.mp h2).resolve_left hx.1
  ext i
  fin_cases i
  · simpa (config := {congrConsts := false}) only [hv3, mul_zero] using hv0
  · simpa (config := {congrConsts := false}) only [hv3, mul_zero] using hv1
  · exact hv2
  · exact hv3

private theorem kerrMetric_cyclic_shift (s M a : ℝ) (k : Fin 4) (hk : k = 0 ∨ k = 3)
    (x : E4) (t : ℝ) : kerrMetric s M a (x + t • coordinateVector k) = kerrMetric s M a x := by
  have h1 : (x + t • coordinateVector k) 1 = x 1 := by
    rcases hk with rfl | rfl <;> simp (config := {congrConsts := false}) [coordinateVector]
  have h2 : (x + t • coordinateVector k) 2 = x 2 := by
    rcases hk with rfl | rfl <;> simp (config := {congrConsts := false}) [coordinateVector]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [kerrMetric_apply, kerrMetric_apply]
  simp (config := {congrConsts := false}) only [C2KerrRingCurvature.coordinatePairing, h1, h2]

private theorem kerrMetric_cyclic_derivative (s M a : ℝ) (k : Fin 4) (hk : k = 0 ∨ k = 3)
    (x : E4) (hx : x ∈ regularDomain a) : fderiv ℝ (kerrMetric s M a) x (coordinateVector k) = 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • coordinateVector k) (coordinateVector k) 0 := by
    simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateVector k)).const_add x
  have hg := ((kerrMetric_contDiffAt s M a x hx.1).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => kerrMetric s M a (x + t • coordinateVector k))
      (fderiv ℝ (kerrMetric s M a) x (coordinateVector k)) 0 := by
    exact hg.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he : (fun t : ℝ => kerrMetric s M a (x + t • coordinateVector k)) =
      (fun _ : ℝ => kerrMetric s M a x) :=
    funext (fun t => kerrMetric_cyclic_shift s M a k hk x t)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 (kerrMetric s M a x))

/-- All applicability is earned for BOTH EF signs and ALL real radii on the
literal full regular nonpolar domain. No Delta or r != 0 restriction occurs. -/
theorem kerrMetric_applicability (s M a : ℝ) (hs : s ^ 2 = 1) :
    IsOpen (regularDomain a) ∧ ContDiffOn ℝ ω (kerrMetric s M a) (regularDomain a) ∧
      (∀ x ∈ regularDomain a, ∀ u v : E4, kerrMetric s M a x u v = kerrMetric s M a x v u) ∧
      (∀ x ∈ regularDomain a, ∀ u : E4, (∀ w : E4, kerrMetric s M a x u w = 0) → u = 0) ∧
      (∀ k : Fin 4, k = 0 ∨ k = 3 → ∀ x ∈ regularDomain a,
        fderiv ℝ (kerrMetric s M a) x (coordinateVector k) = 0) := by
  refine ⟨regularDomain_open a, ?_, ?_, kerrMetric_nondegenerate s M a hs, ?_⟩
  · exact fun x hx => (kerrMetric_contDiffAt s M a x hx.1).contDiffWithinAt
  · intro x hx u v
    rw [kerrMetric_apply, kerrMetric_apply]
    dsimp only [C2KerrRingCurvature.coordinatePairing]
    ring
  · exact fun k hk x hx => kerrMetric_cyclic_derivative s M a k hk x hx

/-- Project -+++ convention: E=-p_0. No mass/affine normalization is imposed. -/
def energy (s M a : ℝ) (x v : E4) : ℝ := -kerrMetric s M a x v (coordinateVector 0)
/-- Project -+++ convention: Phi=p_3. -/
def angularMomentum (s M a : ℝ) (x v : E4) : ℝ := kerrMetric s M a x v (coordinateVector 3)

/-- Literal full-metric energy/angular momentum, BEFORE any equator restriction. -/
theorem energy_angular_formulas (s M a : ℝ) (x v : E4) :
    energy s M a x v = (1-2*M*x 1/Sigma a x)*v 0 - s*v 1 +
      a*(2*M*x 1/Sigma a x)*(Real.sin (x 2))^2*v 3 ∧
    angularMomentum s M a x v = -a*(2*M*x 1/Sigma a x)*(Real.sin (x 2))^2*v 0 -
      s*a*(Real.sin (x 2))^2*v 1 +
      (Sigma a x*(Real.sin (x 2))^2 +
        a^2*(1+2*M*x 1/Sigma a x)*(Real.sin (x 2))^4)*v 3 := by
  constructor <;> simp (config := {congrConsts := false}) [energy, angularMomentum, kerrMetric_apply, C2KerrRingCurvature.coordinatePairing,
    coordinateVector, C2KerrEquatorialDerivativeBridges.Sigma] <;> ring

/-- Actual cyclic energy and angular momentum have derivative ZERO and are
conserved along literal full-metric Gamma affine geodesics on closed intervals. -/
theorem energy_angular_conserved (s M a : ℝ) (hs : s ^ 2 = 1) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r, q t ∈ regularDomain a)
    (hq : ∀ t ∈ Icc l r, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r, HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r,
      HasDerivAt (fun τ => energy s M a (q τ) (v τ)) 0 t ∧
      HasDerivAt (fun τ => angularMomentum s M a (q τ) (v τ)) 0 t ∧
      energy s M a (q t) (v t) = energy s M a (q t₀) (v t₀) ∧
      angularMomentum s M a (q t) (v t) = angularMomentum s M a (q t₀) (v t₀) := by
  obtain ⟨hU, hg, hsym, hnd, hcyc⟩ := kerrMetric_applicability s M a hs
  have hc (k : Fin 4) (hk : k = 0 ∨ k = 3) := cyclicMomentum_conserved
    (kerrMetric s M a) hU hg hnd (coordinateVector k) (hcyc k hk) q v l r t₀ ht₀ hQ hq hv
  intro t ht
  have h0 := cyclicMomentum_hasDerivAt_zero (kerrMetric s M a) hU hg hnd
    (coordinateVector 0) (hcyc 0 (Or.inl rfl)) q v t (hQ t ht) (hq t ht) (hv t ht)
  have h3 := cyclicMomentum_hasDerivAt_zero (kerrMetric s M a) hU hg hnd
    (coordinateVector 3) (hcyc 3 (Or.inr rfl)) q v t (hQ t ht) (hq t ht) (hv t ht)
  refine ⟨?_, h3, ?_, hc 3 (Or.inr rfl) t ht⟩
  · simpa (config := {congrConsts := false}) only [neg_zero] using h0.neg
  · exact congrArg Neg.neg (hc 0 (Or.inl rfl) t ht)

variable (P : C2KerrCornerAttachment.Parameters)

def nativeEnergy (c : Chart) (q : ℝ → E4) (t : ℝ) : ℝ :=
  -metric P (attachedEuler P c (q t))
    (mfderiv 𝓘(ℝ,ℝ) NativeModel (attachedEuler P c ∘ q) t 1)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) (coordinateVector 0))
def nativeAngularMomentum (c : Chart) (q : ℝ → E4) (t : ℝ) : ℝ :=
  metric P (attachedEuler P c (q t))
    (mfderiv 𝓘(ℝ,ℝ) NativeModel (attachedEuler P c ∘ q) t 1)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) (coordinateVector 3))

private theorem native_velocity (c : Chart) (q v : ℝ → E4) (t : ℝ)
    (hx : q t ∈ eulerRegularSet P) (hq : HasDerivAt q (v t) t) :
    mfderiv 𝓘(ℝ,ℝ) NativeModel (attachedEuler P c ∘ q) t 1 =
      mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t) (v t) := by
  have hc := mfderiv_comp_apply t
    ((attachedEuler_analyticAt P c (q t) hx).mdifferentiableAt (by simp))
    hq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv, hq.hasFDerivAt.fderiv] at hc
  have hunit : (ContinuousLinearMap.toSpanSingleton ℝ (v t)) (1 : ℝ) = v t := by
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact hc.trans (congrArg
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (q t)) hunit)

/-- Literal source-native velocity/metric readouts and conservation on earned
regular nonpolar Euler domains. This does not identify arbitrary global native
geodesics with this Euler Gamma equation, or extend cyclic directions to poles. -/
theorem native_energy_angular_conserved (c : Chart) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r, q t ∈ eulerRegularSet P ∧ Real.sin (q t 2) ≠ 0)
    (hq : ∀ t ∈ Icc l r, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r, HasDerivAt v
      (-Gamma (kerrMetric (chartSign c) P.M P.a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r,
      nativeEnergy P c q t = energy (chartSign c) P.M P.a (q t) (v t) ∧
      nativeAngularMomentum P c q t = angularMomentum (chartSign c) P.M P.a (q t) (v t) ∧
      nativeEnergy P c q t = nativeEnergy P c q t₀ ∧
      nativeAngularMomentum P c q t = nativeAngularMomentum P c q t₀ := by
  have hreg : ∀ t ∈ Icc l r, q t ∈ regularDomain P.a := fun t ht =>
    ⟨ne_of_gt ((eulerRegularSet_formula P (q t)).mp (hQ t ht).1), (hQ t ht).2⟩
  have hconst := energy_angular_conserved (chartSign c) P.M P.a (chartSign_square c)
    q v l r t₀ ht₀ hreg hq hv
  have hreturn (t : ℝ) (ht : t ∈ Icc l r) :
      nativeEnergy P c q t = energy (chartSign c) P.M P.a (q t) (v t) ∧
      nativeAngularMomentum P c q t = angularMomentum (chartSign c) P.M P.a (q t) (v t) := by
    constructor
    · unfold nativeEnergy energy
      rw [native_velocity P c q v t (hQ t ht).1 (hq t ht),
        attachedEuler_metric_return P c (q t) (v t) _ (hQ t ht).1, kerrMetric_apply]
    · unfold nativeAngularMomentum angularMomentum
      rw [native_velocity P c q v t (hQ t ht).1 (hq t ht),
        attachedEuler_metric_return P c (q t) (v t) _ (hQ t ht).1, kerrMetric_apply]
  intro t ht
  refine ⟨(hreturn t ht).1, (hreturn t ht).2, ?_, ?_⟩
  · exact (hreturn t ht).1.trans ((hconst t ht).2.2.1.trans (hreturn t₀ ht₀).1.symm)
  · exact (hreturn t ht).2.trans ((hconst t ht).2.2.2.trans (hreturn t₀ ht₀).2.symm)

end SixBirdsQGGR.Continuum.C2KerrCyclicFirstIntegrals

end
