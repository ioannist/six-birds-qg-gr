import SixBirdsQGGR.Continuum.KerrCarterQuadraticIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
P5352 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Literal squared polar/radial potentials from SAME full metric, ACTUAL
massSquared=-g(v,v), E/Phi and actual Q. Both s^2=1 signs and ALL real
regular nonpolar coordinates. No Delta/radial-sign/r!=0 denominator.
Mass conservation is earned independently from actual Gamma compatibility;
closed-interval potentials use ACTUAL readouts at the chosen actual base time.
P5344 Q is frozen SOURCE ONLY/pending. Root owns compiler/axiom qualification.
No square-root sign choice, Hamilton-Jacobi/global/native/polar endpoint or
Carter/maximality classification claim. No tests or generators were run.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrSeparatedPotentials
open C2AmbientLorentzChartConnection (E4 Metric Gamma)
open C2KerrCyclicFirstIntegrals (kerrMetric regularDomain energy angularMomentum)
open C2KerrCarterQuadraticIntegral (massSquared polarMomentum carterQ carterK)
open C2KerrEquatorialDerivativeBridges (Sigma)
open C2KerrHorizonTransition (Delta)

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- Carter's uncharged Theta, with actual massSquared used in applications. -/
def polarPotential (a μ E Φ Q θ : ℝ) : ℝ :=
  Q - (Real.cos θ)^2 * (a^2*(μ-E^2) + Φ^2/(Real.sin θ)^2)

/-- Carter's uncharged R, polynomial in r and Delta; no Delta inverse. -/
def radialPotential (M a μ E Φ Q r : ℝ) : ℝ :=
  (E*(r^2+a^2)-a*Φ)^2 - Delta M a r*(μ*r^2+(Φ-a*E)^2+Q)

private theorem metric_pairing (s M a : ℝ) (x v w : E4) :
    kerrMetric s M a x v w = C2KerrRingCurvature.coordinatePairing s M a x v w := by
  have he : kerrMetric s M a x v w =
      ∑ i,∑ j,C2KerrRingCurvature.fullMetric s M a x i j*v i*w j := by
    simp (config := {congrConsts := false}) only [kerrMetric,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact he.trans (C2KerrRingCurvature.fullMetric_pairing s M a x v w)

/-- Literal full-metric polar square. True for every s; the radial return
below additionally uses s^2=1. No polar velocity or free normalization input. -/
theorem polar_squared_actual (s M a : ℝ) (x v : E4) (hx : x ∈ regularDomain a) :
    (Sigma a x)^2*(v 2)^2 =
      polarPotential a (massSquared s M a x v) (energy s M a x v)
        (angularMomentum s M a x v) (carterQ s M a x v) (x 2) := by
  have h := (C2KerrCarterQuadraticIntegral.carterQ_formula s M a x v hx.2).1
  unfold polarPotential
  linarith

/-- Literal radial square EARNED from the SAME actual full metric and its
actual E/Phi/mass/Q readouts. The proof derives both radial factorizations;
no separation/potential equation is an input. BOTH EF signs and every real
regular radius, including r=0 when Sigma!=0; Delta may vanish. -/
theorem radial_squared_actual (s M a : ℝ) (hs : s^2=1) (x v : E4)
    (hx : x ∈ regularDomain a) :
    (Sigma a x)^2*(v 1)^2 =
      radialPotential M a (massSquared s M a x v) (energy s M a x v)
        (angularMomentum s M a x v) (carterQ s M a x v) (x 1) := by
  let S := Sigma a x
  let B := (Real.sin (x 2))^2
  let k := (x 1)^2+a^2
  let H := 2*M*x 1/S
  let A := v 0-a*B*v 3
  have hSn : S ≠ 0 := hx.1
  have hSB : S+a^2*B=k := by
    dsimp only [S,B,k,C2KerrEquatorialDerivativeBridges.Sigma]
    calc
      _ = (x 1)^2+a^2*((Real.sin (x 2))^2+(Real.cos (x 2))^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have hS : S=k-a^2*B := by linarith [hSB]
  have hSH : S*H=2*M*x 1 := by
    dsimp only [H]
    field_simp [hSn] <;> ring
  have hΔ : Delta M a (x 1)=k-S*H := by
    rw [hSH]
    dsimp only [k,C2KerrHorizonTransition.Delta]
    ring
  obtain ⟨hE,hL⟩ := C2KerrCyclicFirstIntegrals.energy_angular_formulas s M a x v
  have hE' : energy s M a x v=v 0-H*A-s*v 1 := by
    rw [hE]
    dsimp only [H,A,B,S]
    ring
  have hL' : angularMomentum s M a x v = -a*B*(H*A+s*v 1)+k*B*v 3 := by
    have hB4 : (Real.sin (x 2))^4 = B^2 := by
      dsimp only [B]
      ring
    rw [hL,hB4]
    change -a*H*B*v 0-s*a*B*v 1+(S*B+a^2*(1+H)*B^2)*v 3 = _
    rw [←hSB]
    dsimp only [A]
    ring
  have hW : energy s M a x v*k-a*angularMomentum s M a x v =
      Delta M a (x 1)*A-s*S*v 1 := by
    rw [hE',hL',hΔ,←hSB]
    dsimp only [A]
    ring
  have hLE : angularMomentum s M a x v-a*B*energy s M a x v = B*(k*v 3-a*v 0) := by
    rw [hE',hL']
    ring
  have hLE' : angularMomentum s M a x v = a*B*energy s M a x v+B*(k*v 3-a*v 0) := by
    linarith [hLE]
  have hAngular : (a*energy s M a x v*Real.sin (x 2)-
      angularMomentum s M a x v/Real.sin (x 2))^2 = B*(k*v 3-a*v 0)^2 := by
    rw [hLE']
    dsimp only [B]
    field_simp [hx.2] <;> ring
  have hNorm : kerrMetric s M a x v v =
      H*A^2-(v 0)^2+2*s*A*v 1+S*(v 2)^2+k*B*(v 3)^2 := by
    rw [metric_pairing]
    change -(1-H)*v 0*v 0+s*(v 0*v 1+v 1*v 0)-
      s*a*B*(v 3*v 1+v 1*v 3)-a*H*B*(v 3*v 0+v 0*v 3)+
      S*(v 2*v 2+B*v 3*v 3)+a^2*(1+H)*B^2*v 3*v 3 = _
    rw [←hSB]
    dsimp only [A]
    ring
  have hPolar2 : (polarMomentum s M a x v)^2=S^2*(v 2)^2 := by
    have hh := (C2KerrCarterQuadraticIntegral.carterQ_formula s M a x v hx.2).1
    dsimp only [carterQ] at hh
    change (polarMomentum s M a x v)^2 = (Sigma a x)^2*(v 2)^2
    linarith
  have hK : massSquared s M a x v*(x 1)^2+carterK s M a x v =
      Delta M a (x 1)*A^2-2*s*S*A*v 1 := by
    calc
      _ = massSquared s M a x v*S+S^2*(v 2)^2+B*(k*v 3-a*v 0)^2 := by
        dsimp only [carterK]
        rw [hPolar2,hAngular]
        dsimp only [S,C2KerrEquatorialDerivativeBridges.Sigma]
        ring
      _ = _ := by
        dsimp only [massSquared]
        rw [hNorm,hΔ,hS]
        dsimp only [A]
        ring
  have hQK := (C2KerrCarterQuadraticIntegral.carterQ_formula s M a x v hx.2).2
  unfold radialPotential
  rw [hQK]
  have hbracket : massSquared s M a x v*(x 1)^2+
      (angularMomentum s M a x v-a*energy s M a x v)^2+
      (carterK s M a x v-(angularMomentum s M a x v-a*energy s M a x v)^2) =
        massSquared s M a x v*(x 1)^2+carterK s M a x v := by ring
  rw [hbracket,hW,hK]
  change S^2*(v 1)^2 = (Delta M a (x 1)*A-s*S*v 1)^2-
    Delta M a (x 1)*(Delta M a (x 1)*A^2-2*s*S*A*v 1)
  calc
    _ = s^2*S^2*(v 1)^2 := by rw [hs]; ring
    _ = _ := by ring

private theorem massSquared_hasDerivAt_zero (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun τ => massSquared s M a (q τ) (v τ)) 0 t := by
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
    simp (config := {congrConsts := false}) only [map_neg,ContinuousLinearMap.neg_apply]
    ring
  simpa (config := {congrConsts := false}) only [neg_zero] using (hd.congr_deriv hz).neg

/-- Actual massSquared ZERO derivative and CLOSED-interval conservation.
Derived here from actual Gamma compatibility; no private P5344 theorem is
imported and no free mass/normalization/conservation input is supplied. -/
theorem massSquared_conserved (s M a : ℝ) (hs : s^2=1) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r,q t ∈ regularDomain a)
    (hq : ∀ t ∈ Icc l r,HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r,HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r,
      HasDerivAt (fun τ => massSquared s M a (q τ) (v τ)) 0 t ∧
      massSquared s M a (q t) (v t)=massSquared s M a (q t₀) (v t₀) := by
  have hzero := fun t ht => massSquared_hasDerivAt_zero s M a hs q v t (hQ t ht) (hq t ht) (hv t ht)
  have hc : ∀ t ∈ Icc l r,massSquared s M a (q t) (v t)=massSquared s M a (q l) (v l) := by
    apply constant_of_has_deriv_right_zero
    · exact fun t ht => (hzero t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hzero t (mem_Icc_of_Ico ht)).hasDerivWithinAt
  exact fun t ht => ⟨hzero t ht,(hc t ht).trans (hc t₀ ht₀).symm⟩

/-- Both squared potentials on a CLOSED actual affine-geodesic interval,
with E/Phi/massSquared/Q fixed to their ACTUAL readouts at actual base t₀.
No supplied constants/separation equations or square-root signs. -/
theorem squared_potentials_on_closed_interval (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hQ : ∀ t ∈ Icc l r,q t ∈ regularDomain a)
    (hq : ∀ t ∈ Icc l r,HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc l r,HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc l r,
      (Sigma a (q t))^2*(v t 2)^2 =
        polarPotential a (massSquared s M a (q t₀) (v t₀))
          (energy s M a (q t₀) (v t₀)) (angularMomentum s M a (q t₀) (v t₀))
          (carterQ s M a (q t₀) (v t₀)) (q t 2) ∧
      (Sigma a (q t))^2*(v t 1)^2 =
        radialPotential M a (massSquared s M a (q t₀) (v t₀))
          (energy s M a (q t₀) (v t₀)) (angularMomentum s M a (q t₀) (v t₀))
          (carterQ s M a (q t₀) (v t₀)) (q t 1) := by
  have hm := massSquared_conserved s M a hs q v l r t₀ ht₀ hQ hq hv
  have he := C2KerrCyclicFirstIntegrals.energy_angular_conserved s M a hs q v l r t₀ ht₀ hQ hq hv
  have hQconst := C2KerrCarterQuadraticIntegral.carterQ_conserved s M a hs q v l r t₀ ht₀ hQ hq hv
  intro t ht
  have hp := polar_squared_actual s M a (q t) (v t) (hQ t ht)
  have hr := radial_squared_actual s M a hs (q t) (v t) (hQ t ht)
  rw [(hm t ht).2,(he t ht).2.2.1,(he t ht).2.2.2,hQconst t ht] at hp hr
  exact ⟨hp,hr⟩

end SixBirdsQGGR.Continuum.C2KerrSeparatedPotentials
end
