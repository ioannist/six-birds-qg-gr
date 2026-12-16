import SixBirdsQGGR.Continuum.KerrSeparatedPotentials
import SixBirdsQGGR.Continuum.NativeEulerGeodesicFirstIntegrals
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FunProp

/-!
P5396, original V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCREDITED.
Actual Kerr radial acceleration, including radial-velocity zero, obtained
from actual first-integral derivatives and phase-velocity continuity.
No density in TIME, nonstuck premise, or separated acceleration input.
Root owns all compiler/import/axiom qualification. Three public targets;
all other proofs below are private. Endpoint, Mino-time and ring uniqueness
remain unpaid. The native return is local on an EARNED open Euler region.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Classical Manifold

namespace SixBirdsQGGR.Continuum.C2NativeRadialAcceleration
open C2AmbientLorentzChartConnection (E4 Metric Gamma)
open C2KerrCyclicFirstIntegrals (kerrMetric regularDomain energy angularMomentum)
open C2KerrCarterQuadraticIntegral (massSquared carterQ)
open C2KerrSeparatedPotentials (radialPotential)
open C2KerrEquatorialDerivativeBridges (Sigma)
open C2KerrHorizonTransition (Delta)

private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- One half of the r derivative of R with ALL five constants fixed. -/
def radialHalfDerivative (M a μ E Φ Q r : ℝ) : ℝ :=
  2*E*r*(E*(r^2+a^2)-a*Φ) -
    (r-M)*(μ*r^2+(Φ-a*E)^2+Q) - μ*r*Delta M a r

/-- The actual first variation D Sigma(x)[v], retaining the theta term. -/
def sigmaVelocity (a : ℝ) (x v : E4) : ℝ :=
  2*x 1*v 1 - 2*a^2*Real.cos (x 2)*Real.sin (x 2)*v 2

/-- Sigma times the actual affine derivative of Sigma times radial velocity.
The second summand is the actual Kerr connection, not a supplied force. -/
def phaseWeightedAcceleration (s M a : ℝ) (x v : E4) : ℝ :=
  Sigma a x * (sigmaVelocity a x v * v 1 -
    Sigma a x * (Gamma (kerrMetric s M a) x v v) 1)

private theorem coordinate_hasDerivAt (q v : ℝ → E4) (t : ℝ)
    (hq : HasDerivAt q (v t) t) (i : Fin 4) :
    HasDerivAt (fun z => q z i) (v t i) t := by
  simpa (config := {congrConsts := false}) only [Function.comp_apply, ContinuousLinearMap.proj_apply] using
    ((ContinuousLinearMap.proj (R := ℝ) i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hq)

private theorem sigma_hasDerivAt (a : ℝ) (q v : ℝ → E4) (t : ℝ)
    (hq : HasDerivAt q (v t) t) :
    HasDerivAt (fun z => Sigma a (q z)) (sigmaVelocity a (q t) (v t)) t := by
  have h := ((coordinate_hasDerivAt q v t hq 1).pow 2).add
    ((((coordinate_hasDerivAt q v t hq 2).cos).pow 2).const_mul (a^2))
  apply h.congr_deriv
  dsimp only [sigmaVelocity]
  norm_num only [pow_one]
  ring

private theorem radialPotential_hasDerivAt (M a : ℝ)
    (μ E Φ Q r : ℝ → ℝ) (t d : ℝ)
    (hm : HasDerivAt μ 0 t) (he : HasDerivAt E 0 t)
    (hp : HasDerivAt Φ 0 t) (hQ : HasDerivAt Q 0 t)
    (hr : HasDerivAt r d t) :
    HasDerivAt (fun z => radialPotential M a (μ z) (E z) (Φ z) (Q z) (r z))
      (2 * radialHalfDerivative M a (μ t) (E t) (Φ t) (Q t) (r t) * d) t := by
  have hP := (he.mul ((hr.pow 2).add_const (a^2))).sub (hp.const_mul a)
  have hD := ((hr.pow 2).sub (hr.const_mul (2*M))).add_const (a^2)
  have hB := ((hm.mul (hr.pow 2)).add ((hp.sub (he.const_mul a)).pow 2)).add hQ
  have hd := (hP.pow 2).sub (hD.mul hB)
  apply hd.congr_deriv
  dsimp only [radialHalfDerivative, C2KerrHorizonTransition.Delta]
  norm_num only [pow_one,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
  ring

-- This differentiates the ACTUAL identity, not a trajectory certificate.
-- All four readout zeros are earned at this point; singleton intervals
-- are used only to expose the public pointwise mass/E/Phi derivative APIs.
private theorem nonzero_curve_acceleration (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t)
    (hn : v t 1 ≠ 0) :
    phaseWeightedAcceleration s M a (q t) (v t) =
      radialHalfDerivative M a (massSquared s M a (q t) (v t))
        (energy s M a (q t) (v t)) (angularMomentum s M a (q t) (v t))
        (carterQ s M a (q t) (v t)) (q t 1) := by
  have hreg : ∀ z ∈ Icc t t, q z ∈ regularDomain a := by
    intro z hz
    have hz' : z=t := le_antisymm hz.2 hz.1
    subst z
    exact ht
  have hqall : ∀ z ∈ Icc t t, HasDerivAt q (v z) z := by
    intro z hz
    have hz' : z=t := le_antisymm hz.2 hz.1
    subst z
    exact hq
  have hvall : ∀ z ∈ Icc t t,
      HasDerivAt v (-Gamma (kerrMetric s M a) (q z) (v z) (v z)) z := by
    intro z hz
    have hz' : z=t := le_antisymm hz.2 hz.1
    subst z
    exact hv
  have hm := (C2KerrSeparatedPotentials.massSquared_conserved s M a hs q v
    t t t (by simp) hreg hqall hvall t (by simp)).1
  have he := C2KerrCyclicFirstIntegrals.energy_angular_conserved s M a hs q v
    t t t (by simp) hreg hqall hvall t (by simp)
  have hQ := C2KerrCarterQuadraticIntegral.carterQ_hasDerivAt_zero s M a hs q v t ht hq hv
  have hr := coordinate_hasDerivAt q v t hq 1
  have hS := sigma_hasDerivAt a q v t hq
  have hdv : HasDerivAt (fun z => v z 1)
      (-(Gamma (kerrMetric s M a) (q t) (v t) (v t)) 1) t := by
    simpa (config := {congrConsts := false}) only [Function.comp_apply, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv)
  have hleft := (hS.pow 2).mul (hdv.pow 2)
  have hright := radialPotential_hasDerivAt M a _ _ _ _ _ t (v t 1) hm he.1 he.2.1 hQ hr
  obtain ⟨hU,hg,hsym,hnd,hcyc⟩ := C2KerrCyclicFirstIntegrals.kerrMetric_applicability s M a hs
  have heq : (fun z => (Sigma a (q z))^2*(v z 1)^2) =ᶠ[𝓝 t]
      (fun z => radialPotential M a (massSquared s M a (q z) (v z))
        (energy s M a (q z) (v z)) (angularMomentum s M a (q z) (v z))
        (carterQ s M a (q z) (v z)) (q z 1)) := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)] with z hz
    exact C2KerrSeparatedPotentials.radial_squared_actual s M a hs (q z) (v z) hz
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  norm_num only [pow_one,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply] at hder
  have hcancel : (2*(v t 1)) *
      (phaseWeightedAcceleration s M a (q t) (v t) -
        radialHalfDerivative M a (massSquared s M a (q t) (v t))
          (energy s M a (q t) (v t)) (angularMomentum s M a (q t) (v t))
          (carterQ s M a (q t) (v t)) (q t 1)) = 0 := by
    dsimp only [phaseWeightedAcceleration]
    nlinarith only [hder]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero (by norm_num) hn))

private theorem phase_nonzero (s M a : ℝ) (hs : s^2=1)
    (x V : E4) (hx : x ∈ regularDomain a) (hn : V 1 ≠ 0) :
    phaseWeightedAcceleration s M a x V =
      radialHalfDerivative M a (massSquared s M a x V) (energy s M a x V)
        (angularMomentum s M a x V) (carterQ s M a x V) (x 1) := by
  let A := -Gamma (kerrMetric s M a) x V V
  let q : ℝ → E4 := fun z => x+z • V
  let v : ℝ → E4 := fun z => V+z • A
  have hq : HasDerivAt q (v 0) 0 := by
    simpa (config := {congrConsts := false}) only [q,v,zero_smul,add_zero,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const V)
  have hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q 0) (v 0) (v 0)) 0 := by
    simpa (config := {congrConsts := false}) only [q,v,A,zero_smul,add_zero,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) V).add ((hasDerivAt_id (0:ℝ)).smul_const A)
  simpa (config := {congrConsts := false}) only [q,v,zero_smul,add_zero] using
    nonzero_curve_acceleration s M a hs q v 0 (by simpa (config := {congrConsts := false}) only [q,zero_smul,add_zero] using hx)
      hq hv (by simpa (config := {congrConsts := false}) only [v,zero_smul,add_zero] using hn)

/-- Target 1. ACTUAL full real4 Kerr phase law at EVERY velocity, including
v_1=0. Both EF signs, all regular nonpolar signed radii, r=0 off-ring,
and Delta=0 retained. Extension is in PHASE VELOCITY, never in time. -/
theorem actual_phase_radial_acceleration (s M a : ℝ) (hs : s^2=1)
    (x v : E4) (hx : x ∈ regularDomain a) :
    phaseWeightedAcceleration s M a x v =
      radialHalfDerivative M a (massSquared s M a x v) (energy s M a x v)
        (angularMomentum s M a x v) (carterQ s M a x v) (x 1) := by
  by_cases hn : v 1 ≠ 0
  · exact phase_nonzero s M a hs x v hx hn
  · have hv0 : v 1=0 := not_ne_iff.mp hn
    let e : E4 := Pi.single 1 1
    let V : ℝ → E4 := fun z => v+z • e
    have hV : Continuous V := continuous_const.add (continuous_id.smul continuous_const)
    have hm : Continuous (fun z => massSquared s M a x (V z)) := by
      dsimp only [massSquared]
      exact ((continuous_const.clm_apply hV).clm_apply hV).neg
    have he : Continuous (fun z => energy s M a x (V z)) := by
      dsimp only [energy]
      exact ((continuous_const.clm_apply hV).clm_apply continuous_const).neg
    have hp : Continuous (fun z => angularMomentum s M a x (V z)) := by
      dsimp only [angularMomentum]
      exact (continuous_const.clm_apply hV).clm_apply continuous_const
    have hpolar : Continuous (fun z => C2KerrCarterQuadraticIntegral.polarMomentum s M a x (V z)) := by
      dsimp only [C2KerrCarterQuadraticIntegral.polarMomentum]
      exact (continuous_const.clm_apply hV).clm_apply continuous_const
    have hQ : Continuous (fun z => carterQ s M a x (V z)) := by
      dsimp only [carterQ]
      exact (hpolar.pow 2).add (continuous_const.mul
        ((continuous_const.mul (hm.sub (he.pow 2))).add ((hp.pow 2).div_const _)))
    have hΓ : Continuous (fun z => Gamma (kerrMetric s M a) x (V z) (V z)) :=
      (continuous_const.clm_apply hV).clm_apply hV
    have hleft : Continuous (fun z => phaseWeightedAcceleration s M a x (V z)) := by
      dsimp only [phaseWeightedAcceleration,sigmaVelocity]
      fun_prop
    have hright : Continuous (fun z => radialHalfDerivative M a
        (massSquared s M a x (V z)) (energy s M a x (V z))
        (angularMomentum s M a x (V z)) (carterQ s M a x (V z)) (x 1)) := by
      dsimp only [radialHalfDerivative]
      fun_prop
    have hnonzero : EqOn (fun z => phaseWeightedAcceleration s M a x (V z))
        (fun z => radialHalfDerivative M a (massSquared s M a x (V z))
          (energy s M a x (V z)) (angularMomentum s M a x (V z))
          (carterQ s M a x (V z)) (x 1)) ({0}ᶜ : Set ℝ) := by
      intro z hz
      apply phase_nonzero s M a hs x (V z) hx
      have hz0 : z≠0 := by simpa (config := {congrConsts := false}) only [mem_compl_iff,mem_singleton_iff] using hz
      simpa (config := {congrConsts := false}) only [V,e,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,hv0,zero_add] using hz0
    have hzero := hnonzero.closure hleft hright ((dense_compl_singleton (0:ℝ)) 0)
    simpa (config := {congrConsts := false}) only [V,zero_smul,add_zero] using hzero

/-- Target 2. Actual affine curve law, including dr=0. Multiplying the
displayed derivative by Sigma gives R_r/2, i.e. the Mino radial force.
No Mino reparameterization or endpoint claim is hidden in this statement. -/
theorem actual_curve_radial_acceleration (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (t : ℝ) (ht : q t ∈ regularDomain a)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    HasDerivAt (fun z => Sigma a (q z)*v z 1)
      (radialHalfDerivative M a (massSquared s M a (q t) (v t))
        (energy s M a (q t) (v t)) (angularMomentum s M a (q t) (v t))
        (carterQ s M a (q t) (v t)) (q t 1) / Sigma a (q t)) t := by
  have hdv : HasDerivAt (fun z => v z 1)
      (-(Gamma (kerrMetric s M a) (q t) (v t) (v t)) 1) t := by
    simpa (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv)
  apply ((sigma_hasDerivAt a q v t hq).mul hdv).congr_deriv
  have h := actual_phase_radial_acceleration s M a hs (q t) (v t) ht
  apply (eq_div_iff ht.1).mpr
  calc
    _ = phaseWeightedAcceleration s M a (q t) (v t) := by
      dsimp only [phaseWeightedAcceleration]
      simp (config := {congrConsts := false}) only [Pi.neg_apply,mul_neg]
      ring
    _ = _ := h

open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrAllChartLocalConnection
open C2KerrGlobalCurvatureTensor
open C2CarterRegularEF.Patches (Chart)
open C2NativeEulerGeodesicFirstIntegrals (LocalEulerFirstIntegrals eulerReadout localTime)

/-- Target 3. Construct the SAME actual native Euler neighborhood and
return the acceleration there. Ordinary native C2 and affinity in EVERY
containing allChart are the inputs. The output record is NEVER an input. -/
theorem actual_native_local_radial_acceleration (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x : E4) (hx : x ∈ eulerRegularSet P)
    (hθ : Real.sin (x 2) ≠ 0) (δ : ℝ → Attached P)
    (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) NativeModel 2 δ J)
    (haff : ∀ a : Piece, ∀ p : Sphere, ∀ t ∈ J, δ t ∈ (allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (hcenter : δ t₀=attachedEuler P c x) :
    ∃ L : LocalEulerFirstIntegrals P c x hθ δ J t₀,
      ∀ t ∈ localTime P δ J L.nativeNeighborhood,
        let q := eulerReadout P c x hθ δ
        HasDerivAt (fun z => Sigma P.a (q z)*deriv q z 1)
          (radialHalfDerivative P.M P.a (massSquared (chartSign c) P.M P.a (q t) (deriv q t))
            (energy (chartSign c) P.M P.a (q t) (deriv q t))
            (angularMomentum (chartSign c) P.M P.a (q t) (deriv q t))
            (carterQ (chartSign c) P.M P.a (q t) (deriv q t)) (q t 1) /
              Sigma P.a (q t)) t := by
  obtain ⟨L⟩ := C2NativeEulerGeodesicFirstIntegrals.native_euler_geodesic_first_integrals
    P c x hx hθ δ J hJ hδ haff t₀ ht₀ hcenter
  refine ⟨L,?_⟩
  intro t ht
  have hr := L.readout_regular ht
  have hregular : eulerReadout P c x hθ δ t ∈ regularDomain P.a :=
    ⟨ne_of_gt ((eulerRegularSet_formula P _).mp hr.1),hr.2⟩
  exact actual_curve_radial_acceleration (chartSign c) P.M P.a (chartSign_square c)
    (eulerReadout P c x hθ δ) (deriv (eulerReadout P c x hθ δ)) t hregular
    (L.affine t ht).1 (L.affine t ht).2

end SixBirdsQGGR.Continuum.C2NativeRadialAcceleration
end
