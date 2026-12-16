import SixBirdsQGGR.Literature.ActualConnectedSourceReturn

/-! P6440 source candidate, NOT COMPILED. Norm-continuous feedback of the
SAME common quadratic source preserves its earned connected g^2 coefficient.
No nonlinear solution, source identification or amplitude jet is supplied.
ROOT alone compiles and qualifies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Topology InnerProductSpace
open Filter Set MeasureTheory

namespace SixBirdsQGGR.Literature.ActualSourceFeedbackReturn
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments
open ActualOccupationEvolutionLimit ActualFiniteOrderSourceReturn
open ActualSourceSecondTaylorExpansion ActualConnectedSourceReturn

local instance feedbackFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance feedbackFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance feedbackFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance feedbackFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance feedbackFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance feedbackFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance feedbackFockModule : Module ℂ Fock := limitFockModule
local instance feedbackFockReal : NormedSpace ℝ Fock := limitFockReal
local instance feedbackFockRealModule : Module ℝ Fock := limitFockRealModule
local instance feedbackPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance feedbackPairModule : Module ℂ PairTensor := limitPairModule

local instance feedbackOneOperatorRing : NormedRing ActualCutoffEvolutionMoments.OneOp :=
  ContinuousLinearMap.toNormedRing
local instance feedbackFockOperatorRing : NormedRing (Fock →L[ℂ] Fock) :=
  ContinuousLinearMap.toNormedRing

variable {T : ℝ}

/-- Only convergence of the four independent coefficient FIELDS in their
compact-time sup norms. All P(g) are lawful Coefficients by their type. -/
structure FieldConverges (P : ℝ → Coefficients T) (P0 : Coefficients T) : Prop where
  nu : Tendsto (fun g => (P g).nu) (𝓝[≠] 0) (𝓝 P0.nu)
  A : Tendsto (fun g => (P g).A) (𝓝[≠] 0) (𝓝 P0.A)
  B : Tendsto (fun g => (P g).B) (𝓝[≠] 0) (𝓝 P0.B)
  C : Tendsto (fun g => (P g).C) (𝓝[≠] 0) (𝓝 P0.C)

private def fieldDistance (P Q : Coefficients T) : ℝ :=
  ‖P.nu-Q.nu‖+‖P.A-Q.A‖+‖P.B-Q.B‖+2*‖P.C-Q.C‖

private theorem fieldDistance_nonneg (P Q : Coefficients T) :
    0 ≤ fieldDistance P Q := by unfold fieldDistance; positivity

private theorem fieldDistance_tendsto (P : ℝ → Coefficients T) (P0 : Coefficients T)
    (hP : FieldConverges P P0) :
    Tendsto (fun g => fieldDistance (P g) P0) (𝓝[≠] 0) (𝓝 0) := by
  have hn := (hP.nu.sub_const P0.nu).norm
  have ha : Tendsto (fun g => ‖(P g).A-P0.A‖) (𝓝[≠] 0) (𝓝 0) := by
    with_reducible_and_instances
      simpa only [sub_self, norm_zero] using (hP.A.sub_const P0.A).norm
  have hb : Tendsto (fun g => ‖(P g).B-P0.B‖) (𝓝[≠] 0) (𝓝 0) := by
    with_reducible_and_instances
      simpa only [sub_self, norm_zero] using (hP.B.sub_const P0.B).norm
  have hc := ((hP.C.sub_const P0.C).norm).const_mul 2
  simpa only [fieldDistance, sub_self, norm_zero, mul_zero, add_zero] using
    ((hn.add ha).add hb).add hc

private theorem point_distance_le (P Q : Coefficients T) (t : Window T) :
    hSize (P.nu t-Q.nu t) (P.A t-Q.A t) (P.B t-Q.B t) (P.C t-Q.C t) ≤
      fieldDistance P Q := by
  have hn := (P.nu-Q.nu).norm_coe_le_norm t
  have ha := (P.A-Q.A).norm_coe_le_norm t
  have hb := (P.B-Q.B).norm_coe_le_norm t
  have hc := (P.C-Q.C).norm_coe_le_norm t
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at hn ha hb hc
  unfold hSize fieldDistance
  linarith

/-- Fixed occupation cap is used only for the two actual ordered
coefficients; the final evolution and cubic remainder are the full source. -/
private theorem generator_difference (hbar : ℝ) (hhbar : 0 < hbar) (L : ℕ)
    (P Q : Coefficients T) :
    ‖physicalGenerator hbar L P.nu P.A P.B P.C-
      physicalGenerator hbar L Q.nu Q.A Q.B Q.C‖ ≤
        (1/hbar)*((L+1:ℕ):ℝ)*fieldDistance P Q := by
  have hd := fieldDistance_nonneg P Q
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖phaseRate hbar • cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t)-
    phaseRate hbar • cutoffHamiltonian L (Q.nu t) (Q.A t) (Q.B t) (Q.C t)‖ ≤ _
  rw [← smul_sub, norm_smul]
  have hn : ‖phaseRate hbar‖=1/hbar := by
    simp [phaseRate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhbar]
  rw [hn]
  calc
    _ ≤ (1/hbar)*(((L+1:ℕ):ℝ)*hSize (P.nu t-Q.nu t)
        (P.A t-Q.A t) (P.B t-Q.B t) (P.C t-Q.C t)) :=
      mul_le_mul_of_nonneg_left
        (cutoffHamiltonian_difference_bound L (P.nu t) (Q.nu t)
          (P.A t) (P.B t) (Q.A t) (Q.B t) (P.C t) (Q.C t)) (by positivity)
    _ ≤ (1/hbar)*(((L+1:ℕ):ℝ)*fieldDistance P Q) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (point_distance_le P Q t) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem generator_tendsto (hbar : ℝ) (hhbar : 0 < hbar) (L : ℕ)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0) :
    Tendsto (fun g => physicalGenerator hbar L (P g).nu (P g).A (P g).B (P g).C)
      (𝓝[≠] 0) (𝓝 (physicalGenerator hbar L P0.nu P0.A P0.B P0.C)) := by
  with_reducible_and_instances apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (fieldDistance_tendsto P P0 hP).const_mul ((1/hbar)*((L+1:ℕ):ℝ))
  have hz : Tendsto (fun g => ((1/hbar)*((L+1:ℕ):ℝ))*fieldDistance (P g) P0)
      (𝓝[≠] 0) (𝓝 0) := by simpa only [mul_zero] using ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun g => generator_difference hbar hhbar L (P g) P0) hz

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

local instance feedbackGenericOperatorRing : NormedRing (H →L[ℂ] H) :=
  ContinuousLinearMap.toNormedRing

local instance feedbackVolterraOperatorRing : NormedRing (Curves T H →L[ℂ] Curves T H) :=
  ContinuousLinearMap.toNormedRing

private theorem volterra_norm (hT : 0 ≤ T) (K : Curves T (H →L[ℂ] H)) :
    ‖volterra hT K‖ ≤ ‖K‖*T := by
  exact (volterra hT K).opNorm_le_bound (by positivity)
    (fun f => volterraLinear_bound hT K f)

private theorem volterra_sub (hT : 0 ≤ T) (K D : Curves T (H →L[ℂ] H)) :
    volterra hT (K-D)=volterra hT K-volterra hT D := by
  ext f t
  change (∫ s in (0:ℝ)..(t:ℝ), integrand hT (K-D) f s)=
    (∫ s in (0:ℝ)..(t:ℝ), integrand hT K f s)-
      (∫ s in (0:ℝ)..(t:ℝ), integrand hT D f s)
  have hi : integrand hT (K-D) f=integrand hT K f-integrand hT D f := by
    ext s
    change (K-D) (clip T hT s) (f (clip T hT s)) =
      K (clip T hT s) (f (clip T hT s))-D (clip T hT s) (f (clip T hT s))
    exact ContinuousLinearMap.sub_apply _ _ _
  rw [hi]
  exact intervalIntegral.integral_sub
    ((integrand hT K f).continuous.intervalIntegrable _ _)
    ((integrand hT D f).continuous.intervalIntegrable _ _)

private theorem volterra_tendsto (hT : 0 ≤ T)
    (K : ℝ → Curves T (H →L[ℂ] H)) (K0 : Curves T (H →L[ℂ] H))
    (hK : Tendsto K (𝓝[≠] 0) (𝓝 K0)) :
    Tendsto (fun g => volterra hT (K g)) (𝓝[≠] 0) (𝓝 (volterra hT K0)) := by
  with_reducible_and_instances apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun g => ‖K g-K0‖*T) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using ((hK.sub_const K0).norm).mul_const T
  apply squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) hn
  rw [← volterra_sub]
  exact volterra_norm hT (K g-K0)
end

/-- Continuity of the actual first/two ordered scalar coefficients, earned
from primitive field norms and actual Volterra integrals. -/
theorem orderedCoefficients_tendsto (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) :
    Tendsto (fun g => firstCoefficient hT hbar (P g) e N b) (𝓝[≠] 0)
        (𝓝 (firstCoefficient hT hbar P0 e N b)) ∧
      Tendsto (fun g => secondCoefficient hT hbar (P g) e N b) (𝓝[≠] 0)
        (𝓝 (secondCoefficient hT hbar P0 e N b)) := by
  let K := fun g => physicalGenerator hbar (N+N+4) (P g).nu (P g).A (P g).B (P g).C
  let K0 := physicalGenerator hbar (N+N+4) P0.nu P0.A P0.B P0.C
  let z : Curves T Fock := ContinuousMap.const (Window T) (sourceFock e N b)
  have hv := volterra_tendsto hT K K0 (generator_tendsto hbar hhbar (N+N+4) P P0 hP)
  have happ : Continuous (fun p : (Curves T Fock →L[ℂ] Curves T Fock) × Curves T Fock => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hf := happ.continuousAt.tendsto.comp (hv.prodMk_nhds
    (show Tendsto (fun _ : ℝ => z) (𝓝[≠] 0) (𝓝 z) from tendsto_const_nhds))
  have hs := happ.continuousAt.tendsto.comp (hv.prodMk_nhds hf)
  have hev : Continuous (fun f : Curves T Fock => f (terminalPoint T hT)) := by fun_prop
  have hip : Continuous (fun x : Fock => inner ℂ (sourceFock e N b) x) :=
    (innerSL ℂ (sourceFock e N b)).continuous
  constructor
  · delta firstCoefficient firstOrdered
    exact hip.continuousAt.tendsto.comp (hev.continuousAt.tendsto.comp hf)
  · delta secondCoefficient secondOrdered firstOrdered
    exact hip.continuousAt.tendsto.comp (hev.continuousAt.tendsto.comp hs)

/-- The independently explicit actual cubic budget itself converges.
Consequently its local uniform bound is earned, not an additional premise. -/
theorem cubicBudget_tendsto (hbar : ℝ) (P : ℝ → Coefficients T) (P0 : Coefficients T)
    (hP : FieldConverges P P0) (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) :
    Tendsto (fun g => cubicBudget hbar (P g) e N b) (𝓝[≠] 0)
      (𝓝 (cubicBudget hbar P0 e N b)) := by
  have hsize : Tendsto (fun g => sourceSize (P g)) (𝓝[≠] 0) (𝓝 (sourceSize P0)) := by
    delta sourceSize
    with_reducible_and_instances
      exact ((hP.nu.norm.add hP.A.norm).add hP.B.norm).add (hP.C.norm.const_mul 2)
  have hpow := (((hsize.const_mul T).div_const hbar).pow 3).const_mul 27
  have hrate := ((hP.C.norm.const_mul (2*((3:ℝ)^3-1))).div_const hbar).mul_const T
  delta cubicBudget momentRate
  exact (hpow.mul (Real.continuous_exp.continuousAt.tendsto.comp hrate)).mul_const
    ‖weightedEmbedding 3 (sourceCore e N b)‖

private def feedbackJet (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) (b : Branch) : ℂ :=
  (amplitude hT hbar hhbar (P g) e N g b-1-
    (g:ℂ)*firstCoefficient hT hbar (P g) e N b)/(g:ℂ)^2

private theorem feedbackJet_reconstruct (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (e : Fin 4 → OneParticle) (N : ℕ)
    (g : ℝ) (hg : g ≠ 0) (b : Branch) :
    amplitude hT hbar hhbar (P g) e N g b=1+
      (g:ℂ)*firstCoefficient hT hbar (P g) e N b+(g:ℂ)^2*feedbackJet hT hbar hhbar P e N g b := by
  have hgC : (g:ℂ) ≠ 0 := by exact_mod_cast hg
  unfold feedbackJet
  field_simp [hgC] <;> ring

private theorem small : ∀ᶠ g : ℝ in 𝓝[≠] 0, |g| ≤ 1 := by
  have h : ∀ᶠ g : ℝ in 𝓝 0, |g| < 1 := by
    exact (continuous_abs.tendsto (0:ℝ)).eventually
      (isOpen_Iio.mem_nhds (by norm_num : |(0:ℝ)| ∈ Iio 1))
  exact (h.mono (fun _ hg => hg.le)).filter_mono nhdsWithin_le_nhds

private theorem feedbackJet_tendsto (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (b : Branch) :
    Tendsto (fun g => feedbackJet hT hbar hhbar P e N g b) (𝓝[≠] 0)
      (𝓝 (secondCoefficient hT hbar P0 e N b)) := by
  let C0 := cubicBudget hbar P0 e N b+1
  have hu : ∀ᶠ g : ℝ in 𝓝[≠] 0, cubicBudget hbar (P g) e N b ≤ C0 := by
    have h := (cubicBudget_tendsto hbar P P0 hP e N b).eventually
      (isOpen_Iio.mem_nhds (show cubicBudget hbar P0 e N b < C0 by dsimp [C0]; linarith))
    exact h.mono (fun _ hg => hg.le)
  have hb : ∀ᶠ g : ℝ in 𝓝[≠] 0,
      ‖feedbackJet hT hbar hhbar P e N g b-secondCoefficient hT hbar (P g) e N b‖ ≤ C0*|g| := by
    filter_upwards [small, hu, self_mem_nhdsWithin] with g hg hu hg0
    have hgn : g ≠ 0 := by simpa using hg0
    have hgC : (g:ℂ) ≠ 0 := by exact_mod_cast hgn
    have heq : feedbackJet hT hbar hhbar P e N g b-secondCoefficient hT hbar (P g) e N b=
        (amplitude hT hbar hhbar (P g) e N g b-
          (1+(g:ℂ)*firstCoefficient hT hbar (P g) e N b+
            (g:ℂ)^2*secondCoefficient hT hbar (P g) e N b))/(g:ℂ)^2 := by
      unfold feedbackJet
      field_simp [hgC] <;> ring
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (|g|^3*cubicBudget hbar (P g) e N b)/|g|^2 :=
        div_le_div_of_nonneg_right (amplitude_cubic hT hbar hhbar (P g) e he N g hg b) (sq_nonneg _)
      _ = cubicBudget hbar (P g) e N b*|g| := by
        field_simp [abs_ne_zero.mpr hgn] <;> ring
      _ ≤ C0*|g| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hz : Tendsto (fun g : ℝ => C0*|g|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      ((continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul C0
  have h := (squeeze_zero_norm' hb hz).add
    (orderedCoefficients_tendsto hT hbar hhbar P P0 hP e N b).2
  simpa only [sub_add_cancel, zero_add] using h

private def jointJetPolynomial (p : (Branch → ℂ) × (ℂ × (Branch → ℂ))) : ℂ :=
  alt p.2.2+det p.1+p.2.1*(p.1 (0,0)*p.2.2 (1,1)+p.2.2 (0,0)*p.1 (1,1)-
    p.1 (0,1)*p.2.2 (1,0)-p.2.2 (0,1)*p.1 (1,0))+p.2.1^2*det p.2.2

private theorem determinant_identity (z a r : Branch → ℂ) (g : ℂ) (hg : g ≠ 0)
    (hz : ∀ b, z b=1+g*a b+g^2*r b) (ha : alt a=0) :
    det z/g^2=jointJetPolynomial (a,(g,r)) := by
  simp only [det, hz, jointJetPolynomial, alt]
  field_simp [hg]
  dsimp [alt] at ha
  linear_combination g*ha

/-- Actual varying-source determinant limit. No source differentiability,
desired jet, determinant limit or source-evolution equality is a premise. -/
theorem feedback_determinant_second_limit (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => det (amplitude hT hbar hhbar (P g) e N g)/(g:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (connectedCoefficient hT hbar P0 e N)) := by
  let a := fun g => firstCoefficient hT hbar (P g) e N
  let r := feedbackJet hT hbar hhbar P e N
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 (firstCoefficient hT hbar P0 e N)) :=
    tendsto_pi_nhds.2 (fun b => (orderedCoefficients_tendsto hT hbar hhbar P P0 hP e N b).1)
  have hr : Tendsto r (𝓝[≠] 0) (𝓝 (secondCoefficient hT hbar P0 e N)) :=
    tendsto_pi_nhds.2 (fun b => feedbackJet_tendsto hT hbar hhbar P P0 hP e he N b)
  have hg : Tendsto (fun g : ℝ => (g:ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hc : Continuous jointJetPolynomial := by unfold jointJetPolynomial alt det; fun_prop
  have ht := hc.continuousAt.tendsto.comp (ha.prodMk_nhds (hg.prodMk_nhds hr))
  have heq : (fun g : ℝ => jointJetPolynomial (a g,((g:ℂ),r g))) =ᶠ[𝓝[≠] 0]
      fun g => det (amplitude hT hbar hhbar (P g) e N g)/(g:ℂ)^2 := by
    filter_upwards [self_mem_nhdsWithin] with g hg0
    have hgn : g ≠ 0 := by simpa using hg0
    exact (determinant_identity _ (a g) (r g) (g:ℂ) (by exact_mod_cast hgn)
      (fun b => feedbackJet_reconstruct hT hbar hhbar P e N g hgn b)
      (firstCoefficient_alt_zero hT hbar (P g) e he N hN)).symm
  simpa only [jointJetPolynomial, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
    connectedCoefficient] using ht.congr' heq

private theorem feedback_amplitude_tendsto_one (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (b : Branch) :
    Tendsto (fun g => amplitude hT hbar hhbar (P g) e N g b) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have ha := (orderedCoefficients_tendsto hT hbar hhbar P P0 hP e N b).1
  have hr := feedbackJet_tendsto hT hbar hhbar P P0 hP e he N b
  have hg : Tendsto (fun g : ℝ => (g:ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun _ : ℝ => (1:ℂ)) (𝓝[≠] 0) (𝓝 1) := tendsto_const_nhds
  have ht := (h1.add (hg.mul ha)).add ((hg.pow 2).mul hr)
  have ht' : Tendsto (fun g : ℝ => 1+(g:ℂ)*firstCoefficient hT hbar (P g) e N b+
      (g:ℂ)^2*feedbackJet hT hbar hhbar P e N g b) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using ht
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg0
  exact (feedbackJet_reconstruct hT hbar hhbar P e N g (by simpa using hg0) b).symm

private theorem feedback_weight_tendsto_four (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) :
    Tendsto (fun g => ActualConnectedSourceReturn.weight (amplitude hT hbar hhbar (P g) e N g)) (𝓝[≠] (0:ℝ)) (𝓝 4) := by
  have h b := (feedback_amplitude_tendsto_one hT hbar hhbar P P0 hP e he N b).norm.pow 2
  simpa only [ActualConnectedSourceReturn.weight, norm_one, one_pow, show ((1:ℝ)+1+1+1)=4 by norm_num] using
    (((h (0,0)).add (h (1,1))).add (h (0,1))).add (h (1,0))

/-- Earned positive Born event for the actual U(scaleCoefficients g (P g)). -/
theorem feedback_success_eventually_positive (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, 0 < ‖successfulSpin hT hbar hhbar (P g) e N g‖^2 := by
  have ht := (feedback_weight_tendsto_four hT hbar hhbar P P0 hP e he N).eventually
    (isOpen_Ioi.mem_nhds (by norm_num : (4:ℝ) ∈ Ioi 0))
  filter_upwards [ht] with g hg
  rw [successfulSpin_weight]
  exact div_pos hg (by norm_num)

/-- The direct feedback law. Any norm-continuous family of lawful common
quadratic sources with the same leading fields has the same actual native
g^2 coefficient. A self-consistent solution and its P0 identification are
separate physical applicability duties. -/
theorem feedback_native_second_limit (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => nativeNegativity hT hbar hhbar (P g) e N g/g^2)
      (𝓝[≠] 0) (𝓝 (‖connectedCoefficient hT hbar P0 e N‖/4)) := by
  have hd := (feedback_determinant_second_limit hT hbar hhbar P P0 hP e he N hN).norm
  have hw := feedback_weight_tendsto_four hT hbar hhbar P P0 hP e he N
  have ht := hd.div hw (by norm_num : (4:ℝ) ≠ 0)
  have hp := feedback_success_eventually_positive hT hbar hhbar P P0 hP e he N
  apply ht.congr'
  filter_upwards [hp, self_mem_nhdsWithin] with g hg hg0
  have hgn : g ≠ 0 := by simpa using hg0
  have hweight : 0 < ActualConnectedSourceReturn.weight (amplitude hT hbar hhbar (P g) e N g) := by
    rw [successfulSpin_weight] at hg
    linarith
  change ‖det (amplitude hT hbar hhbar (P g) e N g)/(g:ℂ)^2‖ /
    ActualConnectedSourceReturn.weight (amplitude hT hbar hhbar (P g) e N g)=nativeNegativity hT hbar hhbar (P g) e N g/g^2
  rw [nativeNegativity_return hT hbar hhbar (P g) e N g hweight,
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hgn, ne_of_gt hweight]

end SixBirdsQGGR.Literature.ActualSourceFeedbackReturn

end
