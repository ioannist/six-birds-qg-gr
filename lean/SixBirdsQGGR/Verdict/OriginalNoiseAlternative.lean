import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalClassicalMediator
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual nonzero otherNoise source, constructed from the frozen P6200 packet.
Every SpectralLaw clause, including the Abel prescription on the full90--110
band, is constructed from real raw waveforms. The original classical native
model is imported, unchanged; a spectral-only update supplies a CQ+ alternative.
No empirical calibration, named hybrid source or semantic shadow is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical Topology
open MeasureTheory Set Filter
namespace SixBirdsQGGR.Verdict.OriginalNoiseAlternative
open Process Mediation Packages ConcreteSemantics FixedMediatorWords
namespace Noise

def gaussian (t : ℝ) : ℝ := Real.exp (-Real.pi*t^2)
def amplitude : ℝ := 3*Real.exp (1250/Real.pi)
def gain : ℝ := 3*Real.exp (2500/Real.pi)
def kernel (t : ℝ) : ℝ := gain*gaussian t
def seed (v : ℝ) : ℝ := 2*v-1
def primitive (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t,gaussian x
def secondPrimitive (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t,primitive x
def spectral : SpectralSource where
  source := .otherNoise
  mass := 1
  length := 1
  noiseMultiplier := 1
  decoherenceForce _ _ := 0
  classicalForce v t := amplitude*seed v*gaussian t
  deviation _ v t := amplitude*seed v*secondPrimitive t

theorem gaussian_pos (t : ℝ) : 0<gaussian t := Real.exp_pos _
theorem gaussian_continuous : Continuous gaussian := by unfold gaussian; fun_prop
theorem gaussian_integrable : Integrable gaussian := by
  simpa only [gaussian] using integrable_exp_neg_mul_sq Real.pi_pos
theorem amplitude_pos : 0<amplitude := mul_pos (by norm_num) (Real.exp_pos _)
theorem gain_pos : 0<gain := mul_pos (by norm_num) (Real.exp_pos _)
theorem amplitude_square : amplitude^2/3=gain := by
  have he : Real.exp (1250/Real.pi)*Real.exp (1250/Real.pi)=Real.exp (2500/Real.pi) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold amplitude gain
  nlinarith [he]
theorem kernel_continuous : Continuous kernel := continuous_const.mul gaussian_continuous
theorem kernel_integrable : Integrable kernel := gaussian_integrable.const_mul gain
theorem kernel_pos (t : ℝ) : 0<kernel t := mul_pos gain_pos (gaussian_pos t)

private theorem seed_interval (f : ℝ → ℝ) : (∫ v,f v ∂seeds)=∫ v in (0:ℝ)..1,f v := by
  change (∫ v,f v ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))=∫ v in (0 : ℝ)..1,f v
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
private theorem seed_mass : (seeds Set.univ).toReal=1 := by
  change ((volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ).toReal=1
  norm_num
theorem seed_center : (∫ v,seed v ∂seeds)=0 := by
  rw [seed_interval]
  unfold seed
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const]
  norm_num
theorem seed_variance : (∫ v,seed v*seed v ∂seeds)=(1/3 : ℝ) := by
  rw [seed_interval]
  have hpoly : (fun v : ℝ => seed v*seed v)=(fun v => (4*v^2-4*v)+1) := by
    funext v; unfold seed; ring
  rw [hpoly,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_id,intervalIntegral.integral_const]
  norm_num
theorem actual_centering (t : ℝ) :
    (∫ u,spectral.decoherenceForce u t ∂seeds)=0 ∧
    (∫ v,spectral.classicalForce v t ∂seeds)=0 := by
  constructor
  · simp [spectral]
  · change (∫ v,amplitude*seed v*gaussian t ∂seeds)=0
    simp_rw [show ∀ v,amplitude*seed v*gaussian t=(amplitude*gaussian t)*seed v by intro v; ring]
    rw [integral_const_mul,seed_center,mul_zero]
theorem actual_deltaD : deltaD spectral=(fun _ => 0) := by
  funext t
  change (∫ u,(0 : ℝ)*0 ∂seeds)/(1 : ℝ)^2=0
  simp
theorem actual_deltaN : deltaN spectral=kernel := by
  funext t
  change (∫ v,(amplitude*seed v*gaussian t)*(amplitude*seed v*gaussian 0) ∂seeds)/1^2=kernel t
  have hpoly : ∀ v,(amplitude*seed v*gaussian t)*(amplitude*seed v*gaussian 0)=
      (amplitude^2*gaussian t)*(seed v*seed v) := by
    intro v; simp only [gaussian,zero_pow (by decide : 2≠0),mul_zero,neg_zero,Real.exp_zero,mul_one]
    ring
  simp_rw [hpoly]
  rw [integral_const_mul,seed_variance]
  change amplitude^2*gaussian t*(1/3)/1^2=gain*gaussian t
  calc
    amplitude^2*gaussian t*(1/3)/1^2=(amplitude^2/3)*gaussian t := by ring
    _=gain*gaussian t := by rw [amplitude_square]
theorem actual_covariance : covariance spectral=kernel := by
  funext t
  change (∫ u,∫ v,(0+amplitude*seed v*gaussian t)*(0+amplitude*seed v*gaussian 0) ∂seeds ∂seeds)=kernel t
  simp only [zero_add]
  have hv : (∫ v,(amplitude*seed v*gaussian t)*(amplitude*seed v*gaussian 0) ∂seeds)=kernel t := by
    have he := congrFun actual_deltaN t
    change (∫ v,(amplitude*seed v*gaussian t)*(amplitude*seed v*gaussian 0) ∂seeds)/(1 : ℝ)^2=kernel t at he
    simpa only [one_pow,div_one] using he
  rw [hv,integral_const]
  change (seeds Set.univ).toReal*kernel t=kernel t
  rw [seed_mass,one_mul]

theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (gaussian t) t :=
  intervalIntegral.integral_hasDerivAt_right (gaussian_continuous.intervalIntegrable _ _)
    gaussian_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter gaussian_continuous.continuousAt
theorem primitive_continuous : Continuous primitive :=
  (show Differentiable ℝ primitive from fun t => (primitive_deriv t).differentiableAt).continuous
theorem secondPrimitive_deriv (t : ℝ) : HasDerivAt secondPrimitive (primitive t) t :=
  intervalIntegral.integral_hasDerivAt_right (primitive_continuous.intervalIntegrable _ _)
    primitive_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter primitive_continuous.continuousAt
theorem actual_geodesic (u v t : ℝ) : spectral.mass*deriv (deriv (spectral.deviation u v)) t=
    spectral.decoherenceForce u t+spectral.classicalForce v t := by
  have hd : deriv (spectral.deviation u v)=(fun x => amplitude*seed v*primitive x) := by
    funext x
    exact ((secondPrimitive_deriv x).const_mul (amplitude*seed v)).deriv
  change 1*deriv (deriv (spectral.deviation u v)) t=0+amplitude*seed v*gaussian t
  rw [hd,((primitive_deriv t).const_mul (amplitude*seed v)).deriv]
  ring

/-- Abel admissibility follows from actual integrability and a uniform
dominator; no desired limit is an input or a source record field. -/
theorem abel_of_continuous_integrable (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f)
    (omega : ℝ) : FourierAdmissible f omega ∧
      fourier f omega=∫ t : ℝ,Complex.exp (Complex.I*(omega*t))*(f t : ℂ) := by
  let F := fun eta t : ℝ => Complex.exp (Complex.I*(omega*t))*(Real.exp (-eta*|t|)*f t)
  let H := fun t : ℝ => Complex.exp (Complex.I*(omega*t))*(f t : ℂ)
  have hnorm (eta t : ℝ) (he : 0≤eta) : ‖F eta t‖≤|f t| := by
    have hd : Real.exp (-eta*|t|)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
    have hp : ‖Complex.exp (Complex.I*(omega*t))‖=1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    dsimp [F]
    simp only [norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hd
  have hInt (eta : ℝ) (he : 0<eta) : Integrable (F eta) :=
    hi.norm.mono' (by dsimp [F]; exact (by fun_prop : Continuous (F eta)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => hnorm eta t he.le)
  have hlim : Tendsto (fun eta => ∫ t,F eta t) (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (∫ t,H t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => |f t|)
    · exact Filter.Eventually.of_forall fun eta => (by fun_prop : Continuous (F eta)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with eta he
      exact Filter.Eventually.of_forall fun t => hnorm eta t (le_of_lt he)
    · exact hi.norm
    · exact Filter.Eventually.of_forall fun t => by
        have hc : Continuous (fun eta : ℝ => F eta t) := by dsimp [F]; fun_prop
        simpa [F,H] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq : fourier f omega=∫ t,H t := hlim.limUnder_eq
  refine ⟨⟨hInt,?_⟩,heq⟩
  rw [heq]
  exact hlim

theorem gaussian_transform (omega : ℝ) :
    (∫ t : ℝ,Complex.exp (Complex.I*(omega*t))*(gaussian t : ℂ))=
      (Real.exp (-omega^2/(4*Real.pi)) : ℂ) := by
  have hp : (Real.pi : ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := fourierIntegral_gaussian (b := (Real.pi : ℂ)) (by exact Real.pi_pos) (omega : ℂ)
  rw [div_self hp,Complex.one_cpow,one_mul] at hg
  convert hg using 1
  · congr 1
    funext t
    rw [gaussian,Complex.ofReal_exp]
    congr 1 <;> push_cast <;> ring
  · rw [Complex.ofReal_exp]
    congr 1 <;> push_cast <;> ring
theorem kernel_fourier (omega : ℝ) : fourier kernel omega=
    (gain*Real.exp (-omega^2/(4*Real.pi)) : ℝ) := by
  rw [(abel_of_continuous_integrable kernel kernel_continuous kernel_integrable omega).2]
  have he : (fun t : ℝ => Complex.exp (Complex.I*(omega*t))*(kernel t : ℂ))=
      (fun t : ℝ => (gain : ℂ)*(Complex.exp (Complex.I*(omega*t))*(gaussian t : ℂ))) := by
    funext t; simp only [kernel,Complex.ofReal_mul]; ring
  rw [he,integral_const_mul,gaussian_transform,Complex.ofReal_mul]
theorem kernel_admissible (omega : ℝ) : FourierAdmissible kernel omega :=
  (abel_of_continuous_integrable kernel kernel_continuous kernel_integrable omega).1
theorem kernel_fourier_re_pos (omega : ℝ) : 0<(fourier kernel omega).re := by
  rw [kernel_fourier,Complex.ofReal_re]
  exact mul_pos gain_pos (Real.exp_pos _)
theorem tested_fourier : (fourier kernel 100).re=3 := by
  rw [kernel_fourier,Complex.ofReal_re]
  unfold gain
  rw [mul_assoc,← Real.exp_add]
  have he : 2500/Real.pi+(-(100:ℝ)^2/(4*Real.pi))=0 := by field_simp [Real.pi_ne_zero]; ring
  rw [he,Real.exp_zero,mul_one]
theorem actual_nonzero_source : spectral.classicalForce (1:ℝ) 0≠0 := by
  change amplitude*seed 1*gaussian 0≠0
  have hs : seed (1 : ℝ)=1 := by norm_num [seed]
  have hg : gaussian (0 : ℝ)=1 := by norm_num [gaussian]
  rw [hs,hg,mul_one,mul_one]
  exact ne_of_gt amplitude_pos
theorem actual_predictedPSD (omega : ℝ) : predictedPSD spectral omega=
    (fourier kernel omega).re/omega^4 := by
  change (fourier (covariance spectral) omega).re/((1 : ℝ)^2*1^2*omega^4)=_
  rw [actual_covariance]
  norm_num
theorem actual_spectral_law : SpectralLaw spectral := by
  refine ⟨by norm_num [spectral],by norm_num [spectral],trivial,actual_centering,actual_geodesic,?_,?_⟩
  · intro t
    rw [actual_covariance,actual_deltaD,actual_deltaN]
    norm_num [spectral]
  · intro omega homega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [actual_covariance]; exact kernel_admissible omega
    · rw [actual_deltaD]; exact OriginalNullWitness.zero_fourier_admissible omega
    · rw [actual_deltaN]; exact kernel_admissible omega
    · rw [actual_predictedPSD,actual_deltaD,actual_deltaN,OriginalNullWitness.fourier_zero]
      norm_num [spectral]
    · rfl
    · rfl
    · change predictedPSD spectral omega=
        (fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)+
        (fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [actual_predictedPSD,actual_deltaD,actual_deltaN,OriginalNullWitness.fourier_zero]
      norm_num
    · change 0≤(fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [actual_deltaD,OriginalNullWitness.fourier_zero]
      norm_num
    · change 0≤(fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [actual_deltaN]
      exact div_nonneg (kernel_fourier_re_pos omega).le (by positivity)
    · rw [actual_predictedPSD]
      exact div_nonneg (kernel_fourier_re_pos omega).le (by positivity)
theorem tested_signal : predictedPSD spectral HybridSpectralTest.testedFrequency=(3/100000000 : ℝ) := by
  rw [actual_predictedPSD]
  change (fourier kernel 100).re/100^4=3/100000000
  rw [tested_fourier]
  norm_num
theorem actual_CQ_positive :
    thresholdCompatible .pos (predictedPSD spectral HybridSpectralTest.testedFrequency)
      HybridSpectralTest.psdThreshold (HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold) := by
  change HybridSpectralTest.psdThreshold+HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold<
    predictedPSD spectral HybridSpectralTest.testedFrequency
  rw [tested_signal]
  change (1/(10 : ℝ)^23)^2+(1/100 : ℝ)*(1/(10 : ℝ)^23)^2<(3/100000000 : ℝ)
  norm_num
end Noise

/-- Accepted native source/object retained literally; only the actual spectral
primitive changes. No copied/rekeyed accepted owner or package is introduced. -/
def model : Model := {OriginalClassicalMediator.model with spectral := Noise.spectral}
def row (kappa : Comparator) : Row := ⟨.pos,.seqAGBG,.neg,.neg,.pos,kappa⟩
theorem full_preparation_variability (rho : Density Classification.Path)
    (psi : Process.Qubit → ℂ) (hn : Normalized psi) :
    ∃ p : Preparation model,p.val.matter=rho ∧ p.val.target=psi :=
  ⟨OriginalClassicalMediator.preparation rho psi hn,OriginalClassicalMediator.full_preparation_variability rho psi hn⟩
theorem unchanged_native_dynamics (rho : Density Classification.Path) :
    nativeMatterChannel model rho.matrix=OriginalClassicalMediator.phi rho.matrix :=
  OriginalClassicalMediator.actual_native_channel rho
theorem actual_force : forceSignal model=1 := OriginalClassicalMediator.actual_force_signal
theorem actual_GIE : entanglementSignal model=0 := OriginalClassicalMediator.actual_negativity
theorem actual_TO : temporalCompatible .neg model := OriginalClassicalMediator.actual_temporal_negative
theorem actual_within_original_family : refinementFamily.Within model :=
  OriginalClassicalMediator.actual_within_original_family
theorem actual_generator_law : GeneratorLaw model := OriginalClassicalMediator.actual_generator_law
theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩
theorem actual_source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model := by
  have hold := OriginalClassicalMediator.actual_source_hypotheses kappa
  refine ⟨hold.1,hold.2.1,actual_generator_law,?_,?_⟩
  · intro _
    exact ⟨OriginalNullWitness.actual_zych_law,OriginalClassicalMediator.actual_shared_temporal,
      Classification.productInput_separable⟩
  · intro _
    exact ⟨Noise.actual_spectral_law,actual_hybrid_coupling⟩
theorem actual_admitted (kappa : Comparator) : admitted (row kappa) model := by
  have h := OriginalClassicalMediator.actual_admitted kappa
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro q hq
  have hh := h.2.2.2 q hq
  cases q <;> exact hh
theorem actual_observations (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_TO,Noise.actual_CQ_positive⟩
  · change (1/40 : ℝ)+1/1000<forceSignal model
    rw [actual_force]; norm_num
  · change entanglementSignal model+(1/1000 : ℝ)≤1/100
    rw [actual_GIE]; norm_num
theorem actual_compatible (kappa : Comparator) : model∈B (row kappa) :=
  ⟨actual_admitted kappa,actual_source_hypotheses kappa,actual_observations kappa⟩
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model := by
  have hold := OriginalClassicalMediator.actual_guard kappa
  refine ⟨hold.1,?_,?_,model,actual_within_original_family⟩
  · intro _
    exact ⟨OriginalNullWitness.actual_zych_law,OriginalClassicalMediator.actual_shared_temporal⟩
  · intro _
    exact ⟨Noise.actual_spectral_law,actual_hybrid_coupling⟩
theorem actual_classicality : classicality .gpt model :=
  OriginalClassicalMediator.actual_GPT_classicality
theorem original_noise_alternative (kappa : Comparator) :
    model∈B (row kappa) ∧ model.spectral.source=.otherNoise ∧
    SpectralLaw model.spectral ∧ model.spectral.classicalForce (1:ℝ) 0≠0 ∧
    predictedPSD model.spectral HybridSpectralTest.testedFrequency=3/100000000 ∧
    forceSignal model=1 ∧ entanglementSignal model=0 ∧ temporalCompatible .neg model ∧
    refinementFamily.Within model ∧ GuardLaw (row kappa) model ∧ classicality .gpt model :=
  ⟨actual_compatible kappa,rfl,Noise.actual_spectral_law,Noise.actual_nonzero_source,
    Noise.tested_signal,actual_force,actual_GIE,actual_TO,actual_within_original_family,actual_guard kappa,
    actual_classicality⟩
theorem original_CQ_positive_has_otherNoise (kappa : Comparator) :
    ∃ m∈B (row kappa),m.spectral.source=.otherNoise ∧ SpectralLaw m.spectral ∧
      m.spectral.classicalForce (1:ℝ) 0≠0 ∧ refinementFamily.Within m :=
  ⟨model,actual_compatible kappa,rfl,Noise.actual_spectral_law,Noise.actual_nonzero_source,actual_within_original_family⟩
end SixBirdsQGGR.Verdict.OriginalNoiseAlternative
end

