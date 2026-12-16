import SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
import SixBirdsQGGR.Literature.ActualDysonEvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Direct finite physical mode compression. The modes are actual L2
vectors, kernels actual full-Omega AH kernels, and coefficients actual
integrals. No integral operator/HS construction or physical equality premise.
SOURCE ONLY: ROOT alone compiles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.ActualPhysicalModeCompression
open ActualPhysicalSourceKernel ActualDysonEvolution

def cutBall (Lambda : ℝ) : Set Space := Metric.closedBall 0 (2*Lambda)
def cutMeasure (Lambda : ℝ) : Measure Space := momentumMeasure.restrict (cutBall Lambda)
def rootCutMass (Lambda : ℝ) : ℝ := ((cutMeasure Lambda) univ ^ (1/2 : ℝ)).toReal
def cutL1 (Lambda : ℝ) (e : OneParticle) : ℝ := ∫ k, ‖e k‖ ∂cutMeasure Lambda

theorem cutBall_finite (Lambda : ℝ) : momentumMeasure (cutBall Lambda)<∞ := by
  change ((ENNReal.ofReal ((2*Real.pi)^3))⁻¹ • (volume : Measure Space)) (cutBall Lambda)<∞
  rw [Measure.smul_apply,smul_eq_mul]
  apply ENNReal.mul_lt_top
  · apply ENNReal.inv_lt_top.mpr
    apply ENNReal.ofReal_pos.mpr
    positivity
  · exact (isCompact_closedBall (0 : Space) (2*Lambda)).measure_lt_top

instance cutMeasure_finite (Lambda : ℝ) : IsFiniteMeasure (cutMeasure Lambda) where
  measure_univ_lt_top := by
    simpa (config := {congrConsts := false}) only [cutMeasure,Measure.restrict_apply MeasurableSet.univ,univ_inter] using cutBall_finite Lambda

theorem cut_mode_integrable (Lambda : ℝ) (e : OneParticle) :
    Integrable (fun k => e k) (cutMeasure Lambda) :=
  MemLp.integrable (by norm_num) ((Lp.memLp e).restrict (cutBall Lambda))

theorem cut_mode_measurable (Lambda : ℝ) (e : OneParticle) :
    AEStronglyMeasurable (fun k => e k) (cutMeasure Lambda) :=
  (cut_mode_integrable Lambda e).aestronglyMeasurable

theorem rootCutMass_nonneg (Lambda : ℝ) : 0≤rootCutMass Lambda := ENNReal.toReal_nonneg
theorem cutL1_nonneg (Lambda : ℝ) (e : OneParticle) : 0≤cutL1 Lambda e :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- Actual cutoff L2-to-L1 bound. No L1 or finite-energy premise on e. -/
theorem cutL1_le (Lambda : ℝ) (e : OneParticle) :
    cutL1 Lambda e≤‖e‖*rootCutMass Lambda := by
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ENNReal)) (q := (2 : ENNReal)) (by norm_num)
    (cut_mode_measurable Lambda e)
  norm_num only [ENNReal.toReal_one,ENNReal.toReal_ofNat] at hcmp
  have hmono : eLpNorm e 2 (cutMeasure Lambda)≤eLpNorm e 2 momentumMeasure :=
    eLpNorm_mono_measure e Measure.restrict_le_self
  have hmass : (cutMeasure Lambda) univ≠∞ := (measure_lt_top _ _).ne
  have htop : eLpNorm e 2 momentumMeasure * (cutMeasure Lambda) univ ^ (1/2 : ℝ)≠∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top e)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmass)
  have hle : eLpNorm e 1 (cutMeasure Lambda)≤
      eLpNorm e 2 momentumMeasure * (cutMeasure Lambda) univ ^ (1/2 : ℝ) := by
    calc
      _ ≤ eLpNorm e 2 (cutMeasure Lambda) * (cutMeasure Lambda) univ ^ (1/2 : ℝ) := by
        exact hcmp
      _ ≤ _ := mul_le_mul_right' hmono _
  have h := ENNReal.toReal_mono htop hle
  simpa (config := {congrConsts := false}) only [cutL1,integral_norm_eq_lintegral_enorm (cut_mode_measurable Lambda e),
    ← eLpNorm_one_eq_lintegral_enorm,ENNReal.toReal_mul,Lp.norm_def,rootCutMass] using h

theorem potentialFourier_continuous (Phi : Space → ℝ) (hPhi : Integrable Phi) :
    Continuous (potentialFourier Phi) := by
  apply continuous_of_dominated
    (bound := fun x => ‖Phi x‖)
    (fun q => (potentialFourier_integrable Phi hPhi q).aestronglyMeasurable)
    (fun q => Filter.Eventually.of_forall (fun x => by
      simp (config := {congrConsts := false}) only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,le_refl])) hPhi.norm
  exact Filter.Eventually.of_forall (fun x =>
    continuous_const.mul (phase_continuous.comp (by fun_prop : Continuous (fun q : Space => -inner ℝ q x))))

private theorem omega_continuous (c mu : ℝ) : Continuous (omega c mu) := by
  unfold omega
  fun_prop

private theorem factor_continuous (c mu : ℝ) (hmu : 0 < mu) :
    Continuous (fun p : Space × Space => numberFactor c mu p.1 p.2) ∧
      Continuous (fun p : Space × Space => pairFactor c mu p.1 p.2) := by
  have hu : Continuous (fun p : Space × Space => omega c mu p.1) :=
    (omega_continuous c mu).comp continuous_fst
  have hv : Continuous (fun p : Space × Space => omega c mu p.2) :=
    (omega_continuous c mu).comp continuous_snd
  have hd : Continuous (fun p : Space × Space => Real.sqrt (omega c mu p.1*omega c mu p.2)) :=
    Real.continuous_sqrt.comp (hu.mul hv)
  have hn : ∀ p : Space × Space, Real.sqrt (omega c mu p.1*omega c mu p.2)≠0 := by
    intro p
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact mul_pos (hmu.trans_le (mu_le_omega hmu.le p.1))
      (hmu.trans_le (mu_le_omega hmu.le p.2))
  exact ⟨((hu.mul hv).sub continuous_const).div hd hn,
    ((hu.mul hv).add continuous_const).div hd hn⟩

theorem kernelsAt_continuous (c hbar mu : ℝ) (hmu : 0 < mu) (chi Phi : Space → ℝ)
    (hchi : Continuous chi) (hPhi : Integrable Phi) (t : ℝ) :
    Continuous (fun p : Space × Space => numberKernelAt c hbar mu chi Phi t p.1 p.2) ∧
      Continuous (fun p : Space × Space => pairKernelAt c hbar mu chi Phi t p.1 p.2) := by
  have hFourier := potentialFourier_continuous Phi hPhi
  have hnum := (factor_continuous c mu hmu).1
  have hpair := (factor_continuous c mu hmu).2
  have homega := omega_continuous c mu
  have hphase := phase_continuous
  constructor
  · unfold numberKernelAt numberKernel
    fun_prop
  · unfold pairKernelAt pairKernel
    fun_prop

def numberDensity (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ)
    (e f : OneParticle) (p : Space × Space) : ℂ :=
  star (e p.1)*numberKernelAt c hbar mu chi Phi t p.1 p.2*f p.2
def pairDensity (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ)
    (e f : OneParticle) (p : Space × Space) : ℂ :=
  star (e p.1)*pairKernelAt c hbar mu chi Phi t p.1 p.2*star (f p.2)

def numberCoefficient (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (t : ℝ)
    (e f : OneParticle) : ℂ :=
  ∫ p, numberDensity c hbar mu chi Phi t e f p ∂(cutMeasure Lambda).prod (cutMeasure Lambda)
def pairCoefficient (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (t : ℝ)
    (e f : OneParticle) : ℂ :=
  ∫ p, pairDensity c hbar mu chi Phi t e f p ∂(cutMeasure Lambda).prod (cutMeasure Lambda)

section CoefficientLaws
variable {c hbar mu Lambda : ℝ} (hc : 0<c) (hhbar : 0≤hbar) (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0)

include hc hhbar hmu hLambda in
private theorem kernelBound_nonneg : 0≤kernelBound c hbar mu Lambda Phi := by
  have hL1 := potentialL1_nonneg Phi
  unfold kernelBound prefactor omegaMax
  positivity

include hmu hchi hPhi in
private theorem density_measurable (t : ℝ) (e f : OneParticle) :
    AEStronglyMeasurable (numberDensity c hbar mu chi Phi t e f)
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) ∧
    AEStronglyMeasurable (pairDensity c hbar mu chi Phi t e f)
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) := by
  have he := ((cut_mode_measurable Lambda e).comp_fst (ν := cutMeasure Lambda)).star
  have hf := (cut_mode_measurable Lambda f).comp_snd (μ := cutMeasure Lambda)
  have hk := kernelsAt_continuous c hbar mu hmu chi Phi hchi hPhi t
  exact ⟨(he.mul hk.1.aestronglyMeasurable).mul hf,
    (he.mul hk.2.aestronglyMeasurable).mul hf.star⟩

include hc hhbar hmu hLambda hchi01 hsupp in
private theorem density_bound (t : ℝ) (e f : OneParticle) (p : Space × Space) :
    ‖numberDensity c hbar mu chi Phi t e f p‖≤
      kernelBound c hbar mu Lambda Phi*(‖e p.1‖*‖f p.2‖) ∧
    ‖pairDensity c hbar mu chi Phi t e f p‖≤
      kernelBound c hbar mu Lambda Phi*(‖e p.1‖*‖f p.2‖) := by
  have hk := physical_kernelAt_bounds hc hhbar hmu hLambda chi Phi hchi01 hsupp t p.1 p.2
  constructor <;> simp (config := {congrConsts := false}) only [numberDensity,pairDensity,norm_mul,norm_star]
  · calc
      _ ≤ ‖e p.1‖*kernelBound c hbar mu Lambda Phi*‖f p.2‖ := by gcongr; exact hk.1
      _ = _ := by ring
  · calc
      _ ≤ ‖e p.1‖*kernelBound c hbar mu Lambda Phi*‖f p.2‖ := by gcongr; exact hk.2
      _ = _ := by ring

private theorem envelope_integrable (e f : OneParticle) :
    Integrable (fun p : Space × Space => kernelBound c hbar mu Lambda Phi*(‖e p.1‖*‖f p.2‖))
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) :=
  ((cut_mode_integrable Lambda e).norm.mul_prod (cut_mode_integrable Lambda f).norm).const_mul _

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem coefficient_densities_integrable (t : ℝ) (e f : OneParticle) :
    Integrable (numberDensity c hbar mu chi Phi t e f) ((cutMeasure Lambda).prod (cutMeasure Lambda)) ∧
    Integrable (pairDensity c hbar mu chi Phi t e f) ((cutMeasure Lambda).prod (cutMeasure Lambda)) := by
  have hm := density_measurable (c := c) (hbar := hbar) (Lambda := Lambda) hmu chi Phi hchi hPhi t e f
  have hb := density_bound hc hhbar hmu hLambda chi Phi hchi01 hsupp t e f
  exact ⟨(envelope_integrable (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) Phi e f).mono' hm.1
      (Filter.Eventually.of_forall (fun p => (hb p).1)),
    (envelope_integrable (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) Phi e f).mono' hm.2
      (Filter.Eventually.of_forall (fun p => (hb p).2))⟩

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem coefficients_bound (t : ℝ) (e f : OneParticle) :
    ‖numberCoefficient c hbar mu Lambda chi Phi t e f‖≤
      kernelBound c hbar mu Lambda Phi*cutL1 Lambda e*cutL1 Lambda f ∧
    ‖pairCoefficient c hbar mu Lambda chi Phi t e f‖≤
      kernelBound c hbar mu Lambda Phi*cutL1 Lambda e*cutL1 Lambda f := by
  have hi := coefficient_densities_integrable hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp t e f
  have henv := envelope_integrable (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) Phi e f
  have hb := density_bound hc hhbar hmu hLambda chi Phi hchi01 hsupp t e f
  have heval : (∫ p : Space × Space, kernelBound c hbar mu Lambda Phi*(‖e p.1‖*‖f p.2‖)
      ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) =
      kernelBound c hbar mu Lambda Phi*cutL1 Lambda e*cutL1 Lambda f := by
    rw [integral_const_mul,integral_prod_mul
      (μ := cutMeasure Lambda) (ν := cutMeasure Lambda)
      (fun k : Space => ‖e k‖) (fun k : Space => ‖f k‖)]
    unfold cutL1
    ring
  constructor
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.1.norm henv (fun p => (hb p).1)).trans_eq heval)
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.2.norm henv (fun p => (hb p).2)).trans_eq heval)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem coefficients_continuous (e f : OneParticle) :
    Continuous (fun t => numberCoefficient c hbar mu Lambda chi Phi t e f) ∧
      Continuous (fun t => pairCoefficient c hbar mu Lambda chi Phi t e f) := by
  have hm := fun t => density_measurable (c := c) (hbar := hbar) (Lambda := Lambda) hmu chi Phi hchi hPhi t e f
  have hb := fun t => density_bound hc hhbar hmu hLambda chi Phi hchi01 hsupp t e f
  have hi := envelope_integrable (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) Phi e f
  constructor
  · apply continuous_of_dominated (fun t => (hm t).1)
      (fun t => Filter.Eventually.of_forall (fun p => (hb t p).1)) hi
    exact Filter.Eventually.of_forall (fun p =>
      (continuous_const.mul (numberKernelAt_continuous c hbar mu chi Phi p.1 p.2)).mul continuous_const)
  · apply continuous_of_dominated (fun t => (hm t).2)
      (fun t => Filter.Eventually.of_forall (fun p => (hb t p).2)) hi
    exact Filter.Eventually.of_forall (fun p =>
      (continuous_const.mul (pairKernelAt_continuous c hbar mu chi Phi p.1 p.2)).mul continuous_const)
end CoefficientLaws

theorem numberCoefficient_hermitian (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (e f : OneParticle) :
    star (numberCoefficient c hbar mu Lambda chi Phi t e f)=
      numberCoefficient c hbar mu Lambda chi Phi t f e := by
  unfold numberCoefficient
  change (starRingEnd ℂ) (∫ p, numberDensity c hbar mu chi Phi t e f p
    ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) = _
  rw [← integral_conj]
  calc
    _ = ∫ p : Space × Space, numberDensity c hbar mu chi Phi t f e p.swap
        ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change star (star (e p.1)*numberKernelAt c hbar mu chi Phi t p.1 p.2*f p.2) =
          star (f p.2)*numberKernelAt c hbar mu chi Phi t p.2 p.1*e p.1
        simp only [star_mul,star_star,numberKernelAt_hermitian]
        ring)
    _ = _ := integral_prod_swap _

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def AE (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (e : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := numberCoefficient c hbar mu Lambda chi Phi t (e i) (e j)
def BE (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (h : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := numberCoefficient c hbar mu Lambda chi Phi t (h i) (h j)
def CE (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := pairCoefficient c hbar mu Lambda chi Phi t (e i) (h j)

def sourceBound (c hbar mu Lambda : ℝ) (Phi : Space → ℝ) : ℝ :=
  kernelBound c hbar mu Lambda Phi*rootCutMass Lambda*rootCutMass Lambda

theorem sourceBound_nonneg {c hbar mu Lambda : ℝ} (hc : 0<c)
    (hhbar : 0<hbar) (hmu : 0 < mu) (Phi : Space → ℝ) :
    0≤sourceBound c hbar mu Lambda Phi := by
  have hL1 := potentialL1_nonneg Phi
  have hs := rootCutMass_nonneg Lambda
  unfold sourceBound kernelBound prefactor omegaMax
  positivity

section PhysicalArrayReturn
variable {c hbar mu Lambda : ℝ} (hc : 0<c) (hhbar : 0<hbar) (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0)
    (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
private theorem normalized_coefficients_bound (t : ℝ) (f g : OneParticle)
    (hf : ‖f‖=1) (hg : ‖g‖=1) :
    ‖numberCoefficient c hbar mu Lambda chi Phi t f g‖≤sourceBound c hbar mu Lambda Phi ∧
      ‖pairCoefficient c hbar mu Lambda chi Phi t f g‖≤sourceBound c hbar mu Lambda Phi := by
  have hb := coefficients_bound hc hhbar.le hmu hLambda chi Phi hchi hPhi hchi01 hsupp t f g
  have hf1 : cutL1 Lambda f≤rootCutMass Lambda := by simpa (config := {congrConsts := false}) only [hf,one_mul] using cutL1_le Lambda f
  have hg1 : cutL1 Lambda g≤rootCutMass Lambda := by simpa (config := {congrConsts := false}) only [hg,one_mul] using cutL1_le Lambda g
  have hf0 := cutL1_nonneg Lambda f
  have hg0 := cutL1_nonneg Lambda g
  have hs0 := rootCutMass_nonneg Lambda
  have hM : 0≤kernelBound c hbar mu Lambda Phi := by
    have hL1 := potentialL1_nonneg Phi
    unfold kernelBound prefactor omegaMax
    positivity
  have hscalar : kernelBound c hbar mu Lambda Phi*cutL1 Lambda f*cutL1 Lambda g≤
      sourceBound c hbar mu Lambda Phi := by
    unfold sourceBound
    gcongr
  exact ⟨hb.1.trans hscalar,hb.2.trans hscalar⟩

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem AE_continuous (i j : ι) : Continuous (fun t => AE ι c hbar mu Lambda chi Phi e t i j) :=
  (coefficients_continuous hc hhbar.le hmu hLambda chi Phi hchi hPhi hchi01 hsupp (e i) (e j)).1
include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem BE_continuous (i j : ι) : Continuous (fun t => BE ι c hbar mu Lambda chi Phi h t i j) :=
  (coefficients_continuous hc hhbar.le hmu hLambda chi Phi hchi hPhi hchi01 hsupp (h i) (h j)).1
include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem CE_continuous (i j : ι) : Continuous (fun t => CE ι c hbar mu Lambda chi Phi e h t i j) :=
  (coefficients_continuous hc hhbar.le hmu hLambda chi Phi hchi hPhi hchi01 hsupp (e i) (h j)).2

theorem AE_hermitian (t : ℝ) (i j : ι) :
    star (AE ι c hbar mu Lambda chi Phi e t i j)=AE ι c hbar mu Lambda chi Phi e t j i :=
  numberCoefficient_hermitian c hbar mu Lambda chi Phi t (e i) (e j)
theorem BE_hermitian (t : ℝ) (i j : ι) :
    star (BE ι c hbar mu Lambda chi Phi h t i j)=BE ι c hbar mu Lambda chi Phi h t j i :=
  numberCoefficient_hermitian c hbar mu Lambda chi Phi t (h i) (h j)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
theorem actual_sourceCoefficient_bound {T : ℝ} (t : ℝ) (ht : t∈Icc 0 T)
    (a : ActualQuadraticCore.Alphabet ι) :
    ‖sourceCoefficient ι (AE ι c hbar mu Lambda chi Phi e) (BE ι c hbar mu Lambda chi Phi h)
      (CE ι c hbar mu Lambda chi Phi e h) (fun _ => 0) t a‖≤sourceBound c hbar mu Lambda Phi := by
  cases a with
  | none =>
    change ‖(0 : ℂ)‖ ≤ sourceBound c hbar mu Lambda Phi
    simpa only [norm_zero] using sourceBound_nonneg hc hhbar hmu Phi
  | some a =>
    rcases a with ⟨kind,i,j⟩
    cases kind with
    | numberA => exact (normalized_coefficients_bound hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp
        t (e i) (e j) (he.norm_eq_one i) (he.norm_eq_one j)).1
    | numberB => exact (normalized_coefficients_bound hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp
        t (h i) (h j) (hh.norm_eq_one i) (hh.norm_eq_one j)).1
    | pairCreate => exact (normalized_coefficients_bound hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp
        t (e i) (h j) (he.norm_eq_one i) (hh.norm_eq_one j)).2
    | pairAnnihilate =>
      change ‖star (CE ι c hbar mu Lambda chi Phi e h t i j)‖ ≤ sourceBound c hbar mu Lambda Phi
      rw [norm_star]
      exact (normalized_coefficients_bound hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp
        t (e i) (h j) (he.norm_eq_one i) (hh.norm_eq_one j)).2

/-- Actual finite source arrays supply the checked constructor data. Phi
already includes physical source strength, so g_D is EXACTLY ONE. This is
not yet an identification with a physical Fock evolution. -/
def physicalCoefficientUnitary {T : ℝ} (hT : 0≤T)
    (hq : radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T<1) :
    ActualGaussianCore.Hilbert ι ≃ₗᵢ[ℂ] ActualGaussianCore.Hilbert ι :=
  sourceDysonUnitaryOnInterval ι (AE ι c hbar mu Lambda chi Phi e)
    (BE ι c hbar mu Lambda chi Phi h) (CE ι c hbar mu Lambda chi Phi e h) (fun _ => 0)
    (sourceBound_nonneg hc hhbar hmu Phi) hT
    (fun i j => (AE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e i j).continuousOn)
    (fun i j => (BE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp h i j).continuousOn)
    (fun i j => (CE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h i j).continuousOn)
    continuousOn_const
    (fun t _ i j => AE_hermitian (ι := ι) (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) chi Phi e t i j)
    (fun t _ i j => BE_hermitian (ι := ι) (c := c) (hbar := hbar) (mu := mu) (Lambda := Lambda) chi Phi h t i j)
    (fun a t ht => actual_sourceCoefficient_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp
      e h he hh t ht a) 1 hbar hq
end PhysicalArrayReturn

/-- Independent scalar spatial profile, before any source matrix is formed. -/
def signedProfile (Lambda s : ℝ) (a : Space → ℂ) (x : Space) : ℂ :=
  ∫ k, a k*phase (s*inner ℝ k x) ∂cutMeasure Lambda

private theorem phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

def fourierProduct (Lambda s t : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ) : ℂ :=
  ∫ p : Space × Space, a p.1*b p.2*potentialFourier Phi (-(s • p.1+t • p.2))
    ∂(cutMeasure Lambda).prod (cutMeasure Lambda)

private theorem integrable_star {a : Space → ℂ} {Lambda : ℝ}
    (ha : Integrable a (cutMeasure Lambda)) :
    Integrable (fun k => star (a k)) (cutMeasure Lambda) :=
  ha.norm.mono' ha.aestronglyMeasurable.star
    (Filter.Eventually.of_forall (fun k => le_of_eq (norm_star (a k))))

/-- Absolute Fubini for actual spatial Fourier profiles. Only independent
L1 inputs are used; actual cutoff L2 modes supply them below. -/
theorem spatial_fourier_product (Lambda s t : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    (∫ x, (Phi x : ℂ)*signedProfile Lambda s a x*signedProfile Lambda t b x) =
      fourierProduct Lambda s t Phi a b := by
  let F : Space → (Space × Space) → ℂ := fun x p =>
    (Phi x : ℂ)*(a p.1*b p.2)*phase (s*inner ℝ p.1 x+t*inner ℝ p.2 x)
  have hbase := hPhi.ofReal.mul_prod (ha.mul_prod hb)
  have hpcont : Continuous (fun z : Space × (Space × Space) =>
      phase (s*inner ℝ z.2.1 z.1+t*inner ℝ z.2.2 z.1)) := by
    exact phase_continuous.comp (by fun_prop)
  have hF : Integrable (Function.uncurry F) (volume.prod ((cutMeasure Lambda).prod (cutMeasure Lambda))) :=
    hbase.mul_bdd hpcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun _ => le_of_eq (norm_phase _)))
  have hleft : ∀ x, (∫ p, F x p ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) =
      (Phi x : ℂ)*signedProfile Lambda s a x*signedProfile Lambda t b x := by
    intro x
    calc
      _ = (Phi x : ℂ) * (∫ p : Space × Space,
          (a p.1*phase (s*inner ℝ p.1 x))*(b p.2*phase (t*inner ℝ p.2 x))
          ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => by dsimp [F]; rw [phase_add]; ring)
      _ = _ := by
        rw [integral_prod_mul (μ := cutMeasure Lambda) (ν := cutMeasure Lambda)
          (fun k : Space => a k*phase (s*inner ℝ k x))
          (fun k : Space => b k*phase (t*inner ℝ k x))]
        unfold signedProfile
        ring
  have hright : ∀ p : Space × Space, (∫ x, F x p) =
      a p.1*b p.2*potentialFourier Phi (-(s • p.1+t • p.2)) := by
    intro p
    unfold potentialFourier
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      have hangle : s*inner ℝ p.1 x+t*inner ℝ p.2 x =
          -inner ℝ (-(s • p.1+t • p.2)) x := by
        simp (config := {congrConsts := false}) only [inner_neg_left,inner_add_left,inner_smul_left,starRingEnd_apply,star_trivial]
        ring
      dsimp [F]
      rw [hangle]
      ring)
  calc
    _ = ∫ x, ∫ p, F x p ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (hleft x).symm)
    _ = ∫ p : Space × Space, (∫ x : Space, F x p) ∂(cutMeasure Lambda).prod (cutMeasure Lambda) :=
      integral_integral_swap hF
    _ = _ := by
      unfold fourierProduct
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hright

theorem signedProfile_star (Lambda : ℝ) (a : Space → ℂ) (x : Space) :
    star (signedProfile Lambda 1 a x)=signedProfile Lambda (-1) (fun k => star (a k)) x := by
  unfold signedProfile
  change (starRingEnd ℂ) (∫ k, a k*phase (1*inner ℝ k x) ∂cutMeasure Lambda) = _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun k => by
    change star (a k*phase (1*inner ℝ k x)) = star (a k)*phase ((-1)*inner ℝ k x)
    simp only [star_mul,star_phase,one_mul,neg_one_mul,mul_comm])

theorem number_spatial_fourier (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    (∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 a x)*signedProfile Lambda 1 b x) =
      ∫ p : Space × Space, star (a p.1)*potentialFourier Phi (p.1-p.2)*b p.2
        ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
  simp_rw [signedProfile_star]
  have h := spatial_fourier_product Lambda (-1) 1 Phi (fun k => star (a k)) b hPhi (integrable_star ha) hb
  rw [h]
  unfold fourierProduct
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    have harg : -((-1 : ℝ) • p.1+(1 : ℝ) • p.2)=p.1-p.2 := by
      simp (config := {congrConsts := false}) only [neg_one_smul,one_smul]
      abel
    dsimp only
    rw [harg]
    ring)

theorem pair_spatial_fourier (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    (∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 a x)*star (signedProfile Lambda 1 b x)) =
      ∫ p : Space × Space, star (a p.1)*potentialFourier Phi (p.1+p.2)*star (b p.2)
        ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
  simp_rw [signedProfile_star]
  have h := spatial_fourier_product Lambda (-1) (-1) Phi
    (fun k => star (a k)) (fun k => star (b k)) hPhi (integrable_star ha) (integrable_star hb)
  rw [h]
  unfold fourierProduct
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    simp (config := {congrConsts := false}) only [neg_one_smul,neg_add_rev,neg_neg]
    rw [add_comm p.2 p.1]
    ring)

theorem signedProfile_bound (Lambda s : ℝ) (a : Space → ℂ) (x : Space) :
    ‖signedProfile Lambda s a x‖≤∫ k, ‖a k‖ ∂cutMeasure Lambda := by
  calc
    _ ≤ ∫ k, ‖a k*phase (s*inner ℝ k x)‖ ∂cutMeasure Lambda := norm_integral_le_integral_norm _
    _ = _ := by simp (config := {congrConsts := false}) only [norm_mul,norm_phase,mul_one]

theorem signedProfile_continuous (Lambda s : ℝ) (a : Space → ℂ)
    (ha : Integrable a (cutMeasure Lambda)) : Continuous (signedProfile Lambda s a) := by
  apply continuous_of_dominated
    (fun x => ha.aestronglyMeasurable.mul
      (phase_continuous.comp (by fun_prop : Continuous (fun k : Space => s*inner ℝ k x))).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall (fun k => by
      change ‖a k*phase (s*inner ℝ k x)‖ ≤ ‖a k‖
      simp only [norm_mul,norm_phase,mul_one,le_refl])) ha.norm
  exact Filter.Eventually.of_forall (fun k =>
    continuous_const.mul (phase_continuous.comp (by fun_prop : Continuous (fun x : Space => s*inner ℝ k x))))

theorem spatial_product_integrable (Lambda s t : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun x => (Phi x : ℂ)*signedProfile Lambda s a x*signedProfile Lambda t b x) := by
  have ha0 : 0≤∫ k, ‖a k‖ ∂cutMeasure Lambda := integral_nonneg (fun _ => norm_nonneg _)
  have hb0 : 0≤∫ k, ‖b k‖ ∂cutMeasure Lambda := integral_nonneg (fun _ => norm_nonneg _)
  have hmeas := (hPhi.ofReal.aestronglyMeasurable.mul
    (signedProfile_continuous Lambda s a ha).aestronglyMeasurable).mul
      (signedProfile_continuous Lambda t b hb).aestronglyMeasurable
  have hen : Integrable (fun x => ‖Phi x‖ *
      (∫ k, ‖a k‖ ∂cutMeasure Lambda) * (∫ k, ‖b k‖ ∂cutMeasure Lambda)) :=
    (hPhi.norm.mul_const _).mul_const _
  apply hen.mono' hmeas
  exact Filter.Eventually.of_forall (fun x => by
    change ‖(Phi x : ℂ)*signedProfile Lambda s a x*signedProfile Lambda t b x‖ ≤
      ‖Phi x‖*(∫ k, ‖a k‖ ∂cutMeasure Lambda)*(∫ k, ‖b k‖ ∂cutMeasure Lambda)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |Phi x| *(∫ k, ‖a k‖ ∂cutMeasure Lambda)*‖signedProfile Lambda t b x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (signedProfile_bound Lambda s a x) (abs_nonneg _))
          (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (signedProfile_bound Lambda t b x)
        (mul_nonneg (abs_nonneg _) ha0))

theorem fourierProduct_integrable (Lambda s t : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun p : Space × Space => a p.1*b p.2*potentialFourier Phi (-(s • p.1+t • p.2)))
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) := by
  have hFourier := (potentialFourier_continuous Phi hPhi).comp
    (by fun_prop : Continuous (fun p : Space × Space => -(s • p.1+t • p.2)))
  have hm := (ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd).mul
    hFourier.aestronglyMeasurable
  have hi := (ha.norm.mul_prod hb.norm).const_mul (potentialL1 Phi)
  apply hi.mono' hm
  exact Filter.Eventually.of_forall (fun p => by
    change ‖a p.1*b p.2*potentialFourier Phi (-(s • p.1+t • p.2))‖ ≤
      potentialL1 Phi*(‖a p.1‖*‖b p.2‖)
    simp only [norm_mul]
    calc
      _ ≤ (‖a p.1‖*‖b p.2‖)*potentialL1 Phi :=
        mul_le_mul_of_nonneg_left (potentialFourier_bound Phi _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring)

/-- Full-frequency filtered field amplitudes. Multiplying the low amplitude
by omega is exactly its time derivative weight, without applying Omega to e. -/
def modeLow (c mu : ℝ) (chi : Space → ℝ) (e : OneParticle) (t : ℝ) (k : Space) : ℂ :=
  (chi k : ℂ)*e k/(Real.sqrt (omega c mu k) : ℂ)*phase (-(omega c mu k)*t)
def modeHigh (c mu : ℝ) (chi : Space → ℝ) (e : OneParticle) (t : ℝ) (k : Space) : ℂ :=
  (omega c mu k : ℂ)*modeLow c mu chi e t k

def uProfile (c mu Lambda : ℝ) (chi : Space → ℝ) (e : OneParticle) (t : ℝ) : Space → ℂ :=
  signedProfile Lambda 1 (modeLow c mu chi e t)
def wProfile (c mu Lambda : ℝ) (chi : Space → ℝ) (e : OneParticle) (t : ℝ) : Space → ℂ :=
  signedProfile Lambda 1 (modeHigh c mu chi e t)

theorem weighted_modes_integrable {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (e : OneParticle) (t : ℝ) :
    Integrable (modeLow c mu chi e t) (cutMeasure Lambda) ∧
      Integrable (modeHigh c mu chi e t) (cutMeasure Lambda) := by
  have hroot : 0<Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have hmuomega : ∀ k, 0<omega c mu k := fun k => hmu.trans_le (mu_le_omega hmu.le k)
  have hrootomega : ∀ k, 0<Real.sqrt (omega c mu k) := fun k => Real.sqrt_pos.mpr (hmuomega k)
  have hden : Continuous (fun k => (Real.sqrt (omega c mu k) : ℂ)) := by
    have ho := omega_continuous c mu
    fun_prop
  have hweight : Continuous (fun k => (chi k : ℂ)/(Real.sqrt (omega c mu k) : ℂ)*phase (-(omega c mu k)*t)) := by
    have ho := omega_continuous c mu
    have hp := phase_continuous
    fun_prop (disch := intro k; exact_mod_cast (ne_of_gt (hrootomega k)))
  have hlowmeas : AEStronglyMeasurable (modeLow c mu chi e t) (cutMeasure Lambda) := by
    have hm := hweight.aestronglyMeasurable.mul (cut_mode_measurable Lambda e)
    convert hm using 1
    funext k
    simp only [Pi.mul_apply]
    unfold modeLow
    simp only [mul_comm t (omega c mu k)]
    ring
  have hhighmeas : AEStronglyMeasurable (modeHigh c mu chi e t) (cutMeasure Lambda) :=
    ((Complex.continuous_ofReal.comp (omega_continuous c mu)).aestronglyMeasurable).mul hlowmeas
  have hlow : ∀ k, ‖modeLow c mu chi e t k‖≤(Real.sqrt mu)⁻¹*‖e k‖ := by
    intro k
    have hr : Real.sqrt mu≤Real.sqrt (omega c mu k) := Real.sqrt_le_sqrt (mu_le_omega hmu.le k)
    simp (config := {congrConsts := false}) only [modeLow,norm_mul,norm_div,norm_phase,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hchi01 k).1,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1*‖e k‖/Real.sqrt mu := by gcongr; exact (hchi01 k).2
      _ = _ := by ring
  have hhigh : ∀ᵐ k ∂cutMeasure Lambda,
      ‖modeHigh c mu chi e t k‖≤(omegaMax c mu Lambda*(Real.sqrt mu)⁻¹)*‖e k‖ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with k hk
    have hk' : ‖k‖≤2*Lambda := by simpa (config := {congrConsts := false}) only [cutBall,Metric.mem_closedBall,dist_zero_right] using hk
    have hw := omega_le_max (c := c) (mu := mu) hLambda hk'
    simp (config := {congrConsts := false}) only [modeHigh,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hmuomega k).le]
    calc
      _ ≤ omegaMax c mu Lambda*((Real.sqrt mu)⁻¹*‖e k‖) :=
        mul_le_mul hw (hlow k) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  exact ⟨((cut_mode_integrable Lambda e).norm.const_mul _).mono' hlowmeas
      (Filter.Eventually.of_forall hlow),
    ((cut_mode_integrable Lambda e).norm.const_mul _).mono' hhighmeas hhigh⟩

private theorem star_real (x : ℝ) : star (x : ℂ)=(x : ℂ) := by
  simp only [Complex.star_def,Complex.conj_ofReal]

private theorem timePhase_number (c mu t : ℝ) (k l : Space) :
    star (phase (-(omega c mu k)*t))*phase (-(omega c mu l)*t)=
      phase ((omega c mu k-omega c mu l)*t) := by
  rw [star_phase,← phase_add]
  congr 1
  ring

private theorem timePhase_pair (c mu t : ℝ) (k l : Space) :
    star (phase (-(omega c mu k)*t))*star (phase (-(omega c mu l)*t))=
      phase ((omega c mu k+omega c mu l)*t) := by
  rw [star_phase,star_phase,← phase_add]
  congr 1
  ring

private theorem low_products {c mu : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (e f : OneParticle) (t : ℝ) (k l : Space) :
    star (modeLow c mu chi e t k)*modeLow c mu chi f t l =
      ((chi k : ℂ)*(chi l : ℂ)*star (e k)*f l/(Real.sqrt (omega c mu k*omega c mu l) : ℂ))*
        phase ((omega c mu k-omega c mu l)*t) ∧
    star (modeLow c mu chi e t k)*star (modeLow c mu chi f t l) =
      ((chi k : ℂ)*(chi l : ℂ)*star (e k)*star (f l)/(Real.sqrt (omega c mu k*omega c mu l) : ℂ))*
        phase ((omega c mu k+omega c mu l)*t) := by
  have hkpos : 0<omega c mu k := hmu.trans_le (mu_le_omega hmu.le k)
  have hlpos : 0<omega c mu l := hmu.trans_le (mu_le_omega hmu.le l)
  have hk : (Real.sqrt (omega c mu k) : ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hkpos).ne'
  have hl : (Real.sqrt (omega c mu l) : ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hlpos).ne'
  have hd : (Real.sqrt (omega c mu k*omega c mu l) : ℂ) =
      (Real.sqrt (omega c mu k) : ℂ)*(Real.sqrt (omega c mu l) : ℂ) := by
    exact_mod_cast Real.sqrt_mul hkpos.le (omega c mu l)
  constructor
  · calc
      _ = ((chi k : ℂ)*(chi l : ℂ)*star (e k)*f l/
          ((Real.sqrt (omega c mu k) : ℂ)*(Real.sqrt (omega c mu l) : ℂ))) *
          (star (phase (-(omega c mu k)*t))*phase (-(omega c mu l)*t)) := by
        unfold modeLow
        simp only [star_mul,star_div₀,star_inv₀,star_real]
        field_simp [hk,hl] <;> ring
      _ = _ := by rw [timePhase_number,hd]
  · calc
      _ = ((chi k : ℂ)*(chi l : ℂ)*star (e k)*star (f l)/
          ((Real.sqrt (omega c mu k) : ℂ)*(Real.sqrt (omega c mu l) : ℂ))) *
          (star (phase (-(omega c mu k)*t))*star (phase (-(omega c mu l)*t))) := by
        unfold modeLow
        simp only [star_mul,star_div₀,star_inv₀,star_real]
        field_simp [hk,hl] <;> ring
      _ = _ := by rw [timePhase_pair,hd]

/-- Pointwise literal pi/mass coefficient algebra. This relates actual
momentum kernels to independently specified filtered field amplitudes. -/
theorem density_field_identity {c hbar mu : ℝ} (hmu : 0 < mu) (chi Phi : Space → ℝ)
    (t : ℝ) (e f : OneParticle) (p : Space × Space) :
    numberDensity c hbar mu chi Phi t e f p =
      (prefactor c hbar : ℂ)*
        ((star (modeHigh c mu chi e t p.1)*modeHigh c mu chi f t p.2 -
          (mu^2/2 : ℂ)*star (modeLow c mu chi e t p.1)*modeLow c mu chi f t p.2)*
          potentialFourier Phi (p.1-p.2)) ∧
    pairDensity c hbar mu chi Phi t e f p =
      -(prefactor c hbar : ℂ)*
        ((star (modeHigh c mu chi e t p.1)*star (modeHigh c mu chi f t p.2) +
          (mu^2/2 : ℂ)*star (modeLow c mu chi e t p.1)*star (modeLow c mu chi f t p.2))*
          potentialFourier Phi (p.1+p.2)) := by
  have hd : (Real.sqrt (omega c mu p.1*omega c mu p.2) : ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos
      (hmu.trans_le (mu_le_omega hmu.le p.1))
      (hmu.trans_le (mu_le_omega hmu.le p.2)))).ne'
  have hnum : star (modeHigh c mu chi e t p.1)*modeHigh c mu chi f t p.2 =
      ((omega c mu p.1*omega c mu p.2 : ℝ) : ℂ)*
        (star (modeLow c mu chi e t p.1)*modeLow c mu chi f t p.2) := by
    simp (config := {congrConsts := false}) only [modeHigh,star_mul,star_real,Complex.ofReal_mul]
    ring
  have hpair : star (modeHigh c mu chi e t p.1)*star (modeHigh c mu chi f t p.2) =
      ((omega c mu p.1*omega c mu p.2 : ℝ) : ℂ)*
        (star (modeLow c mu chi e t p.1)*star (modeLow c mu chi f t p.2)) := by
    simp (config := {congrConsts := false}) only [modeHigh,star_mul,star_real,Complex.ofReal_mul]
    ring
  constructor
  · rw [hnum]
    have hp := (low_products (c := c) hmu chi e f t p.1 p.2).1
    simp (config := {congrConsts := false}) only [mul_assoc,hp]
    unfold numberDensity numberKernelAt numberKernel numberFactor
    push_cast
    field_simp [hd] <;> ring
  · rw [hpair]
    have hp := (low_products (c := c) hmu chi e f t p.1 p.2).2
    simp (config := {congrConsts := false}) only [mul_assoc,hp]
    unfold pairDensity pairKernelAt pairKernel pairFactor
    push_cast
    field_simp [hd] <;> ring

private theorem numberForm_integrable (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun p : Space × Space => star (a p.1)*potentialFourier Phi (p.1-p.2)*b p.2)
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) := by
  have h := fourierProduct_integrable Lambda (-1) 1 Phi (fun k => star (a k)) b
    hPhi (integrable_star ha) hb
  apply h.congr
  exact Filter.Eventually.of_forall (fun p => by
    have harg : -((-1 : ℝ) • p.1+(1 : ℝ) • p.2)=p.1-p.2 := by
      simp (config := {congrConsts := false}) only [neg_one_smul,one_smul]
      abel
    dsimp only
    rw [harg]
    ring)

private theorem pairForm_integrable (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun p : Space × Space => star (a p.1)*potentialFourier Phi (p.1+p.2)*star (b p.2))
      ((cutMeasure Lambda).prod (cutMeasure Lambda)) := by
  have h := fourierProduct_integrable Lambda (-1) (-1) Phi (fun k => star (a k)) (fun k => star (b k))
    hPhi (integrable_star ha) (integrable_star hb)
  apply h.congr
  exact Filter.Eventually.of_forall (fun p => by
    simp (config := {congrConsts := false}) only [neg_one_smul,neg_add_rev,neg_neg]
    rw [add_comm p.2 p.1]
    ring)

private theorem numberSpatial_integrable (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun x => (Phi x : ℂ)*star (signedProfile Lambda 1 a x)*signedProfile Lambda 1 b x) := by
  simpa (config := {congrConsts := false}) only [← signedProfile_star] using spatial_product_integrable Lambda (-1) 1 Phi
    (fun k => star (a k)) b hPhi (integrable_star ha) hb

private theorem pairSpatial_integrable (Lambda : ℝ) (Phi : Space → ℝ) (a b : Space → ℂ)
    (hPhi : Integrable Phi) (ha : Integrable a (cutMeasure Lambda))
    (hb : Integrable b (cutMeasure Lambda)) :
    Integrable (fun x => (Phi x : ℂ)*star (signedProfile Lambda 1 a x)*star (signedProfile Lambda 1 b x)) := by
  simpa (config := {congrConsts := false}) only [← signedProfile_star] using spatial_product_integrable Lambda (-1) (-1) Phi
    (fun k => star (a k)) (fun k => star (b k)) hPhi (integrable_star ha) (integrable_star hb)

/-- Number coefficient = actual spatial pi/mass profile coefficient.
The equality is earned by ABSOLUTE Fubini and the actual L2 cutoff modes. -/
theorem numberCoefficient_spatial {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e f : OneParticle) (t : ℝ) :
    numberCoefficient c hbar mu Lambda chi Phi t e f =
      (prefactor c hbar : ℂ) * (∫ x, (Phi x : ℂ)*
        (star (wProfile c mu Lambda chi e t x)*wProfile c mu Lambda chi f t x -
          (mu^2/2 : ℂ)*star (uProfile c mu Lambda chi e t x)*uProfile c mu Lambda chi f t x)) := by
  let aH := modeHigh c mu chi e t
  let bH := modeHigh c mu chi f t
  let aL := modeLow c mu chi e t
  let bL := modeLow c mu chi f t
  have he := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 e t
  have hf := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 f t
  have hHi := numberForm_integrable Lambda Phi aH bH hPhi he.2 hf.2
  have hLi := numberForm_integrable Lambda Phi aL bL hPhi he.1 hf.1
  have hHs := numberSpatial_integrable Lambda Phi aH bH hPhi he.2 hf.2
  have hLs := numberSpatial_integrable Lambda Phi aL bL hPhi he.1 hf.1
  calc
    _ = (prefactor c hbar : ℂ)*
        ((∫ p : Space × Space, star (aH p.1)*potentialFourier Phi (p.1-p.2)*bH p.2
            ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) -
          (mu^2/2 : ℂ)*(∫ p : Space × Space, star (aL p.1)*potentialFourier Phi (p.1-p.2)*bL p.2
            ∂(cutMeasure Lambda).prod (cutMeasure Lambda))) := by
      unfold numberCoefficient
      rw [← integral_const_mul,← integral_sub hHi (hLi.const_mul _),← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        rw [(density_field_identity hmu chi Phi t e f p).1]
        dsimp [aH,bH,aL,bL]
        ring)
    _ = (prefactor c hbar : ℂ)*
        ((∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 aH x)*signedProfile Lambda 1 bH x) -
          (mu^2/2 : ℂ)*(∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 aL x)*signedProfile Lambda 1 bL x)) := by
      rw [number_spatial_fourier Lambda Phi aH bH hPhi he.2 hf.2,
        number_spatial_fourier Lambda Phi aL bL hPhi he.1 hf.1]
    _ = _ := by
      congr 1
      rw [← integral_const_mul,← integral_sub hHs (hLs.const_mul _)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by dsimp [aH,bH,aL,bL,wProfile,uProfile]; ring)

/-- Active pair coefficient = actual spatial pi/mass profile coefficient,
including the leading minus sign and the PLUS mass contribution. -/
theorem pairCoefficient_spatial {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e f : OneParticle) (t : ℝ) :
    pairCoefficient c hbar mu Lambda chi Phi t e f =
      -(prefactor c hbar : ℂ) * (∫ x, (Phi x : ℂ)*
        (star (wProfile c mu Lambda chi e t x)*star (wProfile c mu Lambda chi f t x) +
          (mu^2/2 : ℂ)*star (uProfile c mu Lambda chi e t x)*star (uProfile c mu Lambda chi f t x))) := by
  let aH := modeHigh c mu chi e t
  let bH := modeHigh c mu chi f t
  let aL := modeLow c mu chi e t
  let bL := modeLow c mu chi f t
  have he := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 e t
  have hf := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 f t
  have hHi := pairForm_integrable Lambda Phi aH bH hPhi he.2 hf.2
  have hLi := pairForm_integrable Lambda Phi aL bL hPhi he.1 hf.1
  have hHs := pairSpatial_integrable Lambda Phi aH bH hPhi he.2 hf.2
  have hLs := pairSpatial_integrable Lambda Phi aL bL hPhi he.1 hf.1
  calc
    _ = -(prefactor c hbar : ℂ)*
        ((∫ p : Space × Space, star (aH p.1)*potentialFourier Phi (p.1+p.2)*star (bH p.2)
            ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) +
          (mu^2/2 : ℂ)*(∫ p : Space × Space, star (aL p.1)*potentialFourier Phi (p.1+p.2)*star (bL p.2)
            ∂(cutMeasure Lambda).prod (cutMeasure Lambda))) := by
      unfold pairCoefficient
      rw [← integral_const_mul,← integral_add hHi (hLi.const_mul _),← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        rw [(density_field_identity hmu chi Phi t e f p).2]
        dsimp [aH,bH,aL,bL]
        ring)
    _ = -(prefactor c hbar : ℂ)*
        ((∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 aH x)*star (signedProfile Lambda 1 bH x)) +
          (mu^2/2 : ℂ)*(∫ x, (Phi x : ℂ)*star (signedProfile Lambda 1 aL x)*star (signedProfile Lambda 1 bL x))) := by
      rw [pair_spatial_fourier Lambda Phi aH bH hPhi he.2 hf.2,
        pair_spatial_fourier Lambda Phi aL bL hPhi he.1 hf.1]
    _ = _ := by
      congr 1
      rw [← integral_const_mul,← integral_add hHs (hLs.const_mul _)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by dsimp [aH,bH,aL,bL,wProfile,uProfile]; ring)

instance momentumMeasure_sfinite : SFinite momentumMeasure := by
  change SFinite ((ENNReal.ofReal ((2*Real.pi)^3))⁻¹ • (volume : Measure Space))
  infer_instance

/-- Restricting to the cutoff ball changes NO coefficient: both original
kernel cutoff factors are still present, and vanish on its complement. -/
theorem coefficients_full_momentum_integral (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0) (t : ℝ) (e f : OneParticle) :
    numberCoefficient c hbar mu Lambda chi Phi t e f =
      (∫ p : Space × Space, numberDensity c hbar mu chi Phi t e f p ∂momentumMeasure.prod momentumMeasure) ∧
    pairCoefficient c hbar mu Lambda chi Phi t e f =
      (∫ p : Space × Space, pairDensity c hbar mu chi Phi t e f p ∂momentumMeasure.prod momentumMeasure) := by
  have hout : ∀ p : Space × Space, p∉cutBall Lambda ×ˢ cutBall Lambda →
      numberDensity c hbar mu chi Phi t e f p=0 ∧ pairDensity c hbar mu chi Phi t e f p=0 := by
    intro p hp
    have hn : ¬(‖p.1‖≤2*Lambda ∧ ‖p.2‖≤2*Lambda) := by
      simpa (config := {congrConsts := false}) only [Set.mem_prod,cutBall,Metric.mem_closedBall,dist_zero_right] using hp
    have ho : 2*Lambda<‖p.1‖ ∨ 2*Lambda<‖p.2‖ := by
      rcases not_and_or.mp hn with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hz := kernels_vanish_off_cutoff c hbar mu Lambda chi Phi hsupp p.1 p.2 ho
    simp (config := {congrConsts := false}) only [numberDensity,pairDensity,numberKernelAt,pairKernelAt,hz.1,hz.2,mul_zero,zero_mul,and_self]
  constructor
  · unfold numberCoefficient cutMeasure
    rw [Measure.prod_restrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => (hout p hp).1)
  · unfold pairCoefficient cutMeasure
    rw [Measure.prod_restrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => (hout p hp).2)

theorem profiles_full_momentum_integral (c mu Lambda : ℝ) (chi : Space → ℝ)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0) (e : OneParticle) (t : ℝ) (x : Space) :
    uProfile c mu Lambda chi e t x =
      (∫ k, modeLow c mu chi e t k*phase (inner ℝ k x) ∂momentumMeasure) ∧
    wProfile c mu Lambda chi e t x =
      (∫ k, modeHigh c mu chi e t k*phase (inner ℝ k x) ∂momentumMeasure) := by
  have hz : ∀ k, k∉cutBall Lambda → chi k=0 := by
    intro k hk
    exact hsupp k (by simpa (config := {congrConsts := false}) only [cutBall,Metric.mem_closedBall,dist_zero_right,not_le] using hk)
  constructor
  · unfold uProfile signedProfile cutMeasure
    simp (config := {congrConsts := false}) only [one_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun k hk => by simp only [modeLow,hz k hk,Complex.ofReal_zero,zero_mul,zero_div])
  · unfold wProfile signedProfile cutMeasure
    simp (config := {congrConsts := false}) only [one_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun k hk => by simp only [modeHigh,modeLow,hz k hk,Complex.ofReal_zero,zero_mul,zero_div,mul_zero])

theorem pairCoefficient_annihilation (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (e f : OneParticle) :
    star (pairCoefficient c hbar mu Lambda chi Phi t e f) =
      ∫ p : Space × Space, e p.1*pairAnnihilationKernelAt c hbar mu chi Phi t p.1 p.2*f p.2
        ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
  unfold pairCoefficient
  change (starRingEnd ℂ) (∫ p, pairDensity c hbar mu chi Phi t e f p
    ∂(cutMeasure Lambda).prod (cutMeasure Lambda)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    change star (star (e p.1)*pairKernelAt c hbar mu chi Phi t p.1 p.2*star (f p.2)) =
      e p.1*star (pairKernelAt c hbar mu chi Phi t p.1 p.2)*f p.2
    simp only [star_mul,star_star]
    ring)

def numberSpatialDensity (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e f : OneParticle) (t : ℝ) (x : Space) : ℂ :=
  (prefactor c hbar : ℂ)*(Phi x : ℂ)*
    (star (wProfile c mu Lambda chi e t x)*wProfile c mu Lambda chi f t x -
      (mu^2/2 : ℂ)*star (uProfile c mu Lambda chi e t x)*uProfile c mu Lambda chi f t x)
def pairSpatialDensity (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e f : OneParticle) (t : ℝ) (x : Space) : ℂ :=
  -(prefactor c hbar : ℂ)*(Phi x : ℂ)*
    (star (wProfile c mu Lambda chi e t x)*star (wProfile c mu Lambda chi f t x) +
      (mu^2/2 : ℂ)*star (uProfile c mu Lambda chi e t x)*star (uProfile c mu Lambda chi f t x))

theorem spatial_densities_integrable {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e f : OneParticle) (t : ℝ) :
    Integrable (numberSpatialDensity c hbar mu Lambda chi Phi e f t) ∧
      Integrable (pairSpatialDensity c hbar mu Lambda chi Phi e f t) := by
  have he := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 e t
  have hf := weighted_modes_integrable (c := c) hmu hLambda chi hchi hchi01 f t
  have hNH := numberSpatial_integrable Lambda Phi _ _ hPhi he.2 hf.2
  have hNL := numberSpatial_integrable Lambda Phi _ _ hPhi he.1 hf.1
  have hPH := pairSpatial_integrable Lambda Phi _ _ hPhi he.2 hf.2
  have hPL := pairSpatial_integrable Lambda Phi _ _ hPhi he.1 hf.1
  constructor
  · convert (hNH.sub (hNL.const_mul (mu^2/2 : ℂ))).const_mul (prefactor c hbar : ℂ) using 1
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold numberSpatialDensity wProfile uProfile
    ring
  · convert (hPH.add (hPL.const_mul (mu^2/2 : ℂ))).const_mul (-(prefactor c hbar : ℂ)) using 1
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold pairSpatialDensity wProfile uProfile
    ring

theorem spatial_density_integrals {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e f : OneParticle) (t : ℝ) :
    (∫ x, numberSpatialDensity c hbar mu Lambda chi Phi e f t x) =
      numberCoefficient c hbar mu Lambda chi Phi t e f ∧
    (∫ x, pairSpatialDensity c hbar mu Lambda chi Phi e f t x) =
      pairCoefficient c hbar mu Lambda chi Phi t e f := by
  constructor
  · rw [numberCoefficient_spatial hmu hLambda chi Phi hchi hPhi hchi01 e f t,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by unfold numberSpatialDensity; ring)
  · rw [pairCoefficient_spatial hmu hLambda chi Phi hchi hPhi hchi01 e f t,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by unfold pairSpatialDensity; ring)

/-- The independently specified normal-ordered reduced-field polynomial:
number densities from pi*pi† minus mass, pair densities from minus pi/mass,
their actual conjugate annihilator, and zero normal-ordered vacuum scalar.
This definition contains NO AE/BE/CE matrix and NO Hcore call. -/
def spatialAlphabetCoefficient (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) : ActualQuadraticCore.Alphabet ι → ℂ
  | none => 0
  | some (.numberA,i,j) => numberSpatialDensity c hbar mu Lambda chi Phi (e i) (e j) t x
  | some (.numberB,i,j) => numberSpatialDensity c hbar mu Lambda chi Phi (h i) (h j) t x
  | some (.pairCreate,i,j) => pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x
  | some (.pairAnnihilate,i,j) => star (pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x)

def normalOrderedFieldPolynomial (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) :
    ActualGaussianCore.JointCore ι →ₗ[ℂ] ActualGaussianCore.JointCore ι :=
  ∑ a : ActualQuadraticCore.Alphabet ι,
    spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a • ActualQuadraticCore.monomial ι a

theorem spatialAlphabetCoefficient_integrable {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e h : ι → OneParticle) (t : ℝ)
    (a : ActualQuadraticCore.Alphabet ι) :
    Integrable (fun x => spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a) := by
  cases a with
  | none => exact integrable_zero _ _ _
  | some a =>
    rcases a with ⟨kind,i,j⟩
    cases kind with
    | numberA => exact (spatial_densities_integrable (c := c) (hbar := hbar) hmu hLambda chi Phi hchi hPhi hchi01 (e i) (e j) t).1
    | numberB => exact (spatial_densities_integrable (c := c) (hbar := hbar) hmu hLambda chi Phi hchi hPhi hchi01 (h i) (h j) t).1
    | pairCreate => exact (spatial_densities_integrable (c := c) (hbar := hbar) hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2
    | pairAnnihilate =>
      have hi := (spatial_densities_integrable (c := c) (hbar := hbar) hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2
      exact hi.norm.mono' hi.aestronglyMeasurable.star
        (Filter.Eventually.of_forall (fun x => le_of_eq (norm_star _)))

theorem spatialAlphabetCoefficient_integral {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e h : ι → OneParticle) (t : ℝ)
    (a : ActualQuadraticCore.Alphabet ι) :
    (∫ x, spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a) =
      ActualQuadraticCore.coefficient ι (AE ι c hbar mu Lambda chi Phi e t)
        (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 a := by
  cases a with
  | none =>
    change (∫ _ : Space, (0 : ℂ)) = (0 : ℂ)
    exact integral_zero _ _
  | some a =>
    rcases a with ⟨kind,i,j⟩
    cases kind with
    | numberA => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (e j) t).1
    | numberB => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (h i) (h j) t).1
    | pairCreate => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2
    | pairAnnihilate =>
      change (∫ x, (starRingEnd ℂ) (pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x)) = _
      rw [integral_conj]
      exact congrArg star (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2

/-- Every core input has an ACTUAL Bochner-integrable spatial field action.
No finite-energy premise or occupation cap. -/
theorem normalOrderedFieldPolynomial_integrable {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e h : ι → OneParticle) (t : ℝ)
    (z : ActualGaussianCore.JointCore ι) :
    Integrable (fun x => ActualGaussianCore.inclusion ι
      (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x z)) := by
  have hpoint : (fun x => ActualGaussianCore.inclusion ι
      (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x z)) =
      (fun x => ∑ a : ActualQuadraticCore.Alphabet ι,
        spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
          ActualGaussianCore.inclusion ι (ActualQuadraticCore.monomial ι a z)) := by
    funext x
    change ActualGaussianCore.inclusion ι ((∑ a : ActualQuadraticCore.Alphabet ι,
      spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
        ActualQuadraticCore.monomial ι a) z) = _
    rw [LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change ActualGaussianCore.inclusion ι
      (spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
        ActualQuadraticCore.monomial ι a z) = _
    exact map_smul (ActualGaussianCore.inclusion ι) _ _
  rw [hpoint]
  apply integrable_finset_sum Finset.univ
  intro a _
  exact (spatialAlphabetCoefficient_integrable ι hmu hLambda chi Phi hchi hPhi hchi01 e h t a).smul_const _

/-- Direct all-core physical field-profile Hamiltonian return. Physical
polynomial is fixed BEFORE integration; literal matrices are computed by
absolute Fubini. The equation is not a supplied source-equality field. -/
theorem normalOrderedFieldPolynomial_integral {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (e h : ι → OneParticle) (t : ℝ)
    (z : ActualGaussianCore.JointCore ι) :
    (∫ x, ActualGaussianCore.inclusion ι
      (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x z)) =
      ActualGaussianCore.inclusion ι (ActualQuadraticCore.Hcore ι
        (AE ι c hbar mu Lambda chi Phi e t) (BE ι c hbar mu Lambda chi Phi h t)
        (CE ι c hbar mu Lambda chi Phi e h t) 0 z) := by
  have hpoint : (fun x => ActualGaussianCore.inclusion ι
      (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x z)) =
      (fun x => ∑ a : ActualQuadraticCore.Alphabet ι,
        spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
          ActualGaussianCore.inclusion ι (ActualQuadraticCore.monomial ι a z)) := by
    funext x
    change ActualGaussianCore.inclusion ι ((∑ a : ActualQuadraticCore.Alphabet ι,
      spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
        ActualQuadraticCore.monomial ι a) z) = _
    rw [LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change ActualGaussianCore.inclusion ι
      (spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x a •
        ActualQuadraticCore.monomial ι a z) = _
    exact map_smul (ActualGaussianCore.inclusion ι) _ _
  rw [hpoint]
  rw [integral_finset_sum _ (fun a _ =>
    (spatialAlphabetCoefficient_integrable ι hmu hLambda chi Phi hchi hPhi hchi01 e h t a).smul_const _)]
  calc
    _ = ∑ a : ActualQuadraticCore.Alphabet ι,
        ActualQuadraticCore.coefficient ι (AE ι c hbar mu Lambda chi Phi e t)
          (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 a •
          ActualGaussianCore.inclusion ι (ActualQuadraticCore.monomial ι a z) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_smul_const,spatialAlphabetCoefficient_integral ι hmu hLambda chi Phi hchi hPhi hchi01 e h t]
    _ = _ := by
      symm
      change ActualGaussianCore.inclusion ι ((∑ a : ActualQuadraticCore.Alphabet ι,
        ActualQuadraticCore.coefficient ι (AE ι c hbar mu Lambda chi Phi e t)
          (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 a •
          ActualQuadraticCore.monomial ι a) z) = _
      rw [LinearMap.sum_apply,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      change ActualGaussianCore.inclusion ι
        (ActualQuadraticCore.coefficient ι (AE ι c hbar mu Lambda chi Phi e t)
          (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 a •
          ActualQuadraticCore.monomial ι a z) = _
      exact map_smul (ActualGaussianCore.inclusion ι) _ _

end SixBirdsQGGR.Literature.ActualPhysicalModeCompression
end
