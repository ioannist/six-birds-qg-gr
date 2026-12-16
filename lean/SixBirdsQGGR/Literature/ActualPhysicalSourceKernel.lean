import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Literal reduced AH full-frequency physical kernels at fixed smooth
UV/exterior regulators. Phi is the prescribed REAL physical Phi_B, including
its physical source strength. There is NO external coupling factor here.
Partial physical applicability construction, SOURCE ONLY / ROOT compiles.
This does not yet identify finite symmetric Fock with indexed occupations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.ActualPhysicalSourceKernel

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Exactly d^3k/(2 pi)^3, not the 2pi-frequency convention. -/
def momentumMeasure : Measure Space :=
  (ENNReal.ofReal ((2*Real.pi)^3))⁻¹ • volume

abbrev OneParticle := MeasureTheory.Lp ℂ 2 momentumMeasure

def restFrequency (m c hbar : ℝ) : ℝ := m*c^2/hbar
def omega (c mu : ℝ) (k : Space) : ℝ := Real.sqrt (c^2*‖k‖^2+mu^2)
def omegaMax (c mu Lambda : ℝ) : ℝ := Real.sqrt (4*c^2*Lambda^2+mu^2)
def phase (theta : ℝ) : ℂ := Complex.exp ((theta : ℂ)*Complex.I)

theorem restFrequency_pos {m c hbar : ℝ} (hm : 0<m) (hc : 0<c) (hhbar : 0<hbar) :
    0<restFrequency m c hbar := by unfold restFrequency; positivity

@[simp] theorem norm_phase (theta : ℝ) : ‖phase theta‖=1 :=
  Complex.norm_exp_ofReal_mul_I theta

@[simp] theorem star_phase (theta : ℝ) : star (phase theta)=phase (-theta) := by
  change (starRingEnd ℂ) (Complex.exp ((theta : ℂ)*Complex.I)) = _
  rw [← Complex.exp_conj]
  simp (config := {congrConsts := false}) [phase,map_mul]

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

/-- Spatial Fourier transform in the source k convention; spatial measure
is ordinary d^3x. The momentum (2pi)^-3 occurs separately above. -/
def potentialFourier (Phi : Space → ℝ) (q : Space) : ℂ :=
  ∫ x, (Phi x : ℂ)*phase (-inner ℝ q x)

def potentialL1 (Phi : Space → ℝ) : ℝ := ∫ x, |Phi x|

theorem potentialL1_nonneg (Phi : Space → ℝ) : 0≤potentialL1 Phi := by
  exact integral_nonneg (fun _ => abs_nonneg _)

theorem potentialFourier_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (q : Space) : Integrable (fun x => (Phi x : ℂ)*phase (-inner ℝ q x)) := by
  apply hPhi.ofReal.mul_bdd
    ((phase_continuous.comp (by fun_prop : Continuous (fun x : Space => -inner ℝ q x))).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => le_of_eq (norm_phase _))

theorem potentialFourier_bound (Phi : Space → ℝ) (q : Space) :
    ‖potentialFourier Phi q‖≤potentialL1 Phi := by
  calc
    _ ≤ ∫ x, ‖(Phi x : ℂ)*phase (-inner ℝ q x)‖ := norm_integral_le_integral_norm _
    _ = _ := by
      unfold potentialL1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simp (config := {congrConsts := false}) only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs])

theorem star_potentialFourier (Phi : Space → ℝ) (q : Space) :
    star (potentialFourier Phi q)=potentialFourier Phi (-q) := by
  change (starRingEnd ℂ) (∫ x, (Phi x : ℂ)*phase (-inner ℝ q x)) = _
  rw [← integral_conj]
  unfold potentialFourier
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    have hp : (starRingEnd ℂ) (phase (-inner ℝ q x)) = phase (inner ℝ q x) := by
      change star (phase (-inner ℝ q x)) = _
      simpa (config := {congrConsts := false}) only [neg_neg] using star_phase (-inner ℝ q x)
    simp (config := {congrConsts := false}) [map_mul,hp,inner_neg_left])

theorem mu_le_omega {c mu : ℝ} (hmu : 0≤mu) (k : Space) : mu≤omega c mu k := by
  unfold omega
  apply (Real.le_sqrt hmu (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖k‖)]

theorem omega_le_max {c mu Lambda : ℝ} (hLambda : 0≤Lambda) {k : Space}
    (hk : ‖k‖≤2*Lambda) : omega c mu k≤omegaMax c mu Lambda := by
  unfold omega omegaMax
  apply Real.sqrt_le_sqrt
  have hs : ‖k‖^2≤(2*Lambda)^2 :=
    (sq_le_sq₀ (norm_nonneg k) (by positivity)).mpr hk
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg c)]

def numberFactor (c mu : ℝ) (k l : Space) : ℝ :=
  (omega c mu k*omega c mu l-mu^2/2)/Real.sqrt (omega c mu k*omega c mu l)
def pairFactor (c mu : ℝ) (k l : Space) : ℝ :=
  (omega c mu k*omega c mu l+mu^2/2)/Real.sqrt (omega c mu k*omega c mu l)
def prefactor (c hbar : ℝ) : ℝ := 2*hbar/c^2

private theorem factor_bounds {c mu Lambda : ℝ} (hmu : 0<mu) (hLambda : 0≤Lambda)
    {k l : Space} (hk : ‖k‖≤2*Lambda) (hl : ‖l‖≤2*Lambda) :
    |numberFactor c mu k l|≤omegaMax c mu Lambda+mu/2 ∧
      |pairFactor c mu k l|≤omegaMax c mu Lambda+mu/2 := by
  let u := omega c mu k
  let v := omega c mu l
  let d := Real.sqrt (u*v)
  let W := omegaMax c mu Lambda
  have huk : mu≤u := mu_le_omega hmu.le k
  have hvl : mu≤v := mu_le_omega hmu.le l
  have hu0 : 0≤u := hmu.le.trans huk
  have hv0 : 0≤v := hmu.le.trans hvl
  have hW0 : 0≤W := Real.sqrt_nonneg _
  have huW : u≤W := omega_le_max hLambda hk
  have hvW : v≤W := omega_le_max hLambda hl
  have hp : mu*mu≤u*v := mul_le_mul huk hvl hmu.le hu0
  have hd : mu≤d := (Real.le_sqrt hmu.le (mul_nonneg hu0 hv0)).mpr (by simpa (config := {congrConsts := false}) only [pow_two] using hp)
  have hd0 : 0<d := hmu.trans_le hd
  have hdW : d≤W := (Real.sqrt_le_left hW0).mpr (by
    have h := mul_le_mul huW hvW hv0 hW0
    simpa (config := {congrConsts := false}) only [pow_two] using h)
  have hdsq : d^2=u*v := Real.sq_sqrt (mul_nonneg hu0 hv0)
  have hupper : u*v≤W*d := by
    nlinarith [mul_le_mul_of_nonneg_right hdW hd0.le]
  have hmass : mu^2≤mu*d := by
    nlinarith [mul_le_mul_of_nonneg_left hd hmu.le]
  have hnum0 : 0≤(u*v-mu^2/2)/d := div_nonneg (by nlinarith [hp,sq_nonneg mu]) hd0.le
  have hpair0 : 0≤(u*v+mu^2/2)/d := by positivity
  constructor
  · change |(u*v-mu^2/2)/d|≤W+mu/2
    rw [abs_of_nonneg hnum0]
    apply (div_le_iff₀ hd0).mpr
    nlinarith
  · change |(u*v+mu^2/2)/d|≤W+mu/2
    rw [abs_of_nonneg hpair0]
    apply (div_le_iff₀ hd0).mpr
    nlinarith

/-- The printed REDUCED pi/mass number kernel, not a covariant upgrade. -/
def numberKernel (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) : ℂ :=
  (prefactor c hbar : ℂ)*(chi k : ℂ)*(chi l : ℂ)*(numberFactor c mu k l : ℂ)*
    potentialFourier Phi (k-l)

/-- Distinct species: NO identical-species 1/2 factor. -/
def pairKernel (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) : ℂ :=
  -((prefactor c hbar : ℂ)*(chi k : ℂ)*(chi l : ℂ)*(pairFactor c mu k l : ℂ)*
    potentialFourier Phi (k+l))

def pairAnnihilationKernel (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) : ℂ :=
  star (pairKernel c hbar mu chi Phi k l)

def kernelBound (c hbar mu Lambda : ℝ) (Phi : Space → ℝ) : ℝ :=
  prefactor c hbar*(omegaMax c mu Lambda+mu/2)*potentialL1 Phi

theorem numberKernel_hermitian (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) :
    star (numberKernel c hbar mu chi Phi k l)=numberKernel c hbar mu chi Phi l k := by
  simp (config := {congrConsts := false}) [numberKernel,star_mul,star_potentialFourier,numberFactor,neg_sub,
    mul_comm,mul_left_comm,mul_assoc]

theorem kernels_vanish_off_cutoff (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0) (k l : Space)
    (hout : 2*Lambda<‖k‖ ∨ 2*Lambda<‖l‖) :
    numberKernel c hbar mu chi Phi k l=0 ∧ pairKernel c hbar mu chi Phi k l=0 := by
  rcases hout with hk | hl
  · simp (config := {congrConsts := false}) [numberKernel,pairKernel,hsupp k hk]
  · simp (config := {congrConsts := false}) [numberKernel,pairKernel,hsupp l hl]

/-- Actual pointwise physical Fourier-kernel bound on the WHOLE momentum
product. Phi_L1 is an actual integral, not a supplied desired coefficient. -/
theorem physical_kernel_bounds {c hbar mu Lambda : ℝ} (hc : 0<c) (hhbar : 0≤hbar)
    (hmu : 0<mu) (hLambda : 0≤Lambda) (chi Phi : Space → ℝ)
    (hchi : ∀ k, 0≤chi k ∧ chi k≤1)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0) (k l : Space) :
    ‖numberKernel c hbar mu chi Phi k l‖≤kernelBound c hbar mu Lambda Phi ∧
      ‖pairKernel c hbar mu chi Phi k l‖≤kernelBound c hbar mu Lambda Phi := by
  have hpref : 0≤prefactor c hbar := by unfold prefactor; positivity
  have hL1 : 0≤potentialL1 Phi := potentialL1_nonneg Phi
  have hW : 0≤omegaMax c mu Lambda+mu/2 := by unfold omegaMax; positivity
  have hbound0 : 0≤kernelBound c hbar mu Lambda Phi := by
    unfold kernelBound
    exact mul_nonneg (mul_nonneg hpref (by unfold omegaMax; positivity)) (potentialL1_nonneg Phi)
  by_cases hk0 : chi k=0
  · simp (config := {congrConsts := false}) [numberKernel,pairKernel,hk0,hbound0]
  by_cases hl0 : chi l=0
  · simp (config := {congrConsts := false}) [numberKernel,pairKernel,hl0,hbound0]
  have hk : ‖k‖≤2*Lambda := le_of_not_gt (fun h => hk0 (hsupp k h))
  have hl : ‖l‖≤2*Lambda := le_of_not_gt (fun h => hl0 (hsupp l h))
  have hfac := factor_bounds (c := c) hmu hLambda hk hl
  have hck : ‖(chi k : ℂ)‖≤1 := by
    simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hchi k).1] using (hchi k).2
  have hcl : ‖(chi l : ℂ)‖≤1 := by
    simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hchi l).1] using (hchi l).2
  constructor
  · simp (config := {congrConsts := false}) only [numberKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpref]
    calc
      _ ≤ prefactor c hbar*1*1*(omegaMax c mu Lambda+mu/2)*potentialL1 Phi := by
        gcongr
        · simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs] using hck
        · simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs] using hcl
        · exact hfac.1
        · exact potentialFourier_bound Phi (k-l)
      _ = _ := by simp (config := {congrConsts := false}) only [kernelBound,mul_one]
  · simp (config := {congrConsts := false}) only [pairKernel,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpref]
    calc
      _ ≤ prefactor c hbar*1*1*(omegaMax c mu Lambda+mu/2)*potentialL1 Phi := by
        gcongr
        · simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs] using hck
        · simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs] using hcl
        · exact hfac.2
        · exact potentialFourier_bound Phi (k+l)
      _ = _ := by simp (config := {congrConsts := false}) only [kernelBound,mul_one]

def numberKernelAt (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ) (k l : Space) : ℂ :=
  phase ((omega c mu k-omega c mu l)*t)*numberKernel c hbar mu chi Phi k l
def pairKernelAt (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ) (k l : Space) : ℂ :=
  phase ((omega c mu k+omega c mu l)*t)*pairKernel c hbar mu chi Phi k l

theorem numberKernelAt_norm (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ) (k l : Space) :
    ‖numberKernelAt c hbar mu chi Phi t k l‖=‖numberKernel c hbar mu chi Phi k l‖ := by
  simp (config := {congrConsts := false}) only [numberKernelAt,norm_mul,norm_phase,one_mul]

theorem pairKernelAt_norm (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ) (k l : Space) :
    ‖pairKernelAt c hbar mu chi Phi t k l‖=‖pairKernel c hbar mu chi Phi k l‖ := by
  simp (config := {congrConsts := false}) only [pairKernelAt,norm_mul,norm_phase,one_mul]

theorem numberKernelAt_continuous (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) :
    Continuous (fun t => numberKernelAt c hbar mu chi Phi t k l) := by
  unfold numberKernelAt
  exact (phase_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const

theorem pairKernelAt_continuous (c hbar mu : ℝ) (chi Phi : Space → ℝ) (k l : Space) :
    Continuous (fun t => pairKernelAt c hbar mu chi Phi t k l) := by
  unfold pairKernelAt
  exact (phase_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const

theorem numberKernelAt_hermitian (c hbar mu : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (k l : Space) :
    star (numberKernelAt c hbar mu chi Phi t k l)=numberKernelAt c hbar mu chi Phi t l k := by
  simp (config := {congrConsts := false}) only [numberKernelAt,star_mul,star_phase,numberKernel_hermitian]
  have h : -((omega c mu k-omega c mu l)*t)=(omega c mu l-omega c mu k)*t := by ring
  rw [h]
  exact mul_comm _ _

def pairAnnihilationKernelAt (c hbar mu : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (k l : Space) : ℂ := star (pairKernelAt c hbar mu chi Phi t k l)

theorem pairAnnihilationKernelAt_eq (c hbar mu : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (k l : Space) :
    pairAnnihilationKernelAt c hbar mu chi Phi t k l =
      phase (-((omega c mu k+omega c mu l)*t))*pairAnnihilationKernel c hbar mu chi Phi k l := by
  simp (config := {congrConsts := false}) only [pairAnnihilationKernelAt,pairKernelAt,star_mul,star_phase,pairAnnihilationKernel,mul_comm]

theorem physical_kernelAt_bounds {c hbar mu Lambda : ℝ} (hc : 0<c) (hhbar : 0≤hbar)
    (hmu : 0<mu) (hLambda : 0≤Lambda) (chi Phi : Space → ℝ)
    (hchi : ∀ k, 0≤chi k ∧ chi k≤1)
    (hsupp : ∀ k, 2*Lambda<‖k‖ → chi k=0) (t : ℝ) (k l : Space) :
    ‖numberKernelAt c hbar mu chi Phi t k l‖≤kernelBound c hbar mu Lambda Phi ∧
      ‖pairKernelAt c hbar mu chi Phi t k l‖≤kernelBound c hbar mu Lambda Phi := by
  rw [numberKernelAt_norm,pairKernelAt_norm]
  exact physical_kernel_bounds hc hhbar hmu hLambda chi Phi hchi hsupp k l

end SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
end
