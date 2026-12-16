import SixBirdsQGGR.Literature.ActualSourceCovariance
import SixBirdsQGGR.Literature.ActualSourcePairKernel
import SixBirdsQGGR.Literature.ActualTwoVertexKernel
import SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! P6486 SOURCE ONLY / UNCOMPILED. ROOT alone compiles.
Actual Bochner number/pair blocks, physical Fourier multiplication and a
Hilbert-pair two-vertex return. Kernel embeddings are used through ADJOINTS;
no onto equivalence, Schatten axiom or desired source estimate is data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter UniformSpace
open scoped TensorProduct InnerProductSpace BigOperators Topology ENNReal

namespace SixBirdsQGGR.Literature.ActualSourceOperatorHS
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualSourceTensorIntegral hiding PairTensor
open ActualPhysicalFourierState hiding Space
open DimensionIndependentPhysicalSectors
open ActualSourceCovariance
open ActualTwoVertexKernel hiding Space

local instance operatorPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance operatorPairModule : Module ℂ PairTensor := physicalPairModule
local instance operatorMomentumSfinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance

abbrev Position := ActualPhysicalFourierState.PositionHilbert
abbrev OneOp := OneParticle →L[ℂ] OneParticle

section Multiplication
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

private theorem mul_memLp (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) (f : Lp ℂ 2 μ) :
    MemLp (fun x => b x*f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hb.mul (Lp.aestronglyMeasurable f))
    (hM.mono fun x hx => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Bounded multiplication constructed on the ACTUAL L2 carrier. -/
def mulL2 (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ({ toFun := fun f => (mul_memLp μ b hb M hM f).toLp (fun x => b x*f x)
     map_add' := by
       intro f g
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp (mul_memLp μ b hb M hM (f+g)),
         MemLp.coeFn_toLp (mul_memLp μ b hb M hM f),
         MemLp.coeFn_toLp (mul_memLp μ b hb M hM g),Lp.coeFn_add f g,
         Lp.coeFn_add ((mul_memLp μ b hb M hM f).toLp _) ((mul_memLp μ b hb M hM g).toLp _)]
         with x h1 h2 h3 h4 h5
       change (f+g) x=f x+g x at h4
       change _=((mul_memLp μ b hb M hM f).toLp _) x+
         ((mul_memLp μ b hb M hM g).toLp _) x at h5
       rw [h1,h5,h2,h3,h4]
       exact mul_add _ _ _
     map_smul' := by
       intro a f
       change (mul_memLp μ b hb M hM (a • f)).toLp (fun x => b x*(a • f) x)=
         a • (mul_memLp μ b hb M hM f).toLp (fun x => b x*f x)
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp (mul_memLp μ b hb M hM (a • f)),
         MemLp.coeFn_toLp (mul_memLp μ b hb M hM f),Lp.coeFn_smul a f,
         Lp.coeFn_smul a ((mul_memLp μ b hb M hM f).toLp _)] with x h1 h2 h3 h4
       change (a • f) x=a*f x at h3
       change _=a*((mul_memLp μ b hb M hM f).toLp _) x at h4
       rw [h1,h4,h2,h3]
       change b x*(a*f x)=a*(b x*f x)
       ring } : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).mkContinuous M (by
      intro f
      change ‖(mul_memLp μ b hb M hM f).toLp (fun x => b x*f x)‖≤M*‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [MemLp.coeFn_toLp (mul_memLp μ b hb M hM f),hM] with x hx hbound
      rw [hx,norm_mul]
      exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

theorem mulL2_ae (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) (f : Lp ℂ 2 μ) :
    (mulL2 μ b hb M hM f : α → ℂ)=ᵐ[μ] fun x => b x*f x :=
  MemLp.coeFn_toLp (mul_memLp μ b hb M hM f)

theorem mulL2_norm_le (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM0 : 0≤M) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) :
    ‖mulL2 μ b hb M hM‖≤M := by
  apply (mulL2 μ b hb M hM).opNorm_le_bound hM0
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulL2_ae μ b hb M hM f,hM] with x hx hbound
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

private theorem mulL2_inner (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) (f g : Lp ℂ 2 μ) :
    inner ℂ f (mulL2 μ b hb M hM g)=∫ x, star (f x)*b x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL2_ae μ b hb M hM g] with x hx
  rw [hx]
  rw [RCLike.inner_apply']
  simp only [starRingEnd_apply]
  ring
private theorem mulL2_pair_integrable (b : α → ℂ) (hb : AEStronglyMeasurable b μ)
    (M : ℝ) (hM : ∀ᵐ x ∂μ, ‖b x‖≤M) (f g : Lp ℂ 2 μ) :
    Integrable (fun x => star (f x)*b x*g x) μ := by
  apply (L2.integrable_inner f (mulL2 μ b hb M hM g)).congr
  filter_upwards [mulL2_ae μ b hb M hM g] with x hx
  rw [hx,RCLike.inner_apply']
  simp only [starRingEnd_apply]
  ring

end Multiplication

/-- Pointwise position conjugation; independent of the source and Fourier. -/
def positionJ (f : Position) : Position := star f
@[simp] theorem positionJ_norm (f : Position) : ‖positionJ f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_star f] with x hx
  change positionJ f x=star (f x) at hx
  rw [hx]
  exact norm_star _

private theorem positionJ_add (f g : Position) : positionJ (f+g)=positionJ f+positionJ g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f+g),Lp.coeFn_add f g,
    Lp.coeFn_add (positionJ f) (positionJ g),Lp.coeFn_star f,Lp.coeFn_star g] with x ha hb hc hd he
  change positionJ (f+g) x=star ((f+g) x) at ha
  change (f+g) x=f x+g x at hb
  change (positionJ f+positionJ g) x=positionJ f x+positionJ g x at hc
  change positionJ f x=star (f x) at hd
  change positionJ g x=star (g x) at he
  change positionJ (f+g) x=(positionJ f+positionJ g) x
  rw [ha,hb,hc,hd,he,star_add]
private theorem positionJ_smul (a : ℂ) (f : Position) : positionJ (a • f)=star a • positionJ f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f),Lp.coeFn_smul a f,
    Lp.coeFn_smul (star a) (positionJ f),Lp.coeFn_star f] with x ha hb hc hd
  change positionJ (a • f) x=star ((a • f) x) at ha
  change (a • f) x=a*f x at hb
  change (star a • positionJ f) x=star a*positionJ f x at hc
  change positionJ f x=star (f x) at hd
  change positionJ (a • f) x=(star a • positionJ f) x
  rw [ha,hb,hc,hd]
  exact (star_mul a (f x)).trans (mul_comm _ _)

def positionConjugation : Position →L⋆[ℂ] Position :=
  ({ toFun := positionJ, map_add' := positionJ_add, map_smul' := positionJ_smul } :
    Position →ₗ⋆[ℂ] Position).mkContinuous 1 (by
      intro f
      change ‖positionJ f‖≤1*‖f‖
      rw [positionJ_norm,one_mul])

/-- Literal original masks and full-frequency time bands. No support assumption
is used to discard either mask. false=low and true=high. -/
def bandSymbol (c mu Lambda : ℝ) (chi : Space → ℝ) (high : Bool) (t : ℝ) (k : Space) : ℂ :=
  (cutBall Lambda).indicator (fun q =>
    (if high then (omega c mu q : ℂ) else 1) *
      ((chi q : ℂ)/(Real.sqrt (omega c mu q) : ℂ))*phase (-omega c mu q*t)) k

def bandBound (c mu Lambda : ℝ) : ℝ :=
  (1+omegaMax c mu Lambda)*(Real.sqrt mu)⁻¹

private theorem bandBound_nonneg {c mu Lambda : ℝ} (hmu : 0 < mu) :
    0≤bandBound c mu Lambda := by unfold bandBound omegaMax; positivity

private theorem bandSymbol_measurable {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (high : Bool) (t : ℝ) :
    Measurable (bandSymbol c mu Lambda chi high t) := by
  have ho : Continuous (omega c mu) := by unfold omega; fun_prop
  have hd : ∀ k, (Real.sqrt (omega c mu k) : ℂ)≠0 := by
    intro k
    exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le k))).ne'
  have hp : Continuous (fun k : Space => phase (-omega c mu k*t)) :=
    phase_continuous.comp (ho.neg.mul continuous_const)
  have hq : Continuous (fun k : Space => (chi k:ℂ)/(Real.sqrt (omega c mu k):ℂ)) :=
    (Complex.continuous_ofReal.comp hchi).div
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ho)) hd
  apply Measurable.indicator _ measurableSet_closedBall
  cases high
  · change Measurable (fun k : Space => 1*((chi k:ℂ)/(Real.sqrt (omega c mu k):ℂ))*phase (-omega c mu k*t))
    simpa only [one_mul] using (hq.mul hp).measurable
  · change Measurable (fun k : Space => (omega c mu k:ℂ)*((chi k:ℂ)/(Real.sqrt (omega c mu k):ℂ))*phase (-omega c mu k*t))
    exact ((Complex.continuous_ofReal.comp ho).mul hq |>.mul hp).measurable

private theorem bandSymbol_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1) (high : Bool) (t : ℝ) (k : Space) :
    ‖bandSymbol c mu Lambda chi high t k‖≤bandBound c mu Lambda := by
  by_cases hk : k∈cutBall Lambda
  · have hk' : ‖k‖≤2*Lambda := by simpa only [cutBall,Metric.mem_closedBall,dist_zero_right] using hk
    have hw := omega_le_max (c := c) (mu := mu) hLambda hk'
    have hω : 0<omega c mu k := hmu.trans_le (mu_le_omega hmu.le k)
    have hr : 0<Real.sqrt mu := Real.sqrt_pos.mpr hmu
    have hroot : Real.sqrt mu≤Real.sqrt (omega c mu k) := Real.sqrt_le_sqrt (mu_le_omega hmu.le k)
    cases high <;> simp only [bandSymbol,Set.indicator_of_mem hk,Bool.false_eq_true,
      reduceIte,one_mul,norm_mul,norm_div,norm_phase,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hchi01 k).1,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hω.le,bandBound]
    · calc
        _ ≤ 1/Real.sqrt mu := div_le_div₀ (by norm_num : (0:ℝ)≤1) (hchi01 k).2 hr hroot
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hr.le)
    · have hl : chi k/Real.sqrt (omega c mu k)≤(Real.sqrt mu)⁻¹ := by
        simpa only [one_div] using div_le_div₀ (by norm_num : (0:ℝ)≤1) (hchi01 k).2 hr hroot
      calc
        _ ≤ omegaMax c mu Lambda*(Real.sqrt mu)⁻¹ := mul_le_mul hw hl (div_nonneg (hchi01 k).1 (Real.sqrt_nonneg _)) (by unfold omegaMax; positivity)
        _ ≤ _ := by nlinarith [inv_nonneg.mpr hr.le]
  · rw [bandSymbol,Set.indicator_of_notMem hk,norm_zero]
    exact bandBound_nonneg (c := c) hmu

/-- A band multiplier and its physical inverse Fourier wave map. -/
def bandMultiplier {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) : OneOp :=
  mulL2 momentumMeasure (bandSymbol c mu Lambda chi high t)
    (bandSymbol_measurable (c := c) hmu chi hchi high t).aestronglyMeasurable
    (bandBound c mu Lambda) (Eventually.of_forall (bandSymbol_bound (c := c) hmu hLambda chi hchi01 high t))

def bandWave {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) : OneParticle →L[ℂ] Position :=
  physicalFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    (bandMultiplier (c := c) hmu hLambda chi hchi hchi01 high t)

theorem bandWave_norm_le {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) : ‖bandWave (c := c) hmu hLambda chi hchi hchi01 high t‖≤bandBound c mu Lambda := by
  apply ContinuousLinearMap.opNorm_le_bound _ (bandBound_nonneg (c := c) hmu)
  intro f
  change ‖physicalFourier.symm (bandMultiplier (c := c) hmu hLambda chi hchi hchi01 high t f)‖≤_
  rw [physicalFourier.symm.norm_map]
  exact (bandMultiplier (c := c) hmu hLambda chi hchi hchi01 high t).le_of_opNorm_le
    (mulL2_norm_le _ _ _ _ (bandBound_nonneg (c := c) hmu) _) f

/-- Exact ALL-L2 profile identification, from the checked physical inverse
integral, with independent weighted-mode L1 integrability. -/
theorem bandWave_ae {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) (f : OneParticle) :
    (bandWave (c := c) hmu hLambda chi hchi hchi01 high t f : Space → ℂ)=ᵐ[volume]
      (if high then wProfile c mu Lambda chi f t else uProfile c mu Lambda chi f t) := by
  let d := bandMultiplier (c := c) hmu hLambda chi hchi hchi01 high t f
  let m : Space → ℂ := if high then modeHigh c mu chi f t else modeLow c mu chi f t
  have hd : (d : Space → ℂ)=ᵐ[momentumMeasure] fun k => bandSymbol c mu Lambda chi high t k*f k := mulL2_ae _ _ _ _ _ f
  have hm : (fun k => bandSymbol c mu Lambda chi high t k*f k)=(cutBall Lambda).indicator m := by
    funext k
    by_cases hk : k∈cutBall Lambda
    · rw [Set.indicator_of_mem hk]
      cases high <;> simp only [bandSymbol,Set.indicator_of_mem hk,Bool.false_eq_true,
        reduceIte,one_mul,m,modeHigh,modeLow] <;> ring
    · simp only [bandSymbol,Set.indicator_of_notMem hk,zero_mul]
  have he : (d : Space → ℂ)=ᵐ[momentumMeasure] (cutBall Lambda).indicator m :=
    hd.trans (Eventually.of_forall (congrFun hm))
  have hi := weighted_modes_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 f t
  have hi' : Integrable m (momentumMeasure.restrict (cutBall Lambda)) := by
    change Integrable m (cutMeasure Lambda)
    cases high
    · exact hi.1
    · exact hi.2
  have hL1 : Integrable (d : Space → ℂ) momentumMeasure :=
    ((integrable_indicator_iff (show MeasurableSet (cutBall Lambda) from measurableSet_closedBall)).mpr hi').congr he.symm
  refine (physical_inverse_integral_ae d hL1).trans (Eventually.of_forall fun x => ?_)
  delta ActualTwoVertexKernel.inverseIntegral
  have he' : (fun k => d k*phase (inner ℝ k x))=ᵐ[momentumMeasure]
      (cutBall Lambda).indicator (fun k => m k*phase (inner ℝ k x)) := by
    filter_upwards [he] with k hk
    rw [hk]
    by_cases hmem : k∈cutBall Lambda
    · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem,zero_mul]
  rw [integral_congr_ae he',integral_indicator (show MeasurableSet (cutBall Lambda) from measurableSet_closedBall)]
  change (∫ k, m k*phase (inner ℝ k x) ∂cutMeasure Lambda)=_
  delta uProfile wProfile signedProfile
  cases high <;> simp only [m,Bool.false_eq_true,reduceIte,one_mul]

/-- Source multiplication: the physical source is a real scalar function,
independent of g. Its L-infinity bound is an independent input, not an A/C bound. -/
def sourceMultiplication (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (M : ℝ) (hM : ∀ x, |Phi x|≤M) : Position →L[ℂ] Position :=
  mulL2 volume (fun x => (Phi x : ℂ)) hPhi.ofReal.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hM x)

/-- Qbar=J_position Q J_momentum is complex LINEAR, with the same norm budget. -/
def conjugateBandWave {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) : OneParticle →L[ℂ] Position :=
  positionConjugation.comp ((bandWave (c := c) hmu hLambda chi hchi hchi01 high t).comp conjugation)

private theorem conjugateBandWave_norm_le {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (high : Bool) (t : ℝ) :
    ‖conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 high t‖≤bandBound c mu Lambda := by
  apply ContinuousLinearMap.opNorm_le_bound _ (bandBound_nonneg (c := c) hmu)
  intro f
  change ‖positionJ (bandWave (c := c) hmu hLambda chi hchi hchi01 high t (J f))‖≤_
  rw [positionJ_norm]
  simpa only [J_norm] using (bandWave (c := c) hmu hLambda chi hchi hchi01 high t).le_of_opNorm_le
    (bandWave_norm_le (c := c) hmu hLambda chi hchi hchi01 high t) (J f)

/-- Independently defined physical Fourier/multiplication expressions. -/
def numberFourierOperator {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM : ∀ x,|Phi x|≤M)
    (t : ℝ) : OneOp :=
  (prefactor c hbar : ℂ) •
    (((bandWave (c := c) hmu hLambda chi hchi hchi01 true t).adjoint.comp
      ((sourceMultiplication Phi hPhi M hM).comp (bandWave (c := c) hmu hLambda chi hchi hchi01 true t)))-
    (mu^2/2 : ℂ) • ((bandWave (c := c) hmu hLambda chi hchi hchi01 false t).adjoint.comp
      ((sourceMultiplication Phi hPhi M hM).comp (bandWave (c := c) hmu hLambda chi hchi hchi01 false t))))

def pairFourierOperator {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM : ∀ x,|Phi x|≤M)
    (t : ℝ) : OneOp :=
  -(prefactor c hbar : ℂ) •
    (((bandWave (c := c) hmu hLambda chi hchi hchi01 true t).adjoint.comp
      ((sourceMultiplication Phi hPhi M hM).comp (conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 true t)))+
    (mu^2/2 : ℂ) • ((bandWave (c := c) hmu hLambda chi hchi hchi01 false t).adjoint.comp
      ((sourceMultiplication Phi hPhi M hM).comp (conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 false t))))

/-- Full actual number block equals the independently defined physical
Fourier/multiplication operator. ALL inputs are original L2 profiles. -/
theorem actual_number_fourier_identity {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM : ∀ x,|Phi x|≤M)
    (t : ℝ) :
    numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t=
      numberFourierOperator (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi M hM t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro e
  rw [numberOperator_matrix hmu hLambda chi hchi hchi01 hbar Phi hPhi t e f,
    ← (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 e f t).1]
  simp only [numberFourierOperator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,inner_smul_right,inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right,sourceMultiplication,mulL2_inner]
  have hInt (u v : Position) : Integrable (fun x => star (u x)*(Phi x:ℂ)*v x) volume :=
    mulL2_pair_integrable volume (fun x => (Phi x:ℂ)) hPhi.ofReal.aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hM x) u v
  let H : Space → ℂ := fun x : Space => star ((bandWave (c := c) hmu hLambda chi hchi hchi01 true t e) x)*(Phi x:ℂ)*((bandWave (c := c) hmu hLambda chi hchi hchi01 true t f) x)
  let L : Space → ℂ := fun x : Space => star ((bandWave (c := c) hmu hLambda chi hchi hchi01 false t e) x)*(Phi x:ℂ)*((bandWave (c := c) hmu hLambda chi hchi hchi01 false t f) x)
  have hH : Integrable H volume := hInt _ _
  have hL : Integrable L volume := hInt _ _
  calc
    _ = ∫ x, (prefactor c hbar : ℂ)*(H x-((mu:ℂ)^2/2)*L x) := by
      apply integral_congr_ae
      dsimp only [H,L]
      filter_upwards [bandWave_ae (c := c) hmu hLambda chi hchi hchi01 true t e,
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 true t f,
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 false t e,
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 false t f] with x he hf le lf
      rw [he,hf,le,lf]
      simp only [Bool.false_eq_true,reduceIte]
      unfold numberSpatialDensity
      ring
    _ = _ := by
      rw [integral_const_mul,integral_sub hH (hL.const_mul _),integral_const_mul]

/-- The actual pairBlock of the ORIGINAL Bochner tensor, with its literal
leading minus and positive mass term. No pair-kernel onto assumption occurs. -/
theorem actual_pair_fourier_identity {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM : ∀ x,|Phi x|≤M)
    (t : ℝ) :
    pairBlock (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)=
      pairFourierOperator (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi M hM t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro e
  rw [pairBlock_apply,ActualQuadraticFieldLaw.leftSlice_inner,
    pairTensor_matrix hmu hLambda chi hchi hchi01 hbar Phi hPhi t (J f) e,
    ← (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (J f) e t).2]
  simp only [pairFourierOperator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,inner_smul_right,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right,sourceMultiplication,mulL2_inner]
  have hInt (u v : Position) : Integrable (fun x => star (u x)*(Phi x:ℂ)*v x) volume :=
    mulL2_pair_integrable volume (fun x => (Phi x:ℂ)) hPhi.ofReal.aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hM x) u v
  let H : Space → ℂ := fun x : Space => star ((bandWave (c := c) hmu hLambda chi hchi hchi01 true t e) x)*(Phi x:ℂ)*((conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 true t f) x)
  let L : Space → ℂ := fun x : Space => star ((bandWave (c := c) hmu hLambda chi hchi hchi01 false t e) x)*(Phi x:ℂ)*((conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 false t f) x)
  have hH : Integrable H volume := hInt _ _
  have hL : Integrable L volume := hInt _ _
  calc
    _ = ∫ x, (-(prefactor c hbar : ℂ))*(H x+((mu:ℂ)^2/2)*L x) := by
      apply integral_congr_ae
      dsimp only [H,L]
      filter_upwards [bandWave_ae (c := c) hmu hLambda chi hchi hchi01 true t e,
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 true t (J f),
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 false t e,
        bandWave_ae (c := c) hmu hLambda chi hchi hchi01 false t (J f),
        Lp.coeFn_star (bandWave (c := c) hmu hLambda chi hchi hchi01 true t (J f)),
        Lp.coeFn_star (bandWave (c := c) hmu hLambda chi hchi hchi01 false t (J f))] with x he hf le lf hjh hjl
      change _=star ((bandWave (c := c) hmu hLambda chi hchi hchi01 true t (J f)) x) at hjh
      change _=star ((bandWave (c := c) hmu hLambda chi hchi hchi01 false t (J f)) x) at hjl
      have hconj (a : Bool) : conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 a t f=
          star (bandWave (c := c) hmu hLambda chi hchi hchi01 a t (J f)) := rfl
      rw [hconj true,hconj false,hjh,hjl,he,hf,le,lf]
      simp only [Bool.false_eq_true,reduceIte]
      unfold pairSpatialDensity
      ring
    _ = _ := by
      rw [integral_const_mul,integral_add hH (hL.const_mul _),integral_const_mul]

def primitiveBudget (c hbar mu Lambda M : ℝ) : ℝ :=
  |prefactor c hbar| *M*(bandBound c mu Lambda)^2*(1+mu^2/2)

private theorem sandwich_bound (Q R : OneParticle →L[ℂ] Position) (D : Position →L[ℂ] Position)
    (H M : ℝ) (hH : 0≤H) (hM : 0≤M) (hQ : ‖Q‖≤H) (hR : ‖R‖≤H) (hD : ‖D‖≤M) :
    ‖Q.adjoint.comp (D.comp R)‖≤M*H^2 := by
  calc
    _ ≤ ‖Q.adjoint‖*(‖D‖*‖R‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ H*(M*H) := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
    _ = _ := by ring

/-- Uniform-in-source-L1 primitive bounds: only its independent L-infinity
bound appears. In particular no ||C||Hilbert budget is substituted here. -/
theorem actual_primitive_operator_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM0 : 0≤M)
    (hM : ∀ x,|Phi x|≤M) (t : ℝ) :
    ‖numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t‖≤primitiveBudget c hbar mu Lambda M ∧
    ‖pairBlock (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖≤primitiveBudget c hbar mu Lambda M := by
  rw [actual_number_fourier_identity (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi M hM t,
    actual_pair_fourier_identity (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi M hM t]
  have hd : ‖sourceMultiplication Phi hPhi M hM‖≤M := mulL2_norm_le _ _ _ _ hM0 _
  have hs (a b : Bool) :
      ‖(bandWave (c := c) hmu hLambda chi hchi hchi01 a t).adjoint.comp
        ((sourceMultiplication Phi hPhi M hM).comp (bandWave (c := c) hmu hLambda chi hchi hchi01 b t))‖≤
      M*(bandBound c mu Lambda)^2 := sandwich_bound _ _ _ _ _ (bandBound_nonneg (c := c) hmu) hM0
        (bandWave_norm_le (c := c) hmu hLambda chi hchi hchi01 a t)
        (bandWave_norm_le (c := c) hmu hLambda chi hchi hchi01 b t) hd
  have hp (a b : Bool) :
      ‖(bandWave (c := c) hmu hLambda chi hchi hchi01 a t).adjoint.comp
        ((sourceMultiplication Phi hPhi M hM).comp (conjugateBandWave (c := c) hmu hLambda chi hchi hchi01 b t))‖≤
      M*(bandBound c mu Lambda)^2 := sandwich_bound _ _ _ _ _ (bandBound_nonneg (c := c) hmu) hM0
        (bandWave_norm_le (c := c) hmu hLambda chi hchi hchi01 a t)
        (conjugateBandWave_norm_le (c := c) hmu hLambda chi hchi hchi01 b t) hd
  constructor
  · unfold numberFourierOperator primitiveBudget
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans
    rw [norm_smul,show ‖(mu:ℂ)^2/2‖=mu^2/2 by
      norm_num [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]]
    calc
      _ ≤ |prefactor c hbar| *(M*(bandBound c mu Lambda)^2+(mu^2/2)*(M*(bandBound c mu Lambda)^2)) := by gcongr; exact hs true true; exact hs false false
      _ = _ := by ring
  · unfold pairFourierOperator primitiveBudget
    rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans
    rw [norm_smul,show ‖(mu:ℂ)^2/2‖=mu^2/2 by
      norm_num [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]]
    calc
      _ ≤ |prefactor c hbar| *(M*(bandBound c mu Lambda)^2+(mu^2/2)*(M*(bandBound c mu Lambda)^2)) := by gcongr; exact hp true true; exact hp false false
      _ = _ := by ring

/- The no-onto Hilbert-pair construction for the actual spatial kernel. -/
private def coordinateSwap (p : Space × Space) : Space × Space :=
  (toFrequency p.2,toFrequency p.1)
private theorem coordinateSwap_preserving :
    MeasurePreserving coordinateSwap ActualSourcePairKernel.pairMeasure spatialPairMeasure := by
  exact (toFrequency_measurePreserving.prod toFrequency_measurePreserving).comp
    (Measure.measurePreserving_swap (μ := momentumMeasure) (ν := momentumMeasure))

def spatialKernelPull : Lp ℂ 2 spatialPairMeasure →ₗᵢ[ℂ] ActualSourcePairKernel.KernelL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ coordinateSwap coordinateSwap_preserving

/-- Pull back by the ADJOINT of the accepted isometry. No surjectivity is used. -/
def kernelRieszTensor (K : Lp ℂ 2 spatialPairMeasure) : PairTensor :=
  ActualSourcePairKernel.pairKernelEmbedding.toContinuousLinearMap.adjoint (spatialKernelPull K)

theorem kernelRieszTensor_norm_le (K : Lp ℂ 2 spatialPairMeasure) :
    ‖kernelRieszTensor K‖≤‖K‖ := by
  have he : ‖ActualSourcePairKernel.pairKernelEmbedding.toContinuousLinearMap‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro D
    simp only [LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.norm_map,one_mul,le_refl]
  calc
    _ ≤ ‖ActualSourcePairKernel.pairKernelEmbedding.toContinuousLinearMap.adjoint‖*‖spatialKernelPull K‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1*‖K‖ := by rw [ContinuousLinearMap.adjoint.norm_map,spatialKernelPull.norm_map]; gcongr
    _ = _ := one_mul _

private theorem kernelPull_matrix (K : Lp ℂ 2 spatialPairMeasure) (f g : Position) :
    inner ℂ
      (ActualSourcePairKernel.pairKernelEmbedding (HilbertTensor.tmul
        (J (momentumConvention f)) (momentumConvention g))) (spatialKernelPull K)=
      ∫ p, star (g p.1)*K p*f p.2 ∂spatialPairMeasure := by
  rw [L2.inner_def]
  have hK := Lp.coeFn_compMeasurePreserving K coordinateSwap_preserving
  change (spatialKernelPull K : Space × Space → ℂ)=ᵐ[ActualSourcePairKernel.pairMeasure]
    (fun p => K (coordinateSwap p)) at hK
  have hf := momentum_convention_ae f
  have hg := momentum_convention_ae g
  have hJ := Lp.coeFn_star (momentumConvention f)
  have ht := ActualSourcePairKernel.pairKernelEmbedding_tmul
    (J (momentumConvention f)) (momentumConvention g)
  have he :
      (fun p : Space × Space => inner ℂ
        (ActualSourcePairKernel.pairKernelEmbedding (HilbertTensor.tmul
          (J (momentumConvention f)) (momentumConvention g)) p) (spatialKernelPull K p))
        =ᵐ[ActualSourcePairKernel.pairMeasure]
      (fun p => star (g (toFrequency p.2))*K (toFrequency p.2,toFrequency p.1)*f (toFrequency p.1)) := by
    filter_upwards [ht,hK,
      (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae hf,
      (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae hg,
      (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae hJ] with p hp hk hpf hpg hpj
    change (J (momentumConvention f)) p.1=star ((momentumConvention f) p.1) at hpj
    rw [hp,hk,RCLike.inner_apply',starRingEnd_apply]
    rw [hpj,star_mul,star_star,hpf,hpg]
    dsimp only [coordinateSwap]
    ring
  rw [integral_congr_ae he]
  have hcoord : MeasurableEmbedding coordinateSwap :=
    (momentumCoordinates.symm.prodCongr momentumCoordinates.symm).measurableEmbedding.comp
      MeasurableEquiv.prodComm.measurableEmbedding
  exact coordinateSwap_preserving.integral_comp hcoord
    (fun p : Space × Space => star (g p.1)*K p*f p.2)


/-- Exact arbitrary-kernel Riesz testing identity on all original L2 profiles.
The coordinate swap keeps the actual pair tensor convention: input first. -/
theorem kernelRieszTensor_matrix (K : Lp ℂ 2 spatialPairMeasure) (f g : Position) :
    inner ℂ (momentumConvention g) (pairBlock (kernelRieszTensor K) (momentumConvention f))=
      ∫ p, star (g p.1)*K p*f p.2 ∂spatialPairMeasure := by
  rw [pairBlock_apply,ActualQuadraticFieldLaw.leftSlice_inner,kernelRieszTensor,
    ContinuousLinearMap.adjoint_inner_right]
  exact kernelPull_matrix K f g

/-- The physical position operator represented by the Riesz tensor. -/
def kernelPositionOperator (K : Lp ℂ 2 spatialPairMeasure) : Position →L[ℂ] Position :=
  momentumConvention.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((pairBlock (kernelRieszTensor K)).comp momentumConvention.toLinearIsometry.toContinuousLinearMap)

private theorem kernelPositionOperator_matrix (K : Lp ℂ 2 spatialPairMeasure) (f g : Position) :
    inner ℂ g (kernelPositionOperator K f)=∫ p, star (g p.1)*K p*f p.2 ∂spatialPairMeasure := by
  have he := momentumConvention.inner_map_map g (kernelPositionOperator K f)
  have hx : momentumConvention (kernelPositionOperator K f)=
      pairBlock (kernelRieszTensor K) (momentumConvention f) :=
    momentumConvention.apply_symm_apply _
  rw [hx] at he
  exact he.symm.trans (kernelRieszTensor_matrix K f g)

private theorem inverseIntegral_continuous (h : OneParticle)
    (hh : Integrable (h : Space → ℂ) momentumMeasure) : Continuous (inverseIntegral (h : Space → ℂ)) := by
  apply continuous_of_dominated
    (fun x => hh.aestronglyMeasurable.mul
      (phase_continuous.comp (by fun_prop : Continuous (fun k : Space => inner ℝ k x))).aestronglyMeasurable)
    (fun x => Eventually.of_forall (fun k => by
      change ‖h k*phase (inner ℝ k x)‖≤‖h k‖
      simp only [norm_mul,norm_phase,mul_one,le_refl])) hh.norm
  exact Eventually.of_forall (fun k => continuous_const.mul
    (phase_continuous.comp (by fun_prop : Continuous (fun x : Space => inner ℝ k x))))

/-- Actual spatial kernel of TWO source vertices with the original middle
momentum multiplier. Its L2 membership comes from the checked L4 law. -/
def sourceTwoVertexKernel (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure) : Lp ℂ 2 spatialPairMeasure :=
  twoVertexHilbertKernel v w (inverseIntegral (h : Space → ℂ)) hv hw
    (inverseIntegral_continuous h hh).measurable hv4 hw4 (inverseIntegral_memLp h hh)

def sourceTwoVertexTensor (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure) : PairTensor :=
  kernelRieszTensor (sourceTwoVertexKernel v w hv hw hv4 hw4 h hh)

private theorem l2_enorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    ‖f‖ₑ^2=∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  rw [Lp.enorm_def]
  simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_ofNat] using eLpNorm_nnreal_pow_eq_lintegral
    (μ := μ) (f := (f : α → ℂ)) (p := (2:NNReal)) (by norm_num)

/-- Explicit finite two-vertex Hilbert-pair norm-square budget. All constants
are source L4 masses and the ACTUAL middle multiplier L2 norm. -/
theorem sourceTwoVertexTensor_budget (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure) :
    ‖sourceTwoVertexTensor v w hv hw hv4 hw4 h hh‖ₑ^2≤
      (fourthMass v ^ (1/2:ℝ)*fourthMass w ^ (1/2:ℝ))*‖h‖ₑ^2 := by
  have hK := twoVertexHilbertKernel_ae v w (inverseIntegral (h : Space → ℂ)) hv hw
    (inverseIntegral_continuous h hh).measurable hv4 hw4 (inverseIntegral_memLp h hh)
  have hi := physical_inverse_integral_ae h hh
  have hm : secondMass (inverseIntegral (h : Space → ℂ))=‖h‖ₑ^2 := by
    rw [secondMass,← lintegral_congr_ae (hi.mono fun x hx => congrArg (fun a : ℂ => ‖a‖ₑ^2) hx),
      ← l2_enorm_sq]
    congr 1
    simpa only [ofReal_norm_eq_enorm] using congrArg ENNReal.ofReal (physicalFourier.symm.norm_map h)
  have hn : ‖sourceTwoVertexTensor v w hv hw hv4 hw4 h hh‖ₑ≤
      ‖sourceTwoVertexKernel v w hv hw hv4 hw4 h hh‖ₑ := by
    simpa only [ofReal_norm_eq_enorm,sourceTwoVertexTensor] using
      ENNReal.ofReal_le_ofReal (kernelRieszTensor_norm_le (sourceTwoVertexKernel v w hv hw hv4 hw4 h hh))
  calc
    _ ≤ ‖sourceTwoVertexKernel v w hv hw hv4 hw4 h hh‖ₑ^2 := pow_le_pow_left' hn 2
    _ = ∫⁻ p, ‖twoVertexKernel v w (inverseIntegral (h : Space → ℂ)) p‖ₑ^2 ∂spatialPairMeasure := by
      rw [l2_enorm_sq]
      exact lintegral_congr_ae (hK.mono fun p hp => congrArg (fun a : ℂ => ‖a‖ₑ^2) hp)
    _ ≤ _ := by
      have hb := twoVertexKernel_square_bound v w (inverseIntegral (h : Space → ℂ)) hv hw
        (inverseIntegral_continuous h hh).measurable
      rw [hm] at hb
      exact hb

private theorem bounded_integrable_memLp_two (v : Space → ℂ) (hv : Integrable v)
    (M : ℝ) (hM : ∀ x,‖v x‖≤M) : MemLp v 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
  apply (hv.norm.const_mul M).mono' ((continuous_pow 2).comp_aestronglyMeasurable hv.aestronglyMeasurable.norm)
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right (hM x) (norm_nonneg (v x))])

/-- The literal two-source multiplication/Fourier operator, before a tensor
comparison. h is the original compact middle momentum multiplier. -/
def twoVertexPositionOperator (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (M N : ℝ) (hM : ∀ x,‖v x‖≤M) (hN : ∀ x,‖w x‖≤N)
    (h : OneParticle) (H : ℝ) (hH : ∀ᵐ k ∂momentumMeasure,‖h k‖≤H) : Position →L[ℂ] Position :=
  (mulL2 volume v hv.aestronglyMeasurable M (Eventually.of_forall hM)).comp
    (physicalFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((mulL2 momentumMeasure (h : Space → ℂ) (Lp.aestronglyMeasurable h) H
        hH).comp
      (physicalFourier.toLinearIsometry.toContinuousLinearMap.comp
        (mulL2 volume w hw.aestronglyMeasurable N (Eventually.of_forall hN)))))

private theorem sourceIntegralFourier_bound (a : Space → ℂ) (k : Space) :
    ‖sourceIntegralFourier a k‖≤∫ x,‖a x‖ := by
  unfold sourceIntegralFourier
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [norm_mul,norm_phase,mul_one,one_mul]

/-- Actual all-L2 two-vertex composition/Fubini identity. Finite source L1
and L-infinity pay only the identity's test integrability, not its uniform budget. -/
theorem actual_twoVertexPosition_identity (v w : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hv1 : Integrable v) (hw1 : Integrable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (M N : ℝ) (hM : ∀ x,‖v x‖≤M) (hN : ∀ x,‖w x‖≤N)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure)
    (H : ℝ) (hH : ∀ᵐ k ∂momentumMeasure,‖h k‖≤H) :
    twoVertexPositionOperator v w hv hw M N hM hN h H hH=
      kernelPositionOperator (sourceTwoVertexKernel v w hv hw hv4 hw4 h hh) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  let a := mulL2 volume w hw.aestronglyMeasurable N (Eventually.of_forall hN) f
  have ha2 := Lp.memLp a
  have ha1 : Integrable (a : Space → ℂ) volume :=
    ((bounded_integrable_memLp_two w hw1 N hN).integrable_mul (Lp.memLp f)).congr
      (mulL2_ae volume w hw.aestronglyMeasurable N (Eventually.of_forall hN) f).symm
  let b := mulL2 momentumMeasure (h : Space → ℂ) (Lp.aestronglyMeasurable h) H
    hH (physicalFourier a)
  have hfa := physical_fourier_integral_ae a ha1
  have hb : (b : Space → ℂ)=ᵐ[momentumMeasure]
      fun k => h k*sourceIntegralFourier (a : Space → ℂ) k := by
    filter_upwards [mulL2_ae momentumMeasure (h : Space → ℂ) (Lp.aestronglyMeasurable h) H
      hH (physicalFourier a),hfa] with k hk hfk
    rw [hk,hfk]
  have hb1 : Integrable (b : Space → ℂ) momentumMeasure := by
    have hi := hh.mul_bdd
      ((Lp.aestronglyMeasurable (physicalFourier a)).congr hfa)
      (Eventually.of_forall (sourceIntegralFourier_bound (a : Space → ℂ)))
    exact hi.congr hb.symm
  have hinv := physical_inverse_integral_ae b hb1
  have hconvolution : (physicalFourier.symm b : Space → ℂ)=ᵐ[volume]
      fun x => ∫ y, inverseIntegral (h : Space → ℂ) (x-y)*a y := by
    refine hinv.trans (Eventually.of_forall fun x => ?_)
    delta ActualTwoVertexKernel.inverseIntegral
    rw [integral_congr_ae (hb.mono fun k hk => congrArg (fun z : ℂ => z*phase (inner ℝ k x)) hk)]
    exact inverseIntegral_mul_sourceIntegralFourier (h : Space → ℂ) (a : Space → ℂ) hh ha1 x
  have hK := twoVertexHilbertKernel_ae v w (inverseIntegral (h : Space → ℂ)) hv hw
    (inverseIntegral_continuous h hh).measurable hv4 hw4 (inverseIntegral_memLp h hh)
  change (sourceTwoVertexKernel v w hv hw hv4 hw4 h hh : Space × Space → ℂ)
      =ᵐ[spatialPairMeasure] twoVertexKernel v w (inverseIntegral (h : Space → ℂ)) at hK
  have heval : twoVertexPositionOperator v w hv hw M N hM hN h H hH f=
      mulL2 volume v hv.aestronglyMeasurable M (Eventually.of_forall hM) (physicalFourier.symm b) := rfl
  rw [kernelPositionOperator_matrix,heval,L2.inner_def]
  have hproduct : Integrable (fun p : Space × Space =>
      star (g p.1)*sourceTwoVertexKernel v w hv hw hv4 hw4 h hh p*f p.2) spatialPairMeasure := by
    have hfg : MemLp (fun p : Space × Space => star (g p.1)*f p.2) 2 spatialPairMeasure := by
      have hm : StronglyMeasurable (fun p : Space × Space => star (g p.1)*f p.2) :=
        (((Lp.stronglyMeasurable g).comp_measurable measurable_fst).star).mul
          ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
      apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
      have hg2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
      have hf2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
      simpa only [norm_mul,norm_star,mul_pow] using hg2.mul_prod hf2
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hfg.integrable_mul
      (Lp.memLp (sourceTwoVertexKernel v w hv hw hv4 hw4 h hh))
  change _=∫ p : Space × Space,
    star (g p.1)*sourceTwoVertexKernel v w hv hw hv4 hw4 h hh p*f p.2 ∂(volume.prod volume)
  rw [integral_prod _ hproduct]
  apply integral_congr_ae
  filter_upwards [hconvolution,
    mulL2_ae volume v hv.aestronglyMeasurable M (Eventually.of_forall hM) (physicalFourier.symm b),
    (Measure.ae_ae_of_ae_prod hK)] with x hx hvx hkx
  rw [hvx,RCLike.inner_apply',starRingEnd_apply,hx]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hkx,mulL2_ae volume w hw.aestronglyMeasurable N (Eventually.of_forall hN) f] with y hxy hy
  rw [hxy,hy]
  unfold twoVertexKernel
  ring

/-- Immediate tensor outer-factor law for the actual pairBlock convention.
The input tensor factor is the transpose of the RIGHT operator. -/
def outerTensor (A B : OneOp) (D : PairTensor) : PairTensor :=
  HilbertTensor.map (transposeOp B) A D

private theorem transposeOp_norm_le (A : OneOp) : ‖transposeOp A‖≤‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [transposeOp_apply,J_norm]
  simpa only [ContinuousLinearMap.adjoint.norm_map,J_norm] using A.adjoint.le_opNorm (J f)

theorem outerTensor_norm_le (A B : OneOp) (D : PairTensor) :
    ‖outerTensor A B D‖≤‖A‖*‖B‖*‖D‖ := by
  calc
    _ ≤ (‖transposeOp B‖*‖A‖)*‖D‖ :=
      (HilbertTensor.map (transposeOp B) A).le_of_opNorm_le (HilbertTensor.norm_map_le_op _ _) D
    _ ≤ (‖B‖*‖A‖)*‖D‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (transposeOp_norm_le B) (norm_nonneg A)) (norm_nonneg D)
    _ = _ := by ring

private theorem outerTensor_tmul_pairBlock (A B : OneOp) (a b : OneParticle) :
    pairBlock (outerTensor A B (HilbertTensor.tmul a b))=
      A.comp ((pairBlock (HilbertTensor.tmul a b)).comp B) := by
  have hm : outerTensor A B (HilbertTensor.tmul a b)=
      HilbertTensor.tmul (transposeOp B a) (A b) := by
    exact HilbertTensor.map_tmul (transposeOp B) A a b
  apply ContinuousLinearMap.ext
  intro f
  have hi : inner ℂ (J f) (transposeOp B a)=inner ℂ (J (B f)) a := by
    exact (congrArg (fun z : OneParticle => inner ℂ (J f) z) (transposeOp_apply B a)).trans
      ((J_inner f (B.adjoint (J a))).trans
        ((B.adjoint_inner_left f (J a)).trans (J_inner_flip a (B f))))
  have hl : pairBlock (outerTensor A B (HilbertTensor.tmul a b)) f=
      inner ℂ (J f) (transposeOp B a) • A b :=
    (congrArg (fun C : PairTensor => pairBlock C f) hm).trans
      (ActualQuadraticFieldLaw.leftSlice_tmul (J f) (transposeOp B a) (A b))
  have hr : (A.comp ((pairBlock (HilbertTensor.tmul a b)).comp B)) f=
      A (inner ℂ (J (B f)) a • b) :=
    congrArg A (ActualQuadraticFieldLaw.leftSlice_tmul (J (B f)) a b)
  exact hl.trans ((congrArg (fun z : ℂ => z • A b) hi).trans
    ((map_smul A (inner ℂ (J (B f)) a) b).symm.trans hr.symm))

theorem outerTensor_pairBlock (A B : OneOp) (D : PairTensor) :
    pairBlock (outerTensor A B D)=A.comp ((pairBlock D).comp B) := by
  have hL : Continuous (fun C : PairTensor => pairBlock (outerTensor A B C)) :=
    pairBlockFamily.continuous.comp (HilbertTensor.map (transposeOp B) A).continuous
  have hR : Continuous (fun C : PairTensor => A.comp ((pairBlock C).comp B)) :=
    continuous_const.clm_comp (pairBlockFamily.continuous.clm_comp continuous_const)
  have hz : pairBlock (0:PairTensor)=0 := map_zero pairBlockFamily
  have ha (C D : PairTensor) : pairBlock (C+D)=pairBlock C+pairBlock D := map_add pairBlockFamily C D
  induction D using Completion.induction_on with
  | hp => exact isClosed_eq hL hR
  | ih D =>
    induction D using TensorProduct.induction_on with
    | zero => simp only [outerTensor,Completion.coe_zero,map_zero,hz,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
    | add D E hD hE =>
      simpa only [outerTensor,Completion.coe_add,map_add,ha,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp] using
        congrArg₂ (fun L R : OneOp => L+R) hD hE
    | tmul a b => exact outerTensor_tmul_pairBlock A B a b

/-- Transport the ACTUAL spatial two-source operator to momentum and pull it
back to a genuine pair tensor using only bounded outer maps. -/
def physicalTwoVertexTensor (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure) : PairTensor :=
  let U := momentumConvention.symm.trans physicalFourier
  outerTensor U.toLinearIsometry.toContinuousLinearMap U.symm.toLinearIsometry.toContinuousLinearMap
    (sourceTwoVertexTensor v w hv hw hv4 hw4 h hh)

/-- The source composition is represented, not merely assigned a candidate norm. -/
theorem actual_physicalTwoVertex_identity (v w : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hv1 : Integrable v) (hw1 : Integrable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (M N : ℝ) (hM : ∀ x,‖v x‖≤M) (hN : ∀ x,‖w x‖≤N)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure)
    (H : ℝ) (hH : ∀ᵐ k ∂momentumMeasure,‖h k‖≤H) :
    pairBlock (physicalTwoVertexTensor v w hv hw hv4 hw4 h hh)=
      physicalFourier.toLinearIsometry.toContinuousLinearMap.comp
        ((twoVertexPositionOperator v w hv hw M N hM hN h H hH).comp
          physicalFourier.symm.toLinearIsometry.toContinuousLinearMap) := by
  rw [actual_twoVertexPosition_identity v w hv hw hv1 hw1 hv4 hw4 M N hM hN h hh H hH]
  unfold physicalTwoVertexTensor kernelPositionOperator sourceTwoVertexTensor
  rw [outerTensor_pairBlock]
  apply ContinuousLinearMap.ext
  intro f
  rfl

/-- Same finite L4 budget after physical Fourier transport, with no onto claim. -/
theorem physicalTwoVertexTensor_budget (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume)
    (h : OneParticle) (hh : Integrable (h : Space → ℂ) momentumMeasure) :
    ‖physicalTwoVertexTensor v w hv hw hv4 hw4 h hh‖ₑ^2≤
      (fourthMass v ^ (1/2:ℝ)*fourthMass w ^ (1/2:ℝ))*‖h‖ₑ^2 := by
  have hn : ‖physicalTwoVertexTensor v w hv hw hv4 hw4 h hh‖≤
      ‖sourceTwoVertexTensor v w hv hw hv4 hw4 h hh‖ := by
    unfold physicalTwoVertexTensor
    apply (outerTensor_norm_le _ _ _).trans
    have hu := (momentumConvention.symm.trans physicalFourier).toLinearIsometry.norm_toContinuousLinearMap_le
    have hi := (momentumConvention.symm.trans physicalFourier).symm.toLinearIsometry.norm_toContinuousLinearMap_le
    calc
      _ ≤ 1*1*‖sourceTwoVertexTensor v w hv hw hv4 hw4 h hh‖ := by gcongr
      _ = _ := by ring
  have hne : ‖physicalTwoVertexTensor v w hv hw hv4 hw4 h hh‖ₑ≤
      ‖sourceTwoVertexTensor v w hv hw hv4 hw4 h hh‖ₑ := by
    simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal hn
  exact (pow_le_pow_left' hne 2).trans (sourceTwoVertexTensor_budget v w hv hw hv4 hw4 h hh)

private theorem profileLaw_norm_bound (A B : OneOp) (C : PairTensor)
    (M : ℝ) (hM : 0≤M) (hA : ‖A‖≤M) (hB : ‖B‖≤M) (hC : ‖pairBlock C‖≤M) :
    ‖profileLaw A B C‖≤2*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [Prod.norm_def]
  apply max_le
  · calc
      _ ≤ ‖transposeOp A z.1‖+‖(pairBlock C).adjoint z.2‖ := norm_sub_le _ _
      _ ≤ M*‖z.1‖+M*‖z.2‖ := add_le_add
        ((transposeOp A).le_of_opNorm_le ((transposeOp_norm_le A).trans hA) z.1)
        ((pairBlock C).adjoint.le_of_opNorm_le (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hC) z.2)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le z) hM,
          mul_le_mul_of_nonneg_left (norm_snd_le z) hM]
  · calc
      _ ≤ ‖pairBlock C z.1‖+‖B z.2‖ := norm_sub_le _ _
      _ ≤ M*‖z.1‖+M*‖z.2‖ := add_le_add
        ((pairBlock C).le_of_opNorm_le hC z.1) (B.le_of_opNorm_le hB z.2)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le z) hM,
          mul_le_mul_of_nonneg_left (norm_snd_le z) hM]

/-- Uniform primitive-to-profile return. nu is deliberately ABSENT: its scalar
phase need not have any exterior-uniform bound. Physical g occurs once. -/
theorem actualSource_profileGenerator_bound {c mu Lambda T : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0≤chi k ∧ chi k≤1) (hbar : ℝ) (hhbar : 0<hbar)
    (Phi : Space → ℝ) (hPhi : Integrable Phi) (M : ℝ) (hM0 : 0≤M) (hM : ∀ x,|Phi x|≤M)
    (g : ℝ) (t : BoundedVolterraEvolution.Window T) :
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi hPhi)
    ‖profileGenerator hbar P t‖≤(2*|g|/hbar)*primitiveBudget c hbar mu Lambda M := by
  dsimp only
  have hb := actual_primitive_operator_bound (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi M hM0 hM t
  have hscale : pairBlock ((g : ℂ) • pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)=
      (g : ℂ) • pairBlock (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) :=
    map_smul pairBlockFamily (g : ℂ) _
  have hbudget : 0≤primitiveBudget c hbar mu Lambda M := by unfold primitiveBudget; positivity
  have ha : ‖(g : ℂ) • numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t‖≤
      |g| *primitiveBudget c hbar mu Lambda M := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)
  have hc : ‖pairBlock ((g : ℂ) • pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖≤
      |g| *primitiveBudget c hbar mu Lambda M := by
    rw [hscale,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
  have hL := profileLaw_norm_bound _ _ _ (|g| *primitiveBudget c hbar mu Lambda M)
    (mul_nonneg (abs_nonneg _) hbudget) ha ha hc
  change ‖-ActualCutoffEvolutionMoments.phaseRate hbar • profileLaw _ _ _‖≤_
  rw [norm_smul,norm_neg]
  have hp : ‖ActualCutoffEvolutionMoments.phaseRate hbar‖=1/hbar := by
    simp [ActualCutoffEvolutionMoments.phaseRate,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hhbar]
  rw [hp]
  apply (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq
  ring

namespace Exterior
open FiniteTimeScalarAdapter

/-- EVERY original exterior cutoff is included; no derivative bound is data. -/
structure Cutoff (B : ℝ) where
  eta : Space → ℝ
  measurable : Measurable eta
  range : ∀ x,0≤eta x ∧ eta x≤1
  one : ∀ x,‖x‖≤B → eta x=1
  zero : ∀ x,2*B≤‖x‖ → eta x=0

/-- Original dimensionless HALF-SUM, radius R and all four actual centers. -/
def bare (R : ℝ) (centers : Fin 4 → Space) : Space → ℝ := Source.potential R 1 R centers

def regulated (R : ℝ) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B) (x : Space) : ℝ :=
  eta.eta x*bare R centers x

theorem bare_bound {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) (x : Space) :
    |bare R centers x|≤3 := by
  have h := Source.potential_abs_upper centers hR (by norm_num : (0:ℝ)<1) hR x
  simpa only [bare,mul_one,mul_div_cancel_right₀ _ hR.ne'] using h

theorem regulated_bound {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ}
    (eta : Cutoff B) (x : Space) : |regulated R centers eta x|≤3 := by
  rw [regulated,abs_mul,abs_of_nonneg (eta.range x).1]
  calc
    _ ≤ 1*|bare R centers x| := mul_le_mul_of_nonneg_right (eta.range x).2 (abs_nonneg _)
    _ ≤ 3 := by simpa only [one_mul] using bare_bound hR centers x

private theorem bare_measurable (R : ℝ) (centers : Fin 4 → Space) : Measurable (bare R centers) :=
  Source.potential_measurable R 1 R centers
private theorem regulated_measurable (R : ℝ) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B) :
    Measurable (regulated R centers eta) := eta.measurable.mul (bare_measurable R centers)

theorem regulated_integrable {R B : ℝ} (hR : 0<R) (hB : 0<B) (centers : Fin 4 → Space)
    (eta : Cutoff B) : Integrable (regulated R centers eta) volume := by
  let S := Metric.closedBall (0:Space) (2*B)
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0:Space) (2*B)).measure_lt_top⟩
  have hi : IntegrableOn (regulated R centers eta) S volume := Integrable.of_bound
    (regulated_measurable R centers eta).aestronglyMeasurable.restrict 3
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using regulated_bound hR centers eta x)
  have he : S.indicator (regulated R centers eta)=regulated R centers eta := by
    funext x
    by_cases hx : x∈S
    · exact Set.indicator_of_mem hx _
    · have hn : 2*B≤‖x‖ := by
        have : ¬‖x‖≤2*B := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hx
        exact (lt_of_not_ge this).le
      simp only [Set.indicator_of_notMem hx,regulated,eta.zero x hn,zero_mul]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr hi

private theorem decay_memLp_four :
    MemLp (fun x : Space => (((1+‖x‖)⁻¹ : ℝ):ℂ)) 4 volume := by
  have hbase : Continuous (fun x : Space => (1:ℝ)+‖x‖) := continuous_const.add continuous_norm
  have hc : Continuous (fun x : Space => (1+‖x‖)⁻¹) :=
    hbase.inv₀ (fun x : Space => ne_of_gt (show (0:ℝ)<1+‖x‖ by positivity))
  have hm : AEStronglyMeasurable (fun x : Space => (((1+‖x‖)⁻¹:ℝ):ℂ)) volume :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num : (4:ℝ≥0∞)≠0)
    (by norm_num : (4:ℝ≥0∞)≠⊤)).mp
  have hi := integrable_one_add_norm (μ := (volume : Measure Space)) (r := (4:ℝ)) (by norm_num : (Module.finrank ℝ Space:ℝ)<4)
  convert hi using 1
  funext x
  simp only [ENNReal.toReal_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_inv,
    abs_of_pos (by positivity : 0<1+‖x‖),Real.rpow_neg (by positivity : 0≤1+‖x‖),Real.rpow_ofNat,inv_pow]

private theorem sphere_decay_bound {R : ℝ} (hR : 0<R) (r : ℝ) (hr : 0≤r) :
    R*Source.sphereProfile R r≤((3:ℝ)/2*(R+1))*(1+r)⁻¹ := by
  have hp := Source.sphereProfile_positive hR hr
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+r)).mpr
  by_cases h : r≤R
  · have hu := Source.sphereProfile_upper hR hr
    have hb : R*Source.sphereProfile R r≤3/2 := by
      calc
        _ ≤ R*(3/(2*R)) := mul_le_mul_of_nonneg_left hu hR.le
        _ = _ := by field_simp
    calc
      _ ≤ (3/2)*(1+R) := mul_le_mul hb (by linarith : 1+r≤1+R) (by positivity) (by norm_num)
      _ = _ := by ring
  · have hr0 : 0<r := hR.trans (lt_of_not_ge h)
    rw [Source.sphereProfile,if_neg h]
    have hRr : R/r≤1 := (div_le_one hr0).mpr (lt_of_not_ge h).le
    have he : R*(1/r)*(1+r)=R+R/r := by field_simp; ring
    rw [he]
    nlinarith

/-- The actual bare four-sphere potential is L4; no cutoff regularity is used. -/
theorem bare_memLp_four {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) :
    MemLp (fun x => (bare R centers x : ℂ)) 4 volume := by
  have hs (j : Fin 4) : MemLp (fun x : Space => ((R*Source.sphereProfile R (dist x (centers j)) : ℝ):ℂ)) 4 volume := by
    have hdecay := decay_memLp_four.comp_measurePreserving (measurePreserving_add_right volume (-centers j))
    apply hdecay.of_le_mul (c := (3:ℝ)/2*(R+1))
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (Source.sphereProfile_measurable R (centers j)))).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hR.le (Source.sphereProfile_positive hR dist_nonneg).le),
        abs_inv,abs_of_pos (by positivity : 0<1+‖x+-centers j‖)]
      simpa only [dist_eq_norm,sub_eq_add_neg] using sphere_decay_bound hR (dist x (centers j)) dist_nonneg
  have hsum := memLp_finset_sum Finset.univ (fun j _ => hs j)
  have hscaled := hsum.const_smul ((-1/2:ℝ):ℂ)
  convert hscaled using 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul]
  unfold bare Source.potential
  push_cast
  rw [← Finset.mul_sum]
  ring

theorem regulated_memLp_four {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B) :
    MemLp (fun x => (regulated R centers eta x : ℂ)) 4 volume := by
  apply (bare_memLp_four hR centers).of_le_mul (c := (1:ℝ))
    (Complex.continuous_ofReal.measurable.comp (regulated_measurable R centers eta)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    dsimp only [Function.comp_apply]
    simp only [Complex.norm_real,Real.norm_eq_abs,regulated,abs_mul,abs_of_nonneg (eta.range x).1,one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (eta.range x).2

/-- Uniform fourth-mass bound over the WHOLE original cutoff family. -/
theorem regulated_fourthMass_le {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B) :
    fourthMass (fun x => (regulated R centers eta x : ℂ))≤fourthMass (fun x => (bare R centers x : ℂ)) := by
  apply lintegral_mono
  intro x
  apply pow_le_pow_left'
  have hn : ‖(regulated R centers eta x:ℂ)‖≤‖(bare R centers x:ℂ)‖ := by
    simp only [Complex.norm_real,Real.norm_eq_abs,regulated,abs_mul,abs_of_nonneg (eta.range x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (eta.range x).2
  simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal hn

/-- Phi1=c^2*v_B: physical g is deliberately not multiplied here. -/
def physicalSource (c R : ℝ) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B) (x : Space) : ℝ :=
  c^2*regulated R centers eta x

theorem physicalSource_integrable {c R B : ℝ} (hR : 0<R) (hB : 0<B)
    (centers : Fin 4 → Space) (eta : Cutoff B) : Integrable (physicalSource c R centers eta) :=
  (regulated_integrable hR hB centers eta).const_mul (c^2)

theorem physicalSource_bound {c R B : ℝ} (hR : 0<R) (centers : Fin 4 → Space)
    (eta : Cutoff B) (x : Space) : |physicalSource c R centers eta x|≤3*c^2 := by
  unfold physicalSource
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left (regulated_bound hR centers eta x) (sq_nonneg c)]

/-- Actual original sphere/cutoff profile-generator bound, uniform in B and eta,
with no bound on nu or on the Fock evolution. -/
theorem actualSphere_profileGenerator_uniform {c mu Lambda R T B : ℝ}
    (hc : 0<c) (hmu : 0 < mu) (hLambda : 0≤Lambda) (hR : 0<R) (hB : 0<B)
    (centers : Fin 4 → Space) (eta : Cutoff B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (hhbar : 0<hbar) (g : ℝ) (t : BoundedVolterraEvolution.Window T) :
    let Phi1 := physicalSource c R centers eta
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 (physicalSource_integrable hR hB centers eta))
    ‖profileGenerator hbar P t‖≤12*|g| *(bandBound c mu Lambda)^2*(1+mu^2/2) := by
  dsimp only
  apply (actualSource_profileGenerator_bound (c := c) hmu hLambda chi hchi hchi01 hbar hhbar
    (physicalSource c R centers eta) (physicalSource_integrable hR hB centers eta)
    (3*c^2) (by positivity) (physicalSource_bound hR centers eta) g t).trans_eq
  unfold primitiveBudget prefactor
  rw [abs_of_pos (by positivity : 0<2*hbar/c^2)]
  field_simp
  ring
end Exterior

/-- ALL actual middle products, including the reflected momentum leg generated
by pair/adjoint blocks. Time signs can be arbitrary; no source parity is used. -/
def middleSymbol (c mu Lambda : ℝ) (chi : Space → ℝ)
    (a b reflected : Bool) (s t : ℝ) (k : Space) : ℂ :=
  bandSymbol c mu Lambda chi a s k*
    bandSymbol c mu Lambda chi b t (if reflected then -k else k)

private theorem middleSymbol_measurable {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (a b reflected : Bool) (s t : ℝ) :
    Measurable (middleSymbol c mu Lambda chi a b reflected s t) := by
  unfold middleSymbol
  cases reflected
  · exact (bandSymbol_measurable (c := c) hmu chi hchi a s).mul (bandSymbol_measurable (c := c) hmu chi hchi b t)
  · exact (bandSymbol_measurable (c := c) hmu chi hchi a s).mul
      ((bandSymbol_measurable (c := c) hmu chi hchi b t).comp measurable_neg)

private theorem middleSymbol_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) (k : Space) :
    ‖middleSymbol c mu Lambda chi a b reflected s t k‖≤(bandBound c mu Lambda)^2 := by
  rw [middleSymbol,norm_mul]
  apply (mul_le_mul (bandSymbol_bound (c := c) hmu hLambda chi hchi01 a s k)
    (bandSymbol_bound (c := c) hmu hLambda chi hchi01 b t _) (norm_nonneg _) (bandBound_nonneg (c := c) hmu)).trans_eq
  ring

private theorem middleSymbol_zero {c mu Lambda : ℝ} (chi : Space → ℝ)
    (a b reflected : Bool) (s t : ℝ) (k : Space) (hk : k∉cutBall Lambda) :
    middleSymbol c mu Lambda chi a b reflected s t k=0 := by
  simp only [middleSymbol,bandSymbol,Set.indicator_of_notMem hk,zero_mul]

private theorem middleSymbol_memLp {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) :
    MemLp (middleSymbol c mu Lambda chi a b reflected s t) 2 momentumMeasure := by
  letI : IsFiniteMeasure (momentumMeasure.restrict (cutBall Lambda)) := cutMeasure_finite Lambda
  have hm := MemLp.of_bound (μ := momentumMeasure.restrict (cutBall Lambda)) (p := (2:ENNReal))
    (middleSymbol_measurable (c := c) hmu chi hchi a b reflected s t).aestronglyMeasurable.restrict
    ((bandBound c mu Lambda)^2)
    (Eventually.of_forall (middleSymbol_bound (c := c) hmu hLambda chi hchi01 a b reflected s t))
  have he : (cutBall Lambda).indicator (middleSymbol c mu Lambda chi a b reflected s t)=
      middleSymbol c mu Lambda chi a b reflected s t := by
    funext k
    by_cases hk : k∈cutBall Lambda
    · exact Set.indicator_of_mem hk _
    · rw [Set.indicator_of_notMem hk,middleSymbol_zero chi a b reflected s t k hk]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall).mpr hm

def middleProduct {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) : OneParticle :=
  (middleSymbol_memLp (c := c) hmu hLambda chi hchi hchi01 a b reflected s t).toLp _

private theorem middleProduct_ae {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) :
    (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t : Space → ℂ)=ᵐ[momentumMeasure]
      middleSymbol c mu Lambda chi a b reflected s t :=
  MemLp.coeFn_toLp (middleSymbol_memLp (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)

private theorem middleProduct_integrable {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) :
    Integrable (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t : Space → ℂ) momentumMeasure := by
  letI : IsFiniteMeasure (momentumMeasure.restrict (cutBall Lambda)) := cutMeasure_finite Lambda
  have hi : IntegrableOn (middleSymbol c mu Lambda chi a b reflected s t) (cutBall Lambda) momentumMeasure :=
    Integrable.of_bound
      (middleSymbol_measurable (c := c) hmu chi hchi a b reflected s t).aestronglyMeasurable.restrict
      ((bandBound c mu Lambda)^2)
      (Eventually.of_forall (middleSymbol_bound (c := c) hmu hLambda chi hchi01 a b reflected s t))
  have he : (cutBall Lambda).indicator (middleSymbol c mu Lambda chi a b reflected s t)=
      middleSymbol c mu Lambda chi a b reflected s t := by
    funext k
    by_cases hk : k∈cutBall Lambda
    · exact Set.indicator_of_mem hk _
    · rw [Set.indicator_of_notMem hk,middleSymbol_zero chi a b reflected s t k hk]
  have hglobal := (integrable_indicator_iff (show MeasurableSet (cutBall Lambda) from measurableSet_closedBall)).mpr hi
  rw [he] at hglobal
  exact hglobal.congr (middleProduct_ae (c := c) hmu hLambda chi hchi hchi01 a b reflected s t).symm

/-- Uniform spectral middle budget on the ORIGINAL dnu normalization. -/
theorem middleProduct_budget {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (a b reflected : Bool) (s t : ℝ) :
    ‖middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t‖ₑ^2≤
      momentumMeasure (cutBall Lambda)*(ENNReal.ofReal (bandBound c mu Lambda))^4 := by
  rw [l2_enorm_sq,lintegral_congr_ae ((middleProduct_ae (c := c) hmu hLambda chi hchi hchi01 a b reflected s t).mono
    fun k hk => congrArg (fun z : ℂ => ‖z‖ₑ^2) hk)]
  calc
    _ ≤ ∫⁻ k, (cutBall Lambda).indicator
        (fun _ => (ENNReal.ofReal (bandBound c mu Lambda))^4) k ∂momentumMeasure := by
      apply lintegral_mono
      intro k
      by_cases hk : k∈cutBall Lambda
      · rw [Set.indicator_of_mem hk]
        have hb : ‖middleSymbol c mu Lambda chi a b reflected s t k‖ₑ≤
            (ENNReal.ofReal (bandBound c mu Lambda))^2 := by
          simpa only [ofReal_norm_eq_enorm,ENNReal.ofReal_pow (bandBound_nonneg (c := c) hmu)] using
            ENNReal.ofReal_le_ofReal (middleSymbol_bound (c := c) hmu hLambda chi hchi01 a b reflected s t k)
        exact (pow_le_pow_left' hb 2).trans_eq (by rw [← pow_mul])
      · change ‖middleSymbol c mu Lambda chi a b reflected s t k‖ₑ^2≤_
        rw [Set.indicator_of_notMem hk,middleSymbol_zero (c := c) (mu := mu) chi a b reflected s t k hk,enorm_zero,zero_pow (by decide)]
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet (cutBall Lambda) from measurableSet_closedBall),lintegral_const,
        Measure.restrict_apply_univ]
      exact mul_comm _ _

namespace Exterior

def signedRegulated (R : ℝ) (centers : Fin 4 → Space) {B : ℝ} (eta : Cutoff B)
    (reflected : Bool) (x : Space) : ℂ :=
  (regulated R centers eta (if reflected then -x else x) : ℂ)

private theorem signedRegulated_measurable (R : ℝ) (centers : Fin 4 → Space) {B : ℝ}
    (eta : Cutoff B) (r : Bool) : Measurable (signedRegulated R centers eta r) := by
  cases r
  · exact Complex.continuous_ofReal.measurable.comp (regulated_measurable R centers eta)
  · exact (Complex.continuous_ofReal.measurable.comp (regulated_measurable R centers eta)).comp measurable_neg

private theorem signedRegulated_integrable {R B : ℝ} (hR : 0<R) (hB : 0<B)
    (centers : Fin 4 → Space) (eta : Cutoff B) (r : Bool) : Integrable (signedRegulated R centers eta r) := by
  cases r
  · exact (regulated_integrable hR hB centers eta).ofReal
  · exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      ((regulated_integrable hR hB centers eta).ofReal)

private theorem signedRegulated_memLp_four {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ}
    (eta : Cutoff B) (r : Bool) : MemLp (signedRegulated R centers eta r) 4 volume := by
  cases r
  · exact regulated_memLp_four hR centers eta
  · exact (regulated_memLp_four hR centers eta).comp_measurePreserving (Measure.measurePreserving_neg volume)

private theorem signedRegulated_bound {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ}
    (eta : Cutoff B) (r : Bool) (x : Space) : ‖signedRegulated R centers eta r x‖≤3 := by
  simpa only [signedRegulated,Complex.norm_real,Real.norm_eq_abs] using regulated_bound hR centers eta (if r then -x else x)

private theorem signedRegulated_mass_le {R : ℝ} (hR : 0<R) (centers : Fin 4 → Space) {B : ℝ}
    (eta : Cutoff B) (r : Bool) :
    fourthMass (signedRegulated R centers eta r)≤fourthMass (fun x => (bare R centers x:ℂ)) := by
  cases r
  · exact regulated_fourthMass_le hR centers eta
  · have he : fourthMass (signedRegulated R centers eta true)=fourthMass (fun x => (regulated R centers eta x:ℂ)) :=
      (Measure.measurePreserving_neg volume).lintegral_comp
        ((Complex.continuous_ofReal.measurable.comp (regulated_measurable R centers eta)).enorm.pow_const 4)
    rw [he]
    exact regulated_fourthMass_le hR centers eta

/-- A concrete actual two-source tensor for every original cutoff, every time
pair, both high/low legs and every reflection arising from the source adjoints. -/
def actualSphereTwoVertexTensor {c mu Lambda R B : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda) (hR : 0<R)
    (centers : Fin 4 → Space) (eta : Cutoff B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (rv rw a b reflected : Bool) (s t : ℝ) : PairTensor :=
  physicalTwoVertexTensor (signedRegulated R centers eta rv) (signedRegulated R centers eta rw)
    (signedRegulated_measurable R centers eta rv) (signedRegulated_measurable R centers eta rw)
    (signedRegulated_memLp_four hR centers eta rv) (signedRegulated_memLp_four hR centers eta rw)
    (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)
    (middleProduct_integrable (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)

/-- Actual physical Fourier/multiplication identity for the tensor in the
uniform theorem, at EVERY original finite cutoff. The source factors are the
literal regulated sphere source, with reflection only where the operator
adjoint/transpose convention generates it. -/
theorem actualSphere_twoVertex_identity {c mu Lambda R B : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda) (hR : 0<R) (hB : 0<B)
    (centers : Fin 4 → Space) (eta : Cutoff B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (rv rw a b reflected : Bool) (s t : ℝ) :
    pairBlock (actualSphereTwoVertexTensor (c := c) hmu hLambda hR centers eta chi hchi hchi01 rv rw a b reflected s t)=
      physicalFourier.toLinearIsometry.toContinuousLinearMap.comp
        ((twoVertexPositionOperator (signedRegulated R centers eta rv) (signedRegulated R centers eta rw)
          (signedRegulated_measurable R centers eta rv) (signedRegulated_measurable R centers eta rw)
          3 3 (signedRegulated_bound hR centers eta rv) (signedRegulated_bound hR centers eta rw)
          (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t) ((bandBound c mu Lambda)^2)
          (by filter_upwards [middleProduct_ae (c := c) hmu hLambda chi hchi hchi01 a b reflected s t] with k hk
              rw [hk]
              exact middleSymbol_bound (c := c) hmu hLambda chi hchi01 a b reflected s t k)).comp
            physicalFourier.symm.toLinearIsometry.toContinuousLinearMap) := by
  exact actual_physicalTwoVertex_identity
    (signedRegulated R centers eta rv) (signedRegulated R centers eta rw)
    (signedRegulated_measurable R centers eta rv) (signedRegulated_measurable R centers eta rw)
    (signedRegulated_integrable hR hB centers eta rv) (signedRegulated_integrable hR hB centers eta rw)
    (signedRegulated_memLp_four hR centers eta rv) (signedRegulated_memLp_four hR centers eta rw)
    3 3 (signedRegulated_bound hR centers eta rv) (signedRegulated_bound hR centers eta rw)
    (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)
    (middleProduct_integrable (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)
    ((bandBound c mu Lambda)^2) _

/-- Exterior-uniform ACTUAL tensor budget. Its finite constant is independent
of B, eta, the two times, and every source/reflection/high-low choice. -/
theorem actualSphere_twoVertex_uniform {c mu Lambda R B : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda) (hR : 0<R)
    (centers : Fin 4 → Space) (eta : Cutoff B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (rv rw a b reflected : Bool) (s t : ℝ) :
    ‖actualSphereTwoVertexTensor (c := c) hmu hLambda hR centers eta chi hchi hchi01 rv rw a b reflected s t‖ₑ^2≤
      fourthMass (fun x => (bare R centers x:ℂ))*momentumMeasure (cutBall Lambda)*
        (ENNReal.ofReal (bandBound c mu Lambda))^4 := by
  have hb := physicalTwoVertexTensor_budget
    (signedRegulated R centers eta rv) (signedRegulated R centers eta rw)
    (signedRegulated_measurable R centers eta rv) (signedRegulated_measurable R centers eta rw)
    (signedRegulated_memLp_four hR centers eta rv) (signedRegulated_memLp_four hR centers eta rw)
    (middleProduct (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)
    (middleProduct_integrable (c := c) hmu hLambda chi hchi hchi01 a b reflected s t)
  apply hb.trans
  have hv := ENNReal.rpow_le_rpow (signedRegulated_mass_le hR centers eta rv) (by norm_num : (0:ℝ)≤1/2)
  have hw := ENNReal.rpow_le_rpow (signedRegulated_mass_le hR centers eta rw) (by norm_num : (0:ℝ)≤1/2)
  have hh := middleProduct_budget (c := c) hmu hLambda chi hchi hchi01 a b reflected s t
  have he : fourthMass (fun x => (bare R centers x:ℂ))^(1/2:ℝ)*
      fourthMass (fun x => (bare R centers x:ℂ))^(1/2:ℝ)=fourthMass (fun x => (bare R centers x:ℂ)) := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ (fourthMass (fun x => (bare R centers x:ℂ))^(1/2:ℝ)*
        fourthMass (fun x => (bare R centers x:ℂ))^(1/2:ℝ))*
        (momentumMeasure (cutBall Lambda)*(ENNReal.ofReal (bandBound c mu Lambda))^4) :=
      mul_le_mul' (mul_le_mul' hv hw) hh
    _ = _ := by rw [he]; ac_rfl

/-- No formal infinity is hidden in the previous uniform budget. -/
theorem actualSphere_twoVertex_budget_finite {c mu Lambda R : ℝ} (hmu : 0 < mu) (hR : 0<R)
    (centers : Fin 4 → Space) :
    fourthMass (fun x => (bare R centers x:ℂ))*momentumMeasure (cutBall Lambda)*
      (ENNReal.ofReal (bandBound c mu Lambda))^4<⊤ := by
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (fourthMass_lt_top _ (bare_memLp_four hR centers)) (cutBall_finite Lambda))
    (by finiteness)
end Exterior

end SixBirdsQGGR.Literature.ActualSourceOperatorHS
end
