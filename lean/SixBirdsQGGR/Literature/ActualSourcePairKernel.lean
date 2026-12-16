import SixBirdsQGGR.Literature.ActualSourceTensorIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Extend

/-! Actual physical source pair-kernel return.
ROOT qualification and exported-axiom evidence are recorded separately.
The actual Hilbert pair tensor embeds isometrically into physical product L2.
Its actual Bochner source has the literal MASKED reduced pi/mass kernel.
No onto, HS ideal, Gaussian, number-body, or evolution assertion is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace Topology BigOperators ENNReal
open MeasureTheory Set Filter UniformSpace

namespace SixBirdsQGGR.Literature.ActualSourcePairKernel
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open DimensionIndependentPhysicalSectors

def pairMeasure : Measure (Space × Space) := momentumMeasure.prod momentumMeasure
abbrev KernelL2 := Lp ℂ 2 pairMeasure

local instance sourceMomentumSFinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance
local instance sourcePairSFinite : SFinite pairMeasure := by
  delta pairMeasure
  infer_instance
local instance sourcePairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance sourcePairModule : Module ℂ PairTensor := physicalPairModule

private theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at h
  simpa (config := {congrConsts := false}) only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using h

private theorem pure_memLp (e f : OneParticle) :
    MemLp (fun p : Space × Space => e p.1 * f p.2) 2 pairMeasure := by
  have hm : StronglyMeasurable (fun p : Space × Space => e p.1*f p.2) :=
    ((Lp.stronglyMeasurable e).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have he := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable e)).mp (Lp.memLp e)
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  simpa (config := {congrConsts := false}) only [norm_mul,mul_pow] using he.mul_prod hf

private def pureKernel (e f : OneParticle) : KernelL2 :=
  (pure_memLp e f).toLp (fun p : Space × Space => e p.1*f p.2)

private theorem pureKernel_ae (e f : OneParticle) :
    (pureKernel e f : Space × Space → ℂ) =ᵐ[pairMeasure] fun p => e p.1*f p.2 :=
  MemLp.coeFn_toLp (pure_memLp e f)

private theorem pure_add_left (e e' f : OneParticle) :
    pureKernel (e+e') f = pureKernel e f+pureKernel e' f := by
  apply Lp.ext
  filter_upwards [pureKernel_ae (e+e') f,pureKernel_ae e f,pureKernel_ae e' f,
    Lp.coeFn_add (pureKernel e f) (pureKernel e' f),
    (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (Lp.coeFn_add e e')] with p h0 h1 h2 ha he
  simp (config := {congrConsts := false}) only [h0,ha,h1,h2,he,Pi.add_apply,add_mul]

private theorem pure_add_right (e f f' : OneParticle) :
    pureKernel e (f+f') = pureKernel e f+pureKernel e f' := by
  apply Lp.ext
  filter_upwards [pureKernel_ae e (f+f'),pureKernel_ae e f,pureKernel_ae e f',
    Lp.coeFn_add (pureKernel e f) (pureKernel e f'),
    (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (Lp.coeFn_add f f')] with p h0 h1 h2 ha hf
  simp (config := {congrConsts := false}) only [h0,ha,h1,h2,hf,Pi.add_apply,mul_add]

private theorem pure_smul_left (a : ℂ) (e f : OneParticle) :
    pureKernel (a • e) f = a • pureKernel e f := by
  apply Lp.ext
  filter_upwards [pureKernel_ae (a • e) f,pureKernel_ae e f,
    Lp.coeFn_smul a (pureKernel e f),
    (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (Lp.coeFn_smul a e)] with p h0 h1 hs he
  simp (config := {congrConsts := false}) only [h0,hs,h1,he,Pi.smul_apply,smul_eq_mul]
  ring

private theorem pure_smul_right (a : ℂ) (e f : OneParticle) :
    pureKernel e (a • f) = a • pureKernel e f := by
  apply Lp.ext
  filter_upwards [pureKernel_ae e (a • f),pureKernel_ae e f,
    Lp.coeFn_smul a (pureKernel e f),
    (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (Lp.coeFn_smul a f)] with p h0 h1 hs hf
  simp (config := {congrConsts := false}) only [h0,hs,h1,hf,Pi.smul_apply,smul_eq_mul]
  ring

private def pureBilinear : OneParticle →ₗ[ℂ] OneParticle →ₗ[ℂ] KernelL2 where
  toFun e :=
    { toFun := pureKernel e
      map_add' := fun f f' => pure_add_right e f f'
      map_smul' := fun a f => pure_smul_right a e f }
  map_add' := by
    intro e e'
    apply LinearMap.ext
    intro f
    exact pure_add_left e e' f
  map_smul' := by
    intro a e
    apply LinearMap.ext
    intro f
    exact pure_smul_left a e f

private def algebraicKernel : (OneParticle ⊗[ℂ] OneParticle) →ₗ[ℂ] KernelL2 :=
  TensorProduct.lift pureBilinear

private theorem algebraicKernel_tmul (e f : OneParticle) :
    algebraicKernel (e ⊗ₜ[ℂ] f) = pureKernel e f := rfl

private theorem pure_inner (e f u v : OneParticle) :
    inner ℂ (pureKernel e f) (pureKernel u v) = inner ℂ e u*inner ℂ f v := by
  rw [L2.inner_def]
  calc
    _ = ∫ p : Space × Space, inner ℂ (e p.1) (u p.1)*inner ℂ (f p.2) (v p.2)
          ∂pairMeasure := by
      apply integral_congr_ae
      filter_upwards [pureKernel_ae e f,pureKernel_ae u v] with p hp hq
      simp (config := {congrConsts := false}) only [hp,hq,RCLike.inner_apply',starRingEnd_apply,star_mul,map_mul]
      ring
    _ = _ := by
      simpa (config := {congrConsts := false}) only [L2.inner_def] using
        (integral_prod_mul (μ := momentumMeasure) (ν := momentumMeasure)
          (fun k => inner ℂ (e k) (u k)) (fun l => inner ℂ (f l) (v l)))

/-- Preservation of ALL algebraic tensor inner products, proved before
completion. A rank-one norm estimate is not substituted for this law. -/
theorem algebraicKernel_inner (x y : OneParticle ⊗[ℂ] OneParticle) :
    inner ℂ (algebraicKernel x) (algebraicKernel y) = inner ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false}) only [map_zero,inner_zero_left]
  | add x x' hx hx' => simp (config := {congrConsts := false}) only [map_add,inner_add_left,hx,hx']
  | tmul e f =>
    induction y using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [map_zero,inner_zero_right]
    | add y y' hy hy' => simp (config := {congrConsts := false}) only [map_add,inner_add_right,hy,hy']
    | tmul u v => exact (pure_inner e f u v).trans (TensorProduct.inner_tmul ℂ e u f v).symm

private def algebraicKernelIsometry : (OneParticle ⊗[ℂ] OneParticle) →ₗᵢ[ℂ] KernelL2 :=
  algebraicKernel.isometryOfInner algebraicKernel_inner

private def completedKernel : PairTensor →L[ℂ] KernelL2 :=
  algebraicKernelIsometry.toContinuousLinearMap.extend Completion.toComplL

private theorem completedKernel_coe (x : OneParticle ⊗[ℂ] OneParticle) :
    completedKernel (x : PairTensor) = algebraicKernel x :=
  ContinuousLinearMap.extend_eq _ Completion.denseRange_coe
    (Completion.isUniformInducing_coe _) x

/-- The object is independently defined from tensor multiplication and
completion. No surjectivity or source-kernel statement is used. -/
def pairKernelEmbedding : PairTensor →ₗᵢ[ℂ] KernelL2 where
  toLinearMap := completedKernel.toLinearMap
  norm_map' := by
    intro C
    induction C using Completion.induction_on with
    | hp => exact isClosed_eq completedKernel.continuous.norm continuous_norm
    | ih C =>
      change ‖completedKernel (C : PairTensor)‖ = ‖(C : PairTensor)‖
      rw [completedKernel_coe,Completion.norm_coe]
      exact algebraicKernelIsometry.norm_map C

theorem pairKernelEmbedding_tmul (e f : OneParticle) :
    (pairKernelEmbedding (HilbertTensor.tmul e f) : Space × Space → ℂ)
      =ᵐ[pairMeasure] fun p => e p.1*f p.2 := by
  change (completedKernel ((e ⊗ₜ[ℂ] f : OneParticle ⊗[ℂ] OneParticle) : PairTensor) :
    Space × Space → ℂ) =ᵐ[pairMeasure] _
  rw [completedKernel_coe,algebraicKernel_tmul]
  exact pureKernel_ae e f

def pairCut (Lambda : ℝ) : Set (Space × Space) := cutBall Lambda ×ˢ cutBall Lambda
private theorem cut_measurable (Lambda : ℝ) : MeasurableSet (cutBall Lambda) := measurableSet_closedBall
private theorem pairCut_measurable (Lambda : ℝ) : MeasurableSet (pairCut Lambda) :=
  (cut_measurable Lambda).prod (cut_measurable Lambda)
private theorem pairCut_finite (Lambda : ℝ) : pairMeasure (pairCut Lambda) < ⊤ := by
  rw [pairCut,pairMeasure,Measure.prod_prod]
  exact ENNReal.mul_lt_top (cutBall_finite Lambda) (cutBall_finite Lambda)

private theorem cut_continuous_memLp (Lambda : ℝ) (W : Space → ℂ) (hW : Continuous W) :
    MemLp ((cutBall Lambda).indicator W) 2 momentumMeasure := by
  letI : IsFiniteMeasure (momentumMeasure.restrict (cutBall Lambda)) := cutMeasure_finite Lambda
  let w : C(ActualSourceTensorIntegral.Cut Lambda,ℂ) :=
    ⟨fun k => W k,hW.comp continuous_subtype_val⟩
  apply (memLp_indicator_iff_restrict (cut_measurable Lambda)).mpr
  change MemLp W 2 (cutMeasure Lambda)
  apply MemLp.of_bound (hW.aestronglyMeasurable.restrict) ‖w‖
  filter_upwards [ae_restrict_mem (cut_measurable Lambda)] with k hk
  exact w.norm_coe_le_norm ⟨k,hk⟩

private theorem pair_continuous_memLp (Lambda : ℝ) (W : Space × Space → ℂ)
    (hW : Continuous W) : MemLp ((pairCut Lambda).indicator W) 2 pairMeasure := by
  letI : IsFiniteMeasure (pairMeasure.restrict (pairCut Lambda)) :=
    ⟨by simpa using pairCut_finite Lambda⟩
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0:Space) (2*Lambda)).prod
    (isCompact_closedBall (0:Space) (2*Lambda))).exists_bound_of_continuousOn hW.continuousOn
  apply (memLp_indicator_iff_restrict (pairCut_measurable Lambda)).mpr
  apply MemLp.of_bound (hW.aestronglyMeasurable.restrict) D
  filter_upwards [ae_restrict_mem (pairCut_measurable Lambda)] with p hp
  exact hD p hp

private def globalLow (c mu : ℝ) (chi : Space → ℝ) (z : ℝ × Space) (k : Space) : ℂ :=
  (chi k : ℂ)/(Real.sqrt (omega c mu k) : ℂ)*phase (-omega c mu k*z.1+inner ℝ k z.2)
private def globalHigh (c mu : ℝ) (chi : Space → ℝ) (z : ℝ × Space) (k : Space) : ℂ :=
  (omega c mu k : ℂ)*globalLow c mu chi z k

private theorem omega_continuous (c mu : ℝ) : Continuous (omega c mu) := by
  unfold omega
  fun_prop
private theorem globalLow_continuous {c mu : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : Continuous (globalLow c mu chi z) := by
  have ho := omega_continuous c mu
  have hd : Continuous (fun k : Space => (Real.sqrt (omega c mu k) : ℂ)) :=
    Complex.continuous_ofReal.comp ho.sqrt
  have hn : ∀ k, (Real.sqrt (omega c mu k) : ℂ)≠0 := by
    intro k
    exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le k))).ne'
  exact ((Complex.continuous_ofReal.comp hchi).div hd hn).mul
    (phase_continuous.comp (by fun_prop))
private theorem globalHigh_continuous {c mu : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : Continuous (globalHigh c mu chi z) :=
  (Complex.continuous_ofReal.comp (omega_continuous c mu)).mul
    (globalLow_continuous hmu chi hchi z)

/-- Actual Riesz representatives are earned by testing their defining
weightDual against EVERY one-particle L2 vector. -/
private theorem weightRiesz_ae (Lambda : ℝ) (W : Space → ℂ) (hW : Continuous W) :
    (((InnerProductSpace.toDual ℂ OneParticle).symm
      (ActualSourceTensorIntegral.weightDual Lambda
        ⟨fun k => W k,hW.comp continuous_subtype_val⟩) : OneParticle) : Space → ℂ)
      =ᵐ[momentumMeasure] (cutBall Lambda).indicator (fun k => star (W k)) := by
  let hm := cut_continuous_memLp Lambda (fun k => star (W k)) hW.star
  let v : OneParticle := hm.toLp _
  have heq : (InnerProductSpace.toDual ℂ OneParticle).symm
      (ActualSourceTensorIntegral.weightDual Lambda
        ⟨fun k => W k,hW.comp continuous_subtype_val⟩) = v := by
    apply ext_inner_right ℂ
    intro e
    rw [InnerProductSpace.toDual_symm_apply,ActualSourceTensorIntegral.weightDual_apply]
    have hv : inner ℂ v e = ∫ k in cutBall Lambda, W k*e k ∂momentumMeasure := by
      rw [L2.inner_def,← integral_indicator (cut_measurable Lambda)]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hm] with k hk
      change inner ℂ (v k) (e k) = _
      rw [hk]
      by_cases h : k ∈ cutBall Lambda
      · simp (config := {congrConsts := false}) only [Set.indicator_of_mem h,RCLike.inner_apply',starRingEnd_apply,star_mul,star_star]
      · simp (config := {congrConsts := false}) only [Set.indicator_of_notMem h,inner_zero_left]
    rw [hv]
    exact integral_subtype_comap (cut_measurable Lambda) (fun k : Space => W k*e k)
  rw [heq]
  exact MemLp.coeFn_toLp hm

private theorem lowVector_ae {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) :
    (ActualSourceTensorIntegral.lowVector (c := c) (Lambda := Lambda) hmu chi hchi z : Space → ℂ)
      =ᵐ[momentumMeasure] (cutBall Lambda).indicator (fun k => star (globalLow c mu chi z k)) :=
  weightRiesz_ae Lambda _ (globalLow_continuous hmu chi hchi z)

private theorem highVector_ae {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) :
    (ActualSourceTensorIntegral.highVector (c := c) (Lambda := Lambda) hmu chi hchi z : Space → ℂ)
      =ᵐ[momentumMeasure] (cutBall Lambda).indicator (fun k => star (globalHigh c mu chi z k)) :=
  weightRiesz_ae Lambda _ (globalHigh_continuous hmu chi hchi z)

private theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

private def pairSymbol (c hbar mu : ℝ) (chi : Space → ℝ) (t : ℝ)
    (p : Space × Space) : ℂ :=
  phase ((omega c mu p.1+omega c mu p.2)*t) *
    (-((prefactor c hbar : ℂ)*(chi p.1 : ℂ)*(chi p.2 : ℂ)*
      (pairFactor c mu p.1 p.2 : ℂ)))

private theorem pairSymbol_continuous {c mu : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar t : ℝ) :
    Continuous (pairSymbol c hbar mu chi t) := by
  have hu : Continuous (fun p : Space × Space => omega c mu p.1) :=
    (omega_continuous c mu).comp continuous_fst
  have hv : Continuous (fun p : Space × Space => omega c mu p.2) :=
    (omega_continuous c mu).comp continuous_snd
  have hd : Continuous (fun p : Space × Space => Real.sqrt (omega c mu p.1*omega c mu p.2)) :=
    (hu.mul hv).sqrt
  have hn : ∀ p : Space × Space, Real.sqrt (omega c mu p.1*omega c mu p.2)≠0 := by
    intro p
    exact (Real.sqrt_pos.mpr (mul_pos (hmu.trans_le (mu_le_omega hmu.le p.1))
      (hmu.trans_le (mu_le_omega hmu.le p.2)))).ne'
  have hf : Continuous (fun p : Space × Space => pairFactor c mu p.1 p.2) :=
    ((hu.mul hv).add continuous_const).div hd hn
  unfold pairSymbol
  apply (phase_continuous.comp ((hu.add hv).mul continuous_const)).mul
  exact (((continuous_const.mul
    (Complex.continuous_ofReal.comp (hchi.comp continuous_fst))).mul
    (Complex.continuous_ofReal.comp (hchi.comp continuous_snd))).mul
    (Complex.continuous_ofReal.comp hf)).neg

private theorem kernel_factor (c hbar mu : ℝ) (chi Phi : Space → ℝ) (t : ℝ)
    (p : Space × Space) :
    pairKernelAt c hbar mu chi Phi t p.1 p.2 =
      pairSymbol c hbar mu chi t p * potentialFourier Phi (p.1+p.2) := by
  unfold pairKernelAt pairKernel pairSymbol
  ring

/-- Both ORIGINAL cutBall(2Lambda) indicators are retained. No support
condition on chi is inferred from continuity or 0<=chi<=1. -/
def maskedPairKernel (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (t : ℝ) :
    Space × Space → ℂ :=
  (pairCut Lambda).indicator (fun p => pairKernelAt c hbar mu chi Phi t p.1 p.2)

private def cutSymbol (c hbar mu Lambda : ℝ) (chi : Space → ℝ) (t : ℝ) :
    Space × Space → ℂ := (pairCut Lambda).indicator (pairSymbol c hbar mu chi t)

private theorem masked_factor (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (p : Space × Space) :
    maskedPairKernel c hbar mu Lambda chi Phi t p =
      cutSymbol c hbar mu Lambda chi t p * potentialFourier Phi (p.1+p.2) := by
  by_cases h : p ∈ pairCut Lambda
  · simp (config := {congrConsts := false}) only [maskedPairKernel,cutSymbol,Set.indicator_of_mem h,kernel_factor]
  · simp (config := {congrConsts := false}) only [maskedPairKernel,cutSymbol,Set.indicator_of_notMem h,zero_mul]

private theorem masked_memLp {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar : ℝ)
    (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    MemLp (maskedPairKernel c hbar mu Lambda chi Phi t) 2 pairMeasure :=
  pair_continuous_memLp Lambda _ (kernelsAt_continuous c hbar mu hmu chi Phi hchi hPhi t).2

private def sourceKernelL2 {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar : ℝ)
    (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) : KernelL2 :=
  (masked_memLp (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t).toLp _

private theorem sourceKernelL2_ae {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar : ℝ)
    (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    (sourceKernelL2 (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t : Space × Space → ℂ)
      =ᵐ[pairMeasure] maskedPairKernel c hbar mu Lambda chi Phi t :=
  MemLp.coeFn_toLp (masked_memLp (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t)

private theorem star_real (r : ℝ) : star (r : ℂ)=(r : ℂ) :=
  Complex.conj_ofReal r

private theorem conjugate_low (c mu : ℝ) (chi : Space → ℝ) (t : ℝ)
    (x k : Space) :
    star (globalLow c mu chi (t,x) k) =
      (chi k : ℂ)/(Real.sqrt (omega c mu k) : ℂ)*phase (omega c mu k*t-inner ℝ k x) := by
  rw [globalLow,star_mul,star_div₀,star_real,star_real,star_phase]
  have hp : -(-omega c mu k*t+inner ℝ k x)=omega c mu k*t-inner ℝ k x := by ring
  rw [hp]
  exact mul_comm _ _

private theorem pair_weight_identity {c mu : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (t : ℝ) (x k l : Space) :
    star (globalHigh c mu chi (t,x) k)*star (globalHigh c mu chi (t,x) l) +
      (mu^2/2 : ℂ)*star (globalLow c mu chi (t,x) k)*star (globalLow c mu chi (t,x) l) =
      ((chi k : ℂ)*(chi l : ℂ)*(pairFactor c mu k l : ℂ)) *
        (phase ((omega c mu k+omega c mu l)*t)*phase (-inner ℝ (k+l) x)) := by
  have hk : (Real.sqrt (omega c mu k) : ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le k))).ne'
  have hl : (Real.sqrt (omega c mu l) : ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le l))).ne'
  have hcoef :
      (((omega c mu k : ℂ)*(omega c mu l : ℂ)+(mu^2/2 : ℂ))*
        ((chi k : ℂ)/(Real.sqrt (omega c mu k) : ℂ))*
        ((chi l : ℂ)/(Real.sqrt (omega c mu l) : ℂ))) =
      (chi k : ℂ)*(chi l : ℂ)*(pairFactor c mu k l : ℂ) := by
    unfold pairFactor
    rw [Real.sqrt_mul (show 0≤omega c mu k from Real.sqrt_nonneg _)]
    push_cast
    field_simp [hk,hl]
    <;> ring
  have hp : phase (omega c mu k*t-inner ℝ k x)*phase (omega c mu l*t-inner ℝ l x) =
      phase ((omega c mu k+omega c mu l)*t)*phase (-inner ℝ (k+l) x) := by
    rw [← phase_add,← phase_add]
    congr 1
    rw [inner_add_left]
    ring
  calc
    _ = (((omega c mu k : ℂ)*(omega c mu l : ℂ)+(mu^2/2 : ℂ))*
        ((chi k : ℂ)/(Real.sqrt (omega c mu k) : ℂ))*
        ((chi l : ℂ)/(Real.sqrt (omega c mu l) : ℂ))) *
        (phase (omega c mu k*t-inner ℝ k x)*phase (omega c mu l*t-inner ℝ l x)) := by
      simp (config := {congrConsts := false}) only [globalHigh,star_mul,star_real,conjugate_low]
      ring
    _ = _ := by rw [hcoef,hp]

private theorem embedding_pairIntegrand_ae {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar : ℝ)
    (Phi : Space → ℝ) (t : ℝ) (x : Space) :
    (pairKernelEmbedding (ActualSourceTensorIntegral.pairIntegrand
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x) : Space × Space → ℂ)
      =ᵐ[pairMeasure] fun p => cutSymbol c hbar mu Lambda chi t p *
        (Phi x : ℂ)*phase (-inner ℝ (p.1+p.2) x) := by
  let H := ActualSourceTensorIntegral.highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)
  let L := ActualSourceTensorIntegral.lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)
  let EH := pairKernelEmbedding (HilbertTensor.tmul H H)
  let EL := pairKernelEmbedding (HilbertTensor.tmul L L)
  let a : ℂ := mu^2/2
  let s : ℂ := -(prefactor c hbar : ℂ)*(Phi x : ℂ)
  have he : pairKernelEmbedding (ActualSourceTensorIntegral.pairIntegrand
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x) = s • (EH+a • EL) := by
    change pairKernelEmbedding (s • (HilbertTensor.tmul H H+a • HilbertTensor.tmul L L)) = _
    rw [map_smul,map_add,map_smul]
  rw [he]
  filter_upwards [Lp.coeFn_smul s (EH+a • EL),Lp.coeFn_add EH (a • EL),
    Lp.coeFn_smul a EL,pairKernelEmbedding_tmul H H,pairKernelEmbedding_tmul L L,
    (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (highVector_ae (Lambda := Lambda) hmu chi hchi (t,x)),
    (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (highVector_ae (Lambda := Lambda) hmu chi hchi (t,x)),
    (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (lowVector_ae (Lambda := Lambda) hmu chi hchi (t,x)),
    (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (lowVector_ae (Lambda := Lambda) hmu chi hchi (t,x))]
      with p hs ha hsm hH hL hhk hhl hlk hll
  change EH p=H p.1*H p.2 at hH
  change EL p=L p.1*L p.2 at hL
  change (s • (EH+a • EL)) p = _
  simp (config := {congrConsts := false}) only [hs,ha,hsm,hH,hL,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change s*((H p.1*H p.2)+a*(L p.1*L p.2)) = _
  change H p.1 = _ at hhk
  change H p.2 = _ at hhl
  change L p.1 = _ at hlk
  change L p.2 = _ at hll
  rw [hhk,hhl,hlk,hll]
  by_cases hk : p.1 ∈ cutBall Lambda
  · by_cases hl : p.2 ∈ cutBall Lambda
    · have hp : p ∈ pairCut Lambda := ⟨hk,hl⟩
      simp (config := {congrConsts := false}) only [Set.indicator_of_mem hk,Set.indicator_of_mem hl,
        cutSymbol,Set.indicator_of_mem hp]
      have hr : (star (globalHigh c mu chi (t,x) p.1)*star (globalHigh c mu chi (t,x) p.2)) +
          a*(star (globalLow c mu chi (t,x) p.1)*star (globalLow c mu chi (t,x) p.2)) =
        ((chi p.1 : ℂ)*(chi p.2 : ℂ)*(pairFactor c mu p.1 p.2 : ℂ))*
          (phase ((omega c mu p.1+omega c mu p.2)*t)*phase (-inner ℝ (p.1+p.2) x)) := by
        simpa (config := {congrConsts := false}) only [a,mul_assoc] using pair_weight_identity hmu chi t x p.1 p.2
      rw [hr]
      dsimp only [s,pairSymbol]
      ring
    · have hp : p ∉ pairCut Lambda := fun h => hl h.2
      simp (config := {congrConsts := false}) only [Set.indicator_of_notMem hl,cutSymbol,Set.indicator_of_notMem hp,
        mul_zero,zero_add,zero_mul]
  · have hp : p ∉ pairCut Lambda := fun h => hk h.1
    simp (config := {congrConsts := false}) only [Set.indicator_of_notMem hk,cutSymbol,Set.indicator_of_notMem hp,
      mul_zero,zero_add,zero_mul]

/-- The literal original source identity, derived from the Riesz vectors,
actual tensor integral, and scalar Fubini. No kernel-identification premise. -/
theorem pairTensor_embedding {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    pairKernelEmbedding (ActualSourceTensorIntegral.pairTensor
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) =
        sourceKernelL2 (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t := by
  let I := ActualSourceTensorIntegral.pairIntegrand
    (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t
  have hi : Integrable I := (ActualSourceTensorIntegral.integrands_integrable
    (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t).2
  have hei : Integrable (fun x => pairKernelEmbedding (I x)) :=
    pairKernelEmbedding.toContinuousLinearMap.integrable_comp hi
  apply ext_inner_left ℂ
  intro z
  let hm := pair_continuous_memLp Lambda (pairSymbol c hbar mu chi t)
    (pairSymbol_continuous hmu chi hchi hbar t)
  let S : KernelL2 := hm.toLp _
  have hS : (S : Space × Space → ℂ) =ᵐ[pairMeasure] cutSymbol c hbar mu Lambda chi t :=
    MemLp.coeFn_toLp hm
  let g : Space × Space → ℂ := fun p => star (z p)*cutSymbol c hbar mu Lambda chi t p
  have hg : Integrable g pairMeasure := (L2.integrable_inner z S).congr (by
    filter_upwards [hS] with p hp
    simp (config := {congrConsts := false}) only [g,hp,RCLike.inner_apply',starRingEnd_apply,star_mul])
  let F : Space → Space × Space → ℂ := fun x p =>
    (Phi x : ℂ)*g p*phase (-inner ℝ (p.1+p.2) x)
  have hphase : Continuous (fun q : Space × (Space × Space) =>
      phase (-inner ℝ (q.2.1+q.2.2) q.1)) := phase_continuous.comp (by fun_prop)
  have hF : Integrable (Function.uncurry F) (volume.prod pairMeasure) :=
    (hPhi.ofReal.mul_prod hg).mul_bdd hphase.aestronglyMeasurable
      (Eventually.of_forall (fun _ => le_of_eq (norm_phase _)))
  calc
    inner ℂ z (pairKernelEmbedding (ActualSourceTensorIntegral.pairTensor
        (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))
      = ∫ x, inner ℂ z (pairKernelEmbedding (I x)) := by
        change inner ℂ z (pairKernelEmbedding (∫ x, I x)) = _
        rw [← pairKernelEmbedding.integral_comp_comm I,
          ← integral_inner hei z]
    _ = ∫ x, ∫ p, F x p ∂pairMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change inner ℂ z (pairKernelEmbedding (I x)) = ∫ p, F x p ∂pairMeasure
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [embedding_pairIntegrand_ae (Lambda := Lambda) hmu chi hchi hbar Phi t x]
          with p hp
        rw [hp]
        simp (config := {congrConsts := false}) only [RCLike.inner_apply',starRingEnd_apply,star_mul,F,g]
        ring)
    _ = ∫ p, (∫ x, F x p) ∂pairMeasure := integral_integral_swap hF
    _ = ∫ p, g p*potentialFourier Phi (p.1+p.2) ∂pairMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        change (∫ x, F x p)=g p*potentialFourier Phi (p.1+p.2)
        unfold F potentialFourier
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by ring))
    _ = inner ℂ z (sourceKernelL2 (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [sourceKernelL2_ae (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t] with p hp
      rw [hp,masked_factor]
      simp (config := {congrConsts := false}) only [g,RCLike.inner_apply',starRingEnd_apply,star_mul]
      ring

/-- The actual finite-source pair tensor has the literal physical kernel
at almost every (k,l), with BOTH cutoff indicators retained. -/
theorem pairTensor_embedding_ae {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    (pairKernelEmbedding (ActualSourceTensorIntegral.pairTensor
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) : Space × Space → ℂ)
      =ᵐ[pairMeasure] maskedPairKernel c hbar mu Lambda chi Phi t := by
  rw [pairTensor_embedding (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi t]
  exact sourceKernelL2_ae (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t

/-- Exact actual-source norm-square return in physical dnu(k)dnu(l).
This conclusion is earned by the independently constructed isometry. -/
theorem pairTensor_norm_sq {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    ‖ActualSourceTensorIntegral.pairTensor (c := c) (Lambda := Lambda)
      hmu chi hchi hbar Phi t‖^2 =
        ∫ p, ‖maskedPairKernel c hbar mu Lambda chi Phi t p‖^2 ∂pairMeasure := by
  let C := ActualSourceTensorIntegral.pairTensor
    (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t
  calc
    ‖C‖^2 = ‖pairKernelEmbedding C‖^2 := by rw [pairKernelEmbedding.norm_map]
    _ = ∫ p, ‖pairKernelEmbedding C p‖^2 ∂pairMeasure := l2_norm_sq _
    _ = _ := integral_congr_ae ((pairTensor_embedding_ae (c := c) hmu hLambda chi hchi hchi01
      hbar Phi hPhi t).mono fun p hp => congrArg (fun z : ℂ => ‖z‖^2) hp)

/-- The same exact norm budget with the unit-modulus time phase removed,
and both ORIGINAL cutoffs displayed as the product integration region. -/
theorem pairTensor_norm_sq_kernel {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1)
    (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    ‖ActualSourceTensorIntegral.pairTensor (c := c) (Lambda := Lambda)
      hmu chi hchi hbar Phi t‖^2 =
        ∫ p in pairCut Lambda, ‖ActualPhysicalSourceKernel.pairKernel c hbar mu chi Phi p.1 p.2‖^2
          ∂pairMeasure := by
  rw [pairTensor_norm_sq (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi t,
    ← integral_indicator (pairCut_measurable Lambda)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    by_cases hp : p ∈ pairCut Lambda
    · simp (config := {congrConsts := false}) only [maskedPairKernel,Set.indicator_of_mem hp,pairKernelAt_norm]
    · simp [maskedPairKernel,hp])

end SixBirdsQGGR.Literature.ActualSourcePairKernel
end
