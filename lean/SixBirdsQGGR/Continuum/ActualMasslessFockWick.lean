import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualAngularStress
import SixBirdsQGGR.Continuum.ActualCompactKernelRange
import SixBirdsQGGR.Continuum.ActualMasslessHilbertTransport
import SixBirdsQGGR.Literature.ActualQuadraticFieldLaw
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! P6645 source under construction. This file implements the actual
all-source admission segment. It does NOT yet contain the common-form-domain
or improved-stress first-variation endpoint. ROOT alone compiles. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open UniformSpace
open scoped ENNReal NNReal TensorProduct InnerProductSpace Topology

namespace SixBirdsQGGR.Continuum.P6645
open SixBirdsQGGR.Literature
open ActualPhysicalSourceKernel hiding OneParticle
open ActualPhysicalModeCompression
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open ActualSourcePairKernel

local instance physicalPairComplexInstance : NormedSpace ℂ PairTensor := physicalPairComplex
local instance physicalPairModuleInstance : Module ℂ PairTensor := physicalPairModule
local instance sourceSFinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance
local instance shellSFinite : SFinite P6624.massShellMeasure := by
  delta P6624.massShellMeasure
  infer_instance

def rootEnergy (k : Space) : ℝ := Real.sqrt (2 * ‖k‖)
def weightedSource (s : P6614.SpinTwoSource) (u : Space × Space) : ℂ :=
  (P6624.pairSource s u : ℂ) /
    ((rootEnergy u.1 : ℂ) * (rootEnergy u.2 : ℂ))

private theorem total_continuous : Continuous P6624.totalMomentum := by
  apply continuous_pi
  intro i
  cases i <;> unfold P6624.totalMomentum <;> fun_prop

private theorem timelike_nonzero {u : Space × Space} (hu : u ∈ P6624.timelikePairs) :
    u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  constructor
  · intro h
    have hp : 0 < (‖u.1‖ + ‖u.2‖)^2 - ‖u.1 + u.2‖^2 := hu
    simp [h] at hp
  · intro h
    have hp : 0 < (‖u.1‖ + ‖u.2‖)^2 - ‖u.1 + u.2‖^2 := hu
    simp [h] at hp

private theorem inverse_continuousAt {u : Space × Space} (hu : u ∈ P6624.timelikePairs) :
    ContinuousAt (fun v : Space × Space => P6624.inverseMomentum (v.1+v.2) v.1) u := by
  have hD : 0 < P6624.pairDiscriminant (u.1+u.2) u.1 := by
    simpa [P6624.pairDiscriminant, P6624.timelikePairs] using hu
  have hd : ‖u.1‖ + ‖u.1+u.2-u.1‖ +
      Real.sqrt (P6624.pairDiscriminant (u.1+u.2) u.1) ≠ 0 := by
    exact (add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sqrt_pos.mpr hD)).ne'
  have hm : Continuous (fun v : Space × Space =>
      Real.sqrt (P6624.pairDiscriminant (v.1+v.2) v.1)) := by
    unfold P6624.pairDiscriminant
    fun_prop
  unfold P6624.inverseMomentum
  exact continuous_fst.continuousAt.sub
    ((((continuous_fst.norm.continuousAt).add (hm.continuousAt.div_const 2)).div
      (((continuous_fst.norm).add
        ((continuous_fst.add continuous_snd).sub continuous_fst).norm).add hm).continuousAt hd).smul
        (continuous_fst.add continuous_snd).continuousAt)

private theorem direction_continuousAt {u : Space × Space} (hu : u ∈ P6624.timelikePairs) :
    ContinuousAt P6624.relativeDirection u := by
  have hD : u.1 ∈ P6624.fiber (u.1+u.2) := by
    simpa [P6624.fiber, P6624.pairDiscriminant, P6624.timelikePairs] using hu
  have hz : P6624.inverseMomentum (u.1+u.2) u.1 ≠ 0 := by
    simpa [P6624.punctured] using P6624.inverse_mem_punctured (u.1+u.2) u.1 hD
  unfold P6624.relativeDirection
  exact ((inverse_continuousAt hu).norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul
    (inverse_continuousAt hu)

private theorem rootEnergy_continuous : Continuous rootEnergy := by
  unfold rootEnergy
  fun_prop
private theorem rootEnergy_pos {k : Space} (hk : k ≠ 0) : 0 < rootEnergy k :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (norm_pos_iff.mpr hk))
private theorem rootEnergy_nonneg (k : Space) : 0 ≤ rootEnergy k := Real.sqrt_nonneg _
private theorem rootEnergy_sq (k : Space) : rootEnergy k ^ 2 = 2*‖k‖ :=
  Real.sq_sqrt (by positivity)
private theorem rootEnergy_norm (k : Space) : ‖(rootEnergy k : ℂ)‖ = rootEnergy k := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rootEnergy_nonneg k)]

theorem weightedSource_continuous (s : P6614.SpinTwoSource) : Continuous (weightedSource s) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u ∈ P6624.timelikePairs
  · have hY : Continuous P6624.angularY := by delta P6624.angularY; fun_prop
    have hF : ContinuousAt (P6624.pairSource s) u := by
      unfold P6624.pairSource
      exact (continuousAt_const.mul (s.smooth.continuous.comp total_continuous).continuousAt).mul
        (hY.continuousAt.comp (direction_continuousAt hu))
    have hk := timelike_nonzero hu
    have hden : (rootEnergy u.1 : ℂ) * (rootEnergy u.2 : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (rootEnergy_pos hk.1).ne'
      · exact_mod_cast (rootEnergy_pos hk.2).ne'
    unfold weightedSource
    exact (Complex.continuous_ofReal.continuousAt.comp hF).div
      (((Complex.continuous_ofReal.comp rootEnergy_continuous).comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp rootEnergy_continuous).comp continuous_snd)).continuousAt hden
  · have hp : P6624.totalMomentum u ∉ tsupport s.chi := by
      intro hp
      exact hu ((P6624.pair_timelike_iff_total_future u).mpr
        (P6624.same_source_support_future s hp))
    have ho : IsOpen {v : Space × Space | P6624.totalMomentum v ∉ tsupport s.chi} :=
      (isClosed_tsupport s.chi).isOpen_compl.preimage total_continuous
    have he : weightedSource s =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [ho.mem_nhds hp] with v hv
      simp [weightedSource, P6624.pairSource, image_eq_zero_of_notMem_tsupport hv]
    exact continuousAt_const.congr_of_eventuallyEq he

private theorem weightedSource_cut_exists (s : P6614.SpinTwoSource) :
    ∃ Lambda : ℝ, 0 ≤ Lambda ∧ Function.support (weightedSource s) ⊆
      cutBall Lambda ×ˢ cutBall Lambda := by
  obtain ⟨B, hB⟩ := s.compact.exists_bound_of_continuousOn
    (continuous_apply (none : P6614.Index)).continuousOn
  refine ⟨|B|+1, by positivity, ?_⟩
  intro u hu
  have hc : s.chi (P6624.totalMomentum u) ≠ 0 := by
    intro hc
    exact hu (by simp [weightedSource, P6624.pairSource, hc])
  have hb := hB (P6624.totalMomentum u) (subset_tsupport s.chi hc)
  have hb' : ‖u.1‖ + ‖u.2‖ ≤ B := by
    simpa only [P6624.totalMomentum, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hb
  constructor <;> change dist _ 0 ≤ 2*(|B|+1) <;> rw [dist_zero_right]
  · nlinarith [norm_nonneg u.2, le_abs_self B, abs_nonneg B]
  · nlinarith [norm_nonneg u.1, le_abs_self B, abs_nonneg B]

def sourceCut (s : P6614.SpinTwoSource) : ℝ := Classical.choose (weightedSource_cut_exists s)
private theorem sourceCut_nonneg (s : P6614.SpinTwoSource) : 0 ≤ sourceCut s :=
  (Classical.choose_spec (weightedSource_cut_exists s)).1
private theorem sourceCut_support (s : P6614.SpinTwoSource) :
    Function.support (weightedSource s) ⊆ cutBall (sourceCut s) ×ˢ cutBall (sourceCut s) :=
  (Classical.choose_spec (weightedSource_cut_exists s)).2

private theorem source_mask (s : P6614.SpinTwoSource) :
    (cutBall (sourceCut s) ×ˢ cutBall (sourceCut s)).indicator (weightedSource s) = weightedSource s := by
  funext u
  by_cases hu : u ∈ cutBall (sourceCut s) ×ˢ cutBall (sourceCut s)
  · exact Set.indicator_of_mem hu _
  · rw [Set.indicator_of_notMem hu]
    have hz : weightedSource s u = 0 := by
      by_contra hc
      exact hu (sourceCut_support s hc)
    exact hz.symm

theorem weightedSource_memLp (s : P6614.SpinTwoSource) : MemLp (weightedSource s) 2 pairMeasure := by
  rw [← source_mask s]
  exact P6638.compact_kernel_memLp (sourceCut s) (sourceCut_nonneg s)
    (weightedSource s) (weightedSource_continuous s)

def sourceKernel (s : P6614.SpinTwoSource) : KernelL2 :=
  (weightedSource_memLp s).toLp (weightedSource s)
theorem sourceKernel_ae (s : P6614.SpinTwoSource) :
    (sourceKernel s : Space × Space → ℂ) =ᵐ[pairMeasure] weightedSource s :=
  MemLp.coeFn_toLp (weightedSource_memLp s)

private theorem sourceTensor_exists (s : P6614.SpinTwoSource) :
    ∃ C : PairTensor, pairKernelEmbedding C = sourceKernel s := by
  obtain ⟨C, _, hC⟩ := P6638.compact_kernel_tensor_witness (sourceCut s)
    (sourceCut_nonneg s) (weightedSource s) (weightedSource_continuous s)
  refine ⟨C, ?_⟩
  apply Lp.ext
  filter_upwards [hC, sourceKernel_ae s] with u h0 h1
  rw [h0, h1, source_mask]

def sourceTensor (s : P6614.SpinTwoSource) : PairTensor := Classical.choose (sourceTensor_exists s)
theorem sourceTensor_kernel (s : P6614.SpinTwoSource) :
    pairKernelEmbedding (sourceTensor s) = sourceKernel s :=
  Classical.choose_spec (sourceTensor_exists s)
theorem sourceTensor_kernel_ae (s : P6614.SpinTwoSource) :
    (pairKernelEmbedding (sourceTensor s) : Space × Space → ℂ) =ᵐ[pairMeasure] weightedSource s := by
  rw [sourceTensor_kernel]
  exact sourceKernel_ae s

private theorem total_swap (u : Space × Space) :
    P6624.totalMomentum u.swap = P6624.totalMomentum u := by
  ext i
  cases i <;> simp [P6624.totalMomentum, add_comm]

private theorem inverse_swap {u : Space × Space} (hu : u ∈ P6624.timelikePairs) :
    P6624.inverseMomentum (u.2+u.1) u.2 = -P6624.inverseMomentum (u.1+u.2) u.1 := by
  have hD : 0 < (‖u.1‖+‖u.2‖)^2 - ‖u.1+u.2‖^2 := hu
  have hd : ‖u.1‖+‖u.2‖+Real.sqrt ((‖u.1‖+‖u.2‖)^2-‖u.1+u.2‖^2) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sqrt_pos.mpr hD)).ne'
  rw [add_comm u.2 u.1]
  unfold P6624.inverseMomentum P6624.pairDiscriminant
  simp only [add_sub_cancel_left, add_sub_cancel_right, add_comm ‖u.2‖ ‖u.1‖]
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
    smul_eq_mul]
  field_simp [hd] <;> ring

private theorem direction_swap {u : Space × Space} (hu : u ∈ P6624.timelikePairs) :
    P6624.relativeDirection u.swap = -P6624.relativeDirection u := by
  dsimp only [P6624.relativeDirection, Prod.swap]
  rw [inverse_swap hu, norm_neg, smul_neg]

theorem weightedSource_swap (s : P6614.SpinTwoSource) (u : Space × Space) :
    weightedSource s u.swap = weightedSource s u := by
  by_cases hu : u ∈ P6624.timelikePairs
  · unfold weightedSource P6624.pairSource
    rw [total_swap, direction_swap hu]
    have hy : P6624.angularY (-P6624.relativeDirection u) =
        P6624.angularY (P6624.relativeDirection u) := by
      delta P6624.angularY
      simp
    rw [hy]
    dsimp only [Prod.swap]
    rw [mul_comm (rootEnergy u.2 : ℂ) (rootEnergy u.1 : ℂ)]
  · have hu' : u.swap ∉ P6624.timelikePairs := by
      simpa [P6624.timelikePairs, add_comm] using hu
    simp [weightedSource, P6624.pairSource,
      P6624.same_source_zero_off_timelike s hu, P6624.same_source_zero_off_timelike s hu']

private def swapKernel : KernelL2 →ₗᵢ[ℂ] KernelL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap
    (show MeasurePreserving Prod.swap pairMeasure pairMeasure from Measure.measurePreserving_swap)
private theorem swapKernel_ae (f : KernelL2) :
    (swapKernel f : Space × Space → ℂ) =ᵐ[pairMeasure] fun u => f u.swap :=
  Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap

private theorem embedding_flip :
    pairKernelEmbedding.toContinuousLinearMap.comp
      (HilbertTensor.comm : PairTensor ≃ₗᵢ[ℂ] PairTensor).toLinearIsometry.toContinuousLinearMap =
      swapKernel.toContinuousLinearMap.comp pairKernelEmbedding.toContinuousLinearMap := by
  apply ActualQuadraticFieldLaw.tensor_ext
  intro f g
  change pairKernelEmbedding (HilbertTensor.comm (HilbertTensor.tmul f g)) =
    swapKernel (pairKernelEmbedding (HilbertTensor.tmul f g))
  rw [HilbertTensor.comm_tmul]
  apply Lp.ext
  filter_upwards [pairKernelEmbedding_tmul g f,
    swapKernel_ae (pairKernelEmbedding (HilbertTensor.tmul f g)),
    (show MeasurePreserving Prod.swap pairMeasure pairMeasure from Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      (pairKernelEmbedding_tmul f g)] with u h0 h1 h2
  calc
    (pairKernelEmbedding (HilbertTensor.tmul g f)) u = g u.1*f u.2 := h0
    _ = f u.swap.1*g u.swap.2 := by dsimp only [Prod.swap]; ring
    _ = (pairKernelEmbedding (HilbertTensor.tmul f g)) u.swap := h2.symm
    _ = swapKernel (pairKernelEmbedding (HilbertTensor.tmul f g)) u := h1.symm

theorem sourceTensor_symmetric (s : P6614.SpinTwoSource) :
    (HilbertTensor.comm : PairTensor ≃ₗᵢ[ℂ] PairTensor) (sourceTensor s) = sourceTensor s := by
  apply pairKernelEmbedding.injective
  have he := congrArg (fun L : PairTensor →L[ℂ] KernelL2 => L (sourceTensor s)) embedding_flip
  change pairKernelEmbedding (HilbertTensor.comm (sourceTensor s)) =
    swapKernel (pairKernelEmbedding (sourceTensor s)) at he
  rw [he]
  simp only [sourceTensor_kernel]
  apply Lp.ext
  filter_upwards [swapKernel_ae (sourceKernel s), sourceKernel_ae s,
    (show MeasurePreserving Prod.swap pairMeasure pairMeasure from Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      (sourceKernel_ae s)] with u h0 h1 h2
  rw [h0, h2, h1, weightedSource_swap]

private def pairWeight (u : Space × Space) : ℝ≥0 :=
  P6642.energyWeight u.1 * P6642.energyWeight u.2
private theorem energy_coe (k : Space) : (P6642.energyWeight k : ℝ) = 2*‖k‖ := by
  simp [P6642.energyWeight]
private theorem pairWeight_measurable : Measurable pairWeight := by
  unfold pairWeight P6642.energyWeight
  fun_prop

private theorem pair_measure_change : pairMeasure =
    (P6624.massShellMeasure.prod P6624.massShellMeasure).withDensity
      (fun u => (pairWeight u : ℝ≥0∞)) := by
  have hm : pairMeasure =
      (P6624.massShellMeasure.withDensity (fun k => (P6642.energyWeight k : ℝ≥0∞))).prod
        (P6624.massShellMeasure.withDensity (fun k => (P6642.energyWeight k : ℝ≥0∞))) := by
    simp only [P6642.massless_withDensity_energyWeight, pairMeasure]
  rw [hm, prod_withDensity (by unfold P6642.energyWeight; fun_prop)
    (by unfold P6642.energyWeight; fun_prop)]
  congr 1

private theorem pair_zero_first (s : P6614.SpinTwoSource) (p : Space) :
    P6624.pairSource s (0,p) = 0 := by
  have h : (0,p) ∉ P6624.timelikePairs := by simp [P6624.timelikePairs]
  simp [P6624.pairSource, P6624.same_source_zero_off_timelike s h]
private theorem pair_zero_second (s : P6614.SpinTwoSource) (k : Space) :
    P6624.pairSource s (k,0) = 0 := by
  have h : (k,0) ∉ P6624.timelikePairs := by simp [P6624.timelikePairs]
  simp [P6624.pairSource, P6624.same_source_zero_off_timelike s h]

private theorem weighted_norm_identity (s : P6614.SpinTwoSource) (u : Space × Space) :
    pairWeight u • ‖weightedSource s u‖^2 = P6624.normKernel s u := by
  by_cases hk : u.1 = 0
  · have hu : u = (0,u.2) := Prod.ext hk rfl
    rw [hu]
    simp [weightedSource, pairWeight, P6642.energyWeight,
      P6624.normKernel, pair_zero_first]
  by_cases hp : u.2 = 0
  · have hu : u = (u.1,0) := Prod.ext rfl hp
    rw [hu]
    simp [weightedSource, pairWeight, P6642.energyWeight,
      P6624.normKernel, pair_zero_second]
  have hk' : ‖u.1‖ ≠ 0 := (norm_pos_iff.mpr hk).ne'
  have hp' : ‖u.2‖ ≠ 0 := (norm_pos_iff.mpr hp).ne'
  simp only [weightedSource, norm_div, norm_mul, div_pow, mul_pow,
    rootEnergy_norm, rootEnergy_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    NNReal.smul_def, smul_eq_mul, pairWeight, NNReal.coe_mul, energy_coe, P6624.normKernel]
  field_simp [hk', hp'] <;> ring

private theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at h
  simpa (config := {congrConsts := false}) only
    [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

theorem sourceKernel_norm (s : P6614.SpinTwoSource) : ‖sourceKernel s‖ = 1 := by
  have hs : ‖sourceKernel s‖^2 = 1 := by
    calc
      ‖sourceKernel s‖^2 = ∫ u, ‖sourceKernel s u‖^2 ∂pairMeasure := l2_norm_sq _
      _ = ∫ u, ‖weightedSource s u‖^2 ∂pairMeasure := by
        apply integral_congr_ae
        filter_upwards [sourceKernel_ae s] with u hu
        rw [hu]
      _ = ∫ u, pairWeight u • ‖weightedSource s u‖^2
          ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
        rw [pair_measure_change, integral_withDensity_eq_integral_smul pairWeight_measurable]
      _ = ∫ u, P6624.normKernel s u
          ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (weighted_norm_identity s)
      _ = 1 := P6628.actual_pair_norm_one s
  nlinarith [norm_nonneg (sourceKernel s)]

theorem sourceTensor_norm (s : P6614.SpinTwoSource) : ‖sourceTensor s‖ = 1 := by
  rw [← pairKernelEmbedding.norm_map, sourceTensor_kernel, sourceKernel_norm]

/- The only carrier transport needed here is degree two, with its
literal scalar final factor. No all-n Fock unitary is constructed. -/
private def scalarRight : (OneParticle ⊗[ℂ] ℂ) ≃ₗᵢ[ℂ] OneParticle :=
  (TensorProduct.commIsometry ℂ OneParticle ℂ).trans (TensorProduct.lidIsometry ℂ OneParticle)

private theorem scalarRight_symm (f : OneParticle) : scalarRight.symm f = f ⊗ₜ[ℂ] (1 : ℂ) := by
  simp [scalarRight, TensorProduct.lidIsometry_symm_apply]

def pairToPowerTwo : PairTensor ≃ₗᵢ[ℂ] CompletedPower 2 :=
  HilbertTensor.completeEquiv
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ OneParticle) scalarRight.symm)

private theorem pairToPowerTwo_tmul (f g : OneParticle) :
    pairToPowerTwo (HilbertTensor.tmul f g) = completePure 2 ![f,g] := by
  rw [HilbertTensor.tmul_apply, pairToPowerTwo, HilbertTensor.completeEquiv_coe]
  change (↑(show Power 2 from f ⊗ₜ[ℂ] scalarRight.symm g) : CompletedPower 2) = _
  rw [scalarRight_symm]
  rfl

private theorem permutation_two (sigma : Equiv.Perm (Fin 2)) :
    sigma = Equiv.refl (Fin 2) ∨ sigma = Equiv.swap 0 1 := by
  by_cases h : sigma 0 = 0
  · left
    have h1 : sigma 1 = 1 := by
      have hn : sigma 1 ≠ 0 := fun hc => (by decide : (1 : Fin 2) ≠ 0)
        (sigma.injective (hc.trans h.symm))
      apply Fin.ext
      have hb := (sigma 1).isLt
      have hz : (sigma 1).val ≠ 0 := fun hc => hn (Fin.ext hc)
      omega
    ext i
    fin_cases i <;> simp [h, h1]
  · right
    have h0 : sigma 0 = 1 := by
      apply Fin.ext
      have hb := (sigma 0).isLt
      have hz : (sigma 0).val ≠ 0 := fun hc => h (Fin.ext hc)
      omega
    have h1 : sigma 1 = 0 := by
      have hn : sigma 1 ≠ 1 := fun hc => (by decide : (1 : Fin 2) ≠ 0)
        (sigma.injective (hc.trans h0.symm))
      apply Fin.ext
      have hb := (sigma 1).isLt
      have hz : (sigma 1).val ≠ 1 := fun hc => hn (Fin.ext hc)
      omega
    ext i
    fin_cases i <;> simp [h0, h1]

private theorem symTensor_two (f g : OneParticle) :
    symTensor 2 ![f,g] = (1/2 : ℂ) • (completePure 2 ![f,g] + completePure 2 ![g,f]) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap 0 1} := by
    ext sigma
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact permutation_two sigma
  have hn : Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    norm_num at h0
  have hnot : Equiv.refl (Fin 2) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    simpa only [Finset.mem_singleton] using hn
  have hswap : (fun i : Fin 2 => (![f,g] : Fin 2 → OneParticle) (Equiv.swap 0 1 i)) = ![g,f] := by
    funext i
    fin_cases i <;> simp
  rw [symTensor, hu, Finset.sum_insert hnot, Finset.sum_singleton]
  change (1/(Nat.factorial 2 : ℂ)) •
      (completePure 2 ![f,g] + completePure 2
        (fun i => (![f,g] : Fin 2 → OneParticle) (Equiv.swap 0 1 i))) = _
  rw [hswap]
  norm_num

private def pairSymmetrized : PairTensor →L[ℂ] CompletedPower 2 :=
  (1/2 : ℂ) • (pairToPowerTwo.toLinearIsometry.toContinuousLinearMap +
    pairToPowerTwo.toLinearIsometry.toContinuousLinearMap.comp
      (HilbertTensor.comm : PairTensor ≃ₗᵢ[ℂ] PairTensor).toLinearIsometry.toContinuousLinearMap)

private theorem pairSymmetrized_tmul (f g : OneParticle) :
    pairSymmetrized (HilbertTensor.tmul f g) = symTensor 2 ![f,g] := by
  change (1/2 : ℂ) • (pairToPowerTwo (HilbertTensor.tmul f g)+
    pairToPowerTwo (HilbertTensor.comm (HilbertTensor.tmul f g))) = symTensor 2 ![f,g]
  simp only [HilbertTensor.comm_tmul, pairToPowerTwo_tmul, symTensor_two]

private theorem pairSymmetrized_mem (C : PairTensor) :
    pairSymmetrized C ∈ symmetricPower 2 := by
  have hc : IsClosed {C : PairTensor | pairSymmetrized C ∈ symmetricPower 2} :=
    (Submodule.isClosed_topologicalClosure _).preimage pairSymmetrized.continuous
  induction C using Completion.induction_on with
  | hp => exact hc
  | ih C =>
    induction C using TensorProduct.induction_on with
    | zero => simpa only [Completion.coe_zero, map_zero] using (symmetricPower 2).zero_mem
    | add x y hx hy =>
      simpa only [Completion.coe_add, map_add] using (symmetricPower 2).add_mem hx hy
    | tmul f g =>
      change pairSymmetrized (HilbertTensor.tmul f g) ∈ _
      rw [pairSymmetrized_tmul]
      exact symTensor_mem 2 ![f,g]

private theorem sourceTensor_power_mem (s : P6614.SpinTwoSource) :
    pairToPowerTwo (sourceTensor s) ∈ symmetricPower 2 := by
  have he : pairSymmetrized (sourceTensor s) = pairToPowerTwo (sourceTensor s) := by
    change (1/2 : ℂ) • (pairToPowerTwo (sourceTensor s)+
      pairToPowerTwo (HilbertTensor.comm (sourceTensor s))) = _
    rw [sourceTensor_symmetric, ← two_smul ℂ _, smul_smul]
    norm_num
  rw [← he]
  exact pairSymmetrized_mem _

def sourceDegreeTwo (s : P6614.SpinTwoSource) : symmetricPower 2 :=
  ⟨pairToPowerTwo (sourceTensor s), sourceTensor_power_mem s⟩

theorem sourceDegreeTwo_kernel (s : P6614.SpinTwoSource) :
    pairKernelEmbedding (pairToPowerTwo.symm (sourceDegreeTwo s : CompletedPower 2)) = sourceKernel s := by
  change pairKernelEmbedding (pairToPowerTwo.symm (pairToPowerTwo (sourceTensor s))) = _
  rw [pairToPowerTwo.symm_apply_apply, sourceTensor_kernel]

theorem sourceDegreeTwo_kernel_ae (s : P6614.SpinTwoSource) :
    (pairKernelEmbedding (pairToPowerTwo.symm (sourceDegreeTwo s : CompletedPower 2)) :
      Space × Space → ℂ) =ᵐ[pairMeasure] weightedSource s := by
  rw [sourceDegreeTwo_kernel]
  exact sourceKernel_ae s

theorem sourceDegreeTwo_norm (s : P6614.SpinTwoSource) : ‖sourceDegreeTwo s‖ = 1 := by
  change ‖pairToPowerTwo (sourceTensor s)‖ = 1
  rw [pairToPowerTwo.norm_map, sourceTensor_norm]

def vacuumDegree : symmetricPower 0 :=
  ActualQuadraticFieldLaw.symVector (fun i : Fin 0 => Fin.elim0 i)

private theorem create_twice_vacuum (f g : OneParticle) :
    createDegree 1 f (createDegree 0 g vacuumDegree) =
      (Real.sqrt 2 : ℂ) • ActualQuadraticFieldLaw.symVector ![f,g] := by
  unfold vacuumDegree
  rw [ActualQuadraticFieldLaw.create_sym 0 g]
  norm_num only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [ActualQuadraticFieldLaw.create_sym 1 f]
  have hv : Fin.cons f (Fin.cons g (fun i : Fin 0 => Fin.elim0 i)) = ![f,g] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  norm_num

private theorem symmetric_pair_inner (s : P6614.SpinTwoSource) (f g : OneParticle) :
    inner ℂ (ActualQuadraticFieldLaw.symVector ![f,g]) (sourceDegreeTwo s) =
      inner ℂ (HilbertTensor.tmul f g) (sourceTensor s) := by
  have hp : (symmetricPower 2).orthogonalProjection (completePure 2 ![f,g]) =
      ActualQuadraticFieldLaw.symVector ![f,g] := by
    apply Subtype.ext
    exact project_completePure 2 ![f,g]
  calc
    inner ℂ (ActualQuadraticFieldLaw.symVector ![f,g]) (sourceDegreeTwo s) =
        inner ℂ ((symmetricPower 2).orthogonalProjection (completePure 2 ![f,g]))
          (sourceDegreeTwo s) :=
      congrArg (fun z : symmetricPower 2 => inner ℂ z (sourceDegreeTwo s)) hp.symm
    _ = inner ℂ (completePure 2 ![f,g]) (sourceDegreeTwo s : CompletedPower 2) :=
      Submodule.inner_orthogonalProjection_eq_of_mem_right
        (K := symmetricPower 2) (sourceDegreeTwo s) (completePure 2 ![f,g])
    _ = inner ℂ (pairToPowerTwo (HilbertTensor.tmul f g))
        (pairToPowerTwo (sourceTensor s)) :=
      congrArg (fun z : CompletedPower 2 => inner ℂ z (pairToPowerTwo (sourceTensor s)))
        (pairToPowerTwo_tmul f g).symm
    _ = inner ℂ (HilbertTensor.tmul f g) (sourceTensor s) :=
      pairToPowerTwo.inner_map_map _ _

private theorem pair_inner_kernel (s : P6614.SpinTwoSource) (f g : OneParticle) :
    inner ℂ (HilbertTensor.tmul f g) (sourceTensor s) =
      ∫ u : Space × Space, star (f u.1) * star (g u.2) * weightedSource s u ∂pairMeasure := by
  rw [← pairKernelEmbedding.inner_map_map (HilbertTensor.tmul f g) (sourceTensor s), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pairKernelEmbedding_tmul f g, sourceTensor_kernel_ae s] with u h0 h1
  simp only [h0, h1, RCLike.inner_apply', starRingEnd_apply, star_mul'] <;> ring

/-- Genuine degree-adjoint vacuum contraction on the actual original
normalized source vector; no contraction or CCR field is assumed. The
annihilator order is displayed explicitly. -/
theorem sourceDegreeTwo_vacuum_contraction (s : P6614.SpinTwoSource) (f g : OneParticle) :
    inner ℂ vacuumDegree (annihilateDegree 0 g (annihilateDegree 1 f (sourceDegreeTwo s))) =
      (Real.sqrt 2 : ℂ) *
        ∫ u : Space × Space, star (f u.1) * star (g u.2) * weightedSource s u ∂pairMeasure := by
  change inner ℂ vacuumDegree
    ((createDegree 0 g).adjoint ((createDegree 1 f).adjoint (sourceDegreeTwo s))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    create_twice_vacuum, inner_smul_left]
  simp only [starRingEnd_apply, Complex.conj_ofReal]
  rw [symmetric_pair_inner, pair_inner_kernel]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem physical_pair_source_memLp (s : P6614.SpinTwoSource) :
    MemLp (fun u : Space × Space => (P6624.pairSource s u : ℂ)) 2
      (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  have hm : StronglyMeasurable (fun u : Space × Space => (P6624.pairSource s u : ℂ)) := by
    apply Measurable.stronglyMeasurable
    unfold P6624.pairSource P6624.relativeDirection
      P6624.inverseMomentum P6624.pairDiscriminant
    delta P6624.angularY
    have hchi := s.smooth.continuous.measurable.comp total_continuous.measurable
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, P6624.normKernel] using
    P6628.actual_pair_norm_integrable s

private theorem physical_pure_memLp (f g : P6642.MasslessL2) :
    MemLp (fun u : Space × Space => f u.1 * g u.2) 2
      (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  have hm : StronglyMeasurable (fun u : Space × Space => f u.1 * g u.2) :=
    ((Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  simpa only [norm_mul, mul_pow] using hf.mul_prod hg

theorem physical_contraction_integrable (s : P6614.SpinTwoSource) (f g : P6642.MasslessL2) :
    Integrable (fun u : Space × Space => star (f u.1) * star (g u.2) *
      (P6624.pairSource s u : ℂ)) (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  let a := (physical_pure_memLp f g).toLp (fun u : Space × Space => f u.1*g u.2)
  let b := (physical_pair_source_memLp s).toLp (fun u : Space × Space => (P6624.pairSource s u : ℂ))
  apply (L2.integrable_inner a b).congr
  filter_upwards [MemLp.coeFn_toLp (physical_pure_memLp f g),
    MemLp.coeFn_toLp (physical_pair_source_memLp s)] with u ha hb
  simp only [RCLike.inner_apply', starRingEnd_apply]
  dsimp only [a,b]
  rw [ha,hb]
  simp only [star_mul'] <;> ring

private theorem weighted_contraction_identity (s : P6614.SpinTwoSource)
    (f g : Space → ℂ) (u : Space × Space) :
    pairWeight u • (star (f u.1/(rootEnergy u.1 : ℂ)) *
      star (g u.2/(rootEnergy u.2 : ℂ)) * weightedSource s u) =
        star (f u.1)*star (g u.2)*(P6624.pairSource s u : ℂ) := by
  by_cases hk : u.1 = 0
  · have hu : u = (0,u.2) := Prod.ext hk rfl
    rw [hu]
    simp [weightedSource, pair_zero_first, pairWeight, P6642.energyWeight]
  by_cases hp : u.2 = 0
  · have hu : u = (u.1,0) := Prod.ext rfl hp
    rw [hu]
    simp [weightedSource, pair_zero_second, pairWeight, P6642.energyWeight]
  have hqk : (rootEnergy u.1 : ℂ) ≠ 0 := by exact_mod_cast (rootEnergy_pos hk).ne'
  have hqp : (rootEnergy u.2 : ℂ) ≠ 0 := by exact_mod_cast (rootEnergy_pos hp).ne'
  have hqksq : (rootEnergy u.1 : ℂ)^2 = ((2*‖u.1‖ : ℝ) : ℂ) := by
    exact_mod_cast rootEnergy_sq u.1
  have hqpsq : (rootEnergy u.2 : ℂ)^2 = ((2*‖u.2‖ : ℝ) : ℂ) := by
    exact_mod_cast rootEnergy_sq u.2
  push_cast at hqksq hqpsq
  simp only [NNReal.smul_def, Complex.real_smul, pairWeight, NNReal.coe_mul,
    energy_coe, Complex.ofReal_mul, weightedSource, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Complex.ofReal_ofNat]
  rw [← hqksq, ← hqpsq]
  field_simp [hqk, hqp] <;> ring

/-- The SAME actual degree-two vector and actual annihilators return to
the original massless product measure, for EVERY physical L2 test pair. -/
theorem sourceDegreeTwo_massless_contraction (s : P6614.SpinTwoSource)
    (f g : P6642.MasslessL2) :
    inner ℂ vacuumDegree
      (annihilateDegree 0 (P6642.masslessHilbertTransport g)
        (annihilateDegree 1 (P6642.masslessHilbertTransport f) (sourceDegreeTwo s))) =
      (Real.sqrt 2 : ℂ) *
        ∫ u : Space × Space, star (f u.1)*star (g u.2)*(P6624.pairSource s u : ℂ)
          ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
  rw [sourceDegreeTwo_vacuum_contraction]
  congr 1
  calc
    (∫ u : Space × Space, star (P6642.masslessHilbertTransport f u.1) *
      star (P6642.masslessHilbertTransport g u.2) * weightedSource s u ∂pairMeasure) =
        ∫ u : Space × Space, star (f u.1/(rootEnergy u.1 : ℂ)) *
          star (g u.2/(rootEnergy u.2 : ℂ)) * weightedSource s u ∂pairMeasure := by
      apply integral_congr_ae
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
          (P6642.masslessHilbertTransport_ae f),
        (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
          (P6642.masslessHilbertTransport_ae g)] with u hf hg
      rw [hf, hg]
      rfl
    _ = ∫ u : Space × Space, pairWeight u • (star (f u.1/(rootEnergy u.1 : ℂ)) *
          star (g u.2/(rootEnergy u.2 : ℂ)) * weightedSource s u)
          ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
      rw [pair_measure_change, integral_withDensity_eq_integral_smul pairWeight_measurable]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (weighted_contraction_identity s f g)

/-- Weak one-annihilator return against every actual one-particle vacuum
creation. This is the SAME adjoint contraction, retained for compact-form
stabilization without a higher-degree kernel realization. -/
theorem sourceDegreeTwo_one_annihilator_pairing (s : P6614.SpinTwoSource)
    (f g : OneParticle) :
    inner ℂ (createDegree 0 g vacuumDegree) (annihilateDegree 1 f (sourceDegreeTwo s)) =
      (Real.sqrt 2 : ℂ) *
        ∫ u : Space × Space, star (f u.1)*star (g u.2)*weightedSource s u ∂pairMeasure := by
  calc
    _ = inner ℂ vacuumDegree
        (annihilateDegree 0 g (annihilateDegree 1 f (sourceDegreeTwo s))) :=
      (ContinuousLinearMap.adjoint_inner_right (createDegree 0 g) vacuumDegree _).symm
    _ = _ := sourceDegreeTwo_vacuum_contraction s f g

theorem sourceDegreeTwo_massless_one_annihilator_pairing (s : P6614.SpinTwoSource)
    (f g : P6642.MasslessL2) :
    inner ℂ (createDegree 0 (P6642.masslessHilbertTransport g) vacuumDegree)
      (annihilateDegree 1 (P6642.masslessHilbertTransport f) (sourceDegreeTwo s)) =
      (Real.sqrt 2 : ℂ) *
        ∫ u : Space × Space, star (f u.1)*star (g u.2)*(P6624.pairSource s u : ℂ)
          ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
  calc
    _ = inner ℂ vacuumDegree
        (annihilateDegree 0 (P6642.masslessHilbertTransport g)
          (annihilateDegree 1 (P6642.masslessHilbertTransport f) (sourceDegreeTwo s))) :=
      (ContinuousLinearMap.adjoint_inner_right
        (createDegree 0 (P6642.masslessHilbertTransport g)) vacuumDegree _).symm
    _ = _ := sourceDegreeTwo_massless_contraction s f g

end SixBirdsQGGR.Continuum.P6645

end
