import SixBirdsQGGR.Literature.ActualPhysicalModeCompression
import SixBirdsQGGR.Literature.DimensionIndependentPhysicalSectors
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.Ascoli

/-! P6391. Actual fixed-regulator source operators and Hilbert pair tensor.
SOURCE CANDIDATE: ROOT alone compiles and integrates. No formal credit.
The profiles are represented by Riesz, not by a supplied source dictionary.
Compact-open continuity on the compact momentum ball earns norm continuity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology InnerProductSpace TensorProduct
open MeasureTheory Set Filter

namespace SixBirdsQGGR.Literature.ActualSourceTensorIntegral
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open DimensionIndependentPhysicalSectors

abbrev Cut (Lambda : ℝ) := cutBall Lambda
instance cutCompactSpace (Lambda : ℝ) : CompactSpace (Cut Lambda) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space) (2*Lambda))
def cutSubtypeMeasure (Lambda : ℝ) : Measure (Cut Lambda) :=
  momentumMeasure.comap Subtype.val

private theorem mode_subtype_integrable (Lambda : ℝ) (e : OneParticle) :
    Integrable (fun k : Cut Lambda => e k) (cutSubtypeMeasure Lambda) := by
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
    (cut_mode_integrable Lambda e)

private theorem mode_subtype_ae {Lambda : ℝ} {p : Space → Prop}
    (hp : ∀ᵐ k ∂momentumMeasure, p k) :
    ∀ᵐ k : Cut Lambda ∂cutSubtypeMeasure Lambda, p k := by
  exact (ae_restrict_iff_subtype measurableSet_closedBall).mp
    (ae_restrict_of_ae hp)

/-- A continuous cutoff weight acts on the actual momentum L2 space. -/
def weightEval (Lambda : ℝ) (w : C(Cut Lambda, ℂ)) (e : OneParticle) : ℂ :=
  ∫ k : Cut Lambda, w k * e k ∂cutSubtypeMeasure Lambda

theorem weightEval_integrable (Lambda : ℝ) (w : C(Cut Lambda, ℂ))
    (e : OneParticle) :
    Integrable (fun k : Cut Lambda => w k * e k) (cutSubtypeMeasure Lambda) := by
  have hi := (mode_subtype_integrable Lambda e).mul_bdd w.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun k => w.norm_coe_le_norm k))
  simpa only [mul_comm] using hi

theorem weightEval_bound (Lambda : ℝ) (w : C(Cut Lambda, ℂ)) (e : OneParticle) :
    ‖weightEval Lambda w e‖ ≤ rootCutMass Lambda * ‖w‖ * ‖e‖ := by
  have he := mode_subtype_integrable Lambda e
  have hw := weightEval_integrable Lambda w e
  calc
    _ ≤ ∫ k : Cut Lambda, ‖w k * e k‖ ∂cutSubtypeMeasure Lambda :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ k : Cut Lambda, ‖w‖ * ‖e k‖ ∂cutSubtypeMeasure Lambda := by
      apply integral_mono hw.norm (he.norm.const_mul _)
      intro k
      simpa only [norm_mul] using
        mul_le_mul_of_nonneg_right (w.norm_coe_le_norm k) (norm_nonneg (e k))
    _ = ‖w‖ * cutL1 Lambda e := by
      rw [integral_const_mul]
      congr 1
      exact integral_subtype_comap measurableSet_closedBall (fun k : Space => ‖e k‖)
    _ ≤ ‖w‖ * (‖e‖ * rootCutMass Lambda) :=
      mul_le_mul_of_nonneg_left (cutL1_le Lambda e) (norm_nonneg w)
    _ = _ := by ring

private def weightLinear (Lambda : ℝ) :
    C(Cut Lambda, ℂ) →ₗ[ℂ] OneParticle →ₗ[ℂ] ℂ where
  toFun w := {
    toFun := weightEval Lambda w
    map_add' := by
      intro e f
      unfold weightEval
      rw [← integral_add (weightEval_integrable Lambda w e)
        (weightEval_integrable Lambda w f)]
      apply integral_congr_ae
      filter_upwards [mode_subtype_ae (Lp.coeFn_add e f)] with k hk
      simp only [hk, Pi.add_apply, mul_add]
    map_smul' := by
      intro a e
      unfold weightEval
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [mode_subtype_ae (Lp.coeFn_smul a e)] with k hk
      simp only [hk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }
  map_add' := by
    intro w z
    ext e
    change weightEval Lambda (w+z) e = weightEval Lambda w e + weightEval Lambda z e
    unfold weightEval
    rw [← integral_add (weightEval_integrable Lambda w e)
      (weightEval_integrable Lambda z e)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun k => by simp [add_mul])
  map_smul' := by
    intro a w
    ext e
    change weightEval Lambda (a • w) e = a * weightEval Lambda w e
    unfold weightEval
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun k => by simp [mul_assoc])

/-- Independent bounded bilinear law; no physical profile is a hypothesis. -/
def weightDual (Lambda : ℝ) : C(Cut Lambda, ℂ) →L[ℂ] OneParticle →L[ℂ] ℂ :=
  (weightLinear Lambda).mkContinuous₂ (rootCutMass Lambda) (weightEval_bound Lambda)

@[simp] theorem weightDual_apply (Lambda : ℝ) (w : C(Cut Lambda, ℂ)) (e : OneParticle) :
    weightDual Lambda w e = weightEval Lambda w e := rfl

theorem weightDual_norm (Lambda : ℝ) (w : C(Cut Lambda, ℂ)) :
    ‖weightDual Lambda w‖ ≤ rootCutMass Lambda * ‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (rootCutMass_nonneg Lambda) (norm_nonneg w))
  intro e
  simpa only [mul_assoc] using weightEval_bound Lambda w e

private theorem omega_continuous (c mu : ℝ) : Continuous (omega c mu) := by
  delta omega
  fun_prop

/-- Weight of the actual low field profile. z=(time,position). -/
def lowWeight {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : C(Cut Lambda, ℂ) where
  toFun k := (chi k : ℂ) / (Real.sqrt (omega c mu k) : ℂ) *
    phase (-(omega c mu k)*z.1 + inner ℝ (k : Space) z.2)
  continuous_toFun := by
    have ho := omega_continuous c mu
    have hn : ∀ k : Cut Lambda, (Real.sqrt (omega c mu k) : ℂ)≠0 := by
      intro k
      exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le k))).ne'
    have hc : Continuous (fun k : Cut Lambda => (chi k : ℂ)) :=
      Complex.continuous_ofReal.comp (hchi.comp continuous_subtype_val)
    have hd : Continuous (fun k : Cut Lambda => (Real.sqrt (omega c mu k) : ℂ)) :=
      Complex.continuous_ofReal.comp (ho.comp continuous_subtype_val).sqrt
    have ha : Continuous (fun k : Cut Lambda =>
        -(omega c mu k)*z.1 + inner ℝ (k : Space) z.2) :=
      ((ho.comp continuous_subtype_val).neg.mul continuous_const).add
        (continuous_subtype_val.inner continuous_const)
    exact (hc.div hd hn).mul (phase_continuous.comp ha)

def highWeight {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : C(Cut Lambda, ℂ) where
  toFun k := (omega c mu k : ℂ) * lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z k
  continuous_toFun := by
    have ho := omega_continuous c mu
    exact ((Complex.continuous_ofReal.comp ho).comp continuous_subtype_val).mul
      (lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z).continuous

theorem lowWeight_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) :
    Continuous (lowWeight (c := c) (Lambda := Lambda) hmu chi hchi) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have ho := omega_continuous c mu
  have hn : ∀ z : (ℝ × Space) × Cut Lambda,
      (Real.sqrt (omega c mu z.2) : ℂ)≠0 := by
    intro z
    exact_mod_cast (Real.sqrt_pos.mpr (hmu.trans_le (mu_le_omega hmu.le z.2))).ne'
  change Continuous (fun z : (ℝ × Space) × Cut Lambda =>
    (chi z.2 : ℂ) / (Real.sqrt (omega c mu z.2) : ℂ) *
      phase (-(omega c mu z.2)*z.1.1 + inner ℝ (z.2 : Space) z.1.2))
  have hc : Continuous (fun z : (ℝ × Space) × Cut Lambda => (chi z.2 : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hchi.comp (continuous_subtype_val.comp continuous_snd))
  have hd : Continuous (fun z : (ℝ × Space) × Cut Lambda =>
      (Real.sqrt (omega c mu z.2) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (ho.comp (continuous_subtype_val.comp continuous_snd)).sqrt
  have ha : Continuous (fun z : (ℝ × Space) × Cut Lambda =>
      -(omega c mu z.2)*z.1.1 + inner ℝ (z.2 : Space) z.1.2) :=
    ((ho.comp (continuous_subtype_val.comp continuous_snd)).neg.mul
      (continuous_fst.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).inner
          (continuous_snd.comp continuous_fst))
  exact (hc.div hd hn).mul (phase_continuous.comp ha)

theorem highWeight_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) :
    Continuous (highWeight (c := c) (Lambda := Lambda) hmu chi hchi) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hl := lowWeight_continuous (c := c) (Lambda := Lambda) hmu chi hchi
  have ho := omega_continuous c mu
  change Continuous (fun z : (ℝ × Space) × Cut Lambda =>
    (omega c mu z.2 : ℂ) * lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z.1 z.2)
  exact ((Complex.continuous_ofReal.comp ho).comp
    (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_eval.comp ((hl.comp continuous_fst).prodMk continuous_snd))

def lowVector {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : OneParticle :=
  (InnerProductSpace.toDual ℂ OneParticle).symm
    (weightDual Lambda (lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z))
def highVector {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : OneParticle :=
  (InnerProductSpace.toDual ℂ OneParticle).symm
    (weightDual Lambda (highWeight (c := c) (Lambda := Lambda) hmu chi hchi z))

theorem lowVector_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) :
    Continuous (lowVector (c := c) (Lambda := Lambda) hmu chi hchi) :=
  (InnerProductSpace.toDual ℂ OneParticle).symm.continuous.comp
    ((weightDual Lambda).continuous.comp (lowWeight_continuous (c := c) (Lambda := Lambda) hmu chi hchi))
theorem highVector_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) :
    Continuous (highVector (c := c) (Lambda := Lambda) hmu chi hchi) :=
  (InnerProductSpace.toDual ℂ OneParticle).symm.continuous.comp
    ((weightDual Lambda).continuous.comp (highWeight_continuous (c := c) (Lambda := Lambda) hmu chi hchi))

private theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  delta phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-- ALL actual L2 input modes, without an energy-domain condition. -/
theorem inner_lowVector {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (e : OneParticle) (z : ℝ × Space) :
    inner ℂ (lowVector (c := c) (Lambda := Lambda) hmu chi hchi z) e = uProfile c mu Lambda chi e z.1 z.2 := by
  rw [lowVector, InnerProductSpace.toDual_symm_apply]
  change (∫ k : Cut Lambda, lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z k * e k
    ∂cutSubtypeMeasure Lambda) = _
  calc
    _ = ∫ k : Cut Lambda, modeLow c mu chi e z.1 k *
        phase (1 * inner ℝ (k : Space) z.2) ∂cutSubtypeMeasure Lambda := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => by
        delta lowWeight modeLow
        change ((chi (k : Space) : ℂ) / (Real.sqrt (omega c mu k) : ℂ) *
          phase (-omega c mu k * z.1 + inner ℝ (k : Space) z.2)) * e k =
          (chi (k : Space) : ℂ) * e k / (Real.sqrt (omega c mu k) : ℂ) *
            phase (-omega c mu k * z.1) * phase (1 * inner ℝ (k : Space) z.2)
        rw [phase_add]
        simp only [one_mul]
        ring)
    _ = _ := by
      change (∫ k : Cut Lambda, modeLow c mu chi e z.1 k *
        phase (1 * inner ℝ (k : Space) z.2) ∂cutSubtypeMeasure Lambda) =
        ∫ k, modeLow c mu chi e z.1 k * phase (1 * inner ℝ k z.2) ∂cutMeasure Lambda
      exact integral_subtype_comap (μ := momentumMeasure) (s := cutBall Lambda)
        measurableSet_closedBall (fun k : Space =>
          modeLow c mu chi e z.1 k * phase (1 * inner ℝ k z.2))

theorem inner_highVector {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (e : OneParticle) (z : ℝ × Space) :
    inner ℂ (highVector (c := c) (Lambda := Lambda) hmu chi hchi z) e = wProfile c mu Lambda chi e z.1 z.2 := by
  rw [highVector, InnerProductSpace.toDual_symm_apply]
  change (∫ k : Cut Lambda, highWeight (c := c) (Lambda := Lambda) hmu chi hchi z k * e k
    ∂cutSubtypeMeasure Lambda) = _
  calc
    _ = ∫ k : Cut Lambda, modeHigh c mu chi e z.1 k *
        phase (1 * inner ℝ (k : Space) z.2) ∂cutSubtypeMeasure Lambda := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => by
        delta highWeight lowWeight modeHigh modeLow
        change ((omega c mu k : ℂ) * ((chi (k : Space) : ℂ) /
          (Real.sqrt (omega c mu k) : ℂ) *
            phase (-omega c mu k * z.1 + inner ℝ (k : Space) z.2))) * e k =
          (omega c mu k : ℂ) * ((chi (k : Space) : ℂ) * e k /
            (Real.sqrt (omega c mu k) : ℂ) * phase (-omega c mu k * z.1)) *
              phase (1 * inner ℝ (k : Space) z.2)
        rw [phase_add]
        simp only [one_mul]
        ring)
    _ = _ := by
      change (∫ k : Cut Lambda, modeHigh c mu chi e z.1 k *
        phase (1 * inner ℝ (k : Space) z.2) ∂cutSubtypeMeasure Lambda) =
        ∫ k, modeHigh c mu chi e z.1 k * phase (1 * inner ℝ k z.2) ∂cutMeasure Lambda
      exact integral_subtype_comap (μ := momentumMeasure) (s := cutBall Lambda)
        measurableSet_closedBall (fun k : Space =>
          modeHigh c mu chi e z.1 k * phase (1 * inner ℝ k z.2))

def lowBound (mu Lambda : ℝ) : ℝ := rootCutMass Lambda * (Real.sqrt mu)⁻¹
def highBound (c mu Lambda : ℝ) : ℝ :=
  rootCutMass Lambda * (omegaMax c mu Lambda * (Real.sqrt mu)⁻¹)

theorem vector_bounds {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (z : ℝ × Space) :
    ‖lowVector (c := c) (Lambda := Lambda) hmu chi hchi z‖≤lowBound mu Lambda ∧
      ‖highVector (c := c) (Lambda := Lambda) hmu chi hchi z‖≤highBound c mu Lambda := by
  have hl : ∀ k : Cut Lambda,
      ‖lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z k‖≤(Real.sqrt mu)⁻¹ := by
    intro k
    have hr : Real.sqrt mu≤Real.sqrt (omega c mu k) :=
      Real.sqrt_le_sqrt (mu_le_omega hmu.le k)
    have hp := Real.sqrt_pos.mpr hmu
    change ‖(chi (k : Space) : ℂ) / (Real.sqrt (omega c mu k) : ℂ) *
      phase (-omega c mu k*z.1 + inner ℝ (k : Space) z.2)‖ ≤ _
    simp only [norm_mul, norm_div, norm_phase, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hchi01 k).1,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1 / Real.sqrt (omega c mu k) :=
        div_le_div_of_nonneg_right (hchi01 k).2 (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt mu := one_div_le_one_div_of_le hp hr
      _ = _ := one_div _
  have hh : ∀ k : Cut Lambda,
      ‖highWeight (c := c) (Lambda := Lambda) hmu chi hchi z k‖≤omegaMax c mu Lambda*(Real.sqrt mu)⁻¹ := by
    intro k
    have hk : ‖(k : Space)‖≤2*Lambda := by
      simpa only [Cut, cutBall, Metric.mem_closedBall, dist_zero_right] using k.property
    change ‖(omega c mu k : ℂ) * lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z k‖ ≤ _
    have ho0 : 0 ≤ omega c mu k := Real.sqrt_nonneg _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ho0]
    exact mul_le_mul (omega_le_max hLambda hk) (hl k) (norm_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · calc
      _ = ‖weightDual Lambda (lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z)‖ :=
        (InnerProductSpace.toDual ℂ OneParticle).symm.norm_map _
      _ ≤ rootCutMass Lambda * ‖lowWeight (c := c) (Lambda := Lambda) hmu chi hchi z‖ := weightDual_norm _ _
      _ ≤ lowBound mu Lambda := mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (by positivity)).mpr hl) (rootCutMass_nonneg _)
  · calc
      _ = ‖weightDual Lambda (highWeight (c := c) (Lambda := Lambda) hmu chi hchi z)‖ :=
        (InnerProductSpace.toDual ℂ OneParticle).symm.norm_map _
      _ ≤ rootCutMass Lambda * ‖highWeight (c := c) (Lambda := Lambda) hmu chi hchi z‖ := weightDual_norm _ _
      _ ≤ highBound c mu Lambda := mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (by delta omegaMax; positivity)).mpr hh)
        (rootCutMass_nonneg _)

abbrev PairTensor := HilbertTensor.T OneParticle OneParticle
abbrev OneBody := OneParticle →L[ℂ] OneParticle

local instance sourcePairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance sourcePairModule : Module ℂ PairTensor := physicalPairModule

def numberBody {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : OneBody :=
  InnerProductSpace.rankOne ℂ (highVector (c := c) (Lambda := Lambda) hmu chi hchi z) (highVector (c := c) (Lambda := Lambda) hmu chi hchi z) -
    (mu^2/2 : ℂ) •
      InnerProductSpace.rankOne ℂ (lowVector (c := c) (Lambda := Lambda) hmu chi hchi z) (lowVector (c := c) (Lambda := Lambda) hmu chi hchi z)
def pairBody {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (z : ℝ × Space) : PairTensor :=
  HilbertTensor.tmul (highVector (c := c) (Lambda := Lambda) hmu chi hchi z) (highVector (c := c) (Lambda := Lambda) hmu chi hchi z) +
    (mu^2/2 : ℂ) • HilbertTensor.tmul (lowVector (c := c) (Lambda := Lambda) hmu chi hchi z) (lowVector (c := c) (Lambda := Lambda) hmu chi hchi z)

theorem bodies_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) :
    Continuous (numberBody (c := c) (Lambda := Lambda) hmu chi hchi) ∧
      Continuous (pairBody (c := c) (Lambda := Lambda) hmu chi hchi) := by
  have hl := lowVector_continuous (c := c) (Lambda := Lambda) hmu chi hchi
  have hh := highVector_continuous (c := c) (Lambda := Lambda) hmu chi hchi
  have hr : Continuous (fun p : OneParticle × OneParticle =>
      InnerProductSpace.rankOne ℂ p.1 p.2) := by
    change Continuous (fun p : OneParticle × OneParticle => (innerSL ℂ p.2).smulRight p.1)
    exact (ContinuousLinearMap.smulRightL ℂ OneParticle OneParticle).continuous₂.comp
      (((innerSL ℂ).continuous.comp continuous_snd).prodMk continuous_fst)
  have ht := (HilbertTensor.tmul (E := OneParticle) (F := OneParticle)).continuous₂
  exact ⟨(hr.comp (hh.prodMk hh)).sub ((hr.comp (hl.prodMk hl)).const_smul _),
    (ht.comp (hh.prodMk hh)).add ((ht.comp (hl.prodMk hl)).const_smul _)⟩

def bodyBound (c mu Lambda : ℝ) : ℝ :=
  highBound c mu Lambda ^ 2 + (mu^2/2) * lowBound mu Lambda ^ 2
def coefficientBound (c hbar mu Lambda : ℝ) : ℝ :=
  |prefactor c hbar| * bodyBound c mu Lambda

theorem bodyBound_nonneg (c mu Lambda : ℝ) : 0≤bodyBound c mu Lambda := by
  unfold bodyBound
  positivity

theorem bodies_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (z : ℝ × Space) :
    ‖numberBody (c := c) (Lambda := Lambda) hmu chi hchi z‖≤bodyBound c mu Lambda ∧
      ‖pairBody (c := c) (Lambda := Lambda) hmu chi hchi z‖≤bodyBound c mu Lambda := by
  have hb := vector_bounds (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 z
  have hl0 : 0≤lowBound mu Lambda :=
    mul_nonneg (rootCutMass_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hh0 : 0≤highBound c mu Lambda :=
    mul_nonneg (rootCutMass_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have ha : ‖(mu^2/2 : ℂ)‖=mu^2/2 := by
    have ha0 : (0 : ℝ) ≤ mu^2/2 := div_nonneg (sq_nonneg mu) (by norm_num)
    rw [show (mu^2/2 : ℂ)=((mu^2/2 : ℝ) : ℂ) by norm_cast]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_of_nonneg ha0
  have hH : ‖highVector (c := c) (Lambda := Lambda) hmu chi hchi z‖*‖highVector (c := c) (Lambda := Lambda) hmu chi hchi z‖≤highBound c mu Lambda^2 := by
    simpa only [pow_two] using mul_le_mul hb.2 hb.2 (norm_nonneg _) hh0
  have hL : ‖lowVector (c := c) (Lambda := Lambda) hmu chi hchi z‖*‖lowVector (c := c) (Lambda := Lambda) hmu chi hchi z‖≤lowBound mu Lambda^2 := by
    simpa only [pow_two] using mul_le_mul hb.1 hb.1 (norm_nonneg _) hl0
  constructor
  · exact (norm_sub_le _ _).trans (by
      simp only [numberBody, norm_smul, InnerProductSpace.norm_rankOne, ha]
      exact add_le_add hH (mul_le_mul_of_nonneg_left hL (by positivity)))
  · exact (norm_add_le _ _).trans (by
      simp only [pairBody, norm_smul, HilbertTensor.norm_tmul, ha]
      exact add_le_add hH (mul_le_mul_of_nonneg_left hL (by positivity)))

def numberIntegrand {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ) (t : ℝ) (x : Space) : OneBody :=
  ((prefactor c hbar : ℂ)*(Phi x : ℂ)) • numberBody (c := c) (Lambda := Lambda) hmu chi hchi (t,x)
def pairIntegrand {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ) (t : ℝ) (x : Space) : PairTensor :=
  (-(prefactor c hbar : ℂ)*(Phi x : ℂ)) • pairBody (c := c) (Lambda := Lambda) hmu chi hchi (t,x)

/-- Independently specified actual Bochner operators, before a mode comparison. -/
def numberOperator {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ) (t : ℝ) : OneBody :=
  ∫ x, numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x
def pairTensor {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ) (t : ℝ) : PairTensor :=
  ∫ x, pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x

theorem integrands_measurable {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ) (hPhi : Integrable Phi) (t : ℝ) :
    AEStronglyMeasurable (numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) ∧
      AEStronglyMeasurable (pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) := by
  have hb := bodies_continuous (c := c) (Lambda := Lambda) hmu chi hchi
  have hz : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
  exact ⟨(aestronglyMeasurable_const.mul hPhi.ofReal.aestronglyMeasurable).smul
      (hb.1.comp hz).aestronglyMeasurable,
    (aestronglyMeasurable_const.mul hPhi.ofReal.aestronglyMeasurable).smul
      (hb.2.comp hz).aestronglyMeasurable⟩

theorem integrands_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ) (t : ℝ) (x : Space) :
    ‖numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x‖≤coefficientBound c hbar mu Lambda*‖Phi x‖ ∧
      ‖pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x‖≤coefficientBound c hbar mu Lambda*‖Phi x‖ := by
  have hb := bodies_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 (t,x)
  constructor
  · simp only [numberIntegrand, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |prefactor c hbar| * |Phi x| * bodyBound c mu Lambda := by gcongr; exact hb.1
      _ = _ := by unfold coefficientBound; ring
  · simp only [pairIntegrand, norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |prefactor c hbar| * |Phi x| * bodyBound c mu Lambda := by gcongr; exact hb.2
      _ = _ := by unfold coefficientBound; ring

theorem integrands_integrable {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (t : ℝ) :
    Integrable (numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) ∧
      Integrable (pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) := by
  have hm := integrands_measurable (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t
  have he := hPhi.norm.const_mul (coefficientBound c hbar mu Lambda)
  exact ⟨he.mono' hm.1 (Eventually.of_forall (fun x =>
    (integrands_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi t x).1)),
    he.mono' hm.2 (Eventually.of_forall (fun x =>
    (integrands_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi t x).2))⟩

theorem coefficients_norm_continuous {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) :
    Continuous (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi) ∧
      Continuous (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi) := by
  have hm := fun t => integrands_measurable (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi hPhi t
  have hb := fun t x => integrands_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi t x
  have hc := bodies_continuous (c := c) (Lambda := Lambda) hmu chi hchi
  have he := hPhi.norm.const_mul (coefficientBound c hbar mu Lambda)
  constructor
  · apply continuous_of_dominated (fun t => (hm t).1)
      (fun t => Eventually.of_forall (fun x => (hb t x).1)) he
    exact Eventually.of_forall (fun x =>
      ((hc.1.comp (continuous_id.prodMk continuous_const)).const_smul _))
  · apply continuous_of_dominated (fun t => (hm t).2)
      (fun t => Eventually.of_forall (fun x => (hb t x).2)) he
    exact Eventually.of_forall (fun x =>
      ((hc.2.comp (continuous_id.prodMk continuous_const)).const_smul _))

/-- Literal number-kernel return for EVERY actual input pair. -/
theorem numberOperator_matrix {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (t : ℝ) (e f : OneParticle) :
    inner ℂ e (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t f) =
      numberCoefficient c hbar mu Lambda chi Phi t e f := by
  have hi := (integrands_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t).1
  rw [← (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 e f t).1]
  rw [numberOperator, ContinuousLinearMap.integral_apply hi]
  have heval : Integrable (fun x : Space =>
      numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x f) :=
    (ContinuousLinearMap.apply ℂ OneParticle f).integrable_comp hi
  have hinter : (∫ x, inner ℂ e
      (numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x f)) =
      inner ℂ e (∫ x, numberIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x f) :=
    integral_inner heval e
  rw [← hinter]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have hle : inner ℂ e (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) =
        star (uProfile c mu Lambda chi e t x) :=
      (inner_conj_symm e (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x))).symm.trans
        (congrArg star (inner_lowVector (c := c) (Lambda := Lambda) hmu chi hchi e (t,x)))
    have hhe : inner ℂ e (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) =
        star (wProfile c mu Lambda chi e t x) :=
      (inner_conj_symm e (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x))).symm.trans
        (congrArg star (inner_highVector (c := c) (Lambda := Lambda) hmu chi hchi e (t,x)))
    delta numberSpatialDensity
    simp only [numberIntegrand, numberBody, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, inner_smul_right, inner_sub_right,
      InnerProductSpace.inner_right_rankOne_apply, hle, hhe,
      inner_lowVector (c := c) (Lambda := Lambda), inner_highVector (c := c) (Lambda := Lambda)]
    ring)

@[simp] theorem inner_tmul (e f u v : OneParticle) :
    inner ℂ (HilbertTensor.tmul e f) (HilbertTensor.tmul u v) =
      inner ℂ e u * inner ℂ f v := by
  simp only [HilbertTensor.tmul_apply, UniformSpace.Completion.inner_coe,
    TensorProduct.inner_tmul]

set_option maxHeartbeats 800000 in
/-- Literal pair-kernel return, with its leading minus and positive mass term. -/
theorem pairTensor_matrix {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (t : ℝ) (e f : OneParticle) :
    inner ℂ (HilbertTensor.tmul e f) (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) =
      pairCoefficient c hbar mu Lambda chi Phi t e f := by
  have hi := (integrands_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t).2
  rw [← (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 e f t).2]
  rw [pairTensor]
  have hinter : (∫ x, inner ℂ (HilbertTensor.tmul e f)
      (pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x)) =
      inner ℂ (HilbertTensor.tmul e f)
        (∫ x, pairIntegrand (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t x) :=
    integral_inner hi (HilbertTensor.tmul e f)
  rw [← hinter]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have hL (v : OneParticle) : inner ℂ v
        (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) =
        star (uProfile c mu Lambda chi v t x) :=
      (inner_conj_symm v (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x))).symm.trans
        (congrArg star (inner_lowVector (c := c) (Lambda := Lambda) hmu chi hchi v (t,x)))
    have hH (v : OneParticle) : inner ℂ v
        (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) =
        star (wProfile c mu Lambda chi v t x) :=
      (inner_conj_symm v (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x))).symm.trans
        (congrArg star (inner_highVector (c := c) (Lambda := Lambda) hmu chi hchi v (t,x)))
    delta pairSpatialDensity
    simp only [pairIntegrand, pairBody, inner_smul_right, inner_add_right, inner_tmul,
      hL, hH]
    ring)

theorem numberOperator_selfAdjoint {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (t : ℝ) :
    IsSelfAdjoint (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro e f
  change inner ℂ (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t e) f =
    inner ℂ e (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t f)
  have hfe := numberOperator_matrix (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t f e
  have hef := numberOperator_matrix (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t e f
  rw [← inner_conj_symm, hfe]
  exact (numberCoefficient_hermitian c hbar mu Lambda chi Phi t f e).trans hef.symm

/-- The antiparticle one-body operator has the SAME literal kernel; its
matrix is evaluated in the independently chosen antiparticle modes. -/
abbrev antiparticleOperator := @numberOperator

theorem coefficients_norm_bound {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (t : ℝ) :
    ‖numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t‖≤
        coefficientBound c hbar mu Lambda*potentialL1 Phi ∧
    ‖pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t‖≤
        coefficientBound c hbar mu Lambda*potentialL1 Phi := by
  have hi := integrands_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t
  have he := hPhi.norm.const_mul (coefficientBound c hbar mu Lambda)
  have heval : (∫ x, coefficientBound c hbar mu Lambda*‖Phi x‖) =
      coefficientBound c hbar mu Lambda*potentialL1 Phi := by
    rw [integral_const_mul]
    delta potentialL1
    simp only [Real.norm_eq_abs]
  constructor
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.1.norm he (fun x =>
        (integrands_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi t x).1)).trans_eq heval)
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.2.norm he (fun x =>
        (integrands_bound (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi t x).2)).trans_eq heval)

/-- Exact simultaneous AE/BE/CE return for any chosen finite mode families.
This is valid before orthonormality or packet selection is imposed. -/
theorem actual_arrays_return {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (e f : ι → OneParticle) (t : ℝ) (i j : ι) :
    inner ℂ (e i) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t (e j)) =
      AE ι c hbar mu Lambda chi Phi e t i j ∧
    inner ℂ (f i) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t (f j)) =
      BE ι c hbar mu Lambda chi Phi f t i j ∧
    inner ℂ (HilbertTensor.tmul (e i) (f j)) (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) =
      CE ι c hbar mu Lambda chi Phi e f t i j :=
  ⟨numberOperator_matrix (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t _ _,
    numberOperator_matrix (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t _ _,
    pairTensor_matrix (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t _ _⟩

/-! Finite-mode tails. Orthogonal projections are used only through their
selfadjointness, contractivity and strong convergence. Finite rank and
monotonicity are permitted but unnecessary for these analytic estimates. -/

def compress (P : OneBody) : OneBody →L[ℂ] OneBody :=
  ({ toFun := fun X => P.comp (X.comp P)
     map_add' := by intro X Y; ext v; simp
     map_smul' := by intro a X; ext v; simp } : OneBody →ₗ[ℂ] OneBody).mkContinuous
    (‖P‖*‖P‖) (fun X => by
      calc
        _ ≤ ‖P‖ * ‖X.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P‖ * (‖X‖*‖P‖) := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = _ := by ring)

@[simp] theorem compress_apply (P X : OneBody) : compress P X = P.comp (X.comp P) := rfl

theorem compress_norm_le_one (P : OneBody) (hP : ‖P‖≤1) : ‖compress P‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  change ‖P.comp (X.comp P)‖ ≤ ‖X‖
  calc
    _ ≤ ‖P‖ * (‖X‖*‖P‖) :=
      (ContinuousLinearMap.opNorm_comp_le P (X.comp P)).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le X P) (norm_nonneg P))
    _ ≤ 1 * (‖X‖*1) :=
      mul_le_mul hP (mul_le_mul_of_nonneg_left hP (norm_nonneg X))
        (mul_nonneg (norm_nonneg X) (norm_nonneg P)) zero_le_one
    _ = _ := by ring

@[simp] theorem compress_rankOne (P : OneBody) (hP : IsSelfAdjoint P) (u v : OneParticle) :
    compress P (InnerProductSpace.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ (P u) (P v) := by
  apply ContinuousLinearMap.ext
  intro z
  change P (inner ℂ v (P z) • u) = inner ℂ (P v) z • P u
  have hs : inner ℂ v (P z) = inner ℂ (P v) z := (hP.isSymmetric v z).symm
  rw [map_smul, hs]

@[simp] theorem tensorMap_pure (P Q : OneBody) (u v : OneParticle) :
    HilbertTensor.map P Q (HilbertTensor.tmul u v) = HilbertTensor.tmul (P u) (Q v) := by
  simp only [HilbertTensor.tmul_apply, HilbertTensor.map_coe, TensorProduct.map_tmul] <;> rfl

theorem tensorMap_norm_le_one (P Q : OneBody) (hP : ‖P‖≤1) (hQ : ‖Q‖≤1) :
    ‖HilbertTensor.map P Q‖≤1 := by
  exact (HilbertTensor.norm_map_le_op P Q).trans
    (by nlinarith [norm_nonneg P, norm_nonneg Q])

/-- Dominated convergence in the target BANACH norm. The pointwise input
is separately earned from the actual integrated rank-one source formula. -/
theorem integral_compressions_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (F : Space → E) (hF : Integrable F) (L : ℕ → E →L[ℂ] E)
    (hL : ∀ j, ‖L j‖≤1)
    (hpoint : ∀ x, Tendsto (fun j => L j (F x)) atTop (𝓝 (F x))) :
    Tendsto (fun j => L j (∫ x, F x)) atTop (𝓝 (∫ x, F x)) := by
  have hd := tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun j => (L j).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    hF.norm
    (fun j => Eventually.of_forall (fun x => by
      exact ((L j).le_opNorm (F x)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hL j) (norm_nonneg (F x)))))
    (Eventually.of_forall hpoint)
  simpa only [ContinuousLinearMap.integral_comp_comm _ hF] using hd

theorem number_compressions_tendsto {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (P : ℕ → OneBody)
    (hP : ∀ j, IsSelfAdjoint (P j)) (hPc : ∀ j, ‖P j‖≤1)
    (hPs : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => compress (P j) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))
      atTop (𝓝 (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)) := by
  apply integral_compressions_tendsto _
    (integrands_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t).1
    (fun j => compress (P j)) (fun j => compress_norm_le_one _ (hPc j))
  intro x
  have hr : Continuous (fun p : OneParticle × OneParticle =>
      InnerProductSpace.rankOne ℂ p.1 p.2) := by
    change Continuous (fun p : OneParticle × OneParticle => (innerSL ℂ p.2).smulRight p.1)
    exact (ContinuousLinearMap.smulRightL ℂ OneParticle OneParticle).continuous₂.comp
      (((innerSL ℂ).continuous.comp continuous_snd).prodMk continuous_fst)
  have hh := hr.tendsto (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x), highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) |>.comp
    ((hPs _).prodMk_nhds (hPs _))
  have hl := hr.tendsto (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x), lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) |>.comp
    ((hPs _).prodMk_nhds (hPs _))
  simpa only [numberIntegrand, numberBody, map_smul, map_sub, compress_rankOne _ (hP _)] using
    (hh.sub (hl.const_smul (mu^2/2 : ℂ))).const_smul
      ((prefactor c hbar : ℂ)*(Phi x : ℂ))

theorem pair_compressions_tendsto {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (P Q : ℕ → OneBody)
    (hPc : ∀ j, ‖P j‖≤1) (hQc : ∀ j, ‖Q j‖≤1)
    (hPs : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 v))
    (hQs : ∀ v, Tendsto (fun j => Q j v) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => HilbertTensor.map (P j) (Q j) (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))
      atTop (𝓝 (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)) := by
  apply integral_compressions_tendsto _
    (integrands_integrable (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi t).2
    (fun j => HilbertTensor.map (P j) (Q j))
    (fun j => tensorMap_norm_le_one _ _ (hPc j) (hQc j))
  intro x
  have ht := (HilbertTensor.tmul (E := OneParticle) (F := OneParticle)).continuous₂
  have hh := ht.tendsto (highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x), highVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) |>.comp
    ((hPs _).prodMk_nhds (hQs _))
  have hl := ht.tendsto (lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x), lowVector (c := c) (Lambda := Lambda) hmu chi hchi (t,x)) |>.comp
    ((hPs _).prodMk_nhds (hQs _))
  simpa only [pairIntegrand, pairBody, map_smul, map_add, tensorMap_pure] using
    (hh.add (hl.const_smul (mu^2/2 : ℂ))).const_smul
      (-(prefactor c hbar : ℂ)*(Phi x : ℂ))

/-- A finite epsilon-net upgrades the EARNED pointwise tails on a continuous
compact source path. No convergence on arbitrary bounded operators is assumed. -/
theorem compact_compressions_uniform {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : X → E) (hF : Continuous F) (K : Set X) (hK : IsCompact K)
    (L : ℕ → E →L[ℂ] E) (hL : ∀ j, ‖L j‖≤1)
    (hpoint : ∀ x∈K, Tendsto (fun j => L j (F x)) atTop (𝓝 (F x))) :
    ∀ eps>0, ∀ᶠ j in atTop, ∀ x∈K, ‖L j (F x)-F x‖<eps := by
  classical
  intro eps heps
  let U : K → Set X := fun c => {x | ‖F x-F c‖<eps/6}
  have hUo : ∀ c, IsOpen (U c) := fun c =>
    isOpen_lt ((hF.sub continuous_const).norm) continuous_const
  have hcov : K ⊆ ⋃ c, U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, by dsimp [U]; simpa using (by positivity : (0:ℝ)<eps/6)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hUo hcov
  have hsmall : ∀ c : K, ∀ᶠ j in atTop, ‖L j (F c)-F c‖<eps/3 := by
    intro c
    have ht : Tendsto (fun j => ‖L j (F c)-F c‖) atTop (𝓝 (0:ℝ)) := by
      simpa only [sub_self, norm_zero] using
        ((hpoint c c.property).sub (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => F (c : X)) atTop (𝓝 (F (c : X))))).norm
    exact (tendsto_order.mp ht).2 (eps/3) (by positivity)
  have hall : ∀ᶠ j in atTop, ∀ c∈s, ‖L j (F c)-F c‖<eps/3 :=
    (eventually_all_finset s).mpr (fun c _ => hsmall c)
  filter_upwards [hall] with j hj
  intro x hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hcs,hxc⟩ := mem_iUnion.mp hc
  have hdist : ‖F x-F c‖<eps/6 := hxc
  have hmid := hj c hcs
  have hcon : ‖L j (F x-F c)‖≤‖F x-F c‖ :=
    ((L j).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hL j) (norm_nonneg (F x-F c)))
  calc
    _ = ‖(L j (F x-F c))+(L j (F c)-F c)+(F c-F x)‖ := by
      congr 1
      simp only [map_sub]
      abel
    _ ≤ ‖L j (F x-F c)‖+‖L j (F c)-F c‖+‖F c-F x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖F x-F c‖+‖L j (F c)-F c‖+‖F x-F c‖ := by
      rw [norm_sub_rev (F c) (F x)]
      gcongr
    _ < eps := by linarith

/-- The actual source's number-operator tail vanishes uniformly on EVERY
compact time set, in operator norm, for arbitrary contractive selfadjoint
mode projections strongly converging to I. -/
theorem actual_number_tail_uniform {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (P : ℕ → OneBody)
    (hP : ∀ j, IsSelfAdjoint (P j)) (hPc : ∀ j, ‖P j‖≤1)
    (hPs : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 v))
    (J : Set ℝ) (hJ : IsCompact J) :
    ∀ eps>0, ∀ᶠ j in atTop, ∀ t∈J,
      ‖numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t -
        (P j).comp ((numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t).comp (P j))‖<eps := by
  have hc := (coefficients_norm_continuous (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi).1
  have hu := compact_compressions_uniform (X := ℝ) (E := OneBody) _ hc J hJ (fun j => compress (P j))
    (fun j => compress_norm_le_one _ (hPc j))
    (fun t _ => number_compressions_tendsto (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi P hP hPc hPs t)
  intro eps heps
  filter_upwards [hu eps heps] with j hj
  intro t ht
  exact (norm_sub_rev
    (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)
    (compress (P j) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))).trans_lt
      (hj t ht)

theorem actual_pair_tail_uniform {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (P Q : ℕ → OneBody)
    (hPc : ∀ j, ‖P j‖≤1) (hQc : ∀ j, ‖Q j‖≤1)
    (hPs : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 v))
    (hQs : ∀ v, Tendsto (fun j => Q j v) atTop (𝓝 v))
    (J : Set ℝ) (hJ : IsCompact J) :
    ∀ eps>0, ∀ᶠ j in atTop, ∀ t∈J,
      ‖pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t -
        HilbertTensor.map (P j) (Q j) (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖<eps := by
  have hc := (coefficients_norm_continuous (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi).2
  have hu := compact_compressions_uniform (X := ℝ) (E := PairTensor) _ hc J hJ
    (fun j => HilbertTensor.map (P j) (Q j))
    (fun j => tensorMap_norm_le_one _ _ (hPc j) (hQc j))
    (fun t _ => pair_compressions_tendsto (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi
      P Q hPc hQc hPs hQs t)
  intro eps heps
  filter_upwards [hu eps heps] with j hj
  intro t ht
  exact (norm_sub_rev
    (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)
    (HilbertTensor.map (P j) (Q j)
      (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))).trans_lt (hj t ht)

/-- Exactly the coefficient delta consumed by the all-sector Duhamel return.
Both number species and both pair directions are retained. -/
def sourceTail {c mu Lambda : ℝ} (hmu : 0 < mu) (chi : Space → ℝ)
    (hchi : Continuous chi) (hbar : ℝ) (Phi : Space → ℝ)
    (P Q : ℕ → OneBody) (j : ℕ) (t : ℝ) : ℝ :=
  ‖numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t -
    compress (P j) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖ +
  ‖numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t -
    compress (Q j) (numberOperator (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖ +
  2 * ‖pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t -
    HilbertTensor.map (P j) (Q j) (pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)‖

theorem sourceTail_uniform {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (Phi : Space → ℝ)
    (hPhi : Integrable Phi) (P Q : ℕ → OneBody)
    (hP : ∀ j, IsSelfAdjoint (P j)) (hQ : ∀ j, IsSelfAdjoint (Q j))
    (hPc : ∀ j, ‖P j‖≤1) (hQc : ∀ j, ‖Q j‖≤1)
    (hPs : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 v))
    (hQs : ∀ v, Tendsto (fun j => Q j v) atTop (𝓝 v))
    (J : Set ℝ) (hJ : IsCompact J) :
    ∀ eps>0, ∀ᶠ j in atTop, ∀ t∈J,
      sourceTail (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi P Q j t<eps := by
  intro eps heps
  have hsmall : (0:ℝ)<eps/8 := by positivity
  have ha := actual_number_tail_uniform (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi
    P hP hPc hPs J hJ (eps/8) hsmall
  have hb := actual_number_tail_uniform (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi
    Q hQ hQc hQs J hJ (eps/8) hsmall
  have hc := actual_pair_tail_uniform (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi
    P Q hPc hQc hPs hQs J hJ (eps/8) hsmall
  filter_upwards [ha,hb,hc] with j hjA hjB hjC
  intro t ht
  have hAt := hjA t ht
  have hBt := hjB t ht
  have hCt := hjC t ht
  dsimp [sourceTail, compress_apply]
  linarith

end SixBirdsQGGR.Literature.ActualSourceTensorIntegral
end
