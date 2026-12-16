import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! P6469. SOURCE ONLY; ROOT alone compiles and integrates.
The direct two-source-vertex L2 estimate on the ACTUAL spatial carrier.
No Schatten library, source-block identity assumption, or desired HS premise.
Measurable v,w in L4 and K in L2 are independent primitive inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualTwoVertexKernel

abbrev Space := ActualPhysicalSourceKernel.Space
abbrev PositionHilbert := ActualPhysicalFourierState.PositionHilbert
abbrev MomentumHilbert := ActualPhysicalFourierState.MomentumHilbert

/-- Ordinary spatial dx dy. Momentum still uses the separately defined dnu. -/
def spatialPairMeasure : Measure (Space × Space) :=
  (volume : Measure Space).prod volume

/-- No evenness assumption on either source factor. -/
def twoVertexKernel (v w K : Space → ℂ) (p : Space × Space) : ℂ :=
  v p.1 * K (p.1-p.2) * w p.2

def fourthMass (v : Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖v x‖ₑ ^ (4 : ℕ) ∂(volume : Measure Space)

def secondMass (K : Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖K x‖ₑ ^ (2 : ℕ) ∂(volume : Measure Space)

/-- Translation-invariant Cauchy--Schwarz; the bound is independent of z. -/
theorem translated_source_square_bound (v w : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (z : Space) :
    (∫⁻ y, ‖v (z+y)‖ₑ ^ (2 : ℕ) * ‖w y‖ₑ ^ (2 : ℕ)) ≤
      fourthMass v ^ (1/2 : ℝ) * fourthMass w ^ (1/2 : ℝ) := by
  have hc : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space) hc
    (((hv.comp (show Measurable (fun y : Space => z+y) from
      measurable_const.add measurable_id)).enorm.pow_const (2 : ℕ)).aemeasurable)
    ((hw.enorm.pow_const (2 : ℕ)).aemeasurable)
  have htrans : (∫⁻ y, ‖v (z+y)‖ₑ ^ (4 : ℕ)) = fourthMass v :=
    lintegral_add_left_eq_self (fun y : Space => ‖v y‖ₑ ^ (4 : ℕ)) z
  simpa (config := {congrConsts := false}) only [Pi.mul_apply, Function.comp_apply, ENNReal.rpow_ofNat, ← pow_mul,
    show (2 : ℕ)*2=4 by decide, htrans, fourthMass] using h

theorem twoVertexKernel_measurable (v w K : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hK : Measurable K) :
    Measurable (twoVertexKernel v w K) :=
  ((hv.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))).mul
    (hw.comp measurable_snd)

/-- Direct exact squared L2 bound, valid also with infinite right-hand side.
The shear is (z,y) -> (z+y,y), with no Jacobian or reflection loss. -/
theorem twoVertexKernel_square_bound (v w K : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hK : Measurable K) :
    (∫⁻ p, ‖twoVertexKernel v w K p‖ₑ ^ (2 : ℕ) ∂spatialPairMeasure) ≤
      (fourthMass v ^ (1/2 : ℝ) * fourthMass w ^ (1/2 : ℝ)) * secondMass K := by
  let F : Space × Space → ℝ≥0∞ := fun p =>
    ‖twoVertexKernel v w K p‖ₑ ^ (2 : ℕ)
  have hF : Measurable F :=
    (twoVertexKernel_measurable v w K hv hw hK).enorm.pow_const (2 : ℕ)
  have hshear := (measurePreserving_add_prod (volume : Measure Space)
    (volume : Measure Space)).lintegral_comp hF
  have hshearM : Measurable (fun p : Space × Space => F (p.1+p.2,p.2)) :=
    hF.comp ((measurable_fst.add measurable_snd).prodMk measurable_snd)
  calc
    _ = ∫⁻ p : Space × Space, F (p.1+p.2,p.2) ∂spatialPairMeasure :=
      hshear.symm
    _ = ∫⁻ z : Space, ∫⁻ y : Space, F (z+y,y) :=
      lintegral_prod _ hshearM.aemeasurable
    _ = ∫⁻ z : Space, ‖K z‖ₑ ^ (2 : ℕ) *
        (∫⁻ y : Space, ‖v (z+y)‖ₑ ^ (2 : ℕ) * ‖w y‖ₑ ^ (2 : ℕ)) := by
      apply lintegral_congr
      intro z
      have hm : Measurable (fun y : Space =>
          ‖v (z+y)‖ₑ ^ (2 : ℕ) * ‖w y‖ₑ ^ (2 : ℕ)) :=
        (((hv.comp (measurable_const.add measurable_id)).enorm.pow_const (2 : ℕ)).mul
          (hw.enorm.pow_const (2 : ℕ)))
      rw [← lintegral_const_mul (‖K z‖ₑ ^ (2 : ℕ)) hm]
      apply lintegral_congr
      intro y
      simp (config := {congrConsts := false}) only [F,twoVertexKernel,add_sub_cancel_right,enorm_mul,mul_pow]
      ac_rfl
    _ ≤ ∫⁻ z : Space, ‖K z‖ₑ ^ (2 : ℕ) *
        (fourthMass v ^ (1/2 : ℝ) * fourthMass w ^ (1/2 : ℝ)) := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_left' (translated_source_square_bound v w hv hw z) _
    _ = _ := by
      rw [lintegral_mul_const _ (hK.enorm.pow_const (2 : ℕ))]
      exact mul_comm _ _

theorem fourthMass_lt_top (v : Space → ℂ) (hv : MemLp v 4 volume) :
    fourthMass v < ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hv.2
  simpa (config := {congrConsts := false}) only [fourthMass, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using h

theorem secondMass_lt_top (K : Space → ℂ) (hK : MemLp K 2 volume) :
    secondMass K < ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hK.2
  simpa (config := {congrConsts := false}) only [secondMass, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using h

/-- The independent two-vertex analytic budget, with actual product measure. -/
theorem memLp_twoVertexKernel (v w K : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hK : Measurable K)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume) (hK2 : MemLp K 2 volume) :
    MemLp (twoVertexKernel v w K) 2 spatialPairMeasure := by
  refine ⟨(twoVertexKernel_measurable v w K hv hw hK).aestronglyMeasurable, ?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr
  have hfinite : (fourthMass v ^ (1/2 : ℝ) * fourthMass w ^ (1/2 : ℝ)) *
      secondMass K < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (fourthMass_lt_top v hv4).ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (fourthMass_lt_top w hw4).ne))
      (secondMass_lt_top K hK2)
  have hbound := (twoVertexKernel_square_bound v w K hv hw hK).trans_lt hfinite
  simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using hbound

/-- The earned actual product-Hilbert-space kernel, rather than a record whose
fields postulate the desired L2 conclusion. -/
def twoVertexHilbertKernel (v w K : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hK : Measurable K)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume) (hK2 : MemLp K 2 volume) :
    Lp ℂ 2 spatialPairMeasure :=
  (memLp_twoVertexKernel v w K hv hw hK hv4 hw4 hK2).toLp (twoVertexKernel v w K)

theorem twoVertexHilbertKernel_ae (v w K : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w) (hK : Measurable K)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume) (hK2 : MemLp K 2 volume) :
    (twoVertexHilbertKernel v w K hv hw hK hv4 hw4 hK2 : Space × Space → ℂ)
      =ᵐ[spatialPairMeasure] twoVertexKernel v w K :=
  MemLp.coeFn_toLp (memLp_twoVertexKernel v w K hv hw hK hv4 hw4 hK2)

/-- Actual physical inverse Fourier representative, independent of any source law. -/
def middleProfile (h : MomentumHilbert) : Space → ℂ :=
  ActualPhysicalFourierState.physicalFourier.symm h

theorem middleProfile_measurable (h : MomentumHilbert) : Measurable (middleProfile h) :=
  (Lp.stronglyMeasurable (ActualPhysicalFourierState.physicalFourier.symm h)).measurable

theorem middleProfile_memLp (h : MomentumHilbert) : MemLp (middleProfile h) 2 volume :=
  Lp.memLp (ActualPhysicalFourierState.physicalFourier.symm h)

/-- A middle multiplier already in the actual momentum Hilbert space supplies K2
through the CHECKED physical Fourier isometry, rather than a desired kernel premise. -/
theorem memLp_twoVertexKernel_middleProfile (v w : Space → ℂ)
    (hv : Measurable v) (hw : Measurable w)
    (hv4 : MemLp v 4 volume) (hw4 : MemLp w 4 volume) (h : MomentumHilbert) :
    MemLp (twoVertexKernel v w (middleProfile h)) 2 spatialPairMeasure :=
  memLp_twoVertexKernel v w (middleProfile h) hv hw (middleProfile_measurable h)
    hv4 hw4 (middleProfile_memLp h)


open ActualPhysicalSourceKernel

local instance kernelMomentumSfinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance

/-- Actual inverse integral, with k-frequency, positive phase and dnu=dk/(2pi)^3. -/
def inverseIntegral (h : Space → ℂ) (x : Space) : ℂ :=
  ∫ k, h k * phase (inner ℝ k x) ∂momentumMeasure

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Fubini is earned from the independent L1 inputs h and a. In application h
is the compact middle momentum multiplier and a=w*psi for a compact test. -/
theorem inverseIntegral_mul_sourceIntegralFourier (h a : Space → ℂ)
    (hh : Integrable h momentumMeasure) (ha : Integrable a volume) (x : Space) :
    inverseIntegral (fun k => h k * ActualPhysicalFourierState.sourceIntegralFourier a k) x =
      ∫ y, inverseIntegral h (x-y) * a y := by
  let F : Space → Space → ℂ := fun k y => h k * a y * phase (inner ℝ k (x-y))
  have hphase : Continuous (fun p : Space × Space => phase (inner ℝ p.1 (x-p.2))) :=
    phase_continuous.comp (by fun_prop)
  have hF : Integrable (Function.uncurry F) (momentumMeasure.prod volume) :=
    (hh.mul_prod ha).mul_bdd hphase.aestronglyMeasurable
      (Eventually.of_forall (fun _ => le_of_eq (norm_phase _)))
  have hleft : ∀ k : Space, (∫ y, F k y) =
      h k * ActualPhysicalFourierState.sourceIntegralFourier a k * phase (inner ℝ k x) := by
    intro k
    unfold ActualPhysicalFourierState.sourceIntegralFourier
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      dsimp only [F]
      rw [inner_sub_right, sub_eq_add_neg, phase_add]
      ring)
  have hright : ∀ y : Space, (∫ k, F k y ∂momentumMeasure) =
      inverseIntegral h (x-y) * a y := by
    intro y
    unfold inverseIntegral
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall (fun k => by dsimp only [F]; ring)
  calc
    _ = ∫ k, ∫ y, F k y ∂volume ∂momentumMeasure := by
      unfold inverseIntegral
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => (hleft k).symm)
    _ = ∫ y, ∫ k, F k y ∂momentumMeasure := integral_integral_swap hF
    _ = _ := integral_congr_ae (Eventually.of_forall hright)

/-- The physical source factors sit at the two ends. No source parity is used. -/
theorem weighted_inverseIntegral_kernel (v w psi h : Space → ℂ)
    (hh : Integrable h momentumMeasure)
    (hwpsi : Integrable (fun y => w y * psi y) volume) (x : Space) :
    v x * inverseIntegral
      (fun k => h k * ActualPhysicalFourierState.sourceIntegralFourier
        (fun y => w y * psi y) k) x =
      ∫ y, (v x * inverseIntegral h (x-y) * w y) * psi y := by
  rw [inverseIntegral_mul_sourceIntegralFourier h (fun y => w y * psi y) hh hwpsi x,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by ring)

/-- Bounded source multiplication pays the independent test integrability input. -/
theorem source_test_integrable (w psi : Space → ℂ) (C : ℝ)
    (hpsi : Integrable psi volume) (hw : AEStronglyMeasurable w volume)
    (hC : ∀ᵐ y ∂(volume : Measure Space), ‖w y‖ ≤ C) :
    Integrable (fun y => w y * psi y) volume := by
  simpa (config := {congrConsts := false}) only [mul_comm] using hpsi.mul_bdd hw hC



open FourierTransform SchwartzMap
open scoped Topology

/-- Inverse L1/L2 agreement follows from the actual distributional inverse
compatibility and test separation, independently of a multiplier identity. -/
private theorem ordinary_inverse_fourier_ae (f : PositionHilbert)
    (hf : Integrable (f : Space → ℂ) volume) :
    ((𝓕⁻ f : PositionHilbert) : Space → ℂ) =ᵐ[volume]
      𝓕⁻ (f : Space → ℂ) := by
  have hc : Continuous (𝓕⁻ (f : Space → ℂ)) := by
    have h : Continuous (fun x : Space => 𝓕 (f : Space → ℂ) (-x)) :=
      (VectorFourier.fourierIntegral_continuous (L := innerₗ Space)
        Real.continuous_fourierChar continuous_inner hf).comp continuous_neg
    have he : 𝓕⁻ (f : Space → ℂ) = (fun x : Space => 𝓕 (f : Space → ℂ) (-x)) :=
      funext (Real.fourierInv_eq_fourier_neg (f : Space → ℂ))
    rw [he]
    exact h
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ f : PositionHilbert)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let a : 𝓢(Space,ℂ) := hs'.toSchwartzMap hg'
  have hspec : (∫ x : Space, a x * (𝓕⁻ f : PositionHilbert) x) =
      ∫ x : Space, (𝓕⁻ a) x * f x := by
    have h := congrArg (fun u : 𝓢'(Space,ℂ) => u a)
      (Lp.fourierInv_toTemperedDistribution_eq f)
    simpa (config := {congrConsts := false}) only [TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply,smul_eq_mul] using h.symm
  have hswap : (∫ x : Space, 𝓕⁻ (f : Space → ℂ) x * a x) =
      ∫ x : Space, f x * (𝓕⁻ a) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ Space)
      (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
      Real.continuous_fourierChar continuous_inner.neg hf a.integrable
    simpa (config := {congrConsts := false}) [Real.fourierInv_eq,
      SchwartzMap.fourierInv_coe,VectorFourier.fourierIntegral,real_inner_comm] using h
  calc
    _ = ∫ x : Space, a x * (𝓕⁻ f : PositionHilbert) x := by
      change (∫ x : Space, g x • (𝓕⁻ f : PositionHilbert) x) =
        ∫ x : Space, (g x : ℂ) * (𝓕⁻ f : PositionHilbert) x
      simp (config := {congrConsts := false}) only [Complex.real_smul]
    _ = ∫ x : Space, (𝓕⁻ a) x * f x := hspec
    _ = ∫ x : Space, 𝓕⁻ (f : Space → ℂ) x * a x := by
      simpa (config := {congrConsts := false}) only [mul_comm] using hswap.symm
    _ = _ := by
      change (∫ x : Space, 𝓕⁻ (f : Space → ℂ) x * (g x : ℂ)) =
        ∫ x : Space, g x • 𝓕⁻ (f : Space → ℂ) x
      simp (config := {congrConsts := false}) only [Complex.real_smul,mul_comm]

/-- Literal positive-phase dnu inverse integral is the actual physical L2 inverse.
The L1 input is independent; no source-block or Fourier-equality premise. -/
theorem physical_inverse_integral_ae (h : MomentumHilbert)
    (hh : Integrable (h : Space → ℂ) momentumMeasure) :
    (ActualPhysicalFourierState.physicalFourier.symm h : Space → ℂ) =ᵐ[volume]
      inverseIntegral (h : Space → ℂ) := by
  let f : PositionHilbert := ActualPhysicalFourierState.frequencyPullback h
  have hf : Integrable (f : Space → ℂ) volume :=
    (ActualPhysicalFourierState.toMomentum_measurePreserving.integrable_comp_of_integrable hh).congr
      (ActualPhysicalFourierState.frequency_pullback_ae h).symm
  have ha : (((𝓕⁻ f : PositionHilbert) : Space → ℂ)) =ᵐ[volume]
      𝓕⁻ (f : Space → ℂ) := ordinary_inverse_fourier_ae f hf
  change (((𝓕⁻ f : PositionHilbert) : Space → ℂ)) =ᵐ[volume] _
  refine ha.trans (Eventually.of_forall (fun x => ?_))
  calc
    _ = ∫ xi : Space, h (ActualPhysicalFourierState.toMomentum xi) *
        phase (inner ℝ (ActualPhysicalFourierState.toMomentum xi) x) := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards [ActualPhysicalFourierState.frequency_pullback_ae h] with xi hxi
      change _ * f xi = _
      rw [hxi]
      have hp : phase (inner ℝ (ActualPhysicalFourierState.toMomentum xi) x) =
          Complex.exp (((2*Real.pi*inner ℝ xi x : ℝ) : ℂ)*Complex.I) := by
        change phase (inner ℝ (ActualPhysicalFourierState.twoPi • xi) x) = _
        rw [real_inner_smul_left]
        rfl
      rw [hp,mul_comm]
    _ = _ := ActualPhysicalFourierState.toMomentum_measurePreserving.integral_comp
      ActualPhysicalFourierState.momentumCoordinates.measurableEmbedding
      (fun k : Space => h k * phase (inner ℝ k x))

/-- The scalar inverse integral appearing in actual Fourier/Fubini is in L2,
after its independently earned agreement with the physical Hilbert inverse. -/
theorem inverseIntegral_memLp (h : MomentumHilbert)
    (hh : Integrable (h : Space → ℂ) momentumMeasure) :
    MemLp (inverseIntegral (h : Space → ℂ)) 2 volume :=
  (memLp_congr_ae (physical_inverse_integral_ae h hh)).mp (middleProfile_memLp h)

end SixBirdsQGGR.Literature.ActualTwoVertexKernel
end
