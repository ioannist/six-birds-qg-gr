import Lean.Util.CollectAxioms
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

/-!
P6614. SOURCE PROPOSAL ONLY; no compiler or axiom receipt.

The actual P6515 boosted spin-2 amplitude and its actual Lebesgue Fourier
metric/stress are retained. Admission contains NO field equation or amplitude
trace/conservation hypothesis. The stress/Fock and coordinate/geometric-curvature
bridges are NOT declared as axioms: they remain explicit written bridges.

This file deliberately does not import the massive charged-field development,
or copy/rebuild/rekey the protected accepted EinsteinLocal source/object.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open scoped BigOperators FourierTransform ContDiff
open MeasureTheory Set

namespace SixBirdsQGGR.Continuum.P6614

abbrev Index := Option (Fin 3)
abbrev Coord := Index → ℝ
abbrev Tensor := Index → Index → ℝ

def sign : Index → ℝ | none => -1 | some _ => 1
def waveDenominator (P : Coord) : ℝ := P none ^ 2 - ∑ j, P (some j) ^ 2
def mass (P : Coord) : ℝ := Real.sqrt (waveDenominator P)
def FutureTimelike (P : Coord) : Prop := 0 < P none ∧ 0 < waveDenominator P
def basis (a : Index) : Coord := Pi.single a 1

/-- Exactly the P6515 chi family; the redundant nonnegative/nonzero conditions
are needed for the physical normalized Fock interpretation, not for the PDE. -/
structure SpinTwoSource where
  chi : Coord → ℝ
  smooth : ContDiff ℝ ∞ chi
  compact : HasCompactSupport chi
  nonnegative : ∀ P, 0 ≤ chi P
  nonzero : ∃ P, chi P ≠ 0
  timelike : ∀ P ∈ tsupport chi, FutureTimelike P

def sourceMeasure (s : SpinTwoSource) : Measure Coord := volume.restrict (tsupport s.chi)
def phaseSpaceConstant : ℝ := 1 / (8 * (2 * Real.pi) ^ 6)
def harmonicNormalization : ℝ := Real.sqrt (16 * Real.pi / 5)
def sourceNormalization (s : SpinTwoSource) : ℝ :=
  1 / Real.sqrt (phaseSpaceConstant * ∫ P, s.chi P ^ 2)
def quadrupoleWeight : Fin 3 → ℝ := ![-1, -1, 2]

/-- Covariant spatial columns of the actual rotation-free boost. In particular
the time component has the LOWERED-index minus sign. -/
def boostColumn (P : Coord) (a : Fin 3) : Index → ℝ
  | none => -P (some a) / mass P
  | some j => (if a = j then 1 else 0) +
      P (some j) * P (some a) / (mass P * (P none + mass P))

def boostedQuadrupole (P : Coord) (mu nu : Index) : ℝ :=
  ∑ a, quadrupoleWeight a * boostColumn P a mu * boostColumn P a nu

/-- P6515 (3.5), transformed by the same actual boost. Its equality with the
P6515 sphere integral (3.3) is a written-only bridge, not a record field. -/
def stressAmplitude (s : SpinTwoSource) (P : Coord) (mu nu : Index) : ℝ :=
  sourceNormalization s * s.chi P * phaseSpaceConstant *
    (waveDenominator P / 4) * (8 * Real.pi / (15 * harmonicNormalization)) *
      boostedQuadrupole P mu nu

/-- Literal P6515 (4.1) amplitude, including its sign and denominator. -/
def metricAmplitude (s : SpinTwoSource) (GN : ℝ) (P : Coord) (mu nu : Index) : ℝ :=
  -16 * Real.pi * GN * stressAmplitude s P mu nu / waveDenominator P

private theorem mass_pos (s : SpinTwoSource) {P : Coord} (hP : P ∈ tsupport s.chi) :
    0 < mass P := Real.sqrt_pos.2 (s.timelike P hP).2
private theorem mass_square (s : SpinTwoSource) {P : Coord} (hP : P ∈ tsupport s.chi) :
    mass P ^ 2 = waveDenominator P := Real.sq_sqrt (s.timelike P hP).2.le
private theorem boost_den_ne (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) : mass P * (P none + mass P) ≠ 0 := by
  exact (mul_pos (mass_pos s hP) (add_pos (s.timelike P hP).1 (mass_pos s hP))).ne'

private theorem transverse_scalar {t m r : ℝ} (hm : m ≠ 0) (htm : t + m ≠ 0)
    (h : m ^ 2 = t ^ 2 - r) : -t / m + 1 + r / (m * (t + m)) = 0 := by
  field_simp [hm, htm]
  nlinarith

private theorem orthogonal_scalar {t m r : ℝ} (hm : m ≠ 0) (htm : t + m ≠ 0)
    (h : m ^ 2 = t ^ 2 - r) :
    -(1 / m ^ 2) + 2 / (m * (t + m)) + r / (m * (t + m)) ^ 2 = 0 := by
  field_simp [hm, htm]
  nlinarith

private theorem column_transverse (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) (a : Fin 3) :
    (∑ mu, P mu * boostColumn P a mu) = 0 := by
  have hm := (mass_pos s hP).ne'
  have htm := (add_pos (s.timelike P hP).1 (mass_pos s hP)).ne'
  have h := transverse_scalar hm htm (mass_square s hP)
  simp only [waveDenominator] at h
  calc
    _ = P (some a) * (-P none / mass P + 1 +
        (∑ j, P (some j) ^ 2) / (mass P * (P none + mass P))) := by
      fin_cases a <;>
        simp [Fintype.sum_option, boostColumn, Fin.sum_univ_succ, pow_two] <;> ring
    _ = 0 := by rw [h]; ring

private theorem columns_orthonormal (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) (a b : Fin 3) :
    (∑ mu, sign mu * boostColumn P a mu * boostColumn P b mu) =
      if a = b then 1 else 0 := by
  have hm := (mass_pos s hP).ne'
  have htm := (add_pos (s.timelike P hP).1 (mass_pos s hP)).ne'
  have h := orthogonal_scalar hm htm (mass_square s hP)
  simp only [waveDenominator] at h
  calc
    _ = (if a = b then 1 else 0) + P (some a) * P (some b) *
        (-(1 / mass P ^ 2) + 2 / (mass P * (P none + mass P)) +
          (∑ j, P (some j) ^ 2) / (mass P * (P none + mass P)) ^ 2) := by
      fin_cases a <;> fin_cases b <;>
        simp [Fintype.sum_option, sign, boostColumn, Fin.sum_univ_succ, pow_two] <;>
        field_simp [hm, htm] <;> ring
    _ = _ := by rw [h]; ring

private theorem quadrupole_symmetric (P : Coord) (mu nu : Index) :
    boostedQuadrupole P mu nu = boostedQuadrupole P nu mu := by
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem quadrupole_transverse (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) (nu : Index) :
    (∑ mu, P mu * boostedQuadrupole P mu nu) = 0 := by
  simp only [boostedQuadrupole, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ a mu, P mu * (quadrupoleWeight a *
    boostColumn P a mu * boostColumn P a nu) =
    (quadrupoleWeight a * boostColumn P a nu) * (P mu * boostColumn P a mu) by
      intros; ring]
  simp only [← Finset.mul_sum, column_transverse s hP, mul_zero, Finset.sum_const_zero]

private theorem quadrupole_trace (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) :
    (∑ mu, sign mu * boostedQuadrupole P mu mu) = 0 := by
  simp only [boostedQuadrupole, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ a mu, sign mu * (quadrupoleWeight a *
    boostColumn P a mu * boostColumn P a mu) =
    quadrupoleWeight a * (sign mu * boostColumn P a mu * boostColumn P a mu) by
      intros; ring]
  simp only [← Finset.mul_sum, columns_orthonormal s hP, ite_true, mul_one]
  norm_num [quadrupoleWeight, Fin.sum_univ_succ]

private theorem amplitude_transverse (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) (nu : Index) :
    (∑ mu, P mu * stressAmplitude s P mu nu) = 0 := by
  simp only [stressAmplitude]
  simp_rw [show ∀ mu, P mu *
      (sourceNormalization s * s.chi P * phaseSpaceConstant *
        (waveDenominator P / 4) * (8 * Real.pi / (15 * harmonicNormalization)) *
        boostedQuadrupole P mu nu) =
      (sourceNormalization s * s.chi P * phaseSpaceConstant *
        (waveDenominator P / 4) * (8 * Real.pi / (15 * harmonicNormalization))) *
        (P mu * boostedQuadrupole P mu nu) by intros; ring]
  rw [← Finset.mul_sum, quadrupole_transverse s hP, mul_zero]

private theorem amplitude_trace (s : SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) : (∑ mu, sign mu * stressAmplitude s P mu mu) = 0 := by
  simp only [stressAmplitude]
  simp_rw [show ∀ mu, sign mu *
      (sourceNormalization s * s.chi P * phaseSpaceConstant *
        (waveDenominator P / 4) * (8 * Real.pi / (15 * harmonicNormalization)) *
        boostedQuadrupole P mu mu) =
      (sourceNormalization s * s.chi P * phaseSpaceConstant *
        (waveDenominator P / 4) * (8 * Real.pi / (15 * harmonicNormalization))) *
        (sign mu * boostedQuadrupole P mu mu) by intros; ring]
  rw [← Finset.mul_sum, quadrupole_trace s hP, mul_zero]

private theorem amplitude_symmetric (s : SpinTwoSource) (P : Coord) (mu nu : Index) :
    stressAmplitude s P mu nu = stressAmplitude s P nu mu := by
  simp only [stressAmplitude, quadrupole_symmetric P mu nu]

private theorem continuous_denominator : Continuous waveDenominator := by
  unfold waveDenominator
  fun_prop
private theorem continuous_mass : Continuous mass := continuous_denominator.sqrt

private theorem column_continuousOn (s : SpinTwoSource) (a : Fin 3) (mu : Index) :
    ContinuousOn (fun P => boostColumn P a mu) (tsupport s.chi) := by
  cases mu with
  | none =>
      exact (continuous_apply (some a)).continuousOn.neg.div continuous_mass.continuousOn
        (fun P hP => (mass_pos s hP).ne')
  | some j =>
      exact continuousOn_const.add
        (((continuous_apply (some j)).continuousOn.mul
          (continuous_apply (some a)).continuousOn).div
            (continuous_mass.continuousOn.mul
              ((continuous_apply none).continuousOn.add continuous_mass.continuousOn))
            (fun P hP => boost_den_ne s hP))

private theorem amplitude_continuousOn (s : SpinTwoSource) (mu nu : Index) :
    ContinuousOn (fun P => stressAmplitude s P mu nu) (tsupport s.chi) := by
  unfold stressAmplitude boostedQuadrupole
  exact (((((continuousOn_const.mul s.smooth.continuous.continuousOn).mul
    continuousOn_const).mul (continuous_denominator.continuousOn.div_const 4)).mul
      continuousOn_const).mul (continuousOn_finset_sum _ (fun a _ =>
        (continuousOn_const.mul (column_continuousOn s a mu)).mul
          (column_continuousOn s a nu))))

private theorem metricAmplitude_continuousOn (s : SpinTwoSource) (GN : ℝ) (mu nu : Index) :
    ContinuousOn (fun P => metricAmplitude s GN P mu nu) (tsupport s.chi) := by
  exact (continuousOn_const.mul (amplitude_continuousOn s mu nu)).div
    continuous_denominator.continuousOn (fun P hP => (s.timelike P hP).2.ne')

/-- Fixing L=-eta/(2pi) makes Mathlib's exp(-2pi i L(P,x)) equal exp(i P.x).
No Fourier normalization or momentum-measure factor is absorbed into A. -/
def minkowskiPair : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  ∑ a, sign a • ((ContinuousLinearMap.proj a : Coord →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj a : Coord →L[ℝ] ℝ))
def fourierPair : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  (-(1 / (2 * Real.pi))) • minkowskiPair
def physicalPhase (P x : Coord) : ℂ :=
  Complex.exp (((∑ a, sign a * P a * x a : ℝ) : ℂ) * Complex.I)
def realFourier (s : SpinTwoSource) (C : ℝ) (f : Coord → ℂ) (x : Coord) : ℝ :=
  C * (VectorFourier.fourierIntegral Real.fourierChar (sourceMeasure s)
    fourierPair.toLinearMap₁₂ f x).re
def stress (s : SpinTwoSource) (hbar : ℝ) (x : Coord) (mu nu : Index) : ℝ :=
  realFourier s (2 * Real.sqrt 2 * hbar) (fun P => (stressAmplitude s P mu nu : ℂ)) x
def metric (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord) (mu nu : Index) : ℝ :=
  realFourier s (2 * Real.sqrt 2 * hbar) (fun P => (metricAmplitude s GN P mu nu : ℂ)) x

private theorem pair_apply (P x : Coord) :
    fourierPair P x = -(∑ a, sign a * P a * x a) / (2 * Real.pi) := by
  simp only [fourierPair, minkowskiPair, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring
private theorem pair_basis (P : Coord) (a : Index) :
    fourierPair P (basis a) = -(sign a * P a) / (2 * Real.pi) := by
  rw [pair_apply]
  simp [basis, Pi.single_apply]

private theorem actual_character (P x : Coord) :
    (Real.fourierChar (-fourierPair P x) : ℂ) = physicalPhase P x := by
  simp only [Real.fourierChar_apply, physicalPhase, pair_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem moments {f : Coord → ℂ} (s : SpinTwoSource)
    (hf : ContinuousOn f (tsupport s.chi)) (n : ℕ) :
    Integrable (fun P => ‖P‖ ^ n * ‖f P‖) (sourceMeasure s) :=
  ((continuous_norm.pow n).continuousOn.mul hf.norm).integrableOn_compact s.compact

private theorem amplitude_integrable (s : SpinTwoSource) (mu nu : Index) :
    Integrable (fun P => (stressAmplitude s P mu nu : ℂ)) (sourceMeasure s) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (amplitude_continuousOn s mu nu)).integrableOn_compact s.compact
private theorem metricAmplitude_integrable (s : SpinTwoSource) (GN : ℝ) (mu nu : Index) :
    Integrable (fun P => (metricAmplitude s GN P mu nu : ℂ)) (sourceMeasure s) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (metricAmplitude_continuousOn s GN mu nu)).integrableOn_compact s.compact

private theorem realFourier_smooth {f : Coord → ℂ} (s : SpinTwoSource) (C : ℝ)
    (hf : ContinuousOn f (tsupport s.chi)) : ContDiff ℝ ∞ (realFourier s C f) := by
  exact ((C • Complex.reCLM).contDiff.comp
    (VectorFourier.contDiff_fourierIntegral fourierPair (fun n _ => moments s hf n)))

private theorem realFourier_jet {f : Coord → ℂ} (s : SpinTwoSource) (C : ℝ)
    (hf : ContinuousOn f (tsupport s.chi)) (x : Coord) (n : ℕ) (v : Fin n → Coord) :
    iteratedFDeriv ℝ n (realFourier s C f) x v =
      C * (∫ P, physicalPhase P x *
        ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ n *
          (∏ j, (fourierPair P (v j) : ℂ)) * f P) ∂sourceMeasure s).re := by
  have h0 : Integrable f (sourceMeasure s) := hf.integrableOn_compact s.compact
  have hF := VectorFourier.contDiff_fourierIntegral fourierPair
    (N := (n : ℕ∞)) (fun k _ => moments s hf k)
  have hi := VectorFourier.integrable_fourierPowSMulRight fourierPair
    (moments s hf n) h0.aestronglyMeasurable
  change iteratedFDeriv ℝ n ((C • Complex.reCLM) ∘
    VectorFourier.fourierIntegral Real.fourierChar (sourceMeasure s)
      fourierPair.toLinearMap₁₂ f) x v = _
  rw [(C • Complex.reCLM).iteratedFDeriv_comp_left (i := n) hF.contDiffAt le_rfl]
  rw [VectorFourier.iteratedFDeriv_fourierIntegral fourierPair (N := (n : ℕ∞))
    (fun k _ => moments s hf k) h0.aestronglyMeasurable le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [Real.fourierIntegral_continuousMultilinearMap_apply' hi]
  simp only [
    ContinuousLinearMap.smul_apply, Complex.reCLM_apply, smul_eq_mul]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ (fun P => by
    simp only [VectorFourier.fourierIntegral, VectorFourier.fourierPowSMulRight_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply, Circle.smul_def, actual_character,
      smul_eq_mul, Complex.real_smul]
    push_cast
    ring)

/-- The ACTUAL metric integral, ordinary d4P restricted to the actual compact
support; the amplitude vanishes off that support, so this is P6515 (4.1). -/
theorem actual_metric_literal (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord) (mu nu : Index) :
    metric s hbar GN x mu nu = 2 * Real.sqrt 2 * hbar *
      (∫ P, physicalPhase P x *
        ((-16 * Real.pi * GN * stressAmplitude s P mu nu /
          waveDenominator P : ℝ) : ℂ) ∂sourceMeasure s).re := by
  unfold metric realFourier VectorFourier.fourierIntegral metricAmplitude
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ (fun P => by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply, Circle.smul_def,
        actual_character, smul_eq_mul])

/-- All derivatives of the ENTIRE chi family, at EVERY point, with actual
Fréchet derivatives. No derivative or wave-equation premise is supplied. -/
theorem actual_metric_all_jets (s : SpinTwoSource) (hbar GN : ℝ)
    (x : Coord) (mu nu : Index) (n : ℕ) (v : Fin n → Coord) :
    iteratedFDeriv ℝ n (fun y => metric s hbar GN y mu nu) x v =
      (2 * Real.sqrt 2 * hbar) * (∫ P, physicalPhase P x *
        ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ n *
          (∏ j, (fourierPair P (v j) : ℂ)) *
            (metricAmplitude s GN P mu nu : ℂ)) ∂sourceMeasure s).re :=
  realFourier_jet s _ (Complex.continuous_ofReal.comp_continuousOn
    (metricAmplitude_continuousOn s GN mu nu)) x n v

theorem actual_stress_all_jets (s : SpinTwoSource) (hbar : ℝ)
    (x : Coord) (mu nu : Index) (n : ℕ) (v : Fin n → Coord) :
    iteratedFDeriv ℝ n (fun y => stress s hbar y mu nu) x v =
      (2 * Real.sqrt 2 * hbar) * (∫ P, physicalPhase P x *
        ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ n *
          (∏ j, (fourierPair P (v j) : ℂ)) *
            (stressAmplitude s P mu nu : ℂ)) ∂sourceMeasure s).re :=
  realFourier_jet s _ (Complex.continuous_ofReal.comp_continuousOn
    (amplitude_continuousOn s mu nu)) x n v

theorem actual_metric_unrestricted (s : SpinTwoSource) (hbar GN : ℝ)
    (x : Coord) (mu nu : Index) :
    metric s hbar GN x mu nu = 2 * Real.sqrt 2 * hbar *
      (∫ P, physicalPhase P x *
        ((-16 * Real.pi * GN * stressAmplitude s P mu nu /
          waveDenominator P : ℝ) : ℂ)).re := by
  rw [actual_metric_literal]
  congr 2
  change (∫ P in tsupport s.chi, _) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro P hP
  simp [stressAmplitude, image_eq_zero_of_notMem_tsupport hP]

/-- The same actual stress field, with the ordinary unrestricted d4P integral.
Its equality with the conformal Fock expectation derivative remains explicit
written mathematics; it is not a premise of this theorem. -/
theorem actual_stress_unrestricted (s : SpinTwoSource) (hbar : ℝ)
    (x : Coord) (mu nu : Index) :
    stress s hbar x mu nu = 2 * Real.sqrt 2 * hbar *
      (∫ P, physicalPhase P x * (stressAmplitude s P mu nu : ℂ)).re := by
  unfold stress realFourier VectorFourier.fourierIntegral
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply]
  have hphase : (∫ P, Real.fourierChar (-fourierPair P x) •
      (stressAmplitude s P mu nu : ℂ) ∂sourceMeasure s) =
      ∫ P, physicalPhase P x * (stressAmplitude s P mu nu : ℂ) ∂sourceMeasure s := by
    apply integral_congr_ae
    exact ae_of_all _ (fun P => by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply, Circle.smul_def,
        actual_character, smul_eq_mul])
  rw [hphase]
  congr 2
  change (∫ P in tsupport s.chi, _) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro P hP
  simp [stressAmplitude, image_eq_zero_of_notMem_tsupport hP]

theorem actual_metric_smooth (s : SpinTwoSource) (hbar GN : ℝ) (mu nu : Index) :
    ContDiff ℝ ∞ (fun x => metric s hbar GN x mu nu) :=
  realFourier_smooth s _ (Complex.continuous_ofReal.comp_continuousOn
    (metricAmplitude_continuousOn s GN mu nu))

theorem actual_stress_smooth (s : SpinTwoSource) (hbar : ℝ) (mu nu : Index) :
    ContDiff ℝ ∞ (fun x => stress s hbar x mu nu) :=
  realFourier_smooth s _ (Complex.continuous_ofReal.comp_continuousOn
    (amplitude_continuousOn s mu nu))

/-- Coordinate linearized Ricci, at eta, on an actual scalar-component field.
Identification with d/de Ricci(eta+e h)|0 is a separate geometric bridge. -/
def ricciLinear (h : Coord → Tensor) (x : Coord) (mu nu : Index) : ℝ :=
  (1/2 : ℝ) * ∑ a, sign a *
    (iteratedFDeriv ℝ 2 (fun y => h y a nu) x ![basis a, basis mu] +
     iteratedFDeriv ℝ 2 (fun y => h y a mu) x ![basis a, basis nu] -
     iteratedFDeriv ℝ 2 (fun y => h y mu nu) x ![basis a, basis a] -
     iteratedFDeriv ℝ 2 (fun y => h y a a) x ![basis mu, basis nu])
def einsteinLinear (h : Coord → Tensor) (x : Coord) (mu nu : Index) : ℝ :=
  ricciLinear h x mu nu - (1/2 : ℝ) *
    (if mu = nu then sign mu else 0) * ∑ a, sign a * ricciLinear h x a a

private def transform (s : SpinTwoSource) (C : ℝ) (f : Coord → ℝ) : Coord → ℝ :=
  realFourier s C (fun P => (f P : ℂ))

private theorem transform_congr (s : SpinTwoSource) (C : ℝ) {f g : Coord → ℝ}
    (h : ∀ P ∈ tsupport s.chi, f P = g P) (x : Coord) :
    transform s C f x = transform s C g x := by
  unfold transform realFourier VectorFourier.fourierIntegral
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_tsupport s.chi).measurableSet] with P hP
  rw [h P hP]

private theorem transform_mul (s : SpinTwoSource) (C r : ℝ) (f : Coord → ℝ) (x : Coord) :
    transform s C (fun P => r * f P) x = r * transform s C f x := by
  unfold transform realFourier VectorFourier.fourierIntegral
  simp only [Complex.ofReal_mul, Circle.smul_def, smul_eq_mul,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  have hcomm : ∀ P : Coord,
      (Real.fourierChar (-fourierPair P x) : ℂ) * ((r : ℂ) * (f P : ℂ)) =
        (r : ℂ) * ((Real.fourierChar (-fourierPair P x) : ℂ) * (f P : ℂ)) := by
    intro P
    ring
  simp_rw [hcomm]
  rw [integral_const_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem transform_add (s : SpinTwoSource) (C : ℝ) {f g : Coord → ℝ}
    (hf : ContinuousOn f (tsupport s.chi)) (hg : ContinuousOn g (tsupport s.chi))
    (x : Coord) : transform s C (fun P => f P + g P) x =
      transform s C f x + transform s C g x := by
  have hfi : Integrable (fun P => (f P : ℂ)) (sourceMeasure s) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).integrableOn_compact s.compact
  have hgi : Integrable (fun P => (g P : ℂ)) (sourceMeasure s) :=
    (Complex.continuous_ofReal.comp_continuousOn hg).integrableOn_compact s.compact
  unfold transform realFourier
  simp only [Complex.ofReal_add]
  change C * (VectorFourier.fourierIntegral Real.fourierChar (sourceMeasure s)
    fourierPair.toLinearMap₁₂ ((fun P => (f P : ℂ)) + (fun P => (g P : ℂ))) x).re = _
  rw [VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    fourierPair.continuous₂ hfi hgi]
  simp only [Pi.add_apply, Complex.add_re]
  ring

private theorem transform_sub (s : SpinTwoSource) (C : ℝ) {f g : Coord → ℝ}
    (hf : ContinuousOn f (tsupport s.chi)) (hg : ContinuousOn g (tsupport s.chi))
    (x : Coord) : transform s C (fun P => f P - g P) x =
      transform s C f x - transform s C g x := by
  have hneg : transform s C (fun P => -g P) x = -transform s C g x := by
    simpa only [neg_one_mul] using transform_mul s C (-1) g x
  simp only [sub_eq_add_neg]
  rw [transform_add s C hf hg.neg x, hneg]

private theorem transform_sum {ι : Type*} [Fintype ι] (s : SpinTwoSource) (C : ℝ)
    (f : ι → Coord → ℝ) (hf : ∀ i, ContinuousOn (f i) (tsupport s.chi)) (x : Coord) :
    transform s C (fun P => ∑ i, f i P) x = ∑ i, transform s C (f i) x := by
  classical
  have aux (t : Finset ι) : transform s C (fun P => ∑ i ∈ t, f i P) x =
      ∑ i ∈ t, transform s C (f i) x := by
    induction t using Finset.induction_on with
    | empty => simp [transform, realFourier, VectorFourier.fourierIntegral]
    | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        rw [transform_add s C (hf i)
          (continuousOn_finset_sum _ (fun j _ => hf j)), ih]
  simpa using aux Finset.univ

private def frequency (P : Coord) (a : Index) : ℝ := sign a * P a

private theorem second_metric (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord)
    (mu nu a b : Index) :
    iteratedFDeriv ℝ 2 (fun y => metric s hbar GN y mu nu) x ![basis a, basis b] =
      transform s (2 * Real.sqrt 2 * hbar)
        (fun P => -frequency P a * frequency P b * metricAmplitude s GN P mu nu) x := by
  rw [actual_metric_all_jets]
  unfold transform realFourier VectorFourier.fourierIntegral
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ (fun P => by
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply, Circle.smul_def,
        actual_character, smul_eq_mul]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      pair_basis, frequency]
    push_cast
    field_simp [Real.pi_ne_zero]
    simp only [Complex.I_sq]
    ring)

private theorem metricAmplitude_trace (s : SpinTwoSource) (GN : ℝ) {P : Coord}
    (hP : P ∈ tsupport s.chi) :
    (∑ a, sign a * metricAmplitude s GN P a a) = 0 := by
  simp only [metricAmplitude, div_eq_mul_inv]
  simp_rw [show ∀ a, sign a *
      (-16 * Real.pi * GN * stressAmplitude s P a a * (waveDenominator P)⁻¹) =
      (-16 * Real.pi * GN * (waveDenominator P)⁻¹) *
        (sign a * stressAmplitude s P a a) by intros; ring]
  rw [← Finset.mul_sum, amplitude_trace s hP, mul_zero]

private theorem metricAmplitude_transverse (s : SpinTwoSource) (GN : ℝ) {P : Coord}
    (hP : P ∈ tsupport s.chi) (nu : Index) :
    (∑ a, P a * metricAmplitude s GN P a nu) = 0 := by
  simp only [metricAmplitude, div_eq_mul_inv]
  simp_rw [show ∀ a, P a *
      (-16 * Real.pi * GN * stressAmplitude s P a nu * (waveDenominator P)⁻¹) =
      (-16 * Real.pi * GN * (waveDenominator P)⁻¹) *
        (P a * stressAmplitude s P a nu) by intros; ring]
  rw [← Finset.mul_sum, amplitude_transverse s hP, mul_zero]

private theorem frequency_signed (P : Coord) (a : Index) :
    sign a * frequency P a = P a := by cases a <;> simp [frequency, sign]
private theorem frequency_square (P : Coord) :
    (∑ a, sign a * frequency P a ^ 2) = -waveDenominator P := by
  simp [Fintype.sum_option, frequency, sign, waveDenominator]
  ring

/-- This is an algebraic consequence, not a supplied Einstein/gauge law. -/
private theorem ricci_symbol (P : Coord) (B : Tensor)
    (htrace : (∑ a, sign a * B a a) = 0)
    (hdiv : ∀ nu, (∑ a, P a * B a nu) = 0) (mu nu : Index) :
    (1/2 : ℝ) * (∑ a, sign a *
      (-frequency P a * frequency P mu * B a nu +
       -frequency P a * frequency P nu * B a mu -
       -frequency P a * frequency P a * B mu nu -
       -frequency P mu * frequency P nu * B a a)) =
         -(waveDenominator P / 2) * B mu nu := by
  calc
    _ = (1/2 : ℝ) *
        (-(frequency P mu) * (∑ a, P a * B a nu) -
         (frequency P nu) * (∑ a, P a * B a mu) +
         (∑ a, sign a * frequency P a ^ 2) * B mu nu +
         (frequency P mu * frequency P nu) * (∑ a, sign a * B a a)) := by
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      have hs := frequency_signed P a
      linear_combination
        -(frequency P mu * B a nu + frequency P nu * B a mu) * hs
    _ = _ := by rw [hdiv nu, hdiv mu, htrace, frequency_square]; ring

private theorem metric_second_continuousOn (s : SpinTwoSource) (GN : ℝ)
    (mu nu a b : Index) : ContinuousOn
      (fun P => -frequency P a * frequency P b * metricAmplitude s GN P mu nu)
      (tsupport s.chi) := by
  exact ((continuousOn_const.mul (continuous_apply a).continuousOn).neg.mul
    (continuousOn_const.mul (continuous_apply b).continuousOn)).mul
      (metricAmplitude_continuousOn s GN mu nu)

/-- Actual wave equation using the actual second Fréchet derivatives. -/
theorem actual_fourier_metric_wave (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord)
    (mu nu : Index) :
    (∑ a, sign a * iteratedFDeriv ℝ 2
      (fun y => metric s hbar GN y mu nu) x ![basis a, basis a]) =
        -16 * Real.pi * GN * stress s hbar x mu nu := by
  simp_rw [second_metric, ← transform_mul]
  rw [← transform_sum s (2 * Real.sqrt 2 * hbar)
    (fun a P => sign a * (-frequency P a * frequency P a * metricAmplitude s GN P mu nu))
    (fun a => continuousOn_const.mul (metric_second_continuousOn s GN mu nu a a)) x]
  change transform s _ _ x = -16 * Real.pi * GN *
    transform s _ (fun P => stressAmplitude s P mu nu) x
  rw [← transform_mul]
  apply transform_congr s _ _ x
  intro P hP
  calc
    _ = -(∑ a, sign a * frequency P a ^ 2) * metricAmplitude s GN P mu nu := by
      simp only [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
    _ = waveDenominator P * metricAmplitude s GN P mu nu := by
      rw [frequency_square]; ring
    _ = _ := by
      unfold metricAmplitude
      field_simp [(s.timelike P hP).2.ne']
      <;> ring

theorem actual_fourier_metric_trace (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord) :
    (∑ a, sign a * metric s hbar GN x a a) = 0 := by
  change (∑ a, sign a * transform s (2 * Real.sqrt 2 * hbar)
    (fun P => metricAmplitude s GN P a a) x) = 0
  simp_rw [← transform_mul]
  rw [← transform_sum s (2 * Real.sqrt 2 * hbar)
    (fun a P => sign a * metricAmplitude s GN P a a)
    (fun a => continuousOn_const.mul (metricAmplitude_continuousOn s GN a a)) x]
  have hz : transform s (2 * Real.sqrt 2 * hbar)
      (fun P => ∑ a, sign a * metricAmplitude s GN P a a) x =
        transform s (2 * Real.sqrt 2 * hbar) (fun _ => 0) x := by
    apply transform_congr s _ _ x
    intro P hP
    exact metricAmplitude_trace s GN hP
  rw [hz]
  simp [transform, realFourier, VectorFourier.fourierIntegral]

private theorem actual_ricci (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord)
    (mu nu : Index) :
    ricciLinear (metric s hbar GN) x mu nu =
      transform s (2 * Real.sqrt 2 * hbar)
        (fun P => -(waveDenominator P / 2) * metricAmplitude s GN P mu nu) x := by
  unfold ricciLinear
  simp_rw [second_metric]
  have hspec : ∀ a, ContinuousOn
      (fun P => sign a *
        (-frequency P a * frequency P mu * metricAmplitude s GN P a nu +
         -frequency P a * frequency P nu * metricAmplitude s GN P a mu -
         -frequency P a * frequency P a * metricAmplitude s GN P mu nu -
         -frequency P mu * frequency P nu * metricAmplitude s GN P a a))
      (tsupport s.chi) := by
    intro a
    exact continuousOn_const.mul
      ((((metric_second_continuousOn s GN a nu a mu).add
        (metric_second_continuousOn s GN a mu a nu)).sub
        (metric_second_continuousOn s GN mu nu a a)).sub
        (metric_second_continuousOn s GN a a mu nu))
  conv_lhs =>
    arg 2
    arg 2
    ext a
    rw [← transform_add s _ (metric_second_continuousOn s GN a nu a mu)
      (metric_second_continuousOn s GN a mu a nu)]
    rw [← transform_sub s (2 * Real.sqrt 2 * hbar)
      (f := fun P => -frequency P a * frequency P mu * metricAmplitude s GN P a nu +
        -frequency P a * frequency P nu * metricAmplitude s GN P a mu)
      (g := fun P => -frequency P a * frequency P a * metricAmplitude s GN P mu nu)
      ((metric_second_continuousOn s GN a nu a mu).add
        (metric_second_continuousOn s GN a mu a nu))
      (metric_second_continuousOn s GN mu nu a a)]
    rw [← transform_sub s (2 * Real.sqrt 2 * hbar)
      (f := fun P => -frequency P a * frequency P mu * metricAmplitude s GN P a nu +
        -frequency P a * frequency P nu * metricAmplitude s GN P a mu -
        -frequency P a * frequency P a * metricAmplitude s GN P mu nu)
      (g := fun P => -frequency P mu * frequency P nu * metricAmplitude s GN P a a)
      (((metric_second_continuousOn s GN a nu a mu).add
        (metric_second_continuousOn s GN a mu a nu)).sub
        (metric_second_continuousOn s GN mu nu a a))
      (metric_second_continuousOn s GN a a mu nu)]
    rw [← transform_mul]
  rw [← transform_sum s _ _ hspec, ← transform_mul]
  apply transform_congr s _ _ x
  intro P hP
  exact ricci_symbol P (metricAmplitude s GN P)
    (metricAmplitude_trace s GN hP) (metricAmplitude_transverse s GN hP) mu nu

/-- Actual Fourier metric/stress equation for the coordinate linearized
Einstein operator, with all chi and all x quantified. The geometric deltaG
and Fock identification bridges remain outside this uncompiled declaration. -/
theorem actual_fourier_einstein (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord)
    (mu nu : Index) :
    einsteinLinear (metric s hbar GN) x mu nu =
      8 * Real.pi * GN * stress s hbar x mu nu := by
  have hricci (a b : Index) :
      ricciLinear (metric s hbar GN) x a b =
        8 * Real.pi * GN * stress s hbar x a b := by
    rw [actual_ricci]
    change transform s _ _ x = 8 * Real.pi * GN *
      transform s _ (fun P => stressAmplitude s P a b) x
    rw [← transform_mul]
    apply transform_congr s _ _ x
    intro P hP
    unfold metricAmplitude
    field_simp [(s.timelike P hP).2.ne']
    <;> ring
  have hscalar : (∑ a, sign a * ricciLinear (metric s hbar GN) x a a) = 0 := by
    simp_rw [actual_ricci]
    have hc (a : Index) : ContinuousOn
        (fun P => sign a * (-(waveDenominator P / 2) * metricAmplitude s GN P a a))
        (tsupport s.chi) := by
      exact continuousOn_const.mul
        ((continuous_denominator.continuousOn.div_const 2).neg.mul
          (metricAmplitude_continuousOn s GN a a))
    simp_rw [← transform_mul]
    rw [← transform_sum s _ _ hc]
    have hz : transform s (2 * Real.sqrt 2 * hbar)
        (fun P => ∑ a, sign a * (-(waveDenominator P / 2) *
          metricAmplitude s GN P a a)) x = transform s (2 * Real.sqrt 2 * hbar) (fun _ => 0) x := by
      apply transform_congr s _ _ x
      intro P hP
      calc
        _ = -(waveDenominator P / 2) *
            (∑ a, sign a * metricAmplitude s GN P a a) := by
          simp only [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_zero]
          ring
        _ = 0 := by rw [metricAmplitude_trace s GN hP]; ring
    rw [hz]
    simp [transform, realFourier, VectorFourier.fourierIntegral]
  unfold einsteinLinear
  rw [hscalar, mul_zero, sub_zero, hricci]

/-- The real four-dimensional bilinear-form return at every actual point.
This has the same tensor carrier as accepted P1484 with i=Fin 3, Lambda=0. -/
theorem actual_fourier_einstein_tensor (s : SpinTwoSource) (hbar GN : ℝ) (x : Coord) :
    Matrix.toBilin' (einsteinLinear (metric s hbar GN) x) =
      (8 * Real.pi * GN) • Matrix.toBilin' (stress s hbar x) := by
  have he : einsteinLinear (metric s hbar GN) x =
      (8 * Real.pi * GN) • stress s hbar x := by
    funext mu nu
    exact actual_fourier_einstein s hbar GN x mu nu
  rw [he, map_smul]

end SixBirdsQGGR.Continuum.P6614
end
