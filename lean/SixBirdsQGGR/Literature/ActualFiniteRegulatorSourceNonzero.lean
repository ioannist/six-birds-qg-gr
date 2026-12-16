import SixBirdsQGGR.Literature.ActualConnectedSourceReturn
import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import SixBirdsQGGR.Literature.ActualPhysicalModeCompression
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import SixBirdsQGGR.Literature.ActualNormalizedMeshReturn
import SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! P6430 SOURCE CANDIDATE, NOT COMPILED. ROOT alone qualifies the joined
Model/Moments/Analytic source. Actual original sharp L2 modes; both field
cutoffs; full frequency and time phase; prescribed unit-strength Phi once.
There is no source-equality, analyticity, Taylor or nonzero field below. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open MeasureTheory Set Metric

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Model
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualPhysicalFourierState
open ActualConnectedSourceReturn
open FiniteTimeScalarAdapter

abbrev Space := ActualPhysicalSourceKernel.Space

def e1 : Space := EuclideanSpace.single (0 : Fin 3) 1
def center (a : ℝ) : Space := a • e1
def V : ℝ := FiniteTimeScalarAdapter.Source.ballVolume 1

theorem center_eq_axis (a : ℝ) : center a = Counterexample.axis a := by
  ext i
  by_cases hi : i = 0 <;>
    simp (config := {congrConsts := false}) [center, e1, Counterexample.axis, EuclideanSpace.single_apply, hi]

theorem V_pos : 0 < V :=
  FiniteTimeScalarAdapter.Source.ballVolume_positive (by norm_num)

/-- Exactly the allowed primitive source data. In particular no desired
matrix entry, equality, nonzero condition or Taylor coefficient is supplied. -/
structure Primitives where
  mu : ℝ
  mu_pos : 0 < mu
  tau : ℝ
  tau_pos : 0 < tau
  Phi : Space → ℝ
  Phi_integrable : Integrable Phi
  Phi_compact : HasCompactSupport Phi
  chi0 : Space → ℝ
  chi0_continuous : Continuous chi0
  chi0_range : ∀ u, 0 ≤ chi0 u ∧ chi0 u ≤ 1
  chi0_radial : ∀ u v, ‖u‖ = ‖v‖ → chi0 u = chi0 v
  chi0_one : ∀ u, ‖u‖ ≤ 1 → chi0 u = 1
  chi0_zero : ∀ u, 2 < ‖u‖ → chi0 u = 0

def chiAt (P : Primitives) (Lambda : ℝ) (k : Space) : ℝ :=
  P.chi0 (Lambda⁻¹ • k)

theorem chiAt_continuous (P : Primitives) (Lambda : ℝ) :
    Continuous (chiAt P Lambda) :=
  P.chi0_continuous.comp (continuous_const_smul _)

theorem chiAt_range (P : Primitives) (Lambda : ℝ) (k : Space) :
    0 ≤ chiAt P Lambda k ∧ chiAt P Lambda k ≤ 1 :=
  P.chi0_range _

theorem chiAt_scaled (P : Primitives) {Lambda : ℝ} (hLambda : Lambda ≠ 0)
    (u : Space) : chiAt P Lambda (Lambda • u) = P.chi0 u := by
  simp (config := {congrConsts := false}) only [chiAt, smul_smul, inv_mul_cancel₀ hLambda, one_smul]

theorem chiAt_support (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (k : Space) (hk : 2 * Lambda < ‖k‖) : chiAt P Lambda k = 0 := by
  apply P.chi0_zero
  try dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLambda)]
  exact (lt_inv_mul_iff₀ hLambda).mpr (by simpa [mul_comm] using hk)

/-- Literal Fourier integral of the unchanged normalized unit sharp ball. -/
def sharpRaw (a : ℝ) (k : Space) : ℂ :=
  sharpPacketIntegral 1 (center a) k

def sharpMode (a : ℝ) : OneParticle := physicalPacket 1 (center a)

theorem sharpMode_ae (a : ℝ) :
    (sharpMode a : Space → ℂ) =ᵐ[momentumMeasure] sharpRaw a :=
  physical_packet_integral_ae 1 (center a)

def rawDensity (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) : ℂ :=
  star (sharpRaw a p.1) *
    numberKernelAt 1 1 P.mu (chiAt P Lambda) P.Phi t p.1 p.2 * sharpRaw b p.2

theorem numberDensity_sharp_ae (P : Primitives) (Lambda t a b : ℝ) :
    numberDensity 1 1 P.mu (chiAt P Lambda) P.Phi t (sharpMode a) (sharpMode b)
      =ᵐ[momentumMeasure.prod momentumMeasure] rawDensity P Lambda t a b := by
  have ha := (Measure.quasiMeasurePreserving_fst
    (μ := momentumMeasure) (ν := momentumMeasure)).ae (sharpMode_ae a)
  have hb := (Measure.quasiMeasurePreserving_snd
    (μ := momentumMeasure) (ν := momentumMeasure)).ae (sharpMode_ae b)
  filter_upwards [ha, hb] with p hpa hpb
  simp (config := {congrConsts := false}) only [numberDensity, rawDensity, hpa, hpb]

def actualCoefficients (P : Primitives) (Lambda : ℝ) (hLambda : 0 ≤ Lambda) :=
  actualSourceCoefficients (c := 1) (T := P.tau) P.mu_pos hLambda
    (chiAt P Lambda) (chiAt_continuous P Lambda) (chiAt_range P Lambda)
    1 P.Phi P.Phi_integrable

def actualEntry (P : Primitives) (Lambda : ℝ) (hLambda : 0 ≤ Lambda)
    (a b : ℝ) : ℂ :=
  inner ℂ (sharpMode a)
    (sourceJ P.tau_pos.le 1 (actualCoefficients P Lambda hLambda) (sharpMode b))

/-- The canonical actual sourceJ, on the ORIGINAL sharp unfiltered packets,
is the full-momentum integral of the literal raw scalar density. -/
theorem actualEntry_raw (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (a b : ℝ) :
    actualEntry P Lambda hLambda.le a b =
      ∫ t in (0:ℝ)..P.tau,
        ∫ p, rawDensity P Lambda t a b p ∂momentumMeasure.prod momentumMeasure := by
  unfold actualEntry actualCoefficients
  try dsimp only
  rw [Physical.sourceJ_numberCoefficient (c := 1) P.tau_pos.le P.mu_pos hLambda.le
    (chiAt P Lambda) (chiAt_continuous P Lambda) (chiAt_range P Lambda)
    1 P.Phi P.Phi_integrable (sharpMode a) (sharpMode b)]
  norm_num only [Complex.ofReal_one, div_one, one_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  try dsimp only
  rw [(coefficients_full_momentum_integral 1 1 P.mu Lambda
    (chiAt P Lambda) P.Phi (chiAt_support P hLambda) t (sharpMode a) (sharpMode b)).1]
  exact integral_congr_ae (numberDensity_sharp_ae P Lambda t a b)

theorem rawDensity_off (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (t a b : ℝ) (p : Space × Space) (hp : p ∉ cutBall Lambda ×ˢ cutBall Lambda) :
    rawDensity P Lambda t a b p = 0 := by
  have hn : ¬ (‖p.1‖ ≤ 2 * Lambda ∧ ‖p.2‖ ≤ 2 * Lambda) := by
    simpa only [mem_prod, cutBall, Metric.mem_closedBall, dist_zero_right] using hp
  have ho : 2 * Lambda < ‖p.1‖ ∨ 2 * Lambda < ‖p.2‖ := by
    rcases not_and_or.mp hn with hu | hv
    · exact Or.inl (lt_of_not_ge hu)
    · exact Or.inr (lt_of_not_ge hv)
  have hz := (kernels_vanish_off_cutoff 1 1 P.mu Lambda (chiAt P Lambda) P.Phi
    (chiAt_support P hLambda) p.1 p.2 ho).1
  simp (config := {congrConsts := false}) only [rawDensity, numberKernelAt, hz, mul_zero, zero_mul]

/-- Actual integrability, as opposed to a bare equality of totalized integrals. -/
theorem rawDensity_integrable (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (t a b : ℝ) :
    Integrable (rawDensity P Lambda t a b) (momentumMeasure.prod momentumMeasure) := by
  have hi := (coefficient_densities_integrable (c := 1) (hbar := 1) (Lambda := Lambda)
    (by norm_num) (by norm_num) P.mu_pos hLambda.le (chiAt P Lambda) P.Phi
    (chiAt_continuous P Lambda) P.Phi_integrable (chiAt_range P Lambda)
    (chiAt_support P hLambda) t (sharpMode a) (sharpMode b)).1
  have hae := numberDensity_sharp_ae P Lambda t a b
  simp (config := {congrConsts := false}) only [cutMeasure, Measure.prod_restrict] at hi
  have hir : IntegrableOn (rawDensity P Lambda t a b)
      (cutBall Lambda ×ˢ cutBall Lambda) (momentumMeasure.prod momentumMeasure) :=
    hi.congr (ae_restrict_of_ae hae)
  exact hir.integrable_of_forall_notMem_eq_zero (rawDensity_off P hLambda t a b)

/-- Actual positive-normalization Haar structure, used only for the exact
Jacobian theorem. It changes neither states nor the momentum convention. -/
instance momentumHaar : Measure.IsAddHaarMeasure momentumMeasure := by
  unfold momentumMeasure
  apply Measure.IsAddHaarMeasure.smul (volume : Measure Space)
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)^3)).ne'

/-- BOTH real three-dimensional substitutions, hence Lambda^6.
The identity also holds for totalized Bochner integrals; the physical
integrability is earned separately and is not inferred from totalization. -/
theorem momentumProduct_scale (F : Space × Space → ℂ)
    {Lambda : ℝ} (hLambda : 0 < Lambda) :
    (∫ p, F p ∂momentumMeasure.prod momentumMeasure) =
      (Lambda : ℂ)^6 *
        ∫ p, F (Lambda • p.1, Lambda • p.2) ∂momentumMeasure.prod momentumMeasure := by
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (momentumMeasure.prod momentumMeasure)
    (f := fun p : Space × Space => F (Lambda • p.1, Lambda • p.2)) hLambda.le
  have hn : Module.finrank ℝ (Space × Space) = 6 := by
    simp (config := {congrConsts := false}) only [Module.finrank_prod, finrank_euclideanSpace_fin]
    all_goals norm_num
  simp (config := {congrConsts := false}) only [Prod.smul_fst, Prod.smul_snd, smul_smul,
    mul_inv_cancel₀ hLambda.ne', one_smul, hn] at h
  simpa only [Complex.real_smul, Complex.ofReal_pow] using h

/-- Fixed weights chi0(u)chi0(v); only full frequencies, packet phases and
the literal potential Fourier argument carry the parameter. -/
def fixedKernel (P : Primitives) (Lambda t : ℝ) (u v : Space) : ℂ :=
  phase ((omega 1 P.mu (Lambda • u) - omega 1 P.mu (Lambda • v)) * t) *
    ((2 : ℂ) * (P.chi0 u : ℂ) * (P.chi0 v : ℂ) *
      (numberFactor 1 P.mu (Lambda • u) (Lambda • v) : ℂ) *
      potentialFourier P.Phi (Lambda • (u - v)))

def fixedDensity (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) : ℂ :=
  star (sharpRaw a (Lambda • p.1)) * fixedKernel P Lambda t p.1 p.2 *
    sharpRaw b (Lambda • p.2)

theorem rawDensity_scaled (P : Primitives) {Lambda : ℝ} (hLambda : Lambda ≠ 0)
    (t a b : ℝ) (p : Space × Space) :
    rawDensity P Lambda t a b (Lambda • p.1, Lambda • p.2) =
      fixedDensity P Lambda t a b p := by
  delta rawDensity fixedDensity fixedKernel numberKernelAt numberKernel prefactor
  simp only [one_pow,div_one,mul_one,chiAt_scaled P hLambda,smul_sub]
  norm_num

theorem fixedDensity_integrable (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (t a b : ℝ) :
    Integrable (fixedDensity P Lambda t a b) (momentumMeasure.prod momentumMeasure) := by
  have hi := (rawDensity_integrable P hLambda t a b).comp_smul hLambda.ne'
  apply hi.congr
  exact ae_of_all _ fun p => by
    try dsimp only
    simpa only [Prod.smul_fst, Prod.smul_snd] using rawDensity_scaled P hLambda.ne' t a b p

def fixedMomentumMeasure : Measure (Space × Space) :=
  (cutMeasure 1).prod (cutMeasure 1)

instance fixedMomentumMeasure_finite : IsFiniteMeasure fixedMomentumMeasure := by
  unfold fixedMomentumMeasure
  infer_instance

theorem fixedDensity_off (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space)
    (hp : p ∉ cutBall 1 ×ˢ cutBall 1) : fixedDensity P Lambda t a b p = 0 := by
  have hn : ¬ (‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) := by
    simpa only [mem_prod, cutBall, Metric.mem_closedBall, dist_zero_right,
      mul_one] using hp
  rcases not_and_or.mp hn with hu | hv
  · simp (config := {congrConsts := false}) only [fixedDensity, fixedKernel, P.chi0_zero p.1 (lt_of_not_ge hu),
      Complex.ofReal_zero, mul_zero, zero_mul]
  · simp (config := {congrConsts := false}) only [fixedDensity, fixedKernel, P.chi0_zero p.2 (lt_of_not_ge hv),
      Complex.ofReal_zero, mul_zero, zero_mul]

theorem fixedDensity_integral_restrict (P : Primitives) (Lambda t a b : ℝ) :
    (∫ p, fixedDensity P Lambda t a b p ∂momentumMeasure.prod momentumMeasure) =
      ∫ p, fixedDensity P Lambda t a b p ∂fixedMomentumMeasure := by
  unfold fixedMomentumMeasure cutMeasure
  try dsimp only
  rw [Measure.prod_restrict]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fixedDensity_off P Lambda t a b)).symm

def scaledEntry (P : Primitives) (Lambda a b : ℝ) : ℂ :=
  (Lambda : ℂ)^6 * ∫ t in (0:ℝ)..P.tau,
    ∫ p, fixedDensity P Lambda t a b p ∂fixedMomentumMeasure

/-- Exact fixed compact momentum-domain return from the actual sourceJ.
No uncut nonzero hypothesis, mode filter or desired equality is a premise. -/
theorem actualEntry_scaled (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (a b : ℝ) : actualEntry P Lambda hLambda.le a b = scaledEntry P Lambda a b := by
  try dsimp only
  rw [actualEntry_raw P hLambda]
  unfold scaledEntry
  try dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  try dsimp only
  rw [momentumProduct_scale (rawDensity P Lambda t a b) hLambda]
  congr 1
  calc
    _ = ∫ p, fixedDensity P Lambda t a b p ∂momentumMeasure.prod momentumMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ (rawDensity_scaled P hLambda.ne' t a b)
    _ = _ := fixedDensity_integral_restrict P Lambda t a b

/-- Entire packet primitive. u and x are REAL; no complex norm occurs. -/
def beta (z : ℂ) (u : Space) : ℂ :=
  (V : ℂ)⁻¹ * ∫ x in Metric.ball (0 : Space) 1,
    Complex.exp (-Complex.I * z * (inner ℝ u x : ℂ))

/-- Literal compact-source Fourier primitive, with ordinary spatial dx. -/
def potentialTransform (Phi : Space → ℝ) (z : ℂ) (u : Space) : ℂ :=
  ∫ x, (Phi x : ℂ) * Complex.exp (-Complex.I * z * (inner ℝ u x : ℂ))

def radicand (mu : ℝ) (z : ℂ) (u : Space) : ℂ :=
  (mu : ℂ)^2 + z^2 * (‖u‖^2 : ℝ)

def epsilon (mu : ℝ) (z : ℂ) (u : Space) : ℂ :=
  Complex.exp (Complex.log (radicand mu z u) / 2)

def fourthRoot (mu : ℝ) (z : ℂ) (u : Space) : ℂ :=
  Complex.exp (Complex.log (radicand mu z u) / 4)

def symbol (mu : ℝ) (z : ℂ) (u v : Space) : ℂ :=
  fourthRoot mu z u * fourthRoot mu z v -
    (mu : ℂ)^2 / (2 * (fourthRoot mu z u * fourthRoot mu z v))

def radialFactor (mu : ℝ) (z : ℂ) (u v : Space) (s : ℝ) : ℂ :=
  beta z u * beta z v * (2 / (mu : ℂ)) * symbol mu z u v *
    Complex.exp (Complex.I * (s : ℂ) * (epsilon mu z u - epsilon mu z v))

def potentialMass (Phi : Space → ℝ) : ℝ := ∫ x, -Phi x
def sourceDensity (Phi : Space → ℝ) (x : Space) : ℝ := -Phi x / potentialMass Phi
def sourceFirstMoment (Phi : Space → ℝ) : ℝ := ∫ x, (x 0) * sourceDensity Phi x
def sourceMoment11 (Phi : Space → ℝ) : ℝ := ∫ x, (x 0)^2 * sourceDensity Phi x

theorem sourceDensity_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi) :
    Integrable (sourceDensity Phi) := hPhi.neg.div_const _

theorem sourceDensity_integral (Phi : Space → ℝ) (hW : potentialMass Phi ≠ 0) :
    (∫ x, sourceDensity Phi x) = 1 := by
  unfold sourceDensity
  rw [integral_div]
  exact div_self hW

theorem sourceDensity_nonneg (Phi : Space → ℝ) (hPhi : ∀ x, Phi x ≤ 0)
    (hW : 0 < potentialMass Phi) (x : Space) : 0 ≤ sourceDensity Phi x :=
  div_nonneg (neg_nonneg.mpr (hPhi x)) hW.le

/-- Every continuous observable is integrable against a compact L1 source.
This earns the moment applicability used by the coefficient lane. -/
theorem sourceDensity_mul_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hc : HasCompactSupport Phi) (f : Space → ℝ) (hf : Continuous f) :
    Integrable (fun x => f x * sourceDensity Phi x) := by
  have hi : IntegrableOn (fun x => f x * Phi x) (tsupport Phi) volume :=
    IntegrableOn.continuousOn_mul hf.continuousOn hPhi.integrableOn hc
  have hi' : Integrable (fun x => f x * Phi x) :=
    hi.integrable_of_forall_notMem_eq_zero fun x hx => by
      try dsimp only
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  convert hi'.neg.div_const (potentialMass Phi) using 1
  ext x
  simp (config := {congrConsts := false}) only [sourceDensity, Pi.neg_apply, neg_mul, mul_neg, mul_div_assoc]
  <;> ring

theorem sourceFirstMoment_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hc : HasCompactSupport Phi) : Integrable (fun x => (x 0) * sourceDensity Phi x) :=
  sourceDensity_mul_integrable Phi hPhi hc _ (by fun_prop)

theorem sourceMoment11_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hc : HasCompactSupport Phi) : Integrable (fun x => (x 0)^2 * sourceDensity Phi x) :=
  sourceDensity_mul_integrable Phi hPhi hc _ (by fun_prop)

def fieldMass (chi0 : Space → ℝ) : ℝ := ∫ u, chi0 u ∂momentumMeasure
def fieldDensity (chi0 : Space → ℝ) (u : Space) : ℝ := chi0 u / fieldMass chi0
def fieldExpectation (chi0 : Space → ℝ) (f : Space → ℝ) : ℝ :=
  ∫ u, f u * fieldDensity chi0 u ∂momentumMeasure
def fieldMoment11 (chi0 : Space → ℝ) : ℝ := fieldExpectation chi0 (fun u => (u 0)^2)

theorem chi0_integrable (P : Primitives) : Integrable P.chi0 momentumMeasure := by
  have hi : IntegrableOn P.chi0 (Metric.closedBall (0 : Space) 2) momentumMeasure :=
    P.chi0_continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro u hu
  apply P.chi0_zero
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hu

theorem fieldDensity_integrable (P : Primitives) :
    Integrable (fieldDensity P.chi0) momentumMeasure :=
  (chi0_integrable P).div_const _

theorem fieldDensity_integral (chi0 : Space → ℝ) (hI : fieldMass chi0 ≠ 0) :
    (∫ u, fieldDensity chi0 u ∂momentumMeasure) = 1 := by
  unfold fieldDensity
  rw [integral_div]
  exact div_self hI

theorem phase_add (r s : ℝ) : phase (r + s) = phase r * phase s := by
  unfold phase
  try dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Translation of the actual sharp spatial ball. This is a Fourier identity,
not a mode preparation hypothesis or UV filter. -/
theorem sharpRaw_translate (a : ℝ) (k : Space) :
    sharpRaw a k = phase (-inner ℝ k (center a)) * sharpPacketIntegral 1 0 k := by
  unfold sharpRaw sharpPacketIntegral sourceIntegralFourier
  try dsimp only
  rw [← integral_add_right_eq_self
    (fun x => phase (-inner ℝ k x) * Source.packetRaw 1 (center a) x) (center a)]
  simp_rw (config := {congrConsts := false}) [ActualFreeSourceSymmetry.packet_raw_translate, inner_add_right,
    neg_add, phase_add]
  try dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

theorem beta_real (Lambda : ℝ) (u : Space) :
    beta (Lambda : ℂ) u = (V : ℂ)⁻¹ *
      ∫ x in Metric.ball (0 : Space) 1, phase (-inner ℝ (Lambda • u) x) := by
  unfold beta phase
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    try dsimp only
    try dsimp only
    rw [real_inner_smul_left]
    congr 1
    push_cast
    ring

theorem beta_global (z : ℂ) (u : Space) :
    beta z u = (V : ℂ)⁻¹ * ∫ x,
      (Metric.ball (0 : Space) 1).indicator
        (fun x => Complex.exp (-Complex.I * z * (inner ℝ u x : ℂ))) x := by
  try dsimp only
  rw [integral_indicator measurableSet_ball]
  rfl

/-- Entire complex beta has the separately even momentum symmetry needed
by the low-order extraction; no complex norm is inserted into its definition. -/
theorem beta_even (z : ℂ) (u : Space) : beta z (-u) = beta z u := by
  try dsimp only
  rw [beta_global, beta_global]
  congr 1
  calc
    _ = ∫ x, (Metric.ball (0 : Space) 1).indicator
        (fun x => Complex.exp (-Complex.I * z * (inner ℝ u x : ℂ))) (-x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        try dsimp only
        have hb : (-x ∈ Metric.ball (0 : Space) 1) ↔ x ∈ Metric.ball (0 : Space) 1 := by
          simp (config := {congrConsts := false}) only [Metric.mem_ball, dist_zero_right, norm_neg]
        by_cases hx : x ∈ Metric.ball (0 : Space) 1
        · rw [indicator_of_mem hx, indicator_of_mem (hb.mpr hx), inner_neg_left,
            inner_neg_right]
        · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa only [hb] using hx)]
    _ = _ := integral_neg_eq_self
      (fun x => (Metric.ball (0 : Space) 1).indicator
        (fun x => Complex.exp (-Complex.I * z * (inner ℝ u x : ℂ))) x) volume

theorem sharpRaw_centered_integral (k : Space) :
    sharpPacketIntegral 1 0 k =
      (∫ x in Metric.ball (0 : Space) 1, phase (-inner ℝ k x)) /
        (Real.sqrt V : ℂ) := by
  unfold sharpPacketIntegral sourceIntegralFourier
  calc
    _ = ∫ x, (Metric.ball (0 : Space) 1).indicator
        (fun x => phase (-inner ℝ k x)) x * (1 / (Real.sqrt V : ℂ)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        try dsimp only
        by_cases hx : x ∈ Metric.ball (0 : Space) 1
        · simp (config := {congrConsts := false}) only [Source.packetRaw, indicator_of_mem hx, V]
        · simp (config := {congrConsts := false}) only [Source.packetRaw, indicator_of_notMem hx, mul_zero, zero_mul]
    _ = _ := by rw [integral_mul_const, integral_indicator measurableSet_ball]; ring

theorem sharpRaw_scaled_beta (Lambda a : ℝ) (u : Space) :
    sharpRaw a (Lambda • u) =
      phase (-inner ℝ (Lambda • u) (center a)) * (Real.sqrt V : ℂ) * beta (Lambda : ℂ) u := by
  try dsimp only
  rw [sharpRaw_translate, sharpRaw_centered_integral, beta_real]
  have hs : (Real.sqrt V : ℂ)^2 = (V : ℂ) := by
    exact_mod_cast Real.sq_sqrt V_pos.le
  have hV : (V : ℂ) ≠ 0 := by exact_mod_cast V_pos.ne'
  have hS : (Real.sqrt V : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr V_pos).ne'
  try dsimp only
  rw [← hs]
  field_simp [hS]
  <;> ring

theorem sharpRaw_centered_star (k : Space) :
    star (sharpPacketIntegral 1 0 k) = sharpPacketIntegral 1 0 k := by
  unfold sharpPacketIntegral sourceIntegralFourier
  change (starRingEnd ℂ) (∫ x, phase (-inner ℝ k x) * Source.packetRaw 1 0 x) = _
  try dsimp only
  rw [← integral_conj]
  calc
    _ = ∫ x, phase (-inner ℝ k (-x)) * Source.packetRaw 1 0 (-x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        try dsimp only
        have hr : star (Source.packetRaw 1 0 x) = Source.packetRaw 1 0 x := by
          by_cases hx : x ∈ Metric.ball (0 : Space) 1 <;> simp (config := {congrConsts := false}) [Source.packetRaw, hx]
        change star (phase (-inner ℝ k x) * Source.packetRaw 1 0 x) = _
        try dsimp only
        rw [star_mul, star_phase, hr,
          ActualFreeSourceSymmetry.packet_raw_centered_even, inner_neg_right]
        simp (config := {congrConsts := false}) only [neg_neg]
        ring
    _ = _ := integral_neg_eq_self
      (fun x => phase (-inner ℝ k x) * Source.packetRaw 1 0 x) volume

/-- On the real parameter line the centered beta is real. This is proved
from reflection of the original ball; no desired Fourier parity is supplied. -/
theorem beta_real_star (Lambda : ℝ) (u : Space) :
    star (beta (Lambda : ℂ) u) = beta (Lambda : ℂ) u := by
  have he := sharpRaw_scaled_beta Lambda 0 u
  simp (config := {congrConsts := false}) only [center, zero_smul, inner_zero_right, neg_zero, phase,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at he
  have hs := sharpRaw_centered_star (Lambda • u)
  have hc := congrArg star he
  have hS : (Real.sqrt V : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr V_pos).ne'
  simp (config := {congrConsts := false}) only [sharpRaw, center, zero_smul] at he hc
  try dsimp only
  rw [hs, he] at hc
  simp (config := {congrConsts := false}) only [star_mul, Complex.star_def, Complex.conj_ofReal] at hc
  exact mul_left_cancel₀ hS (by simpa (config := {congrConsts := false}) only [mul_comm] using hc.symm)

theorem potentialTransform_real (Phi : Space → ℝ) (Lambda : ℝ) (u : Space) :
    potentialTransform Phi (Lambda : ℂ) u = potentialFourier Phi (Lambda • u) := by
  unfold potentialTransform potentialFourier phase
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    try dsimp only
    try dsimp only
    rw [real_inner_smul_left]
    congr 2
    push_cast
    ring

/-- Fixed real full-frequency scalar, matching the analytic lane's symbol
after its independent positive-real principal-root bridge. -/
def realRadialFactor (P : Primitives) (Lambda : ℝ) (u v : Space) (s : ℝ) : ℂ :=
  beta (Lambda : ℂ) u * beta (Lambda : ℂ) v * (2 / (P.mu : ℂ)) *
    (numberFactor 1 P.mu (Lambda • u) (Lambda • v) : ℂ) *
    phase ((omega 1 P.mu (Lambda • u) - omega 1 P.mu (Lambda • v)) * s)

def expandedDensity (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) : ℂ :=
  (P.mu : ℂ) * (V : ℂ) * realRadialFactor P Lambda p.1 p.2 t *
    phase (inner ℝ (Lambda • p.1) (center a) - inner ℝ (Lambda • p.2) (center b)) *
    potentialTransform P.Phi (Lambda : ℂ) (p.1 - p.2) *
    (P.chi0 p.1 : ℂ) * (P.chi0 p.2 : ℂ)

set_option maxHeartbeats 800000 in
/-- The full fixed-domain density has the literal beta/potential form used
by the moment and analytic lanes. Full numberFactor and time phase survive. -/
theorem fixedDensity_expanded (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) :
    fixedDensity P Lambda t a b p = expandedDensity P Lambda t a b p := by
  try dsimp only
  rw [fixedDensity, sharpRaw_scaled_beta, sharpRaw_scaled_beta]
  simp (config := {congrConsts := false}) only [star_mul, star_phase, beta_real_star, Complex.star_def, Complex.conj_ofReal,
    neg_neg]
  try dsimp only
  rw [fixedKernel, expandedDensity, realRadialFactor, potentialTransform_real]
  simp (config := {congrConsts := false}) only [sub_eq_add_neg, phase_add]
  have hs : (Real.sqrt V : ℂ)^2 = (V : ℂ) := by
    exact_mod_cast Real.sq_sqrt V_pos.le
  have hm : (P.mu : ℂ) ≠ 0 := by exact_mod_cast P.mu_pos.ne'
  try dsimp only
  rw [← hs]
  field_simp [hm]
  <;> ring

theorem actualEntry_expanded (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (a b : ℝ) :
    actualEntry P Lambda hLambda.le a b =
      (Lambda : ℂ)^6 * ∫ t in (0:ℝ)..P.tau,
        ∫ p, expandedDensity P Lambda t a b p ∂fixedMomentumMeasure := by
  try dsimp only
  rw [actualEntry_scaled P hLambda]
  unfold scaledEntry
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  apply integral_congr_ae
  exact ae_of_all _ (fixedDensity_expanded P Lambda t a b)

def sourcePhaseExpectation (Phi : Space → ℝ) (Lambda a b : ℝ) (u v : Space) : ℂ :=
  ∫ x, (sourceDensity Phi x : ℂ) *
    phase (Lambda * (inner ℝ u (center a - x) - inner ℝ v (center b - x)))

theorem sourcePhase_integrable (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (Lambda a b : ℝ) (u v : Space) :
    Integrable (fun x => (sourceDensity Phi x : ℂ) *
      phase (Lambda * (inner ℝ u (center a - x) - inner ℝ v (center b - x)))) := by
  apply (sourceDensity_integrable Phi hPhi).ofReal.mul_bdd
    ((phase_continuous.comp (by fun_prop : Continuous
      (fun x : Space => Lambda * (inner ℝ u (center a - x) -
        inner ℝ v (center b - x))))).aestronglyMeasurable)
  exact ae_of_all _ fun x => le_of_eq (norm_phase _)

theorem phaseCenters_source (Lambda a b : ℝ) (u v x : Space) :
    phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
      phase (-inner ℝ (Lambda • (u - v)) x) =
    phase (Lambda * (inner ℝ u (center a - x) - inner ℝ v (center b - x))) := by
  try dsimp only
  rw [← phase_add]
  congr 1
  simp (config := {congrConsts := false}) only [real_inner_smul_left, inner_sub_left, inner_sub_right]
  ring

theorem phase_potential_expectation (Phi : Space → ℝ) (hW : potentialMass Phi ≠ 0)
    (Lambda a b : ℝ) (u v : Space) :
    phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
      potentialTransform Phi (Lambda : ℂ) (u - v) =
    -(potentialMass Phi : ℂ) * sourcePhaseExpectation Phi Lambda a b u v := by
  try dsimp only
  rw [potentialTransform_real]
  unfold potentialFourier sourcePhaseExpectation
  try dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    try dsimp only
    have hWC : (potentialMass Phi : ℂ) ≠ 0 := by exact_mod_cast hW
    have hr : (Phi x : ℂ) = -(potentialMass Phi : ℂ) * (sourceDensity Phi x : ℂ) := by
      unfold sourceDensity
      push_cast
      field_simp [hWC]
      <;> ring
    try dsimp only
    rw [hr]
    calc
      _ = -(potentialMass Phi : ℂ) * (sourceDensity Phi x : ℂ) *
          (phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
            phase (-inner ℝ (Lambda • (u - v)) x)) := by ring
      _ = _ := by rw [phaseCenters_source]; ring

def normalizedDensity (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) : ℂ :=
  realRadialFactor P Lambda p.1 p.2 t *
    (fieldDensity P.chi0 p.1 : ℂ) * (fieldDensity P.chi0 p.2 : ℂ) *
    sourcePhaseExpectation P.Phi Lambda a b p.1 p.2

def normalizedEntry (P : Primitives) (Lambda a b : ℝ) : ℂ :=
  (P.tau : ℂ)⁻¹ * ∫ t in (0:ℝ)..P.tau,
    ∫ p, normalizedDensity P Lambda t a b p ∂fixedMomentumMeasure

/-- P6429's C, with the signed potential mass and one source insertion. -/
def C (P : Primitives) : ℝ :=
  -P.mu * P.tau * V * potentialMass P.Phi * (fieldMass P.chi0)^2

theorem expandedDensity_normalized (P : Primitives)
    (hW : potentialMass P.Phi ≠ 0) (hI : fieldMass P.chi0 ≠ 0)
    (Lambda t a b : ℝ) (p : Space × Space) :
    expandedDensity P Lambda t a b p =
      (-P.mu * V * potentialMass P.Phi * (fieldMass P.chi0)^2 : ℝ) *
        normalizedDensity P Lambda t a b p := by
  unfold expandedDensity normalizedDensity
  try dsimp only
  rw [show (P.mu : ℂ) * (V : ℂ) * realRadialFactor P Lambda p.1 p.2 t *
      phase (inner ℝ (Lambda • p.1) (center a) - inner ℝ (Lambda • p.2) (center b)) *
      potentialTransform P.Phi (Lambda : ℂ) (p.1 - p.2) =
      (P.mu : ℂ) * (V : ℂ) * realRadialFactor P Lambda p.1 p.2 t *
        (phase (inner ℝ (Lambda • p.1) (center a) - inner ℝ (Lambda • p.2) (center b)) *
          potentialTransform P.Phi (Lambda : ℂ) (p.1 - p.2)) by ring]
  try dsimp only
  rw [phase_potential_expectation P.Phi hW]
  unfold fieldDensity
  have hIC : (fieldMass P.chi0 : ℂ) ≠ 0 := by exact_mod_cast hI
  push_cast
  field_simp [hIC]
  <;> ring

/-- Exact equation (6): the normalized compact-domain expectation, earned
from the actual source entry. hW/hI are scalar denominators only; their
strict positivity is earned by the independent actual sphere/moment lane. -/
theorem actualEntry_normalized (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (hW : potentialMass P.Phi ≠ 0) (hI : fieldMass P.chi0 ≠ 0) (a b : ℝ) :
    actualEntry P Lambda hLambda.le a b =
      (C P : ℂ) * (Lambda : ℂ)^6 * normalizedEntry P Lambda a b := by
  try dsimp only
  rw [actualEntry_expanded P hLambda]
  have he : (∫ t in (0:ℝ)..P.tau,
      ∫ p, expandedDensity P Lambda t a b p ∂fixedMomentumMeasure) =
      (-P.mu * V * potentialMass P.Phi * (fieldMass P.chi0)^2 : ℝ) *
        ∫ t in (0:ℝ)..P.tau,
          ∫ p, normalizedDensity P Lambda t a b p ∂fixedMomentumMeasure := by
    try dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    try dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (expandedDensity_normalized P hW hI Lambda t a b)
  try dsimp only
  rw [he]
  unfold C normalizedEntry
  have ht : (P.tau : ℂ) ≠ 0 := by exact_mod_cast P.tau_pos.ne'
  push_cast
  field_simp [ht]
  <;> ring

/-! Spatial flattening for the independent compact-parameter theorem. The
source coordinate, and both original sharp packet coordinates, are kept. -/

def unitBallMeasure : Measure Space := volume.restrict (Metric.closedBall 0 1)
def sourceMeasure (P : Primitives) : Measure Space := volume.restrict (tsupport P.Phi)
abbrev SpatialSample := Space × (Space × Space)
def spatialMeasure (P : Primitives) : Measure SpatialSample :=
  (sourceMeasure P).prod (unitBallMeasure.prod unitBallMeasure)

instance unitBallMeasure_finite : IsFiniteMeasure unitBallMeasure where
  measure_univ_lt_top := by
    simp (config := {congrConsts := false}) only [unitBallMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_closedBall (0 : Space) 1).measure_lt_top

instance sourceMeasure_finite (P : Primitives) : IsFiniteMeasure (sourceMeasure P) where
  measure_univ_lt_top := by
    simp (config := {congrConsts := false}) only [sourceMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact P.Phi_compact.measure_lt_top

instance spatialMeasure_finite (P : Primitives) : IsFiniteMeasure (spatialMeasure P) := by
  unfold spatialMeasure
  infer_instance

theorem unitBallMeasure_eq_open :
    unitBallMeasure = volume.restrict (Metric.ball (0 : Space) 1) := by
  apply (Measure.restrict_congr_set ?_).symm
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
  · exact (Measure.addHaar_closedBall_eq_addHaar_ball
      (volume : Measure Space) (0 : Space) 1).le
  · exact measurableSet_ball.nullMeasurableSet
  · exact (isCompact_closedBall (0 : Space) 1).measure_ne_top

theorem sourceMeasure_potentialFourier (P : Primitives) (k : Space) :
    (∫ x, (P.Phi x : ℂ) * phase (-inner ℝ k x) ∂sourceMeasure P) =
      potentialFourier P.Phi k := by
  unfold sourceMeasure potentialFourier
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp (config := {congrConsts := false}) only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]



def spatialPhase (Lambda a b : ℝ) (u v : Space) (r : SpatialSample) : ℂ :=
  phase (Lambda * (inner ℝ u (center a + r.2.1 - r.1) -
    inner ℝ v (center b + r.2.2 - r.1)))

def spatialIntegral (P : Primitives) (Lambda a b : ℝ) (u v : Space) : ℂ :=
  ∫ r, (P.Phi r.1 : ℂ) * spatialPhase Lambda a b u v r ∂spatialMeasure P

theorem spatialPhase_split (Lambda a b : ℝ) (u v : Space) (r : SpatialSample) :
    spatialPhase Lambda a b u v r =
      phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
      phase (-inner ℝ (Lambda • (u - v)) r.1) *
      phase (inner ℝ (Lambda • u) r.2.1) * phase (-inner ℝ (Lambda • v) r.2.2) := by
  simp (config := {congrConsts := false}) only [← phase_add, spatialPhase]
  congr 1
  simp (config := {congrConsts := false}) only [real_inner_smul_left, inner_add_right, inner_sub_right, inner_sub_left]
  ring

theorem spatialIntegral_split (P : Primitives) (Lambda a b : ℝ) (u v : Space) :
    spatialIntegral P Lambda a b u v =
      phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
      potentialFourier P.Phi (Lambda • (u - v)) *
      (∫ y, phase (inner ℝ (Lambda • u) y) ∂unitBallMeasure) *
      (∫ y, phase (-inner ℝ (Lambda • v) y) ∂unitBallMeasure) := by
  unfold spatialIntegral spatialMeasure
  calc
    _ = phase (inner ℝ (Lambda • u) (center a) - inner ℝ (Lambda • v) (center b)) *
        ∫ r : SpatialSample,
          ((P.Phi r.1 : ℂ) * phase (-inner ℝ (Lambda • (u - v)) r.1)) *
          (phase (inner ℝ (Lambda • u) r.2.1) * phase (-inner ℝ (Lambda • v) r.2.2))
          ∂(sourceMeasure P).prod (unitBallMeasure.prod unitBallMeasure) := by
      try dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by try dsimp only; rw [spatialPhase_split]; ring
    _ = _ := by
      rw [integral_prod_mul (μ := sourceMeasure P)
        (ν := unitBallMeasure.prod unitBallMeasure)
        (fun x : Space => (P.Phi x : ℂ) * phase (-inner ℝ (Lambda • (u-v)) x))
        (fun yy : Space × Space => phase (inner ℝ (Lambda • u) yy.1) *
          phase (-inner ℝ (Lambda • v) yy.2)),
        integral_prod_mul (μ := unitBallMeasure) (ν := unitBallMeasure)
          (fun y : Space => phase (inner ℝ (Lambda • u) y))
          (fun y : Space => phase (-inner ℝ (Lambda • v) y)),
        sourceMeasure_potentialFourier]
      ring

theorem spatialIntegrand_integrable (P : Primitives) (Lambda a b : ℝ) (u v : Space) :
    Integrable (fun r : SpatialSample => (P.Phi r.1 : ℂ) * spatialPhase Lambda a b u v r)
      (spatialMeasure P) := by
  have hw : Integrable (fun r : SpatialSample => (P.Phi r.1 : ℂ)) (spatialMeasure P) := by
    have hi : Integrable (fun x : Space => (P.Phi x : ℂ)) (sourceMeasure P) :=
      P.Phi_integrable.ofReal.restrict
    have hc : Integrable (fun _ : Space × Space => (1 : ℂ))
        (unitBallMeasure.prod unitBallMeasure) := integrable_const _
    simpa only [spatialMeasure, sourceMeasure, mul_one] using hi.mul_prod hc
  have hc : Continuous (spatialPhase Lambda a b u v) := by
    unfold spatialPhase
    exact phase_continuous.comp (by fun_prop)
  apply hw.mul_bdd hc.aestronglyMeasurable
  exact ae_of_all _ fun r => le_of_eq (norm_phase _)

def flattenedSpatialDensity (P : Primitives) (Lambda t a b : ℝ) (p : Space × Space) : ℂ :=
  (2 / (V : ℂ)) * (P.chi0 p.1 : ℂ) * (P.chi0 p.2 : ℂ) *
    (numberFactor 1 P.mu (Lambda • p.1) (Lambda • p.2) : ℂ) *
    phase ((omega 1 P.mu (Lambda • p.1) - omega 1 P.mu (Lambda • p.2)) * t) *
    spatialIntegral P Lambda a b p.1 p.2

/-- Exact packet/source integral flattening, including the normalization
2/V of the two original sharp packet integrals. -/
theorem fixedDensity_flattenedSpatial (P : Primitives) (Lambda t a b : ℝ)
    (p : Space × Space) :
    fixedDensity P Lambda t a b p = flattenedSpatialDensity P Lambda t a b p := by
  have hV : (V : ℂ) ≠ 0 := by exact_mod_cast V_pos.ne'
  have hmu : (P.mu : ℂ) ≠ 0 := by exact_mod_cast P.mu_pos.ne'
  have hNeg (w : Space) : (∫ y, phase (-inner ℝ (Lambda • w) y) ∂unitBallMeasure) =
      (V : ℂ) * beta (Lambda : ℂ) w := by
    rw [unitBallMeasure_eq_open, beta_real]
    field_simp [hV]
  have hPos (w : Space) : (∫ y, phase (inner ℝ (Lambda • w) y) ∂unitBallMeasure) =
      (V : ℂ) * beta (Lambda : ℂ) w := by
    simpa (config := {congrConsts := false}) only [smul_neg, inner_neg_left, neg_neg,
      beta_even] using hNeg (-w)
  rw [fixedDensity_expanded]
  unfold expandedDensity flattenedSpatialDensity
  rw [spatialIntegral_split, hPos, hNeg, potentialTransform_real]
  unfold realRadialFactor
  field_simp [hV, hmu]
  <;> ring

theorem actualEntry_flattenedSpatial (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (a b : ℝ) :
    actualEntry P Lambda hLambda.le a b =
      (Lambda : ℂ)^6 * ∫ t in (0:ℝ)..P.tau,
        ∫ p, flattenedSpatialDensity P Lambda t a b p ∂fixedMomentumMeasure := by
  try dsimp only
  rw [actualEntry_scaled P hLambda]
  unfold scaledEntry
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  apply integral_congr_ae
  exact ae_of_all _ (fixedDensity_flattenedSpatial P Lambda t a b)

abbrev Sample := (ℝ × (Space × Space)) × SpatialSample
def sampleSet (P : Primitives) : Set Sample :=
  (Icc 0 P.tau ×ˢ (Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 2)) ×ˢ
    (tsupport P.Phi ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
def sampleBaseMeasure : Measure Sample :=
  ((volume : Measure ℝ).prod (momentumMeasure.prod momentumMeasure)).prod
    ((volume : Measure Space).prod ((volume : Measure Space).prod volume))
def sampleMeasure (P : Primitives) : Measure Sample :=
  ((volume.restrict (Icc 0 P.tau)).prod fixedMomentumMeasure).prod (spatialMeasure P)

theorem sampleSet_compact (P : Primitives) : IsCompact (sampleSet P) :=
  (isCompact_Icc.prod ((isCompact_closedBall 0 2).prod (isCompact_closedBall 0 2))).prod
    (P.Phi_compact.prod ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)))

theorem sampleMeasure_eq_restrict (P : Primitives) :
    sampleMeasure P = sampleBaseMeasure.restrict (sampleSet P) := by
  simp (config := {congrConsts := false}) only [sampleMeasure, sampleBaseMeasure, sampleSet, fixedMomentumMeasure,
    cutMeasure, cutBall, spatialMeasure, sourceMeasure, unitBallMeasure, mul_one,
    Measure.prod_restrict]

def sampleWeight (P : Primitives) (r : Sample) : ℂ := (P.Phi r.2.1 : ℂ)

def sampleAmplitude (P : Primitives) (Lambda a b : ℝ) (r : Sample) : ℂ :=
  (2 / (V : ℂ)) * (P.chi0 r.1.2.1 : ℂ) * (P.chi0 r.1.2.2 : ℂ) *
    (numberFactor 1 P.mu (Lambda • r.1.2.1) (Lambda • r.1.2.2) : ℂ) *
    phase ((omega 1 P.mu (Lambda • r.1.2.1) -
      omega 1 P.mu (Lambda • r.1.2.2)) * r.1.1) *
    spatialPhase Lambda a b r.1.2.1 r.1.2.2 r.2

def sampleDensity (P : Primitives) (Lambda a b : ℝ) (r : Sample) : ℂ :=
  sampleAmplitude P Lambda a b r * sampleWeight P r

theorem numberFactor_continuous_scaled (P : Primitives) (Lambda : ℝ) :
    Continuous (fun p : Space × Space => numberFactor 1 P.mu (Lambda • p.1) (Lambda • p.2)) := by
  have hω : Continuous (fun u : Space => omega 1 P.mu (Lambda • u)) := by
    unfold omega
    fun_prop
  have hωp (u : Space) : 0 < omega 1 P.mu (Lambda • u) :=
    P.mu_pos.trans_le (mu_le_omega P.mu_pos.le _)
  unfold numberFactor
  apply Continuous.div
  · exact ((hω.comp continuous_fst).mul (hω.comp continuous_snd)).sub continuous_const
  · exact ((hω.comp continuous_fst).mul (hω.comp continuous_snd)).sqrt
  · intro p
    exact (Real.sqrt_pos.mpr (mul_pos (hωp p.1) (hωp p.2))).ne'

theorem sampleAmplitude_continuous (P : Primitives) (Lambda a b : ℝ) :
    Continuous (sampleAmplitude P Lambda a b) := by
  have hnf := (numberFactor_continuous_scaled P Lambda).comp
    (continuous_fst.snd : Continuous (fun r : Sample => r.1.2))
  have hsp : Continuous (fun r : Sample => spatialPhase Lambda a b r.1.2.1 r.1.2.2 r.2) := by
    unfold spatialPhase
    exact phase_continuous.comp (by fun_prop)
  have hχ1 : Continuous (fun r : Sample => P.chi0 r.1.2.1) :=
    P.chi0_continuous.comp (by fun_prop)
  have hχ2 : Continuous (fun r : Sample => P.chi0 r.1.2.2) :=
    P.chi0_continuous.comp (by fun_prop)
  have hω : Continuous (omega 1 P.mu) := by delta omega; fun_prop
  have ht : Continuous (fun r : Sample =>
      phase ((omega 1 P.mu (Lambda • r.1.2.1) -
        omega 1 P.mu (Lambda • r.1.2.2)) * r.1.1)) :=
    phase_continuous.comp (by fun_prop)
  exact ((((continuous_const.mul (Complex.continuous_ofReal.comp hχ1)).mul
    (Complex.continuous_ofReal.comp hχ2)).mul
    (Complex.continuous_ofReal.comp hnf)).mul ht).mul hsp

theorem sampleWeight_integrable (P : Primitives) : Integrable (sampleWeight P) (sampleMeasure P) := by
  have hx : Integrable (fun x : Space => (P.Phi x : ℂ)) (sourceMeasure P) :=
    P.Phi_integrable.ofReal.restrict
  have hy : Integrable (fun _ : Space × Space => (1 : ℂ))
      (unitBallMeasure.prod unitBallMeasure) := integrable_const _
  have hs : Integrable (fun r : SpatialSample => (P.Phi r.1 : ℂ)) (spatialMeasure P) := by
    simpa only [spatialMeasure, sourceMeasure, mul_one] using hx.mul_prod hy
  have ht : Integrable (fun _ : ℝ × (Space × Space) => (1 : ℂ))
      ((volume.restrict (Icc 0 P.tau)).prod fixedMomentumMeasure) := integrable_const _
  simpa only [sampleWeight, sampleMeasure, one_mul] using ht.mul_prod hs

/-- Joint source/time/momentum/packet integrability is earned from the
primitive compact source and continuous full positive-mass symbol. -/
theorem sampleDensity_integrable (P : Primitives) (Lambda a b : ℝ) :
    Integrable (sampleDensity P Lambda a b) (sampleMeasure P) := by
  have hc := sampleAmplitude_continuous P Lambda a b
  obtain ⟨M, hM⟩ := (sampleSet_compact P).exists_bound_of_continuousOn hc.continuousOn
  have hae : ∀ᵐ r ∂sampleMeasure P, r ∈ sampleSet P := by
    try dsimp only
    rw [sampleMeasure_eq_restrict]
    exact ae_restrict_mem (sampleSet_compact P).measurableSet
  apply (sampleWeight_integrable P).bdd_mul hc.aestronglyMeasurable
  filter_upwards [hae] with r hr
  exact hM r hr

theorem sampleDensity_spatial_integral (P : Primitives) (Lambda t a b : ℝ)
    (p : Space × Space) :
    (∫ r, sampleDensity P Lambda a b ((t,p),r) ∂spatialMeasure P) =
      flattenedSpatialDensity P Lambda t a b p := by
  unfold sampleDensity sampleAmplitude sampleWeight flattenedSpatialDensity spatialIntegral
  try dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by ring

/-- The literal actual sourceJ is exactly a SINGLE compact sample integral.
This pays the nested-to-product Fubini applicability before any analyticity
or Cauchy-coefficient theorem is used. -/
theorem actualEntry_sample (P : Primitives) {Lambda : ℝ} (hLambda : 0 < Lambda)
    (a b : ℝ) :
    actualEntry P Lambda hLambda.le a b =
      (Lambda : ℂ)^6 * ∫ r, sampleDensity P Lambda a b r ∂sampleMeasure P := by
  try dsimp only
  rw [actualEntry_flattenedSpatial P hLambda]
  congr 1
  have hi := sampleDensity_integrable P Lambda a b
  change Integrable (sampleDensity P Lambda a b)
    (((volume.restrict (Icc 0 P.tau)).prod fixedMomentumMeasure).prod (spatialMeasure P)) at hi
  try dsimp only
  delta sampleMeasure
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le P.tau_pos.le]
  apply intervalIntegral.integral_congr
  intro t ht
  apply integral_congr_ae
  exact ae_of_all _ fun p => (sampleDensity_spatial_integral P Lambda t a b p).symm

theorem potentialFourier_zero_mass (Phi : Space → ℝ) :
    potentialFourier Phi 0 = -(potentialMass Phi : ℂ) := by
  delta potentialFourier
  simp only [inner_zero_left,neg_zero,phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one]
  calc
    _ = ((∫ x, Phi x:ℝ):ℂ) := integral_ofReal
    _ = _ := by
      unfold potentialMass
      rw [integral_neg]
      push_cast
      ring

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Model
end

/-! P6429 SOURCE CANDIDATE ONLY / ROOT owns first qualification.
Actual original half-sum sphere potential, its earned positive compact
moment, and the mixed coefficient algebra. No desired J jet/nonzero field
is data. The joined Model/Analytic components precede this namespace.
Private geometry/integration helpers carry no public proof credit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
abbrev Space := ActualPhysicalSourceKernel.Space

/-- The original four disjoint balls translated to their common midpoint. -/
def centers (b d : ℝ) : Fin 4 → Space := ![
  EuclideanSpace.single 0 (-b-d/2), EuclideanSpace.single 0 (-d/2),
  EuclideanSpace.single 0 (d/2), EuclideanSpace.single 0 (b+d/2)]

/-- Lawful exterior profile data, independent of the desired coefficient.
Smooth profiles used physically are included; only continuity is used here. -/
structure ExteriorProfile where
  eta : ℝ → ℝ
  continuous_eta : Continuous eta
  nonneg : ∀ r, 0 ≤ eta r
  le_one : ∀ r, eta r ≤ 1
  one : ∀ r, 0 ≤ r → r ≤ 1 → eta r = 1
  zero : ∀ r, 2 ≤ r → eta r = 0

/-- One explicit original admissible smooth exterior/field profile.
The squared argument also makes its radial spatial realization smooth at zero. -/
def standardExterior : ExteriorProfile where
  eta r := Real.smoothTransition ((4-r^2)/3)
  continuous_eta := Real.smoothTransition.continuous.comp (by fun_prop)
  nonneg r := Real.smoothTransition.nonneg _
  le_one r := Real.smoothTransition.le_one _
  one r hr hr1 := Real.smoothTransition.one_of_one_le (by
    have hs : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
    linarith)
  zero r hr := Real.smoothTransition.zero_of_nonpos (by
    have hs : 4 ≤ r^2 := by nlinarith [sq_nonneg (r-2)]
    linarith)

def standardField (u : Space) : ℝ := standardExterior.eta ‖u‖

theorem standardField_continuous : Continuous standardField :=
  standardExterior.continuous_eta.comp continuous_norm

theorem standardField_range (u : Space) : 0≤standardField u ∧ standardField u≤1 :=
  ⟨standardExterior.nonneg _,standardExterior.le_one _⟩

theorem standardField_radial (u v : Space) (h : ‖u‖=‖v‖) :
    standardField u=standardField v := by unfold standardField; rw [h]

theorem standardField_one (u : Space) (h : ‖u‖≤1) : standardField u=1 :=
  standardExterior.one _ (norm_nonneg _) h

theorem standardField_zero (u : Space) (h : 2<‖u‖) : standardField u=0 :=
  standardExterior.zero _ h.le

/-- EXACT common unit-strength half-sum of uniform sphere potentials,
with one compact exterior cutoff centered at the four-ball midpoint. -/
def spherePotential (b d B : ℝ) (eta : ExteriorProfile) (x : Space) : ℝ :=
  eta.eta (‖x‖/B) * Source.potential 1 1 1 (centers b d) x

def sphereDensity (b d B : ℝ) (eta : ExteriorProfile) (x : Space) : ℝ :=
  -spherePotential b d B eta x

def sourceMass (b d B : ℝ) (eta : ExteriorProfile) : ℝ :=
  ∫ x, sphereDensity b d B eta x

def sourceMomentNumerator (b d B : ℝ) (eta : ExteriorProfile) : ℝ :=
  ∫ x, (x 0)^2 * sphereDensity b d B eta x

/-- Integral definition, not a desired-sign/moment hypothesis. -/
def sourceMoment (b d B : ℝ) (eta : ExteriorProfile) : ℝ :=
  sourceMomentNumerator b d B eta / sourceMass b d B eta

private theorem center_norm_le {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (j : Fin 4) : ‖centers b d j‖ ≤ b+d/2 := by
  fin_cases j <;> simp (config := {congrConsts := false}) [centers, EuclideanSpace.norm_single,
    Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hd,
    abs_of_nonpos (by linarith : -b-d/2 ≤ 0),
    abs_of_nonpos (by linarith : -d/2 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ d/2),
    abs_of_nonneg (by linarith : 0 ≤ b+d/2)] <;> linarith

private theorem sphereDensity_nonneg (b d B : ℝ) (eta : ExteriorProfile) (x : Space) :
    0 ≤ sphereDensity b d B eta x := by
  unfold sphereDensity spherePotential
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (eta.nonneg _)
    (Source.potential_nonpositive (centers b d) (by norm_num) (by norm_num)
      (by norm_num) x))

private theorem sphereDensity_le_three (b d B : ℝ) (eta : ExteriorProfile) (x : Space) :
    sphereDensity b d B eta x ≤ 3 := by
  have hn := Source.potential_nonpositive (centers b d) (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) x
  have hu := Source.potential_abs_upper (centers b d) (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) x
  try dsimp only
  rw [abs_of_nonpos hn] at hu
  have hmul := mul_le_mul_of_nonneg_right (eta.le_one (‖x‖/B)) (neg_nonneg.mpr hn)
  unfold sphereDensity spherePotential
  nlinarith

private theorem sphereDensity_eq_zero {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) (x : Space) (hx : 2*B ≤ ‖x‖) :
    sphereDensity b d B eta x = 0 := by
  unfold sphereDensity spherePotential
  try dsimp only
  rw [eta.zero _ ((le_div_iff₀ hB).2 (by linarith)), zero_mul, neg_zero]

private theorem sphereDensity_continuous (b d B : ℝ) (eta : ExteriorProfile) :
    Continuous (sphereDensity b d B eta) := by
  unfold sphereDensity spherePotential
  exact ((eta.continuous_eta.comp (continuous_norm.div_const B)).mul
    (ActualNormalizedMeshReturn.Scalar.continuous_potential
      (by norm_num : (0:ℝ)<1) 1 1 (centers b d))).neg

private theorem sphereDensity_compact {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) : HasCompactSupport (sphereDensity b d B eta) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0:Space) (2*B))
    isClosed_closedBall
  intro x hx
  apply sphereDensity_eq_zero (b := b) (d := d) hB eta x
  have hx' : ¬‖x‖ ≤ 2*B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  exact (lt_of_not_ge hx').le

private theorem sphereDensity_integrable {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) : Integrable (sphereDensity b d B eta) :=
  (sphereDensity_continuous b d B eta).integrable_of_hasCompactSupport
    (sphereDensity_compact (b := b) (d := d) hB eta)

private theorem sourceNumerator_integrable {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) : Integrable (fun x : Space =>
      (x 0)^2 * sphereDensity b d B eta x) := by
  have hc : Continuous (fun x : Space => (x 0)^2 * sphereDensity b d B eta x) :=
    (show Continuous (fun x : Space => (x 0)^2) by fun_prop).mul (sphereDensity_continuous b d B eta)
  apply hc.integrable_of_hasCompactSupport
  exact (sphereDensity_compact (b := b) (d := d) hB eta).mul_left

/-- The actual source primitive meets the canonical source integrability
hypothesis; no moment/readout assumption is used. -/
theorem spherePotential_integrable {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) : Integrable (spherePotential b d B eta) := by
  have h := sphereDensity_integrable (b := b) (d := d) hB eta
  convert h.neg using 1
  funext x
  simp (config := {congrConsts := false}) only [Pi.neg_apply, sphereDensity, neg_neg]

theorem spherePotential_nonpos (b d B : ℝ) (eta : ExteriorProfile) (x : Space) :
    spherePotential b d B eta x≤0 := by
  exact neg_nonneg.mp (sphereDensity_nonneg b d B eta x)

theorem spherePotential_compact {b d B : ℝ} (hB : 0<B) (eta : ExteriorProfile) :
    HasCompactSupport (spherePotential b d B eta) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0:Space) (2*B)) isClosed_closedBall
  intro x hx
  have hd := sphereDensity_eq_zero (b := b) (d := d) hB eta x (by
    have hh : ¬‖x‖≤2*B := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    exact (lt_of_not_ge hh).le)
  exact neg_eq_zero.mp hd

/-- No stronger Coulomb-integral estimate is needed: pball<=3/2 and support
inside radius 2B give this coarse actual mass bound. -/
theorem actual_sourceMass_upper {b d B : ℝ} (hB : 0 < B)
    (eta : ExteriorProfile) :
    sourceMass b d B eta ≤ 24 * Source.ballVolume 1 * B^3 := by
  have he : (∫ x in Metric.ball (0:Space) (2*B), sphereDensity b d B eta x) =
      sourceMass b d B eta := by
    unfold sourceMass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact sphereDensity_eq_zero (b := b) (d := d) hB eta x (by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx)
  have hm := setIntegral_mono_on
    ((sphereDensity_integrable (b := b) (d := d) hB eta).integrableOn)
    (integrableOn_const measure_ball_ne_top) measurableSet_ball
    (fun x (_hx : x ∈ Metric.ball (0:Space) (2*B)) => sphereDensity_le_three b d B eta x)
  try dsimp only
  rw [he, setIntegral_const, Source.actual_ball_volume (by positivity : 0<2*B)] at hm
  simp (config := {congrConsts := false}) only [smul_eq_mul] at hm
  calc
    sourceMass b d B eta ≤ Source.ballVolume (2*B)*3 := hm
    _ = 24*Source.ballVolume 1*B^3 := by unfold Source.ballVolume; ring

private theorem sphereProfile_lower {B r : ℝ} (hB : 1 ≤ B) (hr : 0 ≤ r)
    (hrB : r ≤ 2*B) : 1/(2*B) ≤ Source.sphereProfile 1 r := by
  by_cases hr1 : r ≤ 1
  · have hs := Source.sphereProfile_inside_lower (by norm_num : (0:ℝ)<1) hr hr1
    have hlow : 1/(2*B) ≤ 1 := by
      apply (div_le_iff₀ (by linarith : 0<2*B)).2
      linarith
    norm_num at hs
    exact hlow.trans hs
  · rw [Source.sphereProfile, if_neg hr1]
    exact one_div_le_one_div_of_le (by linarith : 0<r) hrB

private theorem sphereDensity_lower_on_ball {b d B : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hB : 1 ≤ B) (hA : b+d/2 ≤ B)
    (eta : ExteriorProfile) (x : Space) (hx : ‖x‖ ≤ B) :
    1/B ≤ sphereDensity b d B eta x := by
  have hBp : 0<B := by linarith
  have heta : eta.eta (‖x‖/B)=1 := eta.one _ (div_nonneg (norm_nonneg _) hBp.le)
    ((div_le_one hBp).2 hx)
  have hp (j : Fin 4) : 1/(2*B) ≤ Source.sphereProfile 1 (dist x (centers b d j)) := by
    apply sphereProfile_lower hB dist_nonneg
    calc
      dist x (centers b d j) ≤ ‖x‖+‖centers b d j‖ := by
        simpa only [dist_eq_norm] using norm_sub_le x (centers b d j)
      _ ≤ B+B := add_le_add hx ((center_norm_le hb hd j).trans hA)
      _ = 2*B := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold sphereDensity spherePotential Source.potential
  try dsimp only
  rw [heta,one_mul]
  have he : (1/B : ℝ)=(1/2)*(4*(1/(2*B))) := by field_simp <;> ring
  try dsimp only
  rw [he]
  nlinarith

/-- Off-center ball wholly inside the eta=1 region. It is chosen only for
an elementary lower bound, never as a replacement preparation/detector. -/
def witnessBall (B : ℝ) : Set Space :=
  Metric.ball (EuclideanSpace.single 0 (3*B/4)) (B/8)

private theorem witnessBall_geometry {B : ℝ} (hB : 0 < B) {x : Space}
    (hx : x ∈ witnessBall B) : ‖x‖ ≤ B ∧ B/2 ≤ x 0 := by
  have hdist : ‖x-EuclideanSpace.single 0 (3*B/4)‖ < B/8 := by
    simpa only [witnessBall, Metric.mem_ball, dist_eq_norm] using hx
  have hc : ‖EuclideanSpace.single (0:Fin 3) (3*B/4)‖=3*B/4 := by
    try dsimp only
    rw [EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_pos (by positivity)]
  constructor
  · have hh := norm_le_norm_sub_add x (EuclideanSpace.single 0 (3*B/4))
    try dsimp only
    rw [hc] at hh
    linarith
  · have ha := PiLp.norm_apply_le (x-EuclideanSpace.single (0:Fin 3) (3*B/4)) 0
    have ha' : |x 0-3*B/4| ≤ ‖x-EuclideanSpace.single 0 (3*B/4)‖ := by
      simpa only [PiLp.sub_apply, EuclideanSpace.single_apply, if_pos rfl,
        Real.norm_eq_abs] using ha
    have hh := (abs_le.mp ha').1
    linarith

/-- A lower bound for the ACTUAL unnormalized source second moment.
Only literal sphere pointwise bounds, an actual spatial sub-ball and its
volume enter; neither a desired source moment nor J jet is a premise. -/
theorem actual_sourceMomentNumerator_lower {b d B : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hB : 1 ≤ B) (hA : b+d/2 ≤ B)
    (eta : ExteriorProfile) :
    Source.ballVolume 1 * B^4 / 2048 ≤ sourceMomentNumerator b d B eta := by
  have hBp : 0<B := by linarith
  have hpt (x : Space) (hx : x ∈ witnessBall B) :
      B/4 ≤ (x 0)^2 * sphereDensity b d B eta x := by
    have hg := witnessBall_geometry hBp hx
    have hs := sphereDensity_lower_on_ball hb hd hB hA eta x hg.1
    have hsq : B^2/4 ≤ (x 0)^2 := by nlinarith [sq_nonneg (x 0-B/2)]
    calc
      B/4 = (B^2/4)*(1/B) := by field_simp <;> ring
      _ ≤ (x 0)^2 * sphereDensity b d B eta x :=
        mul_le_mul hsq hs (by positivity) (sq_nonneg _)
  have hi := sourceNumerator_integrable (b := b) (d := d) hBp eta
  have hmono := setIntegral_mono_on
    (integrableOn_const measure_ball_ne_top) hi.integrableOn measurableSet_ball hpt
  have hle := setIntegral_le_integral hi
    (Filter.Eventually.of_forall (fun x =>
      mul_nonneg (sq_nonneg (x 0)) (sphereDensity_nonneg b d B eta x)))
      (s := witnessBall B)
  have hv : volume.real (witnessBall B)=Source.ballVolume (B/8) :=
    Source.actual_ball_volume (by positivity) _
  try dsimp only
  rw [setIntegral_const, show Metric.ball (EuclideanSpace.single (0:Fin 3) (3*B/4)) (B/8) = witnessBall B from rfl, hv] at hmono
  unfold sourceMomentNumerator
  calc
    Source.ballVolume 1*B^4/2048 = Source.ballVolume (B/8)*(B/4) := by
      unfold Source.ballVolume
      ring
    _ ≤ ∫ x in witnessBall B, (x 0)^2*sphereDensity b d B eta x := hmono
    _ ≤ _ := hle

/-- Earned positive mass and normalized moment at the original source.
The larger B threshold simplifies formalization and preserves existence
above every exterior minimum. The stronger linear-B hand bound is separate. -/
theorem actual_sourceMoment_lower {b d B : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hB : 1 ≤ B) (hA : b+d/2 ≤ B)
    (eta : ExteriorProfile) :
    0 < sourceMass b d B eta ∧ B/49152 ≤ sourceMoment b d B eta := by
  have hBp : 0<B := by linarith
  have hV := Source.ballVolume_positive (by norm_num : (0:ℝ)<1)
  have hW := actual_sourceMass_upper (b := b) (d := d) hBp eta
  have hQ := actual_sourceMomentNumerator_lower hb hd hB hA eta
  have hWn : 0≤sourceMass b d B eta := integral_nonneg
    (sphereDensity_nonneg b d B eta)
  have hWp : 0<sourceMass b d B eta := by
    by_contra hn
    have hz : sourceMass b d B eta=0 := le_antisymm (le_of_not_gt hn) hWn
    have hae : sphereDensity b d B eta=ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (sphereDensity_nonneg b d B eta)
        (sphereDensity_integrable (b := b) (d := d) hBp eta)).mp hz
    have hQz : sourceMomentNumerator b d B eta=0 := by
      unfold sourceMomentNumerator
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      simp (config := {congrConsts := false}) only [Pi.zero_apply] at hx
      try dsimp only
      simp (config := {congrConsts := false}) only [hx, mul_zero, Pi.zero_apply]
    rw [hQz] at hQ
    have hp : 0<Source.ballVolume 1*B^4/2048 := by positivity
    linarith
  refine ⟨hWp,?_⟩
  unfold sourceMoment
  apply (le_div_iff₀ hWp).2
  calc
    (B/49152)*sourceMass b d B eta
       ≤ (B/49152)*(24*Source.ballVolume 1*B^3) :=
         mul_le_mul_of_nonneg_left hW (by positivity)
    _ = Source.ballVolume 1*B^4/2048 := by ring
    _ ≤ _ := hQ

/-- Literal actual-source applicability for the first nonzero coefficient.
Any additional finite B minimum can be imposed before choosing this B. -/
theorem actual_sourceMoment_strict {b d B : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hB : 1 ≤ B) (hA : b+d/2 ≤ B)
    (hbig : 98304*(b+d)^2 ≤ B) (eta : ExteriorProfile) :
    0<sourceMass b d B eta ∧ (b+d)^2 < 2*sourceMoment b d B eta := by
  obtain ⟨hW,hM⟩ := actual_sourceMoment_lower hb.le hd hB hA eta
  refine ⟨hW,?_⟩
  have hpos : 0<(b+d)^2 := sq_pos_of_pos (by linarith)
  nlinarith

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! JOIN AFTER ActualFiniteRegulatorSourceNonzero.Model and Moments.
Actual cutoff-weight field moments, with chi rather than chi^2. SOURCE ONLY.
No compiler invocation was made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
open Model ActualPhysicalSourceKernel FiniteTimeScalarAdapter

private theorem field_compact (P : Model.Primitives) : HasCompactSupport P.chi0 := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0:Space) 2) isClosed_closedBall
  intro u hu
  apply P.chi0_zero
  have hn : ¬‖u‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  exact lt_of_not_ge hn

private theorem momentum_positive_scalar :
    0 < ((ENNReal.ofReal ((2*Real.pi)^3))⁻¹).toReal := by
  try dsimp only
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- The literal positive field mass, with no preparation filter. -/
theorem actual_fieldMass_pos (P : Model.Primitives) : 0<Model.fieldMass P.chi0 := by
  have hp : 0<∫ u, P.chi0 u ∂(volume : Measure Space) := by
    apply P.chi0_continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (field_compact P) (fun u => (P.chi0_range u).1) (x := 0)
    try dsimp only
    rw [P.chi0_one 0 (by simp (config := {congrConsts := false}))]
    norm_num
  unfold Model.fieldMass momentumMeasure
  try dsimp only
  rw [integral_smul_measure,smul_eq_mul]
  exact mul_pos momentum_positive_scalar hp

/-- The actual isotropic second moment is strictly positive. No numerical
sphere integral or supplied positive moment is necessary. -/
theorem actual_fieldMoment11_pos (P : Model.Primitives) :
    0<Model.fieldMoment11 P.chi0 := by
  have hc : Continuous (fun u : Space => (u 0)^2*P.chi0 u) :=
    (show Continuous (fun u : Space => (u 0)^2) by fun_prop).mul P.chi0_continuous
  have hs : HasCompactSupport (fun u : Space => (u 0)^2*P.chi0 u) :=
    (field_compact P).mul_left
  have hv : 0<∫ u, (u 0)^2*P.chi0 u ∂(volume : Measure Space) := by
    apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs
      (fun u => mul_nonneg (sq_nonneg _) (P.chi0_range u).1)
      (x := EuclideanSpace.single 0 (1/2))
    try dsimp only
    rw [P.chi0_one _ (by
      try dsimp only
      rw [EuclideanSpace.norm_single,Real.norm_eq_abs]
      norm_num)]
    norm_num
  have hn : 0<∫ u, (u 0)^2*P.chi0 u ∂momentumMeasure := by
    unfold momentumMeasure
    try dsimp only
    rw [integral_smul_measure,smul_eq_mul]
    exact mul_pos momentum_positive_scalar hv
  unfold Model.fieldMoment11 Model.fieldExpectation Model.fieldDensity
  simp_rw (config := {congrConsts := false}) [← mul_div_assoc]
  try dsimp only
  rw [integral_div]
  exact div_pos hn (actual_fieldMass_pos P)

private theorem momentum_isometry (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving e momentumMeasure momentumMeasure := by
  refine ⟨e.continuous.measurable,?_⟩
  unfold momentumMeasure
  try dsimp only
  rw [Measure.map_smul,e.measurePreserving.map_eq]

/-- Actual radial cutoff probability is invariant under all orthogonal
coordinate changes. Totalized integrals need no extra integrability premise. -/
theorem fieldExpectation_isometry (P : Model.Primitives)
    (e : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℝ) :
    Model.fieldExpectation P.chi0 (fun u => f (e u)) =
      Model.fieldExpectation P.chi0 f := by
  unfold Model.fieldExpectation
  calc
    (∫ u, f (e u)*Model.fieldDensity P.chi0 u ∂momentumMeasure) =
        ∫ u, f (e u)*Model.fieldDensity P.chi0 (e u) ∂momentumMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        try dsimp only
        try dsimp only
        simp (config := {congrConsts := false}) only [Model.fieldDensity]
        rw [P.chi0_radial (e u) u (e.norm_map u)]
    _ = _ := (momentum_isometry e).integral_comp e.toHomeomorph.measurableEmbedding
      (fun u : Space => f u*Model.fieldDensity P.chi0 u)

/-- First momentum moments vanish on the ACTUAL cutoff weight. -/
theorem actual_field_first_zero (P : Model.Primitives) (i : Fin 3) :
    Model.fieldExpectation P.chi0 (fun u => u i)=0 := by
  have h := fieldExpectation_isometry P (LinearIsometryEquiv.neg ℝ) (fun u => u i)
  simp (config := {congrConsts := false}) only [LinearIsometryEquiv.coe_neg,PiLp.neg_apply,Model.fieldExpectation,
    neg_mul,integral_neg] at h
  unfold Model.fieldExpectation
  linarith

private def coordinateFlip (i : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin 3 =>
    if j=i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
      else LinearIsometryEquiv.refl ℝ ℝ)

private theorem coordinateFlip_apply (i j : Fin 3) (u : Space) :
    coordinateFlip i u j = if j=i then -u j else u j := by
  simp (config := {congrConsts := false}) only [coordinateFlip,LinearIsometryEquiv.piLpCongrRight_apply,PiLp.toLp_apply]
  split_ifs <;> rfl

private def coordinateSwap (i j : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem coordinateSwap_apply (i j k : Fin 3) (u : Space) :
    coordinateSwap i j u k=u (Equiv.swap i j k) := by
  simp (config := {congrConsts := false}) only [coordinateSwap,LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft',Equiv.symm_swap,Equiv.coe_fn_mk]

private theorem field_diagonal_equal (P : Model.Primitives) (i : Fin 3) :
    Model.fieldExpectation P.chi0 (fun u => (u i)^2)=Model.fieldMoment11 P.chi0 := by
  have h := fieldExpectation_isometry P (coordinateSwap 0 i) (fun u => (u 0)^2)
  simpa only [coordinateSwap_apply,Equiv.swap_apply_left,Model.fieldMoment11] using h

/-- Exact covariance, earned from the actual cutoff's radial symmetry.
This supplies the only momentum second-moment input to the mixed coefficient. -/
theorem actual_field_covariance (P : Model.Primitives) (i j : Fin 3) :
    Model.fieldExpectation P.chi0 (fun u => u i*u j) =
      if i=j then Model.fieldMoment11 P.chi0 else 0 := by
  by_cases hij : i=j
  · subst j
    try dsimp only
    rw [if_pos rfl]
    simpa only [←pow_two] using field_diagonal_equal P i
  · rw [if_neg hij]
    have h := fieldExpectation_isometry P (coordinateFlip i) (fun u => u i*u j)
    simp (config := {congrConsts := false}) only [coordinateFlip_apply,if_pos rfl,if_neg (Ne.symm hij),neg_mul,
      Model.fieldExpectation,neg_mul,integral_neg] at h
    simp (config := {congrConsts := false}) only [ite_true, neg_mul, integral_neg] at h
    unfold Model.fieldExpectation
    linarith

/-- Primitive radial/even coefficients cannot contribute weighted linear
odd moments. In particular this applies to r2 of the literal full-frequency
R_z, once its actual evenness is returned by the Analytic component. -/
theorem actual_field_weighted_odd_zero (P : Model.Primitives)
    (K : Space → ℂ) (hK : ∀ u, K (-u)=K u) (i : Fin 3) :
    (∫ u, (u i : ℂ)*K u*(Model.fieldDensity P.chi0 u : ℂ) ∂momentumMeasure)=0 := by
  let f : Space → ℂ := fun u => (u i : ℂ)*K u*(Model.fieldDensity P.chi0 u : ℂ)
  have h := (momentum_isometry (LinearIsometryEquiv.neg ℝ)).integral_comp
    (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding f
  have he : (fun u => f (-u))=(fun u => -f u) := by
    funext u
    unfold f
    try dsimp only
    rw [hK u]
    have hd : Model.fieldDensity P.chi0 (-u)=Model.fieldDensity P.chi0 u := by
      unfold Model.fieldDensity
      try dsimp only
      rw [P.chi0_radial (-u) u (norm_neg _)]
    try dsimp only
    rw [hd]
    simp (config := {congrConsts := false}) only [PiLp.neg_apply,Complex.ofReal_neg]
    ring
  change (∫ u, f (-u) ∂momentumMeasure)=_ at h
  try dsimp only
  rw [he,integral_neg] at h
  have hz : (∫ u, f u ∂momentumMeasure)=0 := by linear_combination (-1/2:ℂ)*h
  exact hz

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! JOIN AFTER Model, Moments and ActualFieldMoments. SOURCE ONLY.
Exact actual source normalization/contraction and original-branch quartic
phase algebra. The final actual-integral Taylor coefficient transport is
explicitly tracked in FORMAL_GAP.md, never supplied as a J-jet field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
open Model ActualPhysicalSourceKernel FiniteTimeScalarAdapter

/-- Construct the generic actual-source primitive from the original sphere
source and one explicitly defined smooth field/exterior cutoff. Every field
is physical primitive data or an independently proved applicability fact. -/
def spherePrimitives {mu tau b d B : ℝ} (hmu : 0 < mu) (htau : 0<tau)
    (hB : 0<B) (eta : ExteriorProfile) : Model.Primitives where
  mu := mu
  mu_pos := hmu
  tau := tau
  tau_pos := htau
  Phi := spherePotential b d B eta
  Phi_integrable := spherePotential_integrable hB eta
  Phi_compact := spherePotential_compact hB eta
  chi0 := standardField
  chi0_continuous := standardField_continuous
  chi0_range := standardField_range
  chi0_radial := standardField_radial
  chi0_one := standardField_one
  chi0_zero := standardField_zero

theorem sourceMass_model (b d B : ℝ) (eta : ExteriorProfile) :
    Model.potentialMass (spherePotential b d B eta)=sourceMass b d B eta := rfl

theorem sourceMoment_model (b d B : ℝ) (eta : ExteriorProfile) :
    Model.sourceMoment11 (spherePotential b d B eta)=sourceMoment b d B eta := by
  unfold Model.sourceMoment11 Model.sourceDensity sourceMoment sourceMomentNumerator
  simp_rw (config := {congrConsts := false}) [← mul_div_assoc]
  try dsimp only
  rw [integral_div]
  rfl

private theorem dist_neg_single (x : Space) (a : ℝ) :
    dist (-x) (EuclideanSpace.single 0 a)=dist x (EuclideanSpace.single 0 (-a)) := by
  have he : EuclideanSpace.single (0:Fin 3) a = -EuclideanSpace.single 0 (-a) := by
    ext i
    simp (config := {congrConsts := false}) only [EuclideanSpace.single_apply,PiLp.neg_apply]
    split_ifs <;> ring
  try dsimp only
  rw [he,dist_neg_neg]

/-- Centering the original family and its one exterior cutoff earns actual
reflection symmetry; this is not an extra source-output assumption. -/
theorem spherePotential_even (b d B : ℝ) (eta : ExteriorProfile) (x : Space) :
    spherePotential b d B eta (-x)=spherePotential b d B eta x := by
  have hs : (∑ j : Fin 4, Source.sphereProfile 1 (dist (-x) (centers b d j))) =
      ∑ j : Fin 4, Source.sphereProfile 1 (dist x (centers b d j)) := by
    simp (config := {congrConsts := false}) only [Fin.sum_univ_four]
    change
      Source.sphereProfile 1 (dist (-x) (EuclideanSpace.single 0 (-b-d/2)))+
      Source.sphereProfile 1 (dist (-x) (EuclideanSpace.single 0 (-d/2)))+
      Source.sphereProfile 1 (dist (-x) (EuclideanSpace.single 0 (d/2)))+
      Source.sphereProfile 1 (dist (-x) (EuclideanSpace.single 0 (b+d/2))) =
      Source.sphereProfile 1 (dist x (EuclideanSpace.single 0 (-b-d/2)))+
      Source.sphereProfile 1 (dist x (EuclideanSpace.single 0 (-d/2)))+
      Source.sphereProfile 1 (dist x (EuclideanSpace.single 0 (d/2)))+
      Source.sphereProfile 1 (dist x (EuclideanSpace.single 0 (b+d/2)))
    simp_rw (config := {congrConsts := false}) [dist_neg_single]
    have h0 : -(-b-d/2)=b+d/2 := by ring
    have h1 : -(-d/2)=d/2 := by ring
    have h2 : -(d/2)=-d/2 := by ring
    have h3 : -(b+d/2)=-b-d/2 := by ring
    try dsimp only
    rw [h0,h1,h2,h3]
    ring
  unfold spherePotential Source.potential
  try dsimp only
  rw [norm_neg,hs]

/-- The source mean vanishes in the literal compact probability integral. -/
theorem actual_sourceFirstMoment_zero (b d B : ℝ) (eta : ExteriorProfile) :
    Model.sourceFirstMoment (spherePotential b d B eta)=0 := by
  let Phi := spherePotential b d B eta
  have he (x : Space) : Model.sourceDensity Phi (-x)=Model.sourceDensity Phi x := by
    unfold Model.sourceDensity Phi
    try dsimp only
    rw [spherePotential_even]
  have h := (LinearIsometryEquiv.neg ℝ : Space ≃ₗᵢ[ℝ] Space).measurePreserving.integral_comp
    (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding
    (fun x : Space => (x 0)*Model.sourceDensity Phi x)
  simp (config := {congrConsts := false}) only [LinearIsometryEquiv.coe_neg,PiLp.neg_apply,he,neg_mul,integral_neg] at h
  change -Model.sourceFirstMoment Phi=Model.sourceFirstMoment Phi at h
  change Model.sourceFirstMoment Phi=0
  linarith

/-- Source averaging identity proved from the actual compact integral.
Only independent source integrability, compactness and nonzero mass enter. -/
private theorem source_quadratic_average (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hc : HasCompactSupport Phi) (hW : Model.potentialMass Phi≠0) (a b c : ℝ) :
    (∫ x, (a*(x 0)^2+b*(x 0)+c)*Model.sourceDensity Phi x) =
      a*Model.sourceMoment11 Phi+b*Model.sourceFirstMoment Phi+c := by
  have h0 := Model.sourceDensity_integrable Phi hPhi
  have h1 := Model.sourceFirstMoment_integrable Phi hPhi hc
  have h2 := Model.sourceMoment11_integrable Phi hPhi hc
  let A : Space → ℝ := fun x => a*((x 0)^2*Model.sourceDensity Phi x)
  let B : Space → ℝ := fun x => b*((x 0)*Model.sourceDensity Phi x)
  let C : Space → ℝ := fun x => c*Model.sourceDensity Phi x
  have hA : Integrable A := h2.const_mul a
  have hB : Integrable B := h1.const_mul b
  have hC : Integrable C := h0.const_mul c
  have he : (fun x : Space => (a*(x 0)^2+b*(x 0)+c)*Model.sourceDensity Phi x) =
      (A+B)+C := by funext x; dsimp [A,B,C]; ring
  rw [he, integral_add' (hA.add hB) hC, integral_add' hA hB]
  dsimp only [A,B,C]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    Model.sourceDensity_integral Phi hW]
  simp (config := {congrConsts := false}) only [Model.sourceMoment11,
    Model.sourceFirstMoment,mul_one]

/-- The exact remaining source pair average after the four-momentum
covariance contraction. This is the actual compact potential density. -/
def sourcePairPhaseMoment (Phi : Space → ℝ) (L : ℝ) : ℝ :=
  ∫ x, (∫ y, ((x 0+y 0)^2-L^2)*Model.sourceDensity Phi y)*Model.sourceDensity Phi x

/-- Earn the source contribution rather than assuming a desired moment.
No even-source hypothesis is needed: the additional squared mean is >=0. -/
theorem actual_source_pair_contraction (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hc : HasCompactSupport Phi) (hW : Model.potentialMass Phi≠0) (L : ℝ) :
    sourcePairPhaseMoment Phi L =
      2*Model.sourceMoment11 Phi+2*(Model.sourceFirstMoment Phi)^2-L^2 := by
  have hin (x : Space) : (∫ y, ((x 0+y 0)^2-L^2)*Model.sourceDensity Phi y) =
      (x 0)^2+2*Model.sourceFirstMoment Phi*(x 0)+(Model.sourceMoment11 Phi-L^2) := by
    calc
      _ = ∫ y, (1*(y 0)^2+(2*x 0)*(y 0)+((x 0)^2-L^2))*Model.sourceDensity Phi y := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by dsimp only; ring
      _ = _ := by
        rw [source_quadratic_average Phi hPhi hc hW 1 (2*x 0) ((x 0)^2-L^2)]
        ring
  unfold sourcePairPhaseMoment
  simp_rw (config := {congrConsts := false}) [hin]
  have he : (fun x : Space => ((x 0)^2+2*Model.sourceFirstMoment Phi*(x 0)+
      (Model.sourceMoment11 Phi-L^2))*Model.sourceDensity Phi x) =
    (fun x => (1*(x 0)^2+(2*Model.sourceFirstMoment Phi)*(x 0)+
      (Model.sourceMoment11 Phi-L^2))*Model.sourceDensity Phi x) := by funext x; ring
  rw [he,source_quadratic_average Phi hPhi hc hW 1
    (2*Model.sourceFirstMoment Phi) (Model.sourceMoment11 Phi-L^2)]
  ring

/-- Frozen branch order from the actual connected-source consumer. -/
def branchDifference (F : ℝ → ℝ → ℝ) (b d : ℝ) : ℝ :=
  F (-b-d/2) (d/2)+F (-d/2) (b+d/2)-
    F (-b-d/2) (b+d/2)-F (-d/2) (d/2)

/-- Total phase in J_ab J_ba after introducing independent actual momenta.
P=u0-u'0,Q=v0-v'0,L=-(u-v).x+(u'-v').y. -/
def totalPhase (a b P Q L : ℝ) : ℝ := a*P-b*Q+L

/-- Exact degree-two exponential coefficient. Its actual momentum
expectation is zero by separately odd field moments. -/
theorem branch_phase_degree_two (b d P Q L : ℝ) :
    branchDifference (fun a c => -(totalPhase a c P Q L)^2/2) b d = b^2*P*Q := by
  unfold branchDifference totalPhase
  ring

/-- Exact degree-four exponential coefficient BEFORE integration. This
keeps the original four branches and does not assume a desired J jet. -/
theorem branch_phase_degree_four (b d P Q L : ℝ) :
    branchDifference (fun a c => (totalPhase a c P Q L)^4/24) b d =
      -(b^2/2)*P*Q*(L-(b+d)*(P+Q)/2)^2-
        (b^4/24)*P*Q*(P^2+Q^2) := by
  unfold branchDifference totalPhase
  ring

/-- Independent two-group second-moment contraction, exposed as ordinary
scalar algebra. Here X is source coordinate x0, Y is source coordinate y0,
h=(b+d)/2. Separate even field laws kill all other monomials. -/
theorem mixed_covariance_algebra (m X Y h : ℝ) :
    2*m^2*((-X-h)*(X-h)-(-X-h)*(-Y+h)-
      (Y+h)*(X-h)+(Y+h)*(-Y+h)) =
        2*m^2*((2*h)^2-(X+Y)^2) := by ring

/-- The actual normalized mixed coefficient returned after covariance and
source averaging. Its expression depends only on independently defined
literal source/field moments. Identification with the analytic J jet is
not encoded as a hypothesis in this definition. -/
def computedMixedCoefficient (P : Model.Primitives) (b d : ℝ) : ℝ :=
  (Model.C P)^2*(Model.fieldMoment11 P.chi0)^2*b^2*
    (2*Model.sourceMoment11 P.Phi+2*(Model.sourceFirstMoment P.Phi)^2-(b+d)^2)

/-- On the actual original centered family, the computed expression is
EXACTLY the hand c16 formula, with no unproved mean-zero premise. -/
theorem computedMixedCoefficient_sphere_formula {mu tau b d B : ℝ}
    (hmu : 0 < mu) (htau : 0<tau) (hB : 0<B) (eta : ExteriorProfile) :
    computedMixedCoefficient (spherePrimitives (b:=b) (d:=d) hmu htau hB eta) b d =
      (Model.C (spherePrimitives (b:=b) (d:=d) hmu htau hB eta))^2*
        (Model.fieldMoment11 standardField)^2*b^2*
          (2*sourceMoment b d B eta-(b+d)^2) := by
  unfold computedMixedCoefficient
  change (Model.C (spherePrimitives (b := b) (d := d) hmu htau hB eta))^2*
    (Model.fieldMoment11 standardField)^2*b^2*
      (2*Model.sourceMoment11 (spherePotential b d B eta)+
       2*(Model.sourceFirstMoment (spherePotential b d B eta))^2-(b+d)^2)=_
  try dsimp only
  rw [sourceMoment_model,actual_sourceFirstMoment_zero]
  ring

/-- Exact source-pair integral return for that coefficient. -/
theorem computedMixedCoefficient_source_integral (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi≠0) (b d : ℝ) :
    computedMixedCoefficient P b d =
      (Model.C P)^2*(Model.fieldMoment11 P.chi0)^2*b^2*
        sourcePairPhaseMoment P.Phi (b+d) := by
  try dsimp only
  rw [actual_source_pair_contraction P.Phi P.Phi_integrable P.Phi_compact hW]
  rfl

/-- The literal actual normalizer is nonzero, with source strength once.
C contains unit-source Phi and no physical coupling g. -/
theorem actual_C_ne_zero (P : Model.Primitives) (hW : Model.potentialMass P.Phi≠0) :
    Model.C P≠0 := by
  unfold Model.C
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr P.mu_pos.ne') P.tau_pos.ne') Model.V_pos.ne') hW)
    (pow_ne_zero 2 (actual_fieldMass_pos P).ne')

/-- Positive explicit mixed coefficient for the actual original family.
No analytic J coefficient/nonzero invariant is assumed as a record field. -/
theorem actual_computedMixedCoefficient_pos {mu tau b d B : ℝ}
    (hmu : 0 < mu) (htau : 0<tau) (hb : 0<b) (hd : 0≤d)
    (hB : 1≤B) (hA : b+d/2≤B) (hbig : 98304*(b+d)^2≤B)
    (eta : ExteriorProfile) :
    0<computedMixedCoefficient (spherePrimitives (b := b) (d := d) hmu htau (by linarith) eta) b d := by
  let P := spherePrimitives (b := b) (d := d) hmu htau (by linarith : 0<B) eta
  obtain ⟨hW,hM⟩ := actual_sourceMoment_strict hb hd hB hA hbig eta
  have hWm : Model.potentialMass P.Phi≠0 := by
    change Model.potentialMass (spherePotential b d B eta)≠0
    try dsimp only
    rw [sourceMass_model]
    exact hW.ne'
  have hMm : (b+d)^2<2*Model.sourceMoment11 P.Phi := by
    change (b+d)^2<2*Model.sourceMoment11 (spherePotential b d B eta)
    try dsimp only
    rw [sourceMoment_model]
    exact hM
  have hbr : 0<2*Model.sourceMoment11 P.Phi+
      2*(Model.sourceFirstMoment P.Phi)^2-(b+d)^2 := by
    nlinarith [sq_nonneg (Model.sourceFirstMoment P.Phi)]
  change 0<computedMixedCoefficient P b d
  unfold computedMixedCoefficient
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (actual_C_ne_zero P hWm))
    (sq_pos_of_pos (actual_fieldMoment11_pos P))) (sq_pos_of_pos hb)) hbr

/-- Explicit finite exterior choice above every requested minimum.
No uniform B/Lambda limit or cutoff removal is implicit. -/
def exteriorChoice (b d minimum : ℝ) : ℝ :=
  1+max (max minimum 1) (max (b+d/2) (98304*(b+d)^2))

theorem exteriorChoice_bounds (b d minimum : ℝ) :
    minimum≤exteriorChoice b d minimum ∧ 1≤exteriorChoice b d minimum ∧
      b+d/2≤exteriorChoice b d minimum ∧
        98304*(b+d)^2≤exteriorChoice b d minimum := by
  unfold exteriorChoice
  have h1 := le_max_left (max minimum 1) (max (b+d/2) (98304*(b+d)^2))
  have h2 := le_max_right (max minimum 1) (max (b+d/2) (98304*(b+d)^2))
  have h3 := le_max_left minimum 1
  have h4 := le_max_right minimum 1
  have h5 := le_max_left (b+d/2) (98304*(b+d)^2)
  have h6 := le_max_right (b+d/2) (98304*(b+d)^2)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! JOIN AFTER Model and the three P6429 components. SOURCE CANDIDATE ONLY.
Literal normalized chi-weight integrals, compact polynomial integrability,
and the finite four-momentum contractions consumed by the c16 calculation.
No desired J jet or coefficient is a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
open Model ActualPhysicalSourceKernel FiniteTimeScalarAdapter

/-- All polynomial observables below are integrable on the ACTUAL compact
field weight. This is consumed by every additive expectation calculation. -/
theorem actual_field_polynomial_integrable (P : Model.Primitives)
    (f : Space → ℝ) (hf : Continuous f) :
    Integrable (fun u => f u*Model.fieldDensity P.chi0 u) momentumMeasure := by
  have hcomp : HasCompactSupport P.chi0 := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:Space) 2) isClosed_closedBall
    intro u hu
    exact P.chi0_zero u (by
      have hh : ¬‖u‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
      exact lt_of_not_ge hh)
  have hi : Integrable (fun u => f u*P.chi0 u) momentumMeasure :=
    (hf.mul P.chi0_continuous).integrable_of_hasCompactSupport hcomp.mul_left
  convert hi.div_const (Model.fieldMass P.chi0) using 1
  funext u
  simp (config := {congrConsts := false}) only [Model.fieldDensity,mul_div_assoc]

private theorem fieldE_add (P : Model.Primitives) (f g : Space → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    Model.fieldExpectation P.chi0 (fun u => f u+g u)=
      Model.fieldExpectation P.chi0 f+Model.fieldExpectation P.chi0 g := by
  unfold Model.fieldExpectation
  simp_rw (config := {congrConsts := false}) [add_mul]
  exact integral_add (actual_field_polynomial_integrable P f hf)
    (actual_field_polynomial_integrable P g hg)

private theorem fieldE_neg (P : Model.Primitives) (f : Space → ℝ) :
    Model.fieldExpectation P.chi0 (fun u => -f u) = -Model.fieldExpectation P.chi0 f := by
  simp (config := {congrConsts := false}) only [Model.fieldExpectation,neg_mul,integral_neg]

private theorem fieldE_sub (P : Model.Primitives) (f g : Space → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    Model.fieldExpectation P.chi0 (fun u => f u-g u)=
      Model.fieldExpectation P.chi0 f-Model.fieldExpectation P.chi0 g := by
  simp (config := {congrConsts := false}) only [sub_eq_add_neg,fieldE_add P f (fun u => -g u) hf hg.neg,fieldE_neg]

private theorem fieldE_const_mul (P : Model.Primitives) (c : ℝ) (f : Space → ℝ) :
    Model.fieldExpectation P.chi0 (fun u => c*f u)=c*Model.fieldExpectation P.chi0 f := by
  simp (config := {congrConsts := false}) only [Model.fieldExpectation,mul_assoc,integral_const_mul]

private theorem fieldE_mul_const (P : Model.Primitives) (f : Space → ℝ) (c : ℝ) :
    Model.fieldExpectation P.chi0 (fun u => f u*c)=Model.fieldExpectation P.chi0 f*c := by
  simpa only [mul_comm] using fieldE_const_mul P c f

private theorem fieldE_const (P : Model.Primitives) (c : ℝ) :
    Model.fieldExpectation P.chi0 (fun _ => c)=c := by
  unfold Model.fieldExpectation
  try dsimp only
  rw [integral_const_mul,Model.fieldDensity_integral P.chi0 (actual_fieldMass_pos P).ne',mul_one]

private theorem fieldE_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (P : Model.Primitives)
    (F : X × Space → ℝ) (hF : Continuous F) :
    Continuous (fun x => Model.fieldExpectation P.chi0 (fun u => F (x,u))) := by
  have hd : Continuous (Model.fieldDensity P.chi0) :=
    P.chi0_continuous.div_const _
  have hh : Continuous (fun p : X × Space => F p*Model.fieldDensity P.chi0 p.2) :=
    hF.mul (hd.comp continuous_snd)
  have hc := continuous_parametric_integral_of_continuous (μ := momentumMeasure)
      (f := fun x u => F (x,u)*Model.fieldDensity P.chi0 u) hh
      (isCompact_closedBall (0:Space) 2)
  convert hc using 1
  funext x
  unfold Model.fieldExpectation
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
  intro u hu
  have hz : P.chi0 u=0 := P.chi0_zero u (by
    have hh : ¬‖u‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    exact lt_of_not_ge hh)
  simp (config := {congrConsts := false}) only [Model.fieldDensity,hz,zero_div,mul_zero]

private theorem inner_three (u x : Space) :
    inner ℝ u x=u 0*x 0+u 1*x 1+u 2*x 2 := by
  simp (config := {congrConsts := false}) [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
  <;> ring

private theorem fieldE_inner (P : Model.Primitives) (x : Space) :
    Model.fieldExpectation P.chi0 (fun u => inner ℝ u x)=0 := by
  simp_rw (config := {congrConsts := false}) [inner_three]
  simp (config := {congrConsts := false}) (disch := fun_prop) only [fieldE_add,fieldE_mul_const,actual_field_first_zero,
    zero_mul,zero_add]

private theorem fieldE_coordinate_inner (P : Model.Primitives) (i : Fin 3) (x : Space) :
    Model.fieldExpectation P.chi0 (fun u => u i*inner ℝ u x)=
      Model.fieldMoment11 P.chi0*x i := by
  have he : (fun u : Space => u i*inner ℝ u x) =
      fun u => (u i*u 0)*x 0+(u i*u 1)*x 1+(u i*u 2)*x 2 := by
    funext u
    try dsimp only
    rw [inner_three]
    ring
  try dsimp only
  rw [he]
  simp (config := {congrConsts := false}) (disch := fun_prop) only [fieldE_add,fieldE_mul_const,actual_field_covariance]
  fin_cases i <;> norm_num [Fin.ext_iff] <;> try ring
  all_goals exact Or.inl rfl

/-- Pair expectation on the actual normalized field density. Its two
variables are original field momenta, never replacement preparations. -/
def fieldPairExpectation (P : Model.Primitives) (F : Space × Space → ℝ) : ℝ :=
  Model.fieldExpectation P.chi0 (fun u =>
    Model.fieldExpectation P.chi0 (fun v => F (u,v)))

private theorem pairE_congr (P : Model.Primitives) (F G : Space × Space → ℝ)
    (h : ∀ x, F x=G x) : fieldPairExpectation P F=fieldPairExpectation P G := by
  congr 1
  funext x
  exact h x

private theorem pairE_add (P : Model.Primitives) (F G : Space × Space → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    fieldPairExpectation P (fun x => F x+G x)=
      fieldPairExpectation P F+fieldPairExpectation P G := by
  unfold fieldPairExpectation
  have hi (u : Space) := fieldE_add P (fun v => F (u,v)) (fun v => G (u,v))
    (hF.comp (continuous_const.prodMk continuous_id))
    (hG.comp (continuous_const.prodMk continuous_id))
  simp_rw (config := {congrConsts := false}) [hi]
  exact fieldE_add P _ _ (fieldE_continuous_parameter P F hF)
    (fieldE_continuous_parameter P G hG)

private theorem pairE_const_mul (P : Model.Primitives) (c : ℝ) (F : Space × Space → ℝ) :
    fieldPairExpectation P (fun x => c*F x)=c*fieldPairExpectation P F := by
  unfold fieldPairExpectation
  simp_rw (config := {congrConsts := false}) [fieldE_const_mul]

private theorem pairE_mul_const (P : Model.Primitives) (F : Space × Space → ℝ) (c : ℝ) :
    fieldPairExpectation P (fun x => F x*c)=fieldPairExpectation P F*c := by
  simpa only [mul_comm] using pairE_const_mul P c F

private theorem pairE_const (P : Model.Primitives) (c : ℝ) :
    fieldPairExpectation P (fun _ => c)=c := by
  unfold fieldPairExpectation
  simp_rw (config := {congrConsts := false}) [fieldE_const]

private theorem pairE_neg (P : Model.Primitives) (F : Space × Space → ℝ) :
    fieldPairExpectation P (fun x => -F x) = -fieldPairExpectation P F := by
  unfold fieldPairExpectation
  simp_rw (config := {congrConsts := false}) [fieldE_neg]

private theorem pairE_sub (P : Model.Primitives) (F G : Space × Space → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    fieldPairExpectation P (fun x => F x-G x)=
      fieldPairExpectation P F-fieldPairExpectation P G := by
  simp (config := {congrConsts := false}) only [sub_eq_add_neg,pairE_add P F (fun x => -G x) hF hG.neg,pairE_neg]

/-- Difference of the same coordinate in two independent actual fields. -/
def groupP (U : Space × Space) : ℝ := U.1 0-U.2 0

def groupA (A C : Space) (U : Space × Space) : ℝ :=
  inner ℝ U.1 A+inner ℝ U.2 C

private theorem groupP_continuous : Continuous groupP := by unfold groupP; fun_prop
private theorem groupA_continuous (A C : Space) : Continuous (groupA A C) := by
  unfold groupA; fun_prop

private theorem actual_groupP_zero (P : Model.Primitives) : fieldPairExpectation P groupP=0 := by
  unfold fieldPairExpectation groupP
  simp (config := {congrConsts := false}) (disch := fun_prop) only [fieldE_sub,fieldE_const,actual_field_first_zero,sub_zero]

private theorem actual_group_covariance (P : Model.Primitives) (A C : Space) :
    fieldPairExpectation P (fun U => groupP U*groupA A C U)=
      Model.fieldMoment11 P.chi0*(A 0-C 0) := by
  have he (u v : Space) : groupP (u,v)*groupA A C (u,v) =
      (u 0*inner ℝ u A+u 0*inner ℝ v C)-
        (v 0*inner ℝ u A+v 0*inner ℝ v C) := by
    unfold groupP groupA
    ring
  unfold fieldPairExpectation
  simp_rw (config := {congrConsts := false}) [he]
  simp (config := {congrConsts := false}) (disch := fun_prop) only [fieldE_add,fieldE_sub,fieldE_const,
    fieldE_const_mul,fieldE_mul_const,fieldE_inner,fieldE_coordinate_inner,
    actual_field_first_zero,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
  ring

/-- Finite independent-pair expansion. All additive laws below are applied
to continuous polynomials on the literal compact field weights. -/
private theorem actual_pair_cross_square (P : Model.Primitives)
    (p a q b : Space × Space → ℝ)
    (hp : Continuous p) (ha : Continuous a) (hq : Continuous q) (hb : Continuous b)
    (hp0 : fieldPairExpectation P p=0) (hq0 : fieldPairExpectation P q=0) :
    fieldPairExpectation P (fun U => fieldPairExpectation P (fun V =>
      p U*q V*(a U+b V)^2)) =
        2*fieldPairExpectation P (fun U => p U*a U)*
          fieldPairExpectation P (fun V => q V*b V) := by
  have hin (U : Space × Space) : fieldPairExpectation P (fun V =>
      p U*q V*(a U+b V)^2) =
        (p U*(a U)^2)*fieldPairExpectation P q+
        (2*p U*a U)*fieldPairExpectation P (fun V => q V*b V)+
        p U*fieldPairExpectation P (fun V => q V*(b V)^2) := by
    have he : (fun V => p U*q V*(a U+b V)^2) =
        fun V => (p U*(a U)^2)*q V+
          (2*p U*a U)*(q V*b V)+p U*(q V*(b V)^2) := by
      funext V
      ring
    try dsimp only
    rw [he]
    simp (config := {congrConsts := false}) (disch := fun_prop) only [pairE_add,pairE_const_mul]
  simp_rw (config := {congrConsts := false}) [hin,hq0,mul_zero,zero_add]
  have he : (fun U => (2*p U*a U)*fieldPairExpectation P (fun V => q V*b V)+
      p U*fieldPairExpectation P (fun V => q V*(b V)^2)) =
    fun U => (2*fieldPairExpectation P (fun V => q V*b V))*(p U*a U)+
      fieldPairExpectation P (fun V => q V*(b V)^2)*p U := by
    funext U
    ring
  try dsimp only
  rw [he]
  simp (config := {congrConsts := false}) (disch := fun_prop) only [pairE_add,pairE_const_mul,hp0,mul_zero,add_zero]
  ring

private theorem actual_pair_cubic_zero (P : Model.Primitives)
    (p q : Space × Space → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hp0 : fieldPairExpectation P p=0) (hq0 : fieldPairExpectation P q=0) :
    fieldPairExpectation P (fun U => fieldPairExpectation P (fun V =>
      p U*q V*((p U)^2+(q V)^2)))=0 := by
  have hin (U : Space × Space) : fieldPairExpectation P (fun V =>
      p U*q V*((p U)^2+(q V)^2)) =
      (p U)^3*fieldPairExpectation P q+p U*fieldPairExpectation P (fun V => (q V)^3) := by
    have he : (fun V => p U*q V*((p U)^2+(q V)^2)) =
        fun V => (p U)^3*q V+p U*(q V)^3 := by funext V; ring
    try dsimp only
    rw [he]
    simp (config := {congrConsts := false}) (disch := fun_prop) only [pairE_add,pairE_const_mul]
  simp_rw (config := {congrConsts := false}) [hin,hq0,mul_zero,zero_add]
  try dsimp only
  rw [pairE_mul_const,hp0,zero_mul]

/-- The grouped four-field expectation. It integrates four independent
actual normalized chi densities; order regrouping is finite Fubini only. -/
def fourFieldExpectation (P : Model.Primitives)
    (F : Space → Space → Space → Space → ℝ) : ℝ :=
  fieldPairExpectation P (fun U => fieldPairExpectation P (fun V => F U.1 V.1 U.2 V.2))

private theorem pairE_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (P : Model.Primitives)
    (F : X × (Space × Space) → ℝ) (hF : Continuous F) :
    Continuous (fun x => fieldPairExpectation P (fun U => F (x,U))) := by
  have hi : Continuous (fun p : X × Space => Model.fieldExpectation P.chi0
      (fun v => F (p.1,(p.2,v)))) :=
    fieldE_continuous_parameter P
      (fun z : (X × Space) × Space => F (z.1.1,(z.1.2,z.2)))
      (hF.comp (by fun_prop))
  exact fieldE_continuous_parameter P _ hi

private theorem fourE_congr (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℝ)
    (h : ∀ u v up vp, F u v up vp=G u v up vp) :
    fourFieldExpectation P F=fourFieldExpectation P G := by
  unfold fourFieldExpectation
  apply pairE_congr
  intro U
  apply pairE_congr
  intro V
  exact h _ _ _ _

private theorem fourE_add (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℝ)
    (hF : Continuous (fun z : (Space × Space) × (Space × Space) =>
      F z.1.1 z.2.1 z.1.2 z.2.2))
    (hG : Continuous (fun z : (Space × Space) × (Space × Space) =>
      G z.1.1 z.2.1 z.1.2 z.2.2)) :
    fourFieldExpectation P (fun u v up vp => F u v up vp+G u v up vp)=
      fourFieldExpectation P F+fourFieldExpectation P G := by
  unfold fourFieldExpectation
  have hi (U : Space × Space) := pairE_add P
    (fun V : Space × Space => F U.1 V.1 U.2 V.2)
    (fun V : Space × Space => G U.1 V.1 U.2 V.2)
    (hF.comp (continuous_const.prodMk continuous_id))
    (hG.comp (continuous_const.prodMk continuous_id))
  simp_rw (config := {congrConsts := false}) [hi]
  exact pairE_add P _ _ (pairE_continuous_parameter P _ hF)
    (pairE_continuous_parameter P _ hG)

private theorem fourE_const_mul (P : Model.Primitives) (c : ℝ)
    (F : Space → Space → Space → Space → ℝ) :
    fourFieldExpectation P (fun u v up vp => c*F u v up vp)=
      c*fourFieldExpectation P F := by
  unfold fourFieldExpectation
  simp_rw (config := {congrConsts := false}) [pairE_const_mul]

/-- Exact remaining (*) contraction, now with actual field covariance and
integrability earned rather than assumed. -/
theorem actual_four_momentum_square (P : Model.Primitives) (x y : Space) (b d : ℝ) :
    fourFieldExpectation P (fun u v up vp =>
      (u 0-up 0)*(v 0-vp 0)*
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y-
          (b+d)*((u 0-up 0)+(v 0-vp 0))/2)^2) =
      2*(Model.fieldMoment11 P.chi0)^2*((b+d)^2-(x 0+y 0)^2) := by
  let h : ℝ := (b+d)/2
  let e : Space := EuclideanSpace.single 0 h
  let A := -x-e
  let C := y+e
  let B := x-e
  let D := -y+e
  have he (u v up vp : Space) :
      -inner ℝ (u-v) x+inner ℝ (up-vp) y-
        (b+d)*((u 0-up 0)+(v 0-vp 0))/2 =
      groupA A C (u,up)+groupA B D (v,vp) := by
    simp (config := {congrConsts := false}) [groupA,A,B,C,D,e,h,inner_sub_left,inner_sub_right,
      inner_add_right,inner_neg_right,EuclideanSpace.inner_single_right]
    <;> ring
  unfold fourFieldExpectation
  simp_rw (config := {congrConsts := false}) [he]
  change fieldPairExpectation P (fun U => fieldPairExpectation P (fun V =>
      groupP U*groupP V*(groupA A C U+groupA B D V)^2))=_
  try dsimp only
  rw [actual_pair_cross_square P groupP (groupA A C) groupP (groupA B D)
    groupP_continuous (groupA_continuous _ _) groupP_continuous
    (groupA_continuous _ _) (actual_groupP_zero P) (actual_groupP_zero P),
    actual_group_covariance,actual_group_covariance]
  simp (config := {congrConsts := false}) only [A,B,C,D,e,h,PiLp.sub_apply,PiLp.add_apply,PiLp.neg_apply,
    EuclideanSpace.single_apply,ite_true]
  ring

/-- The other quartic term vanishes by actual independence and first moments;
no preparation-domain momentum moment is used. -/
theorem actual_four_momentum_cubic_zero (P : Model.Primitives) :
    fourFieldExpectation P (fun u v up vp =>
      (u 0-up 0)*(v 0-vp 0)*((u 0-up 0)^2+(v 0-vp 0)^2))=0 := by
  exact actual_pair_cubic_zero P groupP groupP groupP_continuous groupP_continuous
    (actual_groupP_zero P) (actual_groupP_zero P)

/-- Quadratic alt vanishes on four actual independent fields. -/
theorem actual_four_momentum_quadratic_zero (P : Model.Primitives) :
    fourFieldExpectation P (fun u v up vp => (u 0-up 0)*(v 0-vp 0))=0 := by
  unfold fourFieldExpectation
  change fieldPairExpectation P (fun U => fieldPairExpectation P (fun V => groupP U*groupP V))=0
  simp_rw (config := {congrConsts := false}) [pairE_const_mul,actual_groupP_zero,mul_zero]
  exact pairE_const P 0

/-- Full exact quartic phase contraction (*), with the frozen original
branch order and the literal four independent field integrals. -/
theorem actual_four_momentum_quartic (P : Model.Primitives) (x y : Space) (b d : ℝ) :
    fourFieldExpectation P (fun u v up vp => branchDifference
      (fun a c => (totalPhase a c (u 0-up 0) (v 0-vp 0)
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y))^4/24) b d) =
      (Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2) := by
  have he := fourE_congr P
    (fun u v up vp => branchDifference
      (fun a c => (totalPhase a c (u 0-up 0) (v 0-vp 0)
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y))^4/24) b d)
    (fun u v up vp =>
      (-(b^2/2))*((u 0-up 0)*(v 0-vp 0)*
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y-
          (b+d)*((u 0-up 0)+(v 0-vp 0))/2)^2)+
      (-(b^4/24))*((u 0-up 0)*(v 0-vp 0)*
        ((u 0-up 0)^2+(v 0-vp 0)^2))) (by
      intro u v up vp
      try dsimp only
      rw [branch_phase_degree_four]
      ring)
  try dsimp only
  rw [he,fourE_add P _ _ (by fun_prop) (by fun_prop),fourE_const_mul,
    fourE_const_mul,actual_four_momentum_square,actual_four_momentum_cubic_zero]
  ring

/-- The literal quartic field/source phase integral whose Cauchy coefficient
identification is owned by the Analytic component. This definition contains
actual integrals, not a supplied Taylor coefficient field. -/
def literalQuarticMoment (P : Model.Primitives) (b d : ℝ) : ℝ :=
  (Model.C P)^2 * ∫ x,
    (∫ y, (fourFieldExpectation P (fun u v up vp => branchDifference
      (fun a c => (totalPhase a c (u 0-up 0) (v 0-vp 0)
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y))^4/24) b d))*
          Model.sourceDensity P.Phi y)*Model.sourceDensity P.Phi x

/-- Return the ACTUAL finite four-field/source quartic integral to the
previously earned positive source-moment expression. -/
theorem literalQuarticMoment_return (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi≠0) (b d : ℝ) :
    literalQuarticMoment P b d=computedMixedCoefficient P b d := by
  unfold literalQuarticMoment
  simp_rw (config := {congrConsts := false}) [actual_four_momentum_quartic]
  have hin (x : Space) :
      (∫ y, ((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2))*
        Model.sourceDensity P.Phi y) =
      ((Model.fieldMoment11 P.chi0)^2*b^2)*
        ∫ y, ((x 0+y 0)^2-(b+d)^2)*Model.sourceDensity P.Phi y := by
    simp (config := {congrConsts := false}) only [mul_assoc,integral_const_mul]
  simp_rw (config := {congrConsts := false}) [hin,mul_assoc,integral_const_mul]
  try dsimp only
  rw [computedMixedCoefficient_source_integral P hW b d]
  unfold sourcePairPhaseMoment
  ring

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! JOIN AFTER ActualFourMomentumContractions. SOURCE CANDIDATE ONLY.
Actual (**) correction cancellation for two separately even primitive
kernels. No desired coefficient/jet is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
open Model ActualPhysicalSourceKernel FiniteTimeScalarAdapter

def complexFieldExpectation (P : Model.Primitives) (f : Space → ℂ) : ℂ :=
  ∫ u, f u*(Model.fieldDensity P.chi0 u : ℂ) ∂momentumMeasure

private theorem cE_congr (P : Model.Primitives) (f g : Space → ℂ)
    (h : ∀ u, f u=g u) : complexFieldExpectation P f=complexFieldExpectation P g :=
  integral_congr_ae (Filter.Eventually.of_forall (fun u => by try dsimp only; rw [h u]))

/-- Complex polynomial factors have the same actual compact integrability
as the real covariance observables. -/
theorem actual_complex_field_polynomial_integrable (P : Model.Primitives)
    (f : Space → ℂ) (hf : Continuous f) :
    Integrable (fun u => f u*(Model.fieldDensity P.chi0 u : ℂ)) momentumMeasure := by
  have hcomp : HasCompactSupport (fun u => (P.chi0 u : ℂ)) := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:Space) 2) isClosed_closedBall
    intro u hu
    try dsimp only
    rw [P.chi0_zero u (by
      have hh : ¬‖u‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
      exact lt_of_not_ge hh)]
    rfl
  have hc : Continuous (fun u => (P.chi0 u : ℂ)) := Complex.continuous_ofReal.comp P.chi0_continuous
  have hi : Integrable (fun u => f u*(P.chi0 u : ℂ)) momentumMeasure :=
    (hf.mul hc).integrable_of_hasCompactSupport hcomp.mul_left
  convert hi.div_const (Model.fieldMass P.chi0 : ℂ) using 1
  funext u
  simp (config := {congrConsts := false}) only [Model.fieldDensity,Complex.ofReal_div,mul_div_assoc]

private theorem cE_add (P : Model.Primitives) (f g : Space → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    complexFieldExpectation P (fun u => f u+g u)=
      complexFieldExpectation P f+complexFieldExpectation P g := by
  unfold complexFieldExpectation
  simp_rw (config := {congrConsts := false}) [add_mul]
  exact integral_add (actual_complex_field_polynomial_integrable P f hf)
    (actual_complex_field_polynomial_integrable P g hg)

private theorem cE_neg (P : Model.Primitives) (f : Space → ℂ) :
    complexFieldExpectation P (fun u => -f u) = -complexFieldExpectation P f := by
  simp (config := {congrConsts := false}) only [complexFieldExpectation,neg_mul,integral_neg]

private theorem cE_sub (P : Model.Primitives) (f g : Space → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    complexFieldExpectation P (fun u => f u-g u)=
      complexFieldExpectation P f-complexFieldExpectation P g := by
  simp (config := {congrConsts := false}) only [sub_eq_add_neg,cE_add P f (fun u => -g u) hf hg.neg,cE_neg]

private theorem cE_const_mul (P : Model.Primitives) (c : ℂ) (f : Space → ℂ) :
    complexFieldExpectation P (fun u => c*f u)=c*complexFieldExpectation P f := by
  simp (config := {congrConsts := false}) only [complexFieldExpectation,mul_assoc,integral_const_mul]

private theorem cE_mul_const (P : Model.Primitives) (f : Space → ℂ) (c : ℂ) :
    complexFieldExpectation P (fun u => f u*c)=complexFieldExpectation P f*c := by
  simpa only [mul_comm] using cE_const_mul P c f

private theorem cE_real (P : Model.Primitives) (f : Space → ℝ) :
    complexFieldExpectation P (fun u => (f u : ℂ))=(Model.fieldExpectation P.chi0 f : ℂ) := by
  unfold complexFieldExpectation Model.fieldExpectation
  simp_rw (config := {congrConsts := false}) [← Complex.ofReal_mul]
  exact integral_ofReal (𝕜 := ℂ)
    (μ := momentumMeasure) (f := fun u => f u*Model.fieldDensity P.chi0 u)

private theorem cE_const (P : Model.Primitives) (c : ℂ) :
    complexFieldExpectation P (fun _ => c)=c := by
  have hn : complexFieldExpectation P (fun _ => (1:ℂ)) = 1 := by
    simpa (config := {congrConsts := false}) only [fieldE_const, Complex.ofReal_one]
      using cE_real P (fun _ => (1:ℝ))
  have h := cE_const_mul P c (fun _ => 1)
  simpa (config := {congrConsts := false}) only [mul_one,hn] using h

private theorem cE_first_zero (P : Model.Primitives) (i : Fin 3) :
    complexFieldExpectation P (fun u => (u i : ℂ))=0 := by
  try dsimp only
  rw [cE_real,actual_field_first_zero]
  rfl

private theorem cE_shift (P : Model.Primitives) (a z : ℂ) :
    complexFieldExpectation P (fun u => (a-(u 0 : ℂ))*z)=a*z := by
  have he : (fun u : Space => (a-(u 0 : ℂ))*z) =
      fun u => a*z-z*(u 0 : ℂ) := by funext u; ring
  try dsimp only
  rw [he,cE_sub P _ _ (by fun_prop) (by fun_prop),cE_const,cE_const_mul,
    cE_first_zero,mul_zero,sub_zero]

private theorem cE_odd_zero (P : Model.Primitives) (K : Space → ℂ)
    (hK : ∀ u, K (-u)=K u) (i : Fin 3) :
    complexFieldExpectation P (fun u => (u i : ℂ)*K u)=0 :=
  actual_field_weighted_odd_zero P K hK i

private theorem cE_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (P : Model.Primitives)
    (F : X × Space → ℂ) (hF : Continuous F) :
    Continuous (fun x => complexFieldExpectation P (fun u => F (x,u))) := by
  have hd : Continuous (fun u => (Model.fieldDensity P.chi0 u : ℂ)) :=
    Complex.continuous_ofReal.comp (P.chi0_continuous.div_const _)
  have hh : Continuous (fun p : X × Space => F p*(Model.fieldDensity P.chi0 p.2 : ℂ)) :=
    hF.mul (hd.comp continuous_snd)
  have hc := continuous_parametric_integral_of_continuous (μ := momentumMeasure)
      (f := fun x u => F (x,u)*(Model.fieldDensity P.chi0 u : ℂ)) hh
      (isCompact_closedBall (0:Space) 2)
  convert hc using 1
  funext x
  unfold complexFieldExpectation
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
  intro u hu
  have hz : P.chi0 u=0 := P.chi0_zero u (by
    have hh : ¬‖u‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    exact lt_of_not_ge hh)
  simp (config := {congrConsts := false}) only [Model.fieldDensity,hz,zero_div,Complex.ofReal_zero,mul_zero]

def complexPairExpectation (P : Model.Primitives) (F : Space × Space → ℂ) : ℂ :=
  complexFieldExpectation P (fun u => complexFieldExpectation P (fun v => F (u,v)))

def complexFourFieldExpectation (P : Model.Primitives)
    (F : Space → Space → Space → Space → ℂ) : ℂ :=
  complexPairExpectation P (fun U => complexPairExpectation P (fun V => F U.1 V.1 U.2 V.2))

private theorem cPair_add (P : Model.Primitives) (F G : Space × Space → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    complexPairExpectation P (fun U => F U+G U)=
      complexPairExpectation P F+complexPairExpectation P G := by
  unfold complexPairExpectation
  have hi (u : Space) := cE_add P (fun v => F (u,v)) (fun v => G (u,v))
    (hF.comp (continuous_const.prodMk continuous_id))
    (hG.comp (continuous_const.prodMk continuous_id))
  simp_rw (config := {congrConsts := false}) [hi]
  exact cE_add P _ _ (cE_continuous_parameter P F hF) (cE_continuous_parameter P G hG)

private theorem cPair_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (P : Model.Primitives)
    (F : X × (Space × Space) → ℂ) (hF : Continuous F) :
    Continuous (fun x => complexPairExpectation P (fun U => F (x,U))) := by
  have hi : Continuous (fun p : X × Space => complexFieldExpectation P
      (fun v => F (p.1,(p.2,v)))) :=
    cE_continuous_parameter P
      (fun z : (X × Space) × Space => F (z.1.1,(z.1.2,z.2)))
      (hF.comp (by fun_prop))
  exact cE_continuous_parameter P _ hi

private theorem cFour_congr (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℂ)
    (h : ∀ u v up vp, F u v up vp=G u v up vp) :
    complexFourFieldExpectation P F=complexFourFieldExpectation P G := by
  unfold complexFourFieldExpectation complexPairExpectation
  apply cE_congr
  intro u
  apply cE_congr
  intro up
  apply cE_congr
  intro v
  apply cE_congr
  intro vp
  exact h u v up vp

private theorem cFour_add (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℂ)
    (hF : Continuous (fun z : (Space × Space) × (Space × Space) =>
      F z.1.1 z.2.1 z.1.2 z.2.2))
    (hG : Continuous (fun z : (Space × Space) × (Space × Space) =>
      G z.1.1 z.2.1 z.1.2 z.2.2)) :
    complexFourFieldExpectation P (fun u v up vp => F u v up vp+G u v up vp)=
      complexFourFieldExpectation P F+complexFourFieldExpectation P G := by
  unfold complexFourFieldExpectation
  have hi (U : Space × Space) := cPair_add P
    (fun V : Space × Space => F U.1 V.1 U.2 V.2)
    (fun V : Space × Space => G U.1 V.1 U.2 V.2)
    (hF.comp (continuous_const.prodMk continuous_id))
    (hG.comp (continuous_const.prodMk continuous_id))
  simp_rw (config := {congrConsts := false}) [hi]
  exact cPair_add P _ _ (cPair_continuous_parameter P _ hF)
    (cPair_continuous_parameter P _ hG)

/-- First primitive r2 copy: the independent shifts integrate out, leaving
u0 times an actually even function of u. Only primitive evenness is used. -/
theorem actual_first_even_kernel_zero (P : Model.Primitives) (K : Space × Space → ℂ)
    (hK : ∀ u v, K (-u,v)=K (u,v)) :
    complexFourFieldExpectation P (fun u v up vp =>
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (u,v))=0 := by
  have hvp (u up v : Space) : complexFieldExpectation P (fun vp =>
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (u,v)) =
      ((u 0 : ℂ)-(up 0 : ℂ))*(v 0 : ℂ)*K (u,v) := by
    calc
      _ = complexFieldExpectation P (fun vp => ((v 0 : ℂ)-(vp 0 : ℂ))*
          (((u 0 : ℂ)-(up 0 : ℂ))*K (u,v))) := by
        apply cE_congr
        intro vp
        ring
      _ = _ := by rw [cE_shift]; ring
  let F : Space → ℂ := fun u => complexFieldExpectation P (fun v => (v 0 : ℂ)*K (u,v))
  have hF (u : Space) : F (-u)=F u := by
    apply cE_congr
    intro v
    try dsimp only
    rw [hK]
  unfold complexFourFieldExpectation complexPairExpectation
  simp_rw (config := {congrConsts := false}) [hvp]
  have hin (u up : Space) : complexFieldExpectation P (fun v =>
      ((u 0 : ℂ)-(up 0 : ℂ))*(v 0 : ℂ)*K (u,v)) =
      ((u 0 : ℂ)-(up 0 : ℂ))*F u := by
    simpa only [mul_assoc] using
      cE_const_mul P ((u 0 : ℂ)-(up 0 : ℂ)) (fun v => (v 0 : ℂ)*K (u,v))
  simp_rw (config := {congrConsts := false}) [hin,cE_shift]
  exact cE_odd_zero P F hF 0

/-- Second primitive r2 copy with the literal reversed pair orientation.
Its vp-weighted odd part is zero; the surviving v0 then averages to zero. -/
theorem actual_second_even_kernel_zero (P : Model.Primitives) (K : Space × Space → ℂ)
    (hc : Continuous K) (hK : ∀ u v, K (-u,v)=K (u,v)) :
    complexFourFieldExpectation P (fun u v up vp =>
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (vp,up))=0 := by
  have hodd (up : Space) : complexFieldExpectation P (fun vp => (vp 0 : ℂ)*K (vp,up))=0 :=
    cE_odd_zero P (fun vp => K (vp,up)) (fun vp => hK vp up) 0
  have hvp (u up v : Space) : complexFieldExpectation P (fun vp =>
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (vp,up)) =
      (((u 0 : ℂ)-(up 0 : ℂ))*(v 0 : ℂ))*
        complexFieldExpectation P (fun vp => K (vp,up)) := by
    have he : (fun vp : Space =>
        ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (vp,up)) =
      fun vp => (((u 0 : ℂ)-(up 0 : ℂ))*(v 0 : ℂ))*K (vp,up)-
        ((u 0 : ℂ)-(up 0 : ℂ))*((vp 0 : ℂ)*K (vp,up)) := by
      funext vp
      ring
    try dsimp only
    rw [he,cE_sub P _ _ (by fun_prop) (by fun_prop),cE_const_mul,
      cE_const_mul,hodd,mul_zero,sub_zero]
  unfold complexFourFieldExpectation complexPairExpectation
  simp_rw (config := {congrConsts := false}) [hvp]
  have hz (u up : Space) : complexFieldExpectation P (fun v =>
      (((u 0 : ℂ)-(up 0 : ℂ))*(v 0 : ℂ))*
        complexFieldExpectation P (fun vp => K (vp,up)))=0 := by
    try dsimp only
    rw [cE_mul_const,cE_const_mul,cE_first_zero,mul_zero,zero_mul]
  simp_rw (config := {congrConsts := false}) [hz,cE_const]

/-- Exact actual (**) cancellation. The continuous, separately even
primitive coefficient kernels are inputs; no desired J jet/nonzero output
is supplied. Analytic.actualRadialProduct_coeff2 supplies these K copies. -/
theorem actual_even_kernel_correction_zero (P : Model.Primitives)
    (K L : Space × Space → ℂ) (hKc : Continuous K) (hLc : Continuous L)
    (hK : ∀ u v, K (-u,v)=K (u,v)) (hL : ∀ u v, L (-u,v)=L (u,v)) :
    complexFourFieldExpectation P (fun u v up vp =>
      (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*(K (u,v)+L (vp,up)))=0 := by
  have he := cFour_congr P
    (fun u v up vp => (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*(K (u,v)+L (vp,up)))
    (fun u v up vp =>
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*K (u,v)+
      ((u 0 : ℂ)-(up 0 : ℂ))*((v 0 : ℂ)-(vp 0 : ℂ))*L (vp,up)) (by
      intro u v up vp
      push_cast
      ring)
  try dsimp only
  rw [he,cFour_add P _ _ (by fun_prop) (by fun_prop),
    actual_first_even_kernel_zero P K hK,actual_second_even_kernel_zero P L hLc hL,
    zero_add]

theorem complexFourFieldExpectation_real (P : Model.Primitives)
    (F : Space → Space → Space → Space → ℝ) :
    complexFourFieldExpectation P (fun u v up vp => (F u v up vp : ℂ)) =
      (fourFieldExpectation P F : ℂ) := by
  unfold complexFourFieldExpectation complexPairExpectation fourFieldExpectation fieldPairExpectation
  simp_rw (config := {congrConsts := false}) [cE_real]

theorem complexFourFieldExpectation_const_mul (P : Model.Primitives) (c : ℂ)
    (F : Space → Space → Space → Space → ℂ) :
    complexFourFieldExpectation P (fun u v up vp => c*F u v up vp)=
      c*complexFourFieldExpectation P F := by
  unfold complexFourFieldExpectation complexPairExpectation
  simp_rw (config := {congrConsts := false}) [cE_const_mul]

private theorem cE_congr_on_field_support (P : Model.Primitives) (f g : Space → ℂ)
    (h : ∀ u, ‖u‖≤2 → f u=g u) :
    complexFieldExpectation P f=complexFieldExpectation P g := by
  unfold complexFieldExpectation
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    try dsimp only
    by_cases hu : ‖u‖≤2
    · rw [h u hu]
    · have hz := P.chi0_zero u (lt_of_not_ge hu)
      simp (config := {congrConsts := false}) only [Model.fieldDensity,hz,zero_div,Complex.ofReal_zero,mul_zero]

private theorem cFour_congr_on_field_support (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℂ)
    (h : ∀ u v up vp, ‖u‖≤2 → ‖v‖≤2 → ‖up‖≤2 → ‖vp‖≤2 →
      F u v up vp=G u v up vp) :
    complexFourFieldExpectation P F=complexFourFieldExpectation P G := by
  unfold complexFourFieldExpectation complexPairExpectation
  apply cE_congr_on_field_support
  intro u hu
  apply cE_congr_on_field_support
  intro up hup
  apply cE_congr_on_field_support
  intro v hv
  apply cE_congr_on_field_support
  intro vp hvp
  exact h u v up vp hu hv hup hvp

/-- Public exact support-congruence wrapper for the joint analytic return. -/
theorem complexFourFieldExpectation_congr_on_support (P : Model.Primitives)
    (F G : Space → Space → Space → Space → ℂ)
    (h : ∀ u v up vp, ‖u‖≤2 → ‖v‖≤2 → ‖up‖≤2 → ‖vp‖≤2 →
      F u v up vp=G u v up vp) :
    complexFourFieldExpectation P F=complexFourFieldExpectation P G :=
  cFour_congr_on_field_support P F G h

/-- Naming adapter for the actual real-to-complex four-field integral. -/
theorem complexFourFieldExpectation_ofReal (P : Model.Primitives)
    (F : Space → Space → Space → Space → ℝ) :
    complexFourFieldExpectation P (fun u v up vp => (F u v up vp : ℂ)) =
      (fourFieldExpectation P F : ℂ) := complexFourFieldExpectation_real P F

/-- Auxiliary extension of a COEFFICIENT on the actual compact momentum
support. It leaves every actual weighted integral unchanged. Reflection
averaging preserves the primitive evenness; no physical profile/preparation
is altered. This avoids demanding unjustified global contour continuity. -/
private theorem continuous_even_coefficient_extension (K : Space × Space → ℂ)
    (hc : ContinuousOn K ((Metric.closedBall (0:Space) 2) ×ˢ
      (Metric.closedBall (0:Space) 2)))
    (heven : ∀ u v, K (-u,v)=K (u,v)) :
    ∃ G : Space × Space → ℂ, Continuous G ∧
      (∀ u v, G (-u,v)=G (u,v)) ∧
      (∀ u v, ‖u‖≤2 → ‖v‖≤2 → G (u,v)=K (u,v)) := by
  let D : Set (Space × Space) := (Metric.closedBall (0:Space) 2) ×ˢ
    (Metric.closedBall (0:Space) 2)
  have hD : IsClosed D := isClosed_closedBall.prod isClosed_closedBall
  let f : C(D,ℂ) := ⟨fun z => K z, hc.restrict⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hD
  have hgp (z : Space × Space) (hz : z∈D) : g z=K z := by
    have hh := congrArg (fun q : C(D,ℂ) => q ⟨z,hz⟩) hg
    exact hh
  let G : Space × Space → ℂ := fun z => (g z+g (-z.1,z.2))/2
  refine ⟨G,?_,?_,?_⟩
  · exact (g.continuous.add (g.continuous.comp (by fun_prop))).div_const _
  · intro u v
    unfold G
    simp (config := {congrConsts := false}) only [neg_neg]
    ring
  · intro u v hu hv
    have huv : (u,v)∈D := by
      exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hu,
        by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩
    have hnuv : (-u,v)∈D := by
      exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg] using hu,
        by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩
    unfold G
    try dsimp only
    rw [hgp (u,v) huv,hgp (-u,v) hnuv,heven]
    ring

/-- Actual support-level (**) interface consumed by primitive radialSecond.
Only its earned compact joint continuity and primitive parity are required;
no global coefficient regularity or J jet is an extra premise. -/
theorem actual_even_kernel_correction_zero_on (P : Model.Primitives)
    (K L : Space × Space → ℂ)
    (hKc : ContinuousOn K ((Metric.closedBall (0:Space) 2) ×ˢ (Metric.closedBall (0:Space) 2)))
    (hLc : ContinuousOn L ((Metric.closedBall (0:Space) 2) ×ˢ (Metric.closedBall (0:Space) 2)))
    (hK : ∀ u v, K (-u,v)=K (u,v)) (hL : ∀ u v, L (-u,v)=L (u,v)) :
    complexFourFieldExpectation P (fun u v up vp =>
      (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*(K (u,v)+L (vp,up)))=0 := by
  obtain ⟨K',hK'c,hK'e,hK'eq⟩ := continuous_even_coefficient_extension K hKc hK
  obtain ⟨L',hL'c,hL'e,hL'eq⟩ := continuous_even_coefficient_extension L hLc hL
  have he := cFour_congr_on_field_support P
    (fun u v up vp =>
      (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*(K (u,v)+L (vp,up)))
    (fun u v up vp =>
      (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*(K' (u,v)+L' (vp,up))) (by
      intro u v up vp hu hv hup hvp
      try dsimp only
      rw [hK'eq u v hu hv,hL'eq vp up hvp hup])
  try dsimp only
  rw [he]
  exact actual_even_kernel_correction_zero P K' L' hK'c hL'c hK'e hL'e

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! P6431 SOURCE CANDIDATE ONLY; never compiled by its author. ROOT owns
qualification. This file earns analytic applicability for the actual flattened
full-frequency compact source kernel, rather than assuming analyticity of J.
No target Taylor coefficient or nonzero field occurs in its construction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic

/-- A single strip works for *all* real cutoff values. -/
def strip (mu : ℝ) : Set ℂ := {z | |z.im| < mu / 4}
def base (mu : ℝ) (z : ℂ) (r : ℝ) : ℂ := (mu : ℂ)^2 + z^2 * (r : ℂ)
def power (mu : ℝ) (n : ℂ) (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.log (base mu z r) / n)
def energy (mu : ℝ) (z : ℂ) (r : ℝ) : ℂ := power mu 2 z r
def quarter (mu : ℝ) (z : ℂ) (r : ℝ) : ℂ := power mu 4 z r
def symbol (mu : ℝ) (z : ℂ) (r q : ℝ) : ℂ :=
  quarter mu z r * quarter mu z q -
    (mu : ℂ)^2 / (2 * (quarter mu z r * quarter mu z q))

lemma isOpen_strip (mu : ℝ) : IsOpen (strip mu) :=
  isOpen_lt (Complex.continuous_im.abs) continuous_const

lemma real_mem_strip {mu : ℝ} (hmu : 0 < mu) (x : ℝ) : (x : ℂ) ∈ strip mu := by
  simp (config := {congrConsts := false}) only [strip, mem_setOf_eq, Complex.ofReal_im, abs_zero]
  positivity

/-- The decisive actual branch certificate; r is |u|², not |z u|². -/
lemma base_re_pos {mu r : ℝ} {z : ℂ} (hmu : 0 < mu)
    (hz : z ∈ strip mu) (hr : 0 ≤ r) (hr4 : r ≤ 4) :
    0 < (base mu z r).re := by
  have hy : z.im^2 < (mu/4)^2 := by
    simpa only [sq_abs] using
      (sq_lt_sq₀ (abs_nonneg z.im) (show 0 ≤ mu/4 by positivity)).2 hz
  have hxr : 0 ≤ z.re^2*r := mul_nonneg (sq_nonneg _) hr
  have hyr : z.im^2*r ≤ z.im^2*4 := mul_le_mul_of_nonneg_left hr4 (sq_nonneg _)
  simp (config := {congrConsts := false}) only [base, Complex.add_re, Complex.mul_re, pow_two,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
  nlinarith [sq_nonneg mu]

lemma base_slit {mu r : ℝ} {z : ℂ} (hmu : 0 < mu)
    (hz : z ∈ strip mu) (hr : 0 ≤ r) (hr4 : r ≤ 4) :
    base mu z r ∈ Complex.slitPlane := by
  exact Or.inl (base_re_pos hmu hz hr hr4)

lemma base_hasDerivAt (mu r : ℝ) (z : ℂ) :
    HasDerivAt (fun w => base mu w r) (2*z*(r:ℂ)) z := by
  simpa [base, mul_assoc] using
    ((hasDerivAt_id z).pow 2 |>.mul_const (r:ℂ)).const_add ((mu:ℂ)^2)

lemma power_hasDerivAt {mu r : ℝ} {z n : ℂ}
    (h : base mu z r ∈ Complex.slitPlane) :
    HasDerivAt (fun w => power mu n w r)
      (power mu n z r * ((2*z*(r:ℂ)/base mu z r)/n)) z := by
  simpa [power, mul_comm] using
    ((base_hasDerivAt mu r z).clog h |>.div_const n).cexp

lemma power_analyticAt {mu r : ℝ} {z n : ℂ}
    (h : base mu z r ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w => power mu n w r) z := by
  apply DifferentiableOn.analyticAt (s := {w | base mu w r ∈ Complex.slitPlane})
  · intro w hw
    exact (power_hasDerivAt hw).differentiableAt.differentiableWithinAt
  · exact (Complex.isOpen_slitPlane.preimage (by unfold base; fun_prop)).mem_nhds h

lemma power_ne_zero (mu r : ℝ) (z n : ℂ) : power mu n z r ≠ 0 :=
  Complex.exp_ne_zero _

lemma power_even (mu r : ℝ) (z n : ℂ) : power mu n (-z) r = power mu n z r := by
  simp (config := {congrConsts := false}) [power, base]

/-- Positive-real branch return, used by Model's actual physical adapter. -/
lemma exp_log_half_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.exp (Complex.log (x:ℂ)/2) = (Real.sqrt x:ℂ) := by
  try dsimp only
  rw [← Complex.ofReal_log hx.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  have he : (Real.log x:ℂ)/2 = ((Real.log x/2:ℝ):ℂ) := by push_cast; ring
  try dsimp only
  rw [he, ← Complex.ofReal_exp]
  congr 1
  ring

lemma exp_log_quarter_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.exp (Complex.log (x:ℂ)/4) = (Real.sqrt (Real.sqrt x):ℂ) := by
  try dsimp only
  rw [← exp_log_half_ofReal (Real.sqrt_pos.2 hx)]
  congr 1
  try dsimp only
  rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_log (Real.sqrt_nonneg x), Real.log_sqrt hx.le]
  push_cast
  ring

lemma base_ofReal (mu L r : ℝ) :
    base mu (L:ℂ) r = ((mu^2+L^2*r:ℝ):ℂ) := by
  simp (config := {congrConsts := false}) [base]

lemma energy_ofReal {mu : ℝ} (hmu : 0 < mu) (L : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    energy mu (L:ℂ) r = (Real.sqrt (mu^2+L^2*r):ℂ) := by
  apply Eq.trans (by rw [energy, power, base_ofReal])
  apply exp_log_half_ofReal
  nlinarith [mul_nonneg (sq_nonneg L) hr]

lemma quarter_ofReal {mu : ℝ} (hmu : 0 < mu) (L : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    quarter mu (L:ℂ) r = (Real.sqrt (Real.sqrt (mu^2+L^2*r)):ℂ) := by
  apply Eq.trans (by rw [quarter, power, base_ofReal])
  apply exp_log_quarter_ofReal
  nlinarith [mul_nonneg (sq_nonneg L) hr]

/-- Written before any target coefficient: the *actual* flattened integrand.
The real feature ell includes centers, source x and both unit-ball packet
coordinates. The full dispersion, mass subtraction and finite time survive. -/
def kernel (mu : ℝ) (z : ℂ) (r q s ell : ℝ) : ℂ :=
  symbol mu z r q * Complex.exp
    (Complex.I * (z*(ell:ℂ)+(s:ℂ)*(energy mu z r-energy mu z q)))

def energyPrime (mu : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  energy mu z r * ((2*z*(r:ℂ)/base mu z r)/2)
def quarterPrime (mu : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  quarter mu z r * ((2*z*(r:ℂ)/base mu z r)/4)
def rootProduct (mu : ℝ) (z : ℂ) (r q : ℝ) : ℂ := quarter mu z r*quarter mu z q
def rootProductPrime (mu : ℝ) (z : ℂ) (r q : ℝ) : ℂ :=
  quarterPrime mu z r*quarter mu z q+quarter mu z r*quarterPrime mu z q
def symbolPrime (mu : ℝ) (z : ℂ) (r q : ℝ) : ℂ :=
  rootProductPrime mu z r q + (mu:ℂ)^2 *
    rootProductPrime mu z r q/(2*(rootProduct mu z r q)^2)
def kernelPrime (mu : ℝ) (z : ℂ) (r q s ell : ℝ) : ℂ :=
  (symbolPrime mu z r q + symbol mu z r q *
    (Complex.I*((ell:ℂ)+(s:ℂ)*(energyPrime mu z r-energyPrime mu z q)))) *
  Complex.exp (Complex.I*(z*(ell:ℂ)+(s:ℂ)*(energy mu z r-energy mu z q)))

lemma kernel_hasDerivAt {mu r q : ℝ} {z : ℂ} (s ell : ℝ)
    (hr : base mu z r ∈ Complex.slitPlane)
    (hq : base mu z q ∈ Complex.slitPlane) :
    HasDerivAt (fun w => kernel mu w r q s ell) (kernelPrime mu z r q s ell) z := by
  have er := power_hasDerivAt (n := (2:ℂ)) hr
  have eq := power_hasDerivAt (n := (2:ℂ)) hq
  have ar := power_hasDerivAt (n := (4:ℂ)) hr
  have aq := power_hasDerivAt (n := (4:ℂ)) hq
  have ha := ar.mul aq
  have ha0 : rootProduct mu z r q ≠ 0 :=
    mul_ne_zero (power_ne_zero _ _ _ _) (power_ne_zero _ _ _ _)
  have hs := ha.sub ((hasDerivAt_const z ((mu:ℂ)^2)).div
    (ha.const_mul 2) (mul_ne_zero (by norm_num) ha0))
  have hp := (((hasDerivAt_id z).mul_const (ell:ℂ)).add
    ((er.sub eq).const_mul (s:ℂ))).const_mul Complex.I
  convert hs.mul hp.cexp using 1 <;>
    dsimp [kernel, kernelPrime, symbol, symbolPrime, rootProduct,
      rootProductPrime, quarterPrime, energyPrime, quarter, energy, power] at *
  all_goals try field_simp [ha0]
  all_goals ring

/-- Compact weighted parameter integration. Its inputs are the primitive
pointwise derivative and a locally continuous derivative, not analyticity of
the desired source integral. Signed/measurable source weights are allowed. -/
theorem weighted_integral_analytic {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] {nu : Measure A} {S : Set ℂ}
    (hS : IsOpen S) (F F' : ℂ → A → ℂ) (w : A → ℂ)
    (hw : Integrable w nu)
    (hF : ∀ z ∈ S, Continuous (F z))
    (hF' : ContinuousOn (Function.uncurry F') (S ×ˢ (univ : Set A)))
    (hder : ∀ z ∈ S, ∀ a, HasDerivAt (fun z => F z a) (F' z a) z) :
    AnalyticOnNhd ℂ (fun z => ∫ a, F z a*w a ∂nu) S := by
  apply DifferentiableOn.analyticOnNhd _ hS
  intro z hz
  obtain ⟨d, hd, hdS⟩ := Metric.isOpen_iff.1 hS z hz
  let e : ℝ := d/2
  have he : 0 < e := by dsimp [e]; positivity
  have hD : closedBall z e ⊆ S := by
    intro y hy
    apply hdS
    change dist y z ≤ e at hy
    exact lt_of_le_of_lt hy (by change d/2 < d; linarith)
  have hcomp : IsCompact (closedBall z e ×ˢ (univ : Set A)) :=
    (isCompact_closedBall z e).prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hF'.mono (prod_mono hD (Subset.refl _)))
  let B : ℝ := max C 0
  have hslice' (y : ℂ) (hy : y ∈ S) : Continuous (F' y) := by
    apply continuous_iff_continuousAt.2
    intro a
    apply (hF'.continuousAt ((hS.prod isOpen_univ).mem_nhds ⟨hy, mem_univ a⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn (hF z hz).continuousOn
  have hint : Integrable (fun a => F z a*w a) nu :=
    hw.bdd_mul (hF z hz).aestronglyMeasurable (ae_of_all _ fun a => hC0 a (mem_univ a))
  have hmeas : ∀ᶠ y in 𝓝 z, AEStronglyMeasurable (fun a => F y a*w a) nu := by
    filter_upwards [hS.mem_nhds hz] with y hy
    exact (hF y hy).aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun a => F' z a*w a) nu :=
    (hslice' z hz).aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hbound : ∀ᵐ a ∂nu, ∀ y ∈ closedBall z e,
      ‖F' y a*w a‖ ≤ B*‖w a‖ := by
    exact ae_of_all _ fun a y hy => by
      try dsimp only
      try dsimp only
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (hC (y,a) ⟨hy,mem_univ a⟩).trans (le_max_left C 0)
  have hdif : ∀ᵐ a ∂nu, ∀ y ∈ closedBall z e,
      HasDerivAt (fun y => F y a*w a) (F' y a*w a) y := by
    exact ae_of_all _ fun a y hy => (hder y (hD hy) a).mul_const (w a)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds z he) hmeas hint hmeas' hbound
    (hw.norm.const_mul B) hdif).2.differentiableAt.differentiableWithinAt

private theorem actualPower_continuousAt {A : Type*} [TopologicalSpace A]
    (mu : ℝ) (n : ℂ) (f : A → ℝ) (hf : Continuous f) (p : ℂ × A)
    (hp : base mu p.1 (f p.2) ∈ Complex.slitPlane) :
    ContinuousAt (fun x : ℂ × A => power mu n x.1 (f x.2)) p := by
  have hb : ContinuousAt (fun x : ℂ × A => base mu x.1 (f x.2)) p := by
    apply Continuous.continuousAt
    unfold base
    fun_prop
  exact ((hb.clog hp).div_const n).cexp

/-- Joint continuity of the displayed actual kernel, also used to earn
circle/base integrability for the coefficient interchange law. -/
theorem kernel_feature_continuousOn {A : Type*} [TopologicalSpace A]
    {mu : ℝ} (hmu : 0 < mu) (r q s ell : A → ℝ)
    (hr : Continuous r) (hq : Continuous q) (hs : Continuous s) (hl : Continuous ell)
    (hr0 : ∀ a, 0 ≤ r a) (hr4 : ∀ a, r a ≤ 4)
    (hq0 : ∀ a, 0 ≤ q a) (hq4 : ∀ a, q a ≤ 4) :
    ContinuousOn (fun p : ℂ × A => kernel mu p.1 (r p.2) (q p.2) (s p.2) (ell p.2))
      (strip mu ×ˢ univ) := by
  intro p hp
  have hbr := base_slit hmu hp.1 (hr0 p.2) (hr4 p.2)
  have hbq := base_slit hmu hp.1 (hq0 p.2) (hq4 p.2)
  have hAr := actualPower_continuousAt mu 4 r hr p hbr
  have hAq := actualPower_continuousAt mu 4 q hq p hbq
  have hEr := actualPower_continuousAt mu 2 r hr p hbr
  have hEq := actualPower_continuousAt mu 2 q hq p hbq
  have hM := hAr.mul hAq
  have hM0 : quarter mu p.1 (r p.2)*quarter mu p.1 (q p.2) ≠ 0 :=
    mul_ne_zero (power_ne_zero _ _ _ _) (power_ne_zero _ _ _ _)
  have hnum : ContinuousAt (fun _ : ℂ × A => (mu:ℂ)^2) p := continuousAt_const
  have htwo : ContinuousAt (fun _ : ℂ × A => (2:ℂ)) p := continuousAt_const
  have hsym : ContinuousAt (fun x : ℂ × A => symbol mu x.1 (r x.2) (q x.2)) p :=
    hM.sub (hnum.div (htwo.mul hM) (mul_ne_zero (by norm_num) hM0))
  have hsc : ContinuousAt (fun x : ℂ × A => (s x.2 : ℂ)) p :=
    (Complex.continuous_ofReal.comp (hs.comp continuous_snd)).continuousAt
  have hlc : ContinuousAt (fun x : ℂ × A => (ell x.2 : ℂ)) p :=
    (Complex.continuous_ofReal.comp (hl.comp continuous_snd)).continuousAt
  have hI : ContinuousAt (fun _ : ℂ × A => Complex.I) p := continuousAt_const
  have hphase := (hI.mul ((continuousAt_fst.mul hlc).add
    (hsc.mul (hEr.sub hEq)))).cexp
  exact (hsym.mul hphase).continuousWithinAt

/-- Applicability for the actual full-frequency kernel: all analytic inputs
below are constructed from its displayed exp/log formula and primitive real
compact-domain features. No analytic-J premise is used. -/
theorem compact_kernel_integral_analytic {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] {nu : Measure A}
    {mu : ℝ} (hmu : 0 < mu) (r q s ell : A → ℝ)
    (hr : Continuous r) (hq : Continuous q) (hs : Continuous s) (hl : Continuous ell)
    (hr0 : ∀ a, 0 ≤ r a) (hr4 : ∀ a, r a ≤ 4)
    (hq0 : ∀ a, 0 ≤ q a) (hq4 : ∀ a, q a ≤ 4)
    (w : A → ℂ) (hw : Integrable w nu) :
    AnalyticOnNhd ℂ
      (fun z => ∫ a, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) (strip mu) := by
  let U : Set (ℂ × A) := strip mu ×ˢ univ
  have hK := kernel_feature_continuousOn hmu r q s ell hr hq hs hl hr0 hr4 hq0 hq4
  have hKp : ContinuousOn
      (fun x : ℂ × A => kernelPrime mu x.1 (r x.2) (q x.2) (s x.2) (ell x.2)) U := by
    intro p hp
    have hbr := base_slit hmu hp.1 (hr0 p.2) (hr4 p.2)
    have hbq := base_slit hmu hp.1 (hq0 p.2) (hq4 p.2)
    have hbr0 := Complex.slitPlane_ne_zero hbr
    have hbq0 := Complex.slitPlane_ne_zero hbq
    have hR := actualPower_continuousAt mu 4 r hr p hbr
    have hQ := actualPower_continuousAt mu 4 q hq p hbq
    have hEr := actualPower_continuousAt mu 2 r hr p hbr
    have hEq := actualPower_continuousAt mu 2 q hq p hbq
    have hc (f : A → ℝ) (hf : Continuous f) :
        ContinuousAt (fun x : ℂ × A => (f x.2 : ℂ)) p :=
      (Complex.continuous_ofReal.comp (hf.comp continuous_snd)).continuousAt
    have hb (f : A → ℝ) (hf : Continuous f) :
        ContinuousAt (fun x : ℂ × A => base mu x.1 (f x.2)) p := by
      apply Continuous.continuousAt
      unfold base
      fun_prop
    have htwo : ContinuousAt (fun _ : ℂ × A => (2:ℂ)) p := continuousAt_const
    have hI : ContinuousAt (fun _ : ℂ × A => Complex.I) p := continuousAt_const
    have hnum : ContinuousAt (fun _ : ℂ × A => (mu:ℂ)^2) p := continuousAt_const
    have hDr : ContinuousAt
        (fun x : ℂ × A => 2*x.1*(r x.2:ℂ)/base mu x.1 (r x.2)) p :=
      ((htwo.mul continuousAt_fst).mul (hc r hr)).div (hb r hr) hbr0
    have hDq : ContinuousAt
        (fun x : ℂ × A => 2*x.1*(q x.2:ℂ)/base mu x.1 (q x.2)) p :=
      ((htwo.mul continuousAt_fst).mul (hc q hq)).div (hb q hq) hbq0
    have hErp : ContinuousAt (fun x : ℂ × A => energyPrime mu x.1 (r x.2)) p :=
      hEr.mul (hDr.div_const 2)
    have hEqp : ContinuousAt (fun x : ℂ × A => energyPrime mu x.1 (q x.2)) p :=
      hEq.mul (hDq.div_const 2)
    have hRp : ContinuousAt (fun x : ℂ × A => quarterPrime mu x.1 (r x.2)) p :=
      hR.mul (hDr.div_const 4)
    have hQp : ContinuousAt (fun x : ℂ × A => quarterPrime mu x.1 (q x.2)) p :=
      hQ.mul (hDq.div_const 4)
    have hM : ContinuousAt (fun x : ℂ × A => rootProduct mu x.1 (r x.2) (q x.2)) p :=
      hR.mul hQ
    have hM0 : rootProduct mu p.1 (r p.2) (q p.2) ≠ 0 :=
      mul_ne_zero (power_ne_zero _ _ _ _) (power_ne_zero _ _ _ _)
    have hMp : ContinuousAt (fun x : ℂ × A => rootProductPrime mu x.1 (r x.2) (q x.2)) p :=
      (hRp.mul hQ).add (hR.mul hQp)
    have hsym : ContinuousAt (fun x : ℂ × A => symbol mu x.1 (r x.2) (q x.2)) p :=
      hM.sub (hnum.div (htwo.mul hM) (mul_ne_zero (by norm_num) hM0))
    have hsp : ContinuousAt (fun x : ℂ × A => symbolPrime mu x.1 (r x.2) (q x.2)) p :=
      hMp.add ((hnum.mul hMp).div (htwo.mul (hM.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM0)))
    have hphase := (hI.mul ((continuousAt_fst.mul (hc ell hl)).add
      ((hc s hs).mul (hEr.sub hEq)))).cexp
    have hfactor := hI.mul ((hc ell hl).add ((hc s hs).mul (hErp.sub hEqp)))
    exact ((hsp.add (hsym.mul hfactor)).mul hphase).continuousWithinAt
  apply weighted_integral_analytic (isOpen_strip mu)
    (fun z a => kernel mu z (r a) (q a) (s a) (ell a))
    (fun z a => kernelPrime mu z (r a) (q a) (s a) (ell a)) w hw
  · intro z hz
    exact continuousOn_univ.mp (ContinuousOn.uncurry_left
      (f := fun z (a : A) => kernel mu z (r a) (q a) (s a) (ell a)) z hz hK)
  · exact hKp
  · intro z hz a
    exact kernel_hasDerivAt (s a) (ell a)
      (base_slit hmu hz (hr0 a) (hr4 a))
      (base_slit hmu hz (hq0 a) (hq4 a))

/-- The compact-carrier implementation can be used on the literal product
of restricted physical measures. The subtype is only an internal integration
adapter, not a changed source family. -/
theorem compact_kernel_setIntegral_analytic {A : Type*} [TopologicalSpace A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {nu : Measure A} {K : Set A} (hK : IsCompact K)
    {mu : ℝ} (hmu : 0 < mu) (r q s ell : A → ℝ)
    (hr : Continuous r) (hq : Continuous q) (hs : Continuous s) (hl : Continuous ell)
    (hr0 : ∀ a ∈ K, 0 ≤ r a) (hr4 : ∀ a ∈ K, r a ≤ 4)
    (hq0 : ∀ a ∈ K, 0 ≤ q a) (hq4 : ∀ a ∈ K, q a ≤ 4)
    (w : A → ℂ) (hw : IntegrableOn w K nu) :
    AnalyticOnNhd ℂ
      (fun z => ∫ a in K, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) (strip mu) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hi : Integrable (fun a : K => w a) (Measure.comap Subtype.val nu) :=
    (integrableOn_iff_comap_subtypeVal hK.measurableSet).1 hw
  have h := compact_kernel_integral_analytic
    (nu := Measure.comap Subtype.val nu) hmu
    (fun a : K => r a) (fun a : K => q a) (fun a : K => s a) (fun a : K => ell a)
    (hr.comp continuous_subtype_val) (hq.comp continuous_subtype_val)
    (hs.comp continuous_subtype_val) (hl.comp continuous_subtype_val)
    (fun a => hr0 a a.property) (fun a => hr4 a a.property)
    (fun a => hq0 a a.property) (fun a => hq4 a a.property)
    (fun a : K => w a) hi
  have he : (fun z => ∫ a : K, kernel mu z (r a) (q a) (s a) (ell a)*w a
      ∂Measure.comap Subtype.val nu) =
      (fun z => ∫ a in K, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) := by
    funext z
    exact integral_subtype_comap hK.measurableSet
      (fun a => kernel mu z (r a) (q a) (s a) (ell a)*w a)
  rw [he] at h
  exact h

namespace Geometric
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualPhysicalSourceKernel ActualPhysicalModeCompression

/-- EXACT raw sample order agreed with Model's source Fubini adapter. -/
abbrev Sample := (ℝ × (Space × Space)) × (Space × (Space × Space))
def sampleMeasure : Measure Sample :=
  (volume.prod (momentumMeasure.prod momentumMeasure)).prod
    (volume.prod (volume.prod volume))
def sampleDomain (tau : ℝ) (Phi : Space → ℝ) : Set Sample :=
  ((Icc 0 tau) ×ˢ ((closedBall (0:Space) 2) ×ˢ (closedBall (0:Space) 2))) ×ˢ
    ((tsupport Phi) ×ˢ ((closedBall (0:Space) 1) ×ˢ (closedBall (0:Space) 1)))
def r (p : Sample) : ℝ := ‖p.1.2.1‖^2
def q (p : Sample) : ℝ := ‖p.1.2.2‖^2
def time (p : Sample) : ℝ := p.1.1
def ell (a b : Space) (p : Sample) : ℝ :=
  inner ℝ p.1.2.1 (a+p.2.2.1-p.2.1)-inner ℝ p.1.2.2 (b+p.2.2.2-p.2.1)
def weight (chi Phi : Space → ℝ) (p : Sample) : ℂ :=
  1 * (((chi p.1.2.1:ℂ)*(chi p.1.2.2:ℂ))*((Phi p.2.1:ℂ)*(1*1)))

lemma sampleDomain_compact {tau : ℝ} {Phi : Space → ℝ} (hPhi : HasCompactSupport Phi) :
    IsCompact (sampleDomain tau Phi) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
    (hPhi.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

/-- No analytic/source-output field: primitive Phi integrability and the fixed
field profile's continuity and range earn the actual product-weight integrability. -/
lemma weight_integrable {tau : ℝ} {chi Phi : Space → ℝ}
    (hchi : Continuous chi) (hchiRange : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1)
    (hPhi : Integrable Phi) :
    IntegrableOn (weight chi Phi) (sampleDomain tau Phi) sampleMeasure := by
  have ht : Integrable (fun _ : ℝ => (1:ℂ)) (volume.restrict (Icc 0 tau)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hy : Integrable (fun _ : Space => (1:ℂ)) (volume.restrict (closedBall (0:Space) 1)) :=
    integrableOn_const (isCompact_closedBall (0:Space) 1).measure_ne_top
  have hu : Integrable (fun u : Space => (chi u:ℂ)) (cutMeasure 1) := by
    apply (integrable_const (1:ℂ)).mono (hchi.measurable.complex_ofReal.aestronglyMeasurable)
    exact ae_of_all _ fun u => by
      try dsimp only
      simp (config := {congrConsts := false}) only [Complex.norm_real, Real.norm_eq_abs, norm_one]
      try dsimp only
      rw [abs_of_nonneg (hchiRange u).1]
      exact (hchiRange u).2
  have hu' : Integrable (fun u : Space => (chi u:ℂ))
      (momentumMeasure.restrict (closedBall (0:Space) 2)) := by
    simpa only [cutMeasure,cutBall,mul_one] using hu
  have hx : Integrable (fun x : Space => (Phi x:ℂ)) (volume.restrict (tsupport Phi)) :=
    hPhi.integrableOn.ofReal
  have hw := (ht.mul_prod (hu'.mul_prod hu')).mul_prod (hx.mul_prod (hy.mul_prod hy))
  change Integrable (weight chi Phi) (sampleMeasure.restrict (sampleDomain tau Phi))
  simp only [sampleDomain,sampleMeasure,← Measure.prod_restrict]
  convert hw using 1
  funext p
  unfold weight
  ring

/-- Literal six-factor actual source integral, before the Model Fubini return.
Centers a,b are arbitrary real spatial centers; the original e1 family is a
specialization. The measure is the original ds dnu² dx dy dy'. -/
def flatEntry (mu tau : ℝ) (chi Phi : Space → ℝ) (a b : Space) (z : ℂ) : ℂ :=
  (2 / ((4*Real.pi/3:ℝ):ℂ))*z^6 *
    ∫ p in sampleDomain tau Phi,
      kernel mu z (r p) (q p) (time p) (ell a b p)*weight chi Phi p ∂sampleMeasure

/-- Actual geometric compact-parameter applicability, with all analytic
hypotheses earned from raw source primitives. This is not a wrapper taking
analyticity of flatEntry or J as a premise. -/
theorem flatEntry_analytic {mu tau : ℝ} (hmu : 0 < mu) {chi Phi : Space → ℝ}
    (hchi : Continuous chi) (hchiRange : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1)
    (hPhi : Integrable Phi) (hPhiComp : HasCompactSupport Phi) (a b : Space) :
    AnalyticOnNhd ℂ (flatEntry mu tau chi Phi a b) (strip mu) := by
  have hr : Continuous r := by unfold r; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have ht : Continuous time := by unfold time; fun_prop
  have hl : Continuous (ell a b) := by unfold ell; fun_prop
  have hr4 (p : Sample) (hp : p ∈ sampleDomain tau Phi) : r p ≤ 4 := by
    have h : ‖p.1.2.1‖ ≤ 2 := by simpa using hp.1.2.1
    unfold r
    nlinarith [norm_nonneg p.1.2.1]
  have hq4 (p : Sample) (hp : p ∈ sampleDomain tau Phi) : q p ≤ 4 := by
    have h : ‖p.1.2.2‖ ≤ 2 := by simpa using hp.1.2.2
    unfold q
    nlinarith [norm_nonneg p.1.2.2]
  have hI := compact_kernel_setIntegral_analytic
    (nu := sampleMeasure) (sampleDomain_compact hPhiComp) hmu r q time (ell a b)
    hr hq ht hl (fun p _ => sq_nonneg _) hr4 (fun p _ => sq_nonneg _) hq4
    (weight chi Phi) (weight_integrable hchi hchiRange hPhi)
  intro z hz
  exact ((analyticAt_const.mul (analyticAt_id.pow 6)).mul (hI z hz))

end Geometric

/-- The actual Taylor coefficient representation, normalized by the same
Cauchy power series that mathlib's analytic theorem constructs. -/
def cauchyCoefficient (f : ℂ → ℂ) (rho : ℝ) (n : ℕ) : ℂ :=
  (cauchyPowerSeries f 0 rho n) (fun _ => 1)

lemma cauchyCoefficient_eq (f : ℂ → ℂ) (rho : ℝ) (n : ℕ) :
    cauchyCoefficient f rho n =
      (2*Real.pi*Complex.I:ℂ)⁻¹ *
        ∮ z in C(0,rho), z⁻¹^n*z⁻¹*f z := by
  simp (config := {congrConsts := false}) only [cauchyCoefficient, cauchyPowerSeries_apply, sub_zero, one_div,
    smul_eq_mul, mul_assoc]

/-- Cauchy coefficient interchange with all orders covered by one law.
Compact-circle/base integrability is EARNED below from joint continuity and
an integrable primitive weight; it is not an input coefficient assertion. -/
theorem cauchyCoefficient_weighted_integral {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] {nu : Measure A} [SFinite nu]
    (F : ℂ → A → ℂ) (w : A → ℂ) (hw : Integrable w nu)
    {rho : ℝ} (hrho : 0 < rho)
    (hF : ContinuousOn (Function.uncurry F) (sphere (0:ℂ) rho ×ˢ (univ:Set A)))
    (n : ℕ) :
    cauchyCoefficient (fun z => ∫ a, F z a*w a ∂nu) rho n =
      ∫ a, cauchyCoefficient (fun z => F z a) rho n*w a ∂nu := by
  let C : ℝ → ℂ := circleMap 0 rho
  let T : Set ℝ := Icc 0 (2*Real.pi)
  let K : ℝ × A → ℂ := fun p =>
    deriv C p.1 * (C p.1)⁻¹^n * (C p.1)⁻¹ * F (C p.1) p.2
  have hC : Continuous (fun p : ℝ × A => C p.1) :=
    (continuous_circleMap 0 rho).comp continuous_fst
  have hC0 (p : ℝ × A) : C p.1 ≠ 0 := circleMap_ne_center hrho.ne'
  have hCi := hC.inv₀ hC0
  have hCd : Continuous (fun p : ℝ × A => deriv C p.1) := by
    simpa only [C,deriv_circleMap,smul_eq_mul,mul_comm] using hC.const_smul Complex.I
  have hFC : Continuous (fun p : ℝ × A => F (C p.1) p.2) := by
    apply continuousOn_univ.mp
    exact hF.comp (hC.prodMk continuous_snd).continuousOn
      (fun p _ => ⟨circleMap_mem_sphere 0 hrho.le p.1,mem_univ p.2⟩)
  have hK : Continuous K := ((hCd.mul (hCi.pow n)).mul hCi).mul hFC
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ:Set A))).exists_bound_of_continuousOn
    hK.continuousOn
  have hW : Integrable (fun p : ℝ × A => w p.2) ((volume.restrict T).prod nu) :=
    hw.comp_snd (volume.restrict T)
  have htheta : ∀ᵐ p ∂(volume.restrict T).prod nu, p.1 ∈ T :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict T) (ν := nu)).ae
      (ae_restrict_mem measurableSet_Icc)
  have hD : Integrable (fun p : ℝ × A => K p*w p.2) ((volume.restrict T).prod nu) := by
    apply hW.bdd_mul hK.aestronglyMeasurable
    filter_upwards [htheta] with p hp
    exact hB p ⟨hp,mem_univ p.2⟩
  have hswap := integral_integral_swap (f := fun theta a => K (theta,a)*w a) hD
  calc
    _ = (2*Real.pi*Complex.I:ℂ)⁻¹ *
        ∫ theta in T, ∫ a, K (theta,a)*w a ∂nu := by
      simp (config := {congrConsts := false}) only [cauchyCoefficient_eq, circleIntegral_def_Icc, smul_eq_mul,
        K, C, T, mul_assoc, integral_const_mul]
    _ = (2*Real.pi*Complex.I:ℂ)⁻¹ *
        ∫ a, (∫ theta in T, K (theta,a)*w a) ∂nu := by rw [hswap]
    _ = _ := by
      simp only [cauchyCoefficient_eq,circleIntegral_def_Icc,smul_eq_mul,
        K,C,T,mul_assoc,integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun a => by
        dsimp only
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun theta => by ring

/-- The coefficient interchange instantiated to the literal full-frequency
kernel. Its circle continuity and coefficient meaning are both earned; there
is no desired integral-jet assumption. -/
theorem compact_kernel_cauchyCoefficient {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] {nu : Measure A} [SFinite nu]
    {mu : ℝ} (hmu : 0 < mu) (r q s ell : A → ℝ)
    (hr : Continuous r) (hq : Continuous q) (hs : Continuous s) (hl : Continuous ell)
    (hr0 : ∀ a, 0 ≤ r a) (hr4 : ∀ a, r a ≤ 4)
    (hq0 : ∀ a, 0 ≤ q a) (hq4 : ∀ a, q a ≤ 4)
    (w : A → ℂ) (hw : Integrable w nu)
    {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) (n : ℕ) :
    cauchyCoefficient
      (fun z => ∫ a, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) rho n =
      ∫ a, cauchyCoefficient (fun z => kernel mu z (r a) (q a) (s a) (ell a)) rho n*w a ∂nu := by
  apply cauchyCoefficient_weighted_integral _ w hw hrho
  apply (kernel_feature_continuousOn hmu r q s ell hr hq hs hl hr0 hr4 hq0 hq4).mono
  rintro ⟨z,a⟩ ⟨hz,ha⟩
  refine ⟨?_,ha⟩
  have hn : ‖z‖ = rho := by simpa using hz
  change |z.im| < mu/4
  exact (Complex.abs_im_le_norm z).trans_lt (hn ▸ hrhomu)

/-- Set-integral version, matching Model's literal compact restriction.
Finiteness of the compact restriction is a measure property, not a desired
coefficient premise. The actual geometric instance is constructed below. -/
theorem compact_kernel_setIntegral_cauchyCoefficient {A : Type*} [TopologicalSpace A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {nu : Measure A} {K : Set A} (hK : IsCompact K)
    [IsFiniteMeasure (nu.restrict K)]
    {mu : ℝ} (hmu : 0 < mu) (r q s ell : A → ℝ)
    (hr : Continuous r) (hq : Continuous q) (hs : Continuous s) (hl : Continuous ell)
    (hr0 : ∀ a ∈ K, 0 ≤ r a) (hr4 : ∀ a ∈ K, r a ≤ 4)
    (hq0 : ∀ a ∈ K, 0 ≤ q a) (hq4 : ∀ a ∈ K, q a ≤ 4)
    (w : A → ℂ) (hw : IntegrableOn w K nu)
    {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) (n : ℕ) :
    cauchyCoefficient
      (fun z => ∫ a in K, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) rho n =
      ∫ a in K, cauchyCoefficient (fun z => kernel mu z (r a) (q a) (s a) (ell a)) rho n*w a ∂nu := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let nuK : Measure K := Measure.comap Subtype.val (nu.restrict K)
  have hi : Integrable (fun a : K => w a) nuK := by
    apply (integrableOn_iff_comap_subtypeVal hK.measurableSet).1
    simpa only [IntegrableOn,Measure.restrict_restrict hK.measurableSet,inter_self] using hw
  have h := compact_kernel_cauchyCoefficient (nu := nuK) hmu
    (fun a : K => r a) (fun a : K => q a) (fun a : K => s a) (fun a : K => ell a)
    (hr.comp continuous_subtype_val) (hq.comp continuous_subtype_val)
    (hs.comp continuous_subtype_val) (hl.comp continuous_subtype_val)
    (fun a => hr0 a a.property) (fun a => hr4 a a.property)
    (fun a => hq0 a a.property) (fun a => hq4 a a.property)
    (fun a : K => w a) hi hrho hrhomu n
  have he (f : A → ℂ) : (∫ a : K, f a ∂nuK) = ∫ a in K, f a ∂nu := by
    exact (integral_subtype_comap hK.measurableSet f).trans
      (by rw [Measure.restrict_restrict hK.measurableSet,inter_self])
  have heF : (fun z => ∫ a : K, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nuK) =
      (fun z => ∫ a in K, kernel mu z (r a) (q a) (s a) (ell a)*w a ∂nu) := by
    funext z
    exact he (fun a => kernel mu z (r a) (q a) (s a) (ell a)*w a)
  rw [heF,he (fun a => cauchyCoefficient
    (fun z => kernel mu z (r a) (q a) (s a) (ell a)) rho n*w a)] at h
  exact h

namespace Geometric
open ActualPhysicalSourceKernel ActualPhysicalModeCompression

lemma sample_restriction_finite {tau : ℝ} {Phi : Space → ℝ} (hPhi : HasCompactSupport Phi) :
    IsFiniteMeasure (sampleMeasure.restrict (sampleDomain tau Phi)) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) tau)) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      (isCompact_Icc : IsCompact (Icc (0:ℝ) tau)).measure_lt_top⟩
  letI : IsFiniteMeasure ((volume:Measure Space).restrict (closedBall (0:Space) 1)) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      (isCompact_closedBall (0:Space) 1).measure_lt_top⟩
  letI : IsFiniteMeasure ((volume:Measure Space).restrict (tsupport Phi)) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hPhi.measure_lt_top⟩
  letI : IsFiniteMeasure (ActualPhysicalSourceKernel.momentumMeasure.restrict
      (closedBall (0:Space) 2)) := by
    simpa only [ActualPhysicalModeCompression.cutMeasure,
      ActualPhysicalModeCompression.cutBall,mul_one] using
      (inferInstance : IsFiniteMeasure (ActualPhysicalModeCompression.cutMeasure 1))
  simp (config := {congrConsts := false}) only [sampleMeasure,sampleDomain,← Measure.prod_restrict]
  infer_instance

/-- The actual source integral before the known z^6 Jacobian and 2/V factor. -/
def reducedEntry (mu tau : ℝ) (chi Phi : Space → ℝ) (a b : Space) (z : ℂ) : ℂ :=
  ∫ p in sampleDomain tau Phi,
    kernel mu z (r p) (q p) (time p) (ell a b p)*weight chi Phi p ∂sampleMeasure

/-- Coefficient extraction for the ACTUAL compact source integral. Primitive
source/field conditions earn every compact/Cauchy/Fubini applicability input. -/
theorem reducedEntry_cauchyCoefficient {mu tau : ℝ} (hmu : 0 < mu)
    {chi Phi : Space → ℝ} (hchi : Continuous chi)
    (hchiRange : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1)
    (hPhi : Integrable Phi) (hPhiComp : HasCompactSupport Phi)
    (a b : Space) {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) (n : ℕ) :
    cauchyCoefficient (reducedEntry mu tau chi Phi a b) rho n =
      ∫ p in sampleDomain tau Phi,
        cauchyCoefficient (fun z => kernel mu z (r p) (q p) (time p) (ell a b p)) rho n *
          weight chi Phi p ∂sampleMeasure := by
  letI := sample_restriction_finite (tau := tau) hPhiComp
  have hr : Continuous r := by unfold r; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have ht : Continuous time := by unfold time; fun_prop
  have hl : Continuous (ell a b) := by unfold ell; fun_prop
  have hr4 (p : Sample) (hp : p ∈ sampleDomain tau Phi) : r p ≤ 4 := by
    have h : ‖p.1.2.1‖ ≤ 2 := by simpa using hp.1.2.1
    unfold r
    nlinarith [norm_nonneg p.1.2.1]
  have hq4 (p : Sample) (hp : p ∈ sampleDomain tau Phi) : q p ≤ 4 := by
    have h : ‖p.1.2.2‖ ≤ 2 := by simpa using hp.1.2.2
    unfold q
    nlinarith [norm_nonneg p.1.2.2]
  exact compact_kernel_setIntegral_cauchyCoefficient
    (nu := sampleMeasure) (sampleDomain_compact hPhiComp) hmu r q time (ell a b)
    hr hq ht hl (fun p _ => sq_nonneg _) hr4 (fun p _ => sq_nonneg _) hq4
    (weight chi Phi) (weight_integrable hchi hchiRange hPhi) hrho hrhomu n

end Geometric

/-- Cauchy coefficients above ARE the Taylor series of the function, by the
imported theorem's actual closed-disc differentiability hypothesis. -/
theorem cauchyCoefficient_is_actual_taylor {f : ℂ → ℂ} {rho : ℝ≥0}
    (hrho : 0 < rho) (hf : DifferentiableOn ℂ f (closedBall 0 rho)) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 rho) 0 rho :=
  hf.hasFPowerSeriesOnBall hrho

/-- The only input to continuation from Moments is an independently earned
nonzero low-parameter value. This helper contains no physical construction. -/
theorem nonzero_in_every_finite_interval {H : ℝ → ℂ}
    (hH : AnalyticOnNhd ℝ H (Ioi (0:ℝ)))
    (hseed : ∃ x, 0 < x ∧ H x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ x ∈ Ioo M (M+1), H x ≠ 0 := by
  by_contra hn
  push_neg at hn
  let c : ℝ := M+1/2
  have hc : c ∈ Ioo M (M+1) := by dsimp [c]; constructor <;> linarith
  have hc0 : c ∈ Ioi (0:ℝ) := by dsimp [c]; change 0 < M+1/2; linarith
  have hzero : H =ᶠ[𝓝 c] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    exact hn x hx
  have hall := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Ioi (0:ℝ)).isPreconnected hc0 hzero
  obtain ⟨x,hx,hxn⟩ := hseed
  exact hxn (hall hx)

/-- A nonzero coefficient/asymptotic supplied by the *independent* moment
extraction suffices. No assertion of the coefficient is put into the model. -/
theorem positive_seed_of_nonzero_scaled_limit {H : ℝ → ℂ} {c : ℂ} {n : ℕ}
    (hc : c ≠ 0)
    (hlim : Tendsto (fun x : ℝ => H x/(x:ℂ)^n) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    ∃ x, 0 < x ∧ H x ≠ 0 := by
  have he := hlim.eventually (isOpen_ne.mem_nhds hc)
  have hx : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hpos,hval⟩ := (hx.and he).exists
  refine ⟨x,hpos,?_⟩
  intro hz
  apply hval
  simp (config := {congrConsts := false}) [hz]

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic

end

/-! P6431 SOURCE CANDIDATE, never compiled by author. Module import names are
ROOT's anticipated placement names. Joins actual Model sourceJ to the earned
geometric compact integral, with no source-equality/analyticity premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
open ActualPhysicalSourceKernel

/-- Literal unit-ball packet factor is entire; no complex norm or packet
analyticity field is introduced. -/
lemma model_beta_analytic (u : Space) : AnalyticOnNhd ℂ (fun z => Model.beta z u) univ := by
  let B : Set Space := closedBall 0 1
  letI : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let nu : Measure B := Measure.comap Subtype.val (volume:Measure Space)
  let F : ℂ → B → ℂ := fun z y => Complex.exp (-Complex.I*z*(inner ℝ u (y:Space):ℂ))
  let F' : ℂ → B → ℂ := fun z y =>
    Complex.exp (-Complex.I*z*(inner ℝ u (y:Space):ℂ))*(-Complex.I*(inner ℝ u (y:Space):ℂ))
  have hw : Integrable (fun _ : B => (1:ℂ)) nu := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).1
      (integrableOn_const (isCompact_closedBall (0:Space) 1).measure_ne_top)
  have hF (z : ℂ) (_ : z ∈ (univ:Set ℂ)) : Continuous (F z) := by unfold F; fun_prop
  have hF' : ContinuousOn (Function.uncurry F') ((univ:Set ℂ) ×ˢ (univ:Set B)) := by
    apply Continuous.continuousOn
    unfold F' Function.uncurry
    fun_prop
  have hd (z : ℂ) (_ : z ∈ (univ:Set ℂ)) (y : B) : HasDerivAt (fun z => F z y) (F' z y) z := by
    simpa only [F,F',id_eq,mul_one] using
      (((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (inner ℝ u (y:Space):ℂ)).cexp
  have h := weighted_integral_analytic isOpen_univ F F' (fun _ => 1) hw hF hF' hd
  have heq (z : ℂ) : Model.beta z u = (Model.V:ℂ)⁻¹*(∫ y : B, F z y ∂nu) := by
    unfold Model.beta
    rw [← Model.unitBallMeasure_eq_open]
    exact congrArg (fun c : ℂ => (Model.V:ℂ)⁻¹*c)
      (integral_subtype_comap (μ := volume) (s := B) measurableSet_closedBall
        (fun y : Space => Complex.exp (-Complex.I*z*(inner ℝ u y:ℂ)))).symm
  intro z hz
  simpa only [heq,mul_one] using (analyticAt_const.mul (h z hz))

lemma model_beta_joint_continuous : Continuous (fun p : ℂ × Space => Model.beta p.1 p.2) := by
  have h : Continuous (fun p : ℂ × Space =>
      ∫ y in closedBall (0:Space) 1, Complex.exp (-Complex.I*p.1*(inner ℝ p.2 y:ℂ))) :=
    continuous_parametric_integral_of_continuous
      (f := fun (p : ℂ × Space) y => Complex.exp (-Complex.I*p.1*(inner ℝ p.2 y:ℂ)))
      (by fun_prop) (isCompact_closedBall (0:Space) 1)
  have heq (p : ℂ × Space) : Model.beta p.1 p.2 = (Model.V:ℂ)⁻¹*
      ∫ y in closedBall (0:Space) 1, Complex.exp (-Complex.I*p.1*(inner ℝ p.2 y:ℂ)) := by
    change _ = (Model.V:ℂ)⁻¹*∫ y, Complex.exp (-Complex.I*p.1*(inner ℝ p.2 y:ℂ)) ∂Model.unitBallMeasure
    try dsimp only
    rw [Model.unitBallMeasure_eq_open]
    rfl
  simpa only [heq] using (continuous_const : Continuous (fun _ : ℂ × Space => (Model.V:ℂ)⁻¹)).mul h

/-- Orthogonal invariance earned from the actual ball Fourier integral. -/
lemma model_beta_orthogonal (O : Space ≃ₗᵢ[ℝ] Space) (z : ℂ) (u : Space) :
    Model.beta z (O u) = Model.beta z u := by
  try dsimp only
  rw [Model.beta_global,Model.beta_global]
  congr 1
  let f : Space → ℂ := (ball (0:Space) 1).indicator
    (fun x => Complex.exp (-Complex.I*z*(inner ℝ (O u) x:ℂ)))
  calc
    _ = ∫ y, f (O y) :=
      (O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding f).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        try dsimp only
        have hb : O y ∈ ball (0:Space) 1 ↔ y ∈ ball (0:Space) 1 := by
          simp (config := {congrConsts := false}) only [mem_ball,dist_zero_right,O.norm_map]
        by_cases hy : y ∈ ball (0:Space) 1
        · simp (config := {congrConsts := false}) only [f,indicator_of_mem hy,indicator_of_mem (hb.2 hy),O.inner_map_map]
        · simp (config := {congrConsts := false}) only [f,indicator_of_notMem hy,indicator_of_notMem (mt hb.1 hy)]

lemma model_beta_parameter_even (z : ℂ) (u : Space) : Model.beta (-z) u = Model.beta z u := by
  calc
    _ = Model.beta z (-u) := by
      unfold Model.beta
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        try dsimp only
        try dsimp only
        rw [inner_neg_left]
        push_cast
        congr 1
        ring
    _ = _ := Model.beta_even z u

lemma model_beta_zero (u : Space) : Model.beta 0 u = 1 := by
  have hvol := FiniteTimeScalarAdapter.Source.actual_ball_volume (by norm_num : (0:ℝ)<1) (0:Space)
  have hV : (Model.V:ℂ) ≠ 0 := by exact_mod_cast Model.V_pos.ne'
  unfold Model.beta
  simp only [mul_zero,zero_mul,Complex.exp_zero,integral_const,
    MeasureTheory.measureReal_restrict_apply_univ]
  rw [hvol,Complex.real_smul]
  have hv : FiniteTimeScalarAdapter.Source.ballVolume 1 = Model.V := by
    delta FiniteTimeScalarAdapter.Source.ballVolume Model.V
    norm_num
  rw [hv,mul_one,inv_mul_cancel₀ hV]

lemma model_epsilon_real {mu : ℝ} (hmu : 0 < mu) (L : ℝ) (u : Space) :
    Model.epsilon mu (L:ℂ) u = (omega 1 mu (L • u):ℂ) := by
  change energy mu (L:ℂ) (‖u‖^2) = _
  try dsimp only
  rw [energy_ofReal hmu L (sq_nonneg ‖u‖)]
  congr 1
  unfold omega
  congr 1
  try dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma model_fourthRoot_real {mu : ℝ} (hmu : 0 < mu) (L : ℝ) (u : Space) :
    Model.fourthRoot mu (L:ℂ) u = (Real.sqrt (omega 1 mu (L • u)):ℂ) := by
  change quarter mu (L:ℂ) (‖u‖^2) = _
  try dsimp only
  rw [quarter_ofReal hmu L (sq_nonneg ‖u‖)]
  congr 1
  congr 1
  unfold omega
  congr 1
  try dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma model_fourthRoot_product_real {mu : ℝ} (hmu : 0 < mu) (L : ℝ) (u v : Space) :
    Model.fourthRoot mu (L:ℂ) u * Model.fourthRoot mu (L:ℂ) v =
      (Real.sqrt (omega 1 mu (L • u)*omega 1 mu (L • v)):ℂ) := by
  try dsimp only
  rw [model_fourthRoot_real hmu,model_fourthRoot_real hmu,← Complex.ofReal_mul,
    ← Real.sqrt_mul (hmu.trans_le (mu_le_omega hmu.le (L • u))).le]

lemma model_symbol_real {mu : ℝ} (hmu : 0 < mu) (L : ℝ) (u v : Space) :
    Model.symbol mu (L:ℂ) u v = (numberFactor 1 mu (L • u) (L • v):ℂ) := by
  unfold Model.symbol
  try dsimp only
  rw [model_fourthRoot_product_real hmu]
  have hu : 0 < omega 1 mu (L • u) := hmu.trans_le (mu_le_omega hmu.le _)
  have hv : 0 < omega 1 mu (L • v) := hmu.trans_le (mu_le_omega hmu.le _)
  have hs : Real.sqrt (omega 1 mu (L • u)*omega 1 mu (L • v)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hu hv)).ne'
  have hs2 := Real.sq_sqrt (mul_pos hu hv).le
  unfold numberFactor
  push_cast
  have hsc : (Real.sqrt (omega 1 mu (L • u)*omega 1 mu (L • v)):ℂ) ≠ 0 := by
    exact_mod_cast hs
  have hs2c : (Real.sqrt (omega 1 mu (L • u)*omega 1 mu (L • v)):ℂ)^2 =
      (omega 1 mu (L • u):ℂ)*(omega 1 mu (L • v):ℂ) := by exact_mod_cast hs2
  field_simp [hsc]
  linear_combination 2*hs2c

lemma model_radialFactor_parameter_even (mu : ℝ) (z : ℂ) (u v : Space) (s : ℝ) :
    Model.radialFactor mu (-z) u v s = Model.radialFactor mu z u v s := by
  simp (config := {congrConsts := false}) only [Model.radialFactor,model_beta_parameter_even,Model.symbol,Model.fourthRoot,
    Model.epsilon,Model.radicand,neg_sq]

/-- Independent rotations of u and v preserve the exact R primitive. This
is the full separate radiality used by the moment extraction. -/
lemma model_radialFactor_orthogonal (O P : Space ≃ₗᵢ[ℝ] Space)
    (mu : ℝ) (z : ℂ) (u v : Space) (s : ℝ) :
    Model.radialFactor mu z (O u) (P v) s = Model.radialFactor mu z u v s := by
  simp (config := {congrConsts := false}) only [Model.radialFactor,model_beta_orthogonal,Model.symbol,Model.fourthRoot,
    Model.epsilon,Model.radicand,O.norm_map,P.norm_map]

lemma model_radialFactor_zero {mu : ℝ} (hmu : 0 < mu) (u v : Space) (s : ℝ) :
    Model.radialFactor mu 0 u v s = 1 := by
  have ho : omega 1 mu (0:Space) = mu := by
    delta omega
    norm_num [Real.sqrt_sq hmu.le]
  have he (w : Space) : Model.epsilon mu 0 w = (mu:ℂ) := by
    simpa only [Complex.ofReal_zero,zero_smul,ho] using model_epsilon_real hmu 0 w
  have hsym : Model.symbol mu 0 u v = (mu:ℂ)/2 := by
    have h := model_symbol_real hmu 0 u v
    simp only [Complex.ofReal_zero,zero_smul] at h
    delta numberFactor at h
    rw [ho,Real.sqrt_mul_self hmu.le] at h
    rw [h]
    have hm : (mu:ℂ) ≠ 0 := by exact_mod_cast hmu.ne'
    push_cast
    field_simp [hm] <;> ring
  simp only [Model.radialFactor,model_beta_zero,he,hsym,sub_self,mul_zero,
    Complex.exp_zero,mul_one,one_mul]
  field_simp [show (mu:ℂ) ≠ 0 by exact_mod_cast hmu.ne']

/-- Direct real-parameter return to the literal full source sample density. -/
lemma model_sampleDensity_flat (P : Model.Primitives) (L a b : ℝ) (p : Model.Sample) :
    Model.sampleDensity P L a b p =
      (2/(Model.V:ℂ)) * kernel P.mu (L:ℂ)
        (Geometric.r p) (Geometric.q p) (Geometric.time p)
        (Geometric.ell (Model.center a) (Model.center b) p) *
      Geometric.weight P.chi0 P.Phi p := by
  have he (u : Space) := model_epsilon_real P.mu_pos L u
  have hsym := model_symbol_real P.mu_pos L p.1.2.1 p.1.2.2
  unfold Model.sampleDensity Model.sampleAmplitude Model.sampleWeight
  unfold Geometric.r Geometric.q Geometric.time Geometric.ell Geometric.weight
  unfold kernel
  change _ = (2/(Model.V:ℂ)) *
    (Model.symbol P.mu (L:ℂ) p.1.2.1 p.1.2.2 *
      Complex.exp (Complex.I*((L:ℂ)*((inner ℝ p.1.2.1
        (Model.center a+p.2.2.1-p.2.1)-inner ℝ p.1.2.2
        (Model.center b+p.2.2.2-p.2.1):ℝ):ℂ)+(p.1.1:ℂ)*
        (Model.epsilon P.mu (L:ℂ) p.1.2.1-Model.epsilon P.mu (L:ℂ) p.1.2.2)))) * _
  try dsimp only
  rw [hsym,he,he]
  have hphase : Complex.I*((L:ℂ)*((inner ℝ p.1.2.1
        (Model.center a+p.2.2.1-p.2.1)-inner ℝ p.1.2.2
        (Model.center b+p.2.2.2-p.2.1):ℝ):ℂ)+(p.1.1:ℂ)*
        ((omega 1 P.mu (L • p.1.2.1):ℂ)-(omega 1 P.mu (L • p.1.2.2):ℂ))) =
      (((omega 1 P.mu (L • p.1.2.1)-omega 1 P.mu (L • p.1.2.2))*p.1.1:ℝ):ℂ)*Complex.I+
      (L:ℂ)*((inner ℝ p.1.2.1 (Model.center a+p.2.2.1-p.2.1)-
        inner ℝ p.1.2.2 (Model.center b+p.2.2.2-p.2.1):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  try dsimp only
  rw [hphase,Complex.exp_add]
  unfold Model.spatialPhase phase
  push_cast
  ring

/-- The actually earned complex source function. Its real values are actual
sourceJ matrix entries by the next theorem, not by a supplied adapter field. -/
def complexEntry (P : Model.Primitives) (a b : ℝ) : ℂ → ℂ :=
  Geometric.flatEntry P.mu P.tau P.chi0 P.Phi (Model.center a) (Model.center b)

theorem complexEntry_analytic (P : Model.Primitives) (a b : ℝ) :
    AnalyticOnNhd ℂ (complexEntry P a b) (strip P.mu) :=
  Geometric.flatEntry_analytic P.mu_pos P.chi0_continuous P.chi0_range
    P.Phi_integrable P.Phi_compact _ _

theorem actualEntry_eq_complexEntry (P : Model.Primitives) {L : ℝ}
    (hL : 0 < L) (a b : ℝ) :
    Model.actualEntry P L hL.le a b = complexEntry P a b (L:ℂ) := by
  try dsimp only
  rw [Model.actualEntry_sample P hL,Model.sampleMeasure_eq_restrict]
  unfold complexEntry Geometric.flatEntry
  change (L:ℂ)^6 * (∫ p in Model.sampleSet P, Model.sampleDensity P L a b p
    ∂Model.sampleBaseMeasure) = _
  have hn : Model.V = 4*Real.pi/3 := by
    delta Model.V FiniteTimeScalarAdapter.Source.ballVolume
    norm_num
  have hden : ∀ p, Model.sampleDensity P L a b p = (2/(Model.V:ℂ))*
      (kernel P.mu (L:ℂ) (Geometric.r p) (Geometric.q p) (Geometric.time p)
        (Geometric.ell (Model.center a) (Model.center b) p)*Geometric.weight P.chi0 P.Phi p) := by
    intro p
    try dsimp only
    rw [model_sampleDensity_flat]
    ring
  simp_rw (config := {congrConsts := false}) [hden,integral_const_mul]
  try dsimp only
  rw [hn]
  dsimp [Model.sampleSet,Geometric.sampleDomain,Model.sampleBaseMeasure,Geometric.sampleMeasure]
  ring

/-- Hermitian-compatible holomorphic invariant; there is no conjugation of z. -/
def complexInvariant (P : Model.Primitives) (a0 a1 b0 b1 : ℝ) (z : ℂ) : ℂ :=
  complexEntry P a0 b0 z * complexEntry P b0 a0 z+
  complexEntry P a1 b1 z * complexEntry P b1 a1 z-
  complexEntry P a0 b1 z * complexEntry P b1 a0 z-
  complexEntry P a1 b0 z * complexEntry P b0 a1 z

theorem complexInvariant_analytic (P : Model.Primitives) (a0 a1 b0 b1 : ℝ) :
    AnalyticOnNhd ℂ (complexInvariant P a0 a1 b0 b1) (strip P.mu) :=
  (((complexEntry_analytic P a0 b0).mul (complexEntry_analytic P b0 a0)).add
    ((complexEntry_analytic P a1 b1).mul (complexEntry_analytic P b1 a1))).sub
    ((complexEntry_analytic P a0 b1).mul (complexEntry_analytic P b1 a0)) |>.sub
    ((complexEntry_analytic P a1 b0).mul (complexEntry_analytic P b0 a1))

theorem realInvariant_analytic (P : Model.Primitives) (a0 a1 b0 b1 : ℝ) :
    AnalyticOnNhd ℝ (fun L : ℝ => complexInvariant P a0 a1 b0 b1 (L:ℂ)) (Ioi (0:ℝ)) := by
  intro L hL
  exact ((complexInvariant_analytic P a0 a1 b0 b1 (L:ℂ)
    (real_mem_strip P.mu_pos L)).restrictScalars).comp (Complex.ofRealCLM.analyticAt L)

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
end

/-! P6431 SOURCE ONLY. Actual exponential branch jets and even primitive
R-product multiplication. No desired J/invariant Taylor field is data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
open ActualPhysicalSourceKernel

lemma cauchyCoefficient_eq_iteratedDeriv {f : ℂ → ℂ} {rho : ℝ}
    (hrho : 0 < rho) (hf : DifferentiableOn ℂ f (closedBall 0 rho)) (n : ℕ) :
    cauchyCoefficient f rho n = iteratedDeriv n f 0/(n.factorial:ℂ) := by
  let R : ℝ≥0 := ⟨rho,hrho.le⟩
  have hp := hf.hasFPowerSeriesOnBall (R := R) hrho
  have hh := hp.factorial_smul (1:ℂ) n
  have hfactor : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  apply (eq_div_iff hfactor).2
  simpa only [cauchyCoefficient, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const_one,mul_one,one_smul,nsmul_eq_mul,mul_comm,R] using hh

/-- The shift needed for the actual Lambda^12 from the two Jacobians.
This is a direct contour identity; no high derivative chain is introduced. -/
lemma cauchyCoefficient_zpow_mul (f : ℂ → ℂ) {rho : ℝ} (hrho : 0 < rho)
    (n k : ℕ) :
    cauchyCoefficient (fun z => z^k*f z) rho (n+k) = cauchyCoefficient f rho n := by
  rw [cauchyCoefficient_eq,cauchyCoefficient_eq]
  congr 1
  apply circleIntegral.integral_congr hrho.le
  intro z hz
  have hz0 : z ≠ 0 := by
    intro he
    have hn : ‖z‖ = rho := by simpa using hz
    rw [he, norm_zero] at hn
    exact hrho.ne' hn.symm
  calc
    z⁻¹^(n+k)*z⁻¹*(z^k*f z) =
        (z⁻¹^n*z⁻¹*f z)*(z⁻¹*z)^k := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ hz0, one_pow, mul_one]

/-- An even primitive has no linear coefficient, earned by differentiating
its actual symmetry. No series coefficient is assumed as a field. -/
lemma even_iteratedDeriv_one_zero {S : ℂ → ℂ} (hS : ∀ z, S (-z)=S z) :
    iteratedDeriv 1 S 0 = 0 := by
  have heq : (fun z => S (-z)) = S := funext hS
  have h := iteratedDeriv_comp_neg 1 S (0:ℂ)
  try dsimp only
  rw [heq] at h
  simp (config := {congrConsts := false}) only [neg_zero,pow_one,smul_eq_mul,neg_one_mul] at h
  linear_combination (1/2:ℂ)*h

/-- Four branches are kept in their actual frozen order. -/
def fourExp (c00 c11 c01 c10 : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (c00*z)+Complex.exp (c11*z)-Complex.exp (c01*z)-Complex.exp (c10*z)

lemma fourExp_iteratedDeriv (c00 c11 c01 c10 : ℂ) (n : ℕ) :
    iteratedDeriv n (fourExp c00 c11 c01 c10) 0 = c00^n+c11^n-c01^n-c10^n := by
  have he (c : ℂ) : ContDiffAt ℂ n (fun z : ℂ => Complex.exp (c*z)) 0 := by fun_prop
  unfold fourExp
  try dsimp only
  rw [iteratedDeriv_fun_sub (((he c00).add (he c11)).sub (he c01)) (he c10),
    iteratedDeriv_fun_sub ((he c00).add (he c11)) (he c01),
    iteratedDeriv_fun_add (he c00) (he c11)]
  simp (config := {congrConsts := false}) only [iteratedDeriv_cexp_const_mul,mul_zero,Complex.exp_zero,mul_one]

/-- Actual affine phases from the original four centers. -/
def phase00 (b d P Q L : ℝ) : ℝ := (-b-d/2)*P-(d/2)*Q+L
def phase11 (b d P Q L : ℝ) : ℝ := (-d/2)*P-(b+d/2)*Q+L
def phase01 (b d P Q L : ℝ) : ℝ := (-b-d/2)*P-(b+d/2)*Q+L
def phase10 (b d P Q L : ℝ) : ℝ := (-d/2)*P-(d/2)*Q+L
def branchExponential (b d P Q L : ℝ) : ℂ → ℂ :=
  fourExp (Complex.I*(phase00 b d P Q L:ℂ)) (Complex.I*(phase11 b d P Q L:ℂ))
    (Complex.I*(phase01 b d P Q L:ℂ)) (Complex.I*(phase10 b d P Q L:ℂ))
def phaseFourth (b d P Q L : ℝ) : ℝ :=
  ((phase00 b d P Q L)^4+(phase11 b d P Q L)^4-
    (phase01 b d P Q L)^4-(phase10 b d P Q L)^4)/24

lemma branchExponential_jets (b d P Q L : ℝ) :
    iteratedDeriv 0 (branchExponential b d P Q L) 0 = 0 ∧
    iteratedDeriv 1 (branchExponential b d P Q L) 0 = 0 ∧
    iteratedDeriv 2 (branchExponential b d P Q L) 0 = (2*b^2*P*Q:ℝ) ∧
    iteratedDeriv 4 (branchExponential b d P Q L) 0 = (24*phaseFourth b d P Q L:ℝ) := by
  constructor
  · rw [branchExponential,fourExp_iteratedDeriv]
    ring
  constructor
  · rw [branchExponential,fourExp_iteratedDeriv]
    unfold phase00 phase11 phase01 phase10
    push_cast
    ring
  constructor
  · rw [branchExponential,fourExp_iteratedDeriv]
    unfold phase00 phase11 phase01 phase10
    push_cast
    calc
      _ = Complex.I^2 * ((-2*b^2*P*Q:ℝ):ℂ) := by push_cast; ring
      _ = _ := by norm_num [Complex.I_sq] <;> ring
  · rw [branchExponential,fourExp_iteratedDeriv]
    unfold phaseFourth
    push_cast
    calc
      _ = Complex.I^4 * (((phase00 b d P Q L:ℂ)^4+(phase11 b d P Q L:ℂ)^4-
        (phase01 b d P Q L:ℂ)^4-(phase10 b d P Q L:ℂ)^4)) := by push_cast; ring
      _ = _ := by norm_num [Complex.I_sq] <;> ring

/-- The actual primitive fourth-coefficient multiplication law. S is an
independently constructed even normalized radial factor (instantiated below
by the actual R product). It assumes no J or alternating-integral coefficient. -/
theorem even_factor_branch_fourth {S : ℂ → ℂ} {rho : ℝ} (hrho : 0 < rho)
    (hS : DifferentiableOn ℂ S (closedBall 0 rho))
    (hSeven : ∀ z, S (-z)=S z) (hS0 : S 0=1) (b d P Q L : ℝ) :
    cauchyCoefficient (fun z => S z*branchExponential b d P Q L z) rho 4 =
      (phaseFourth b d P Q L:ℂ)+cauchyCoefficient S rho 2*(b^2*P*Q:ℝ) := by
  have hB : Differentiable ℂ (branchExponential b d P Q L) := by
    unfold branchExponential fourExp
    fun_prop
  have hprod : DifferentiableOn ℂ (fun z => S z*branchExponential b d P Q L z) (closedBall 0 rho) :=
    hS.mul hB.differentiableOn
  try dsimp only
  rw [cauchyCoefficient_eq_iteratedDeriv hrho hprod,
    cauchyCoefficient_eq_iteratedDeriv hrho hS]
  have hcS : ContDiffAt ℂ 4 S 0 := (hS.analyticAt (closedBall_mem_nhds 0 hrho)).contDiffAt
  have hcB : ContDiffAt ℂ 4 (branchExponential b d P Q L) 0 :=
    (hB.analyticAt 0).contDiffAt
  try dsimp only
  rw [iteratedDeriv_fun_mul hcS hcB]
  obtain ⟨hB0,hB1,hB2,hB4⟩ := branchExponential_jets b d P Q L
  have hS1 := even_iteratedDeriv_one_zero hSeven
  simp (config := {congrConsts := false}) only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,
    Nat.choose_self,iteratedDeriv_zero,hS0,hS1,hB0,hB1,hB2,hB4]
  norm_num [Nat.choose]
  ring

/-- The R primitive is the literal packet beta factors times the actual
full-frequency kernel at zero center/source phase. -/
lemma model_radialFactor_eq_kernel (mu : ℝ) (z : ℂ) (u v : Space) (s : ℝ) :
    Model.radialFactor mu z u v s =
      Model.beta z u*Model.beta z v*(2/(mu:ℂ))*kernel mu z (‖u‖^2) (‖v‖^2) s 0 := by
  unfold Model.radialFactor kernel
  change Model.beta z u*Model.beta z v*(2/(mu:ℂ))*
      symbol mu z (‖u‖^2) (‖v‖^2)*
      Complex.exp (Complex.I*(s:ℂ)*(energy mu z (‖u‖^2)-energy mu z (‖v‖^2))) = _
  simp only [Complex.ofReal_zero,mul_zero,zero_add]
  rw [show Complex.I*(s:ℂ)*(energy mu z (‖u‖^2)-energy mu z (‖v‖^2)) =
      Complex.I*((s:ℂ)*(energy mu z (‖u‖^2)-energy mu z (‖v‖^2))) by ring]
  ring

lemma model_radialFactor_analytic {mu : ℝ} (hmu : 0 < mu) (u v : Space)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (s : ℝ) :
    AnalyticOnNhd ℂ (fun z => Model.radialFactor mu z u v s) (strip mu) := by
  have hu4 : ‖u‖^2 ≤ 4 := by nlinarith [norm_nonneg u]
  have hv4 : ‖v‖^2 ≤ 4 := by nlinarith [norm_nonneg v]
  have hK : AnalyticOnNhd ℂ (fun z => kernel mu z (‖u‖^2) (‖v‖^2) s 0) (strip mu) := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_strip mu)
    intro z hz
    exact (kernel_hasDerivAt s 0 (base_slit hmu hz (sq_nonneg _) hu4)
      (base_slit hmu hz (sq_nonneg _) hv4)).differentiableAt.differentiableWithinAt
  intro z hz
  simpa only [model_radialFactor_eq_kernel] using
    ((((model_beta_analytic u z (mem_univ z)).mul (model_beta_analytic v z (mem_univ z))).mul
      analyticAt_const).mul (hK z hz))

/-- Actual product orientation in J_ab J_ba: the independent copy has its
momenta reversed. No conjugation of the complex parameter occurs. -/
def actualRadialProduct (mu : ℝ) (u v u' v' : Space) (s t : ℝ) (z : ℂ) : ℂ :=
  Model.radialFactor mu z u v s * Model.radialFactor mu z v' u' t

lemma actualRadialProduct_even (mu : ℝ) (u v u' v' : Space) (s t : ℝ) (z : ℂ) :
    actualRadialProduct mu u v u' v' s t (-z) = actualRadialProduct mu u v u' v' s t z := by
  simp (config := {congrConsts := false}) only [actualRadialProduct,model_radialFactor_parameter_even]

lemma actualRadialProduct_zero {mu : ℝ} (hmu : 0 < mu)
    (u v u' v' : Space) (s t : ℝ) : actualRadialProduct mu u v u' v' s t 0 = 1 := by
  simp (config := {congrConsts := false}) only [actualRadialProduct,model_radialFactor_zero hmu,one_mul]

/-- Actual, not supplied, R-product coefficient extraction at degree four.
The correction is exactly the single primitive R-product coefficient that
Moments kills by separate momentum parity. -/
theorem actual_radial_product_branch_fourth {mu : ℝ} (hmu : 0 < mu)
    (u v u' v' : Space) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2)
    (hu' : ‖u'‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) (s t : ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) (b d P Q L : ℝ) :
    cauchyCoefficient (fun z => actualRadialProduct mu u v u' v' s t z *
      branchExponential b d P Q L z) rho 4 =
      (phaseFourth b d P Q L:ℂ)+
        cauchyCoefficient (actualRadialProduct mu u v u' v' s t) rho 2*(b^2*P*Q:ℝ) := by
  apply even_factor_branch_fourth hrho
  · have hA := (model_radialFactor_analytic hmu u v hu hv s).mul
      (model_radialFactor_analytic hmu v' u' hv' hu' t)
    apply hA.differentiableOn.mono
    intro z hz
    change |z.im| < mu/4
    have hn : ‖z‖ ≤ rho := by simpa using hz
    exact (Complex.abs_im_le_norm z).trans_lt (hn.trans_lt hrhomu)
  · exact actualRadialProduct_even mu u v u' v' s t
  · exact actualRadialProduct_zero hmu u v u' v' s t

lemma radialFactor_differentiableOn_closedBall {mu : ℝ} (hmu : 0 < mu)
    (u v : Space) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (s : ℝ)
    {rho : ℝ} (hrhomu : rho < mu/4) :
    DifferentiableOn ℂ (fun z => Model.radialFactor mu z u v s) (closedBall 0 rho) := by
  apply (model_radialFactor_analytic hmu u v hu hv s).differentiableOn.mono
  intro z hz
  change |z.im| < mu/4
  exact (Complex.abs_im_le_norm z).trans_lt ((by simpa using hz : ‖z‖ ≤ rho).trans_lt hrhomu)

/-- Unknown primitive R coefficient retained with its actual definition.
It is not set equal to a desired target coefficient. -/
def radialSecond (mu rho : ℝ) (u v : Space) (s : ℝ) : ℂ :=
  cauchyCoefficient (fun z => Model.radialFactor mu z u v s) rho 2

/-- Actual R has joint compact-parameter continuity; beta's continuity was
earned from its literal ball integral in ModelReturn. -/
theorem model_radialFactor_feature_continuousOn {A : Type*} [TopologicalSpace A]
    {mu : ℝ} (hmu : 0 < mu) (u v : A → Space) (s : A → ℝ)
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s)
    (hu2 : ∀ a, ‖u a‖ ≤ 2) (hv2 : ∀ a, ‖v a‖ ≤ 2) :
    ContinuousOn (fun p : ℂ × A => Model.radialFactor mu p.1 (u p.2) (v p.2) (s p.2))
      (strip mu ×ˢ univ) := by
  have hbu : Continuous (fun p : ℂ × A => Model.beta p.1 (u p.2)) :=
    model_beta_joint_continuous.comp (continuous_fst.prodMk (hu.comp continuous_snd))
  have hbv : Continuous (fun p : ℂ × A => Model.beta p.1 (v p.2)) :=
    model_beta_joint_continuous.comp (continuous_fst.prodMk (hv.comp continuous_snd))
  have hru : Continuous (fun a => ‖u a‖^2) := by fun_prop
  have hrv : Continuous (fun a => ‖v a‖^2) := by fun_prop
  have hKu := kernel_feature_continuousOn hmu
    (fun a => ‖u a‖^2) (fun a => ‖v a‖^2) s (fun _ => 0)
    hru hrv hs continuous_const (fun _ => sq_nonneg _) (fun a => by
      nlinarith [hu2 a,norm_nonneg (u a)])
    (fun _ => sq_nonneg _) (fun a => by nlinarith [hv2 a,norm_nonneg (v a)])
  simpa only [model_radialFactor_eq_kernel] using
    (((hbu.continuousOn.mul hbv.continuousOn).mul continuousOn_const).mul hKu)

/-- Exactly the compact continuity needed for the actual field correction.
No unnecessary continuity for arbitrarily large momentum is asserted. -/
theorem radialSecond_continuousOn {mu rho : ℝ} (hmu : 0 < mu)
    (hrho : 0 < rho) (hrhomu : rho < mu/4) (s : ℝ) :
    ContinuousOn (fun p : Space × Space => radialSecond mu rho p.1 p.2 s)
      (closedBall (0:Space) 2 ×ˢ closedBall (0:Space) 2) := by
  let K : Set (Space × Space) := closedBall (0:Space) 2 ×ˢ closedBall (0:Space) 2
  letI : CompactSpace K := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0:Space) 2).prod (isCompact_closedBall (0:Space) 2))
  have hu : Continuous (fun p : K => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hv : Continuous (fun p : K => p.val.2) := continuous_snd.comp continuous_subtype_val
  have hu2 (p : K) : ‖p.val.1‖ ≤ 2 := by simpa using p.property.1
  have hv2 (p : K) : ‖p.val.2‖ ≤ 2 := by simpa using p.property.2
  have hR := model_radialFactor_feature_continuousOn hmu
    (fun p : K => p.val.1) (fun p : K => p.val.2) (fun _ => s)
    hu hv continuous_const hu2 hv2
  have hcircle (theta : ℝ) : circleMap 0 rho theta ∈ strip mu := by
    change |(circleMap 0 rho theta).im| < mu/4
    apply (Complex.abs_im_le_norm _).trans_lt
    simpa only [norm_circleMap_zero,abs_of_pos hrho] using hrhomu
  have hRC : Continuous (fun p : K × ℝ =>
      Model.radialFactor mu (circleMap 0 rho p.2) p.1.val.1 p.1.val.2 s) := by
    apply continuousOn_univ.mp
    let C : K × ℝ → ℂ × K := fun p => (circleMap 0 rho p.2,p.1)
    have hC : Continuous C := ((continuous_circleMap 0 rho).comp continuous_snd).prodMk continuous_fst
    exact ContinuousOn.comp (g := fun p : ℂ × K =>
        Model.radialFactor mu p.1 p.2.val.1 p.2.val.2 s)
      (f := C) hR hC.continuousOn (fun p _ => ⟨hcircle p.2,mem_univ p.1⟩)
  have hC : Continuous (fun p : K × ℝ => circleMap 0 rho p.2) :=
    (continuous_circleMap 0 rho).comp continuous_snd
  have hCi := hC.inv₀ (fun _ => circleMap_ne_center hrho.ne')
  have hCd : Continuous (fun p : K × ℝ => deriv (circleMap 0 rho) p.2) := by
    simpa only [deriv_circleMap,smul_eq_mul,mul_comm] using hC.const_smul Complex.I
  have hG := (((hCd.mul (hCi.pow 2)).mul hCi).mul hRC)
  have hInt := continuous_parametric_integral_of_continuous (μ := (volume:Measure ℝ))
    (s := Icc (0:ℝ) (2*Real.pi))
    (f := fun (p : K) (theta : ℝ) => deriv (circleMap 0 rho) theta *
      (circleMap 0 rho theta)⁻¹^2 * (circleMap 0 rho theta)⁻¹ *
        Model.radialFactor mu (circleMap 0 rho theta) p.val.1 p.val.2 s)
    (by simpa only [Pi.mul_apply] using hG) isCompact_Icc
  apply continuousOn_iff_continuous_restrict.2
  simpa only [Set.restrict,radialSecond,cauchyCoefficient_eq,circleIntegral_def_Icc,
    smul_eq_mul,mul_assoc] using ((continuous_const : Continuous (fun _ : K => (2*Real.pi*Complex.I:ℂ)⁻¹)).mul hInt)

lemma radialSecond_neg_left (mu rho : ℝ) (u v : Space) (s : ℝ) :
    radialSecond mu rho (-u) v s = radialSecond mu rho u v s := by
  unfold radialSecond
  congr 1
  funext z
  simp (config := {congrConsts := false}) only [Model.radialFactor,Model.beta_even,Model.symbol,Model.fourthRoot,
    Model.epsilon,Model.radicand,norm_neg]

lemma radialSecond_neg_right (mu rho : ℝ) (u v : Space) (s : ℝ) :
    radialSecond mu rho u (-v) s = radialSecond mu rho u v s := by
  unfold radialSecond
  congr 1
  funext z
  simp (config := {congrConsts := false}) only [Model.radialFactor,Model.beta_even,Model.symbol,Model.fourthRoot,
    Model.epsilon,Model.radicand,norm_neg]

/-- The only R correction needed by the actual field contraction is the sum
of two separately even primitive coefficients, with the reverse-copy order. -/
theorem actualRadialProduct_coeff2 {mu : ℝ} (hmu : 0 < mu)
    (u v u' v' : Space) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2)
    (hu' : ‖u'‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) (s t : ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) :
    cauchyCoefficient (actualRadialProduct mu u v u' v' s t) rho 2 =
      radialSecond mu rho u v s+radialSecond mu rho v' u' t := by
  have hA := radialFactor_differentiableOn_closedBall hmu u v hu hv s hrhomu
  have hB := radialFactor_differentiableOn_closedBall hmu v' u' hv' hu' t hrhomu
  change cauchyCoefficient
      ((fun z => Model.radialFactor mu z u v s) * (fun z => Model.radialFactor mu z v' u' t)) rho 2 =
    cauchyCoefficient (fun z => Model.radialFactor mu z u v s) rho 2 +
      cauchyCoefficient (fun z => Model.radialFactor mu z v' u' t) rho 2
  rw [cauchyCoefficient_eq_iteratedDeriv hrho (hA.mul hB),
    cauchyCoefficient_eq_iteratedDeriv hrho hA,cauchyCoefficient_eq_iteratedDeriv hrho hB]
  try dsimp only
  change iteratedDeriv 2 (fun z => Model.radialFactor mu z u v s *
      Model.radialFactor mu z v' u' t) 0 / (Nat.factorial 2:ℂ) = _
  rw [iteratedDeriv_fun_mul ((hA.analyticAt (closedBall_mem_nhds 0 hrho)).contDiffAt)
    ((hB.analyticAt (closedBall_mem_nhds 0 hrho)).contDiffAt)]
  have hA1 := even_iteratedDeriv_one_zero (S := fun z => Model.radialFactor mu z u v s)
    (fun z => model_radialFactor_parameter_even mu z u v s)
  have hB1 := even_iteratedDeriv_one_zero (S := fun z => Model.radialFactor mu z v' u' t)
    (fun z => model_radialFactor_parameter_even mu z v' u' t)
  simp (config := {congrConsts := false}) only [Finset.sum_range_succ,Finset.sum_range_zero,iteratedDeriv_zero,hA1,hB1,
    model_radialFactor_zero hmu]
  norm_num
  rw [model_radialFactor_zero hmu v' u' t]
  ring

/-- Final pointwise extraction contract for Moments: the entire actual
branch coefficient is phaseFourth plus precisely its parity-killed correction. -/
theorem actual_branch_coefficient_four {mu : ℝ} (hmu : 0 < mu)
    (u v u' v' : Space) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2)
    (hu' : ‖u'‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) (s t : ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < mu/4) (b d P Q L : ℝ) :
    cauchyCoefficient (fun z => actualRadialProduct mu u v u' v' s t z *
      branchExponential b d P Q L z) rho 4 =
      (phaseFourth b d P Q L:ℂ)+
        (radialSecond mu rho u v s+radialSecond mu rho v' u' t)*(b^2*P*Q:ℝ) := by
  try dsimp only
  rw [actual_radial_product_branch_fourth hmu u v u' v' hu hv hu' hv' s t hrho hrhomu,
    actualRadialProduct_coeff2 hmu u v u' v' hu hv hu' hv' s t hrho hrhomu]

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
end

/-! P6430 complementary SOURCE CANDIDATE ONLY. Single-entry ALL-COMPLEX
normalization of the actual compact geometric source. ROOT alone compiles.
The frozen real Model is unchanged. No desired equality, coefficient or
nonzero field is supplied. Product/Cauchy extraction belongs to P6431. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
open ActualPhysicalSourceKernel ActualPhysicalModeCompression

abbrev NormalSample := (ℝ × (Space × Space)) × Space

def normalSet (P : Model.Primitives) : Set NormalSample :=
  (Icc 0 P.tau ×ˢ (closedBall 0 2 ×ˢ closedBall 0 2)) ×ˢ tsupport P.Phi

def normalBaseMeasure : Measure NormalSample :=
  ((volume : Measure ℝ).prod (momentumMeasure.prod momentumMeasure)).prod volume

def normalMeasure (P : Model.Primitives) : Measure NormalSample :=
  ((volume.restrict (Icc 0 P.tau)).prod Model.fixedMomentumMeasure).prod (Model.sourceMeasure P)

theorem normalSet_compact (P : Model.Primitives) : IsCompact (normalSet P) :=
  (isCompact_Icc.prod ((isCompact_closedBall 0 2).prod (isCompact_closedBall 0 2))).prod
    P.Phi_compact

theorem normalMeasure_eq_restrict (P : Model.Primitives) :
    normalMeasure P = normalBaseMeasure.restrict (normalSet P) := by
  simp (config := {congrConsts := false}) only [normalMeasure, normalBaseMeasure, normalSet, Model.fixedMomentumMeasure,
    Model.sourceMeasure, cutMeasure, cutBall, mul_one, Measure.prod_restrict]

instance normalMeasure_finite (P : Model.Primitives) : IsFiniteMeasure (normalMeasure P) := by
  unfold normalMeasure
  infer_instance

def normalPhase (a b : ℝ) (r : NormalSample) : ℝ :=
  inner ℝ r.1.2.1 (Model.center a - r.2) - inner ℝ r.1.2.2 (Model.center b - r.2)

def normalKernel (P : Model.Primitives) (a b : ℝ) (z : ℂ) (r : NormalSample) : ℂ :=
  Model.radialFactor P.mu z r.1.2.1 r.1.2.2 r.1.1 *
    Complex.exp (Complex.I * z * (normalPhase a b r : ℂ))

def normalWeight (P : Model.Primitives) (r : NormalSample) : ℂ :=
  (Model.fieldDensity P.chi0 r.1.2.1 : ℂ) * (Model.fieldDensity P.chi0 r.1.2.2 : ℂ) *
    (Model.sourceDensity P.Phi r.2 : ℂ)

def normalEntry (P : Model.Primitives) (a b : ℝ) (z : ℂ) : ℂ :=
  (P.tau : ℂ)⁻¹ * ∫ r, normalKernel P a b z r * normalWeight P r ∂normalMeasure P

theorem normalWeight_integrable (P : Model.Primitives) :
    Integrable (normalWeight P) (normalMeasure P) := by
  have hu : Integrable (fun u => (Model.fieldDensity P.chi0 u : ℂ)) (cutMeasure 1) :=
    (Model.fieldDensity_integrable P).ofReal.restrict (s := cutBall 1)
  have hx : Integrable (fun x => (Model.sourceDensity P.Phi x : ℂ)) (Model.sourceMeasure P) :=
    (Model.sourceDensity_integrable P.Phi P.Phi_integrable).ofReal.restrict (s := tsupport P.Phi)
  have ht : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Icc 0 P.tau)) :=
    integrable_const _
  have h := (ht.mul_prod (hu.mul_prod hu)).mul_prod hx
  unfold normalMeasure Model.fixedMomentumMeasure
  convert h using 1
  funext r
  unfold normalWeight
  ring

/-- The compact source restriction preserves every literal weighted
readout; downstream moments remain the original ordinary-dx moments. -/
theorem sourceDensity_restrict_integral (P : Model.Primitives) (F : Space → ℂ) :
    (∫ x, F x * (Model.sourceDensity P.Phi x : ℂ) ∂Model.sourceMeasure P) =
      ∫ x, F x * (Model.sourceDensity P.Phi x : ℂ) := by
  unfold Model.sourceMeasure
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp (config := {congrConsts := false}) only [Model.sourceDensity, image_eq_zero_of_notMem_tsupport hx,
    neg_zero, zero_div, Complex.ofReal_zero, mul_zero]

/-- chi0 is a FIELD weight; its compact restriction preserves the actual
full-dnu moments and never inserts chi0 into a prepared state. -/
theorem fieldDensity_restrict_integral (P : Model.Primitives) (F : Space → ℂ) :
    (∫ u, F u * (Model.fieldDensity P.chi0 u : ℂ) ∂cutMeasure 1) =
      ∫ u, F u * (Model.fieldDensity P.chi0 u : ℂ) ∂momentumMeasure := by
  unfold cutMeasure
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hu2 : 2 < ‖u‖ := by
    simpa only [cutBall, mem_closedBall, dist_zero_right, mul_one, not_le] using hu
  simp (config := {congrConsts := false}) only [Model.fieldDensity, P.chi0_zero u hu2, zero_div,
    Complex.ofReal_zero, mul_zero]

/-- Joint compact-parameter continuity; the subtype earns |u|,|v|<=2.
This is the actual kernel, with its actual beta and full dispersion. -/
theorem normalKernel_joint_continuousOn (P : Model.Primitives) (a b : ℝ) :
    ContinuousOn (fun p : ℂ × normalSet P => normalKernel P a b p.1 p.2)
      (strip P.mu ×ˢ univ) := by
  have hu : Continuous (fun r : normalSet P => r.val.1.2.1) := by fun_prop
  have hv : Continuous (fun r : normalSet P => r.val.1.2.2) := by fun_prop
  have hs : Continuous (fun r : normalSet P => r.val.1.1) := by fun_prop
  have hu2 (r : normalSet P) : ‖r.val.1.2.1‖ ≤ 2 := by simpa using r.property.1.2.1
  have hv2 (r : normalSet P) : ‖r.val.1.2.2‖ ≤ 2 := by simpa using r.property.1.2.2
  have hR := model_radialFactor_feature_continuousOn P.mu_pos
    (fun r : normalSet P => r.val.1.2.1) (fun r => r.val.1.2.2) (fun r => r.val.1.1)
    hu hv hs hu2 hv2
  have hp : Continuous (fun p : ℂ × normalSet P =>
      Complex.exp (Complex.I * p.1 * (normalPhase a b p.2 : ℂ))) := by
    unfold normalPhase
    fun_prop
  exact hR.mul hp.continuousOn

theorem normalKernel_continuousOn (P : Model.Primitives) (a b : ℝ)
    {z : ℂ} (hz : z ∈ strip P.mu) :
    ContinuousOn (normalKernel P a b z) (normalSet P) := by
  apply continuousOn_iff_continuous_restrict.2
  apply continuousOn_univ.mp
  exact ContinuousOn.uncurry_left
    (f := fun z (r : normalSet P) => normalKernel P a b z r)
    z hz (normalKernel_joint_continuousOn P a b)

/-- Actual compact integration bound. The only input weight is the
primitive L1 weight, not a source-entry equality or desired coefficient. -/
theorem compact_weighted_integrable {A : Type*} [TopologicalSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {nu : Measure A} {K : Set A} (hK : IsCompact K) (F w : A → ℂ)
    (hF : ContinuousOn F K) (hw : IntegrableOn w K nu) :
    IntegrableOn (fun r => F r * w r) K nu := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  apply hw.bdd_mul (hF.aestronglyMeasurable hK.measurableSet)
  filter_upwards [ae_restrict_mem hK.measurableSet] with r hr
  exact hM r hr

theorem normalKernel_weight_integrable (P : Model.Primitives) (a b : ℝ)
    {z : ℂ} (hz : z ∈ strip P.mu) :
    Integrable (fun r => normalKernel P a b z r * normalWeight P r) (normalMeasure P) := by
  have hw := normalWeight_integrable P
  try dsimp only
  rw [normalMeasure_eq_restrict] at hw ⊢
  exact compact_weighted_integrable (normalSet_compact P) _ _
    (normalKernel_continuousOn P a b hz) hw

/-- Complex plane wave, with real compact spatial feature. It is never
identified with Model.phase for a non-real parameter. -/
def complexWave (z : ℂ) (ell : ℝ) : ℂ := Complex.exp (Complex.I * z * (ell : ℂ))

lemma complexWave_add (z : ℂ) (r s : ℝ) :
    complexWave z (r + s) = complexWave z r * complexWave z s := by
  unfold complexWave
  try dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Opening each ORIGINAL sharp-ball Fourier integral for a complex z.
The first packet uses +u.y, earned by beta_even, rather than conjugating z. -/
theorem beta_open_positive (z : ℂ) (u : Space) :
    (∫ y, complexWave z (inner ℝ u y) ∂Model.unitBallMeasure) =
      (Model.V : ℂ) * Model.beta z u := by
  have hb : Model.beta z (-u) = (Model.V : ℂ)⁻¹ *
      ∫ y, Complex.exp (-Complex.I * z * (inner ℝ (-u) y : ℂ))
        ∂Model.unitBallMeasure := by
    try dsimp only
    rw [Model.unitBallMeasure_eq_open]
    rfl
  have hV : (Model.V : ℂ) ≠ 0 := by exact_mod_cast Model.V_pos.ne'
  calc
    _ = ∫ y, Complex.exp (-Complex.I * z * (inner ℝ (-u) y : ℂ))
        ∂Model.unitBallMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        try dsimp only
        try dsimp only
        rw [inner_neg_left]
        unfold complexWave
        push_cast
        congr 1
        ring
    _ = _ := by
      calc
        _ = (Model.V : ℂ) * ((Model.V : ℂ)⁻¹ *
            ∫ y, Complex.exp (-Complex.I * z * (inner ℝ (-u) y : ℂ))
              ∂Model.unitBallMeasure) := by rw [← mul_assoc, mul_inv_cancel₀ hV, one_mul]
        _ = _ := by rw [← hb, Model.beta_even]

theorem beta_open_negative (z : ℂ) (v : Space) :
    (∫ y, complexWave z (-inner ℝ v y) ∂Model.unitBallMeasure) =
      (Model.V : ℂ) * Model.beta z v := by
  have hb := beta_open_positive z (-v)
  simpa only [inner_neg_left, Model.beta_even] using hb

def rawComplexDensity (P : Model.Primitives) (a b : ℝ) (z : ℂ) (r : Model.Sample) : ℂ :=
  kernel P.mu z (Geometric.r r) (Geometric.q r) (Geometric.time r)
    (Geometric.ell (Model.center a) (Model.center b) r) * Geometric.weight P.chi0 P.Phi r

theorem rawComplexKernel_continuousOn (P : Model.Primitives) (a b : ℝ)
    {z : ℂ} (hz : z ∈ strip P.mu) :
    ContinuousOn (fun r : Model.Sample => kernel P.mu z
      (Geometric.r r) (Geometric.q r) (Geometric.time r)
      (Geometric.ell (Model.center a) (Model.center b) r)) (Model.sampleSet P) := by
  apply continuousOn_iff_continuous_restrict.2
  have hr : Continuous (fun r : Model.sampleSet P => Geometric.r r) := by
    unfold Geometric.r
    fun_prop
  have hq : Continuous (fun r : Model.sampleSet P => Geometric.q r) := by
    unfold Geometric.q
    fun_prop
  have ht : Continuous (fun r : Model.sampleSet P => Geometric.time r) := by
    unfold Geometric.time
    fun_prop
  have hl : Continuous (fun r : Model.sampleSet P =>
      Geometric.ell (Model.center a) (Model.center b) r) := by
    unfold Geometric.ell
    fun_prop
  have hr4 (r : Model.sampleSet P) : Geometric.r r ≤ 4 := by
    have hu : ‖r.val.1.2.1‖ ≤ 2 := by simpa using r.property.1.2.1
    unfold Geometric.r
    nlinarith [norm_nonneg r.val.1.2.1]
  have hq4 (r : Model.sampleSet P) : Geometric.q r ≤ 4 := by
    have hv : ‖r.val.1.2.2‖ ≤ 2 := by simpa using r.property.1.2.2
    unfold Geometric.q
    nlinarith [norm_nonneg r.val.1.2.2]
  have hK := kernel_feature_continuousOn P.mu_pos
    (fun r : Model.sampleSet P => Geometric.r r) (fun r => Geometric.q r)
    (fun r => Geometric.time r) (fun r => Geometric.ell (Model.center a) (Model.center b) r)
    hr hq ht hl (fun _ => sq_nonneg _) hr4 (fun _ => sq_nonneg _) hq4
  apply continuousOn_univ.mp
  exact ContinuousOn.uncurry_left
    (f := fun z (r : Model.sampleSet P) => kernel P.mu z
      (Geometric.r r) (Geometric.q r) (Geometric.time r)
      (Geometric.ell (Model.center a) (Model.center b) r)) z hz hK

/-- Joint actual complex raw integrability, BEFORE complex Fubini. -/
theorem rawComplexDensity_integrable (P : Model.Primitives) (a b : ℝ)
    {z : ℂ} (hz : z ∈ strip P.mu) :
    Integrable (rawComplexDensity P a b z) (Model.sampleMeasure P) := by
  try dsimp only
  rw [Model.sampleMeasure_eq_restrict]
  have hw := Geometric.weight_integrable (tau := P.tau)
    P.chi0_continuous P.chi0_range P.Phi_integrable
  change IntegrableOn (rawComplexDensity P a b z) (Model.sampleSet P) Model.sampleBaseMeasure
  apply compact_weighted_integrable (Model.sampleSet_compact P) _ _
    (rawComplexKernel_continuousOn P a b hz)
  exact hw

theorem packetComplexWave_integrable (z : ℂ) (u : Space) :
    Integrable (fun y => complexWave z (inner ℝ u y)) Model.unitBallMeasure := by
  change IntegrableOn (fun y => complexWave z (inner ℝ u y)) (closedBall (0 : Space) 1) volume
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  unfold complexWave
  fun_prop

def sourceComplexExpectation (P : Model.Primitives) (a b : ℝ) (z : ℂ)
    (u v : Space) : ℂ :=
  ∫ x, (Model.sourceDensity P.Phi x : ℂ) *
    complexWave z (inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x))
    ∂Model.sourceMeasure P

theorem sourceComplexExpectation_integrable (P : Model.Primitives) (a b : ℝ)
    (z : ℂ) (u v : Space) :
    Integrable (fun x => (Model.sourceDensity P.Phi x : ℂ) *
      complexWave z (inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x)))
      (Model.sourceMeasure P) := by
  have hw : Integrable (fun x => (Model.sourceDensity P.Phi x:ℂ))
      (Model.sourceMeasure P) :=
    (Model.sourceDensity_integrable P.Phi P.Phi_integrable).ofReal.restrict
      (s := tsupport P.Phi)
  have hF : Continuous (fun x =>
      complexWave z (inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x))) := by
    unfold complexWave
    fun_prop
  have hi := compact_weighted_integrable P.Phi_compact _ _ hF.continuousOn hw
  apply hi.congr
  exact ae_of_all _ fun x => mul_comm _ _

theorem sourceRawComplex_normalized (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (a b : ℝ) (z : ℂ) (u v : Space) :
    (∫ x, (P.Phi x : ℂ) *
      complexWave z (inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x))
      ∂Model.sourceMeasure P) =
      -(Model.potentialMass P.Phi : ℂ) * sourceComplexExpectation P a b z u v := by
  unfold sourceComplexExpectation
  try dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    try dsimp only
    have hWC : (Model.potentialMass P.Phi : ℂ) ≠ 0 := by exact_mod_cast hW
    unfold Model.sourceDensity
    push_cast
    field_simp [hWC]
    <;> ring

/-- Complex source and both packet phases, with no conjugation of z. -/
theorem rawSpatialKernel_split (mu : ℝ) (a b : ℝ) (z : ℂ) (t : ℝ)
    (u v x y y' : Space) :
    kernel mu z (‖u‖^2) (‖v‖^2) t
      (inner ℝ u (Model.center a + y - x) - inner ℝ v (Model.center b + y' - x)) =
      kernel mu z (‖u‖^2) (‖v‖^2) t 0 *
      complexWave z (inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x)) *
      complexWave z (inner ℝ u y) * complexWave z (-inner ℝ v y') := by
  unfold kernel complexWave
  simp (config := {congrConsts := false}) only [Complex.ofReal_zero, mul_zero, zero_add]
  have he : Complex.I * (z * ((inner ℝ u (Model.center a + y - x) -
      inner ℝ v (Model.center b + y' - x) : ℝ) : ℂ) +
      (t : ℂ) * (energy mu z (‖u‖^2) - energy mu z (‖v‖^2))) =
      Complex.I * ((t : ℂ) * (energy mu z (‖u‖^2) - energy mu z (‖v‖^2))) +
      Complex.I * z * ((inner ℝ u (Model.center a - x) - inner ℝ v (Model.center b - x) : ℝ) : ℂ) +
      Complex.I * z * (inner ℝ u y : ℂ) + Complex.I * z * (-inner ℝ v y' : ℝ) := by
    simp (config := {congrConsts := false}) only [inner_add_right, inner_sub_right]
    push_cast
    ring
  try dsimp only
  rw [he]
  simp (config := {congrConsts := false}) only [Complex.exp_add]
  ring

theorem rawComplexDensity_spatial_split (P : Model.Primitives) (a b : ℝ) (z : ℂ)
    (t : ℝ) (p : Space × Space) :
    (∫ r, rawComplexDensity P a b z ((t,p),r) ∂Model.spatialMeasure P) =
      (P.chi0 p.1 : ℂ) * (P.chi0 p.2 : ℂ) *
        kernel P.mu z (‖p.1‖^2) (‖p.2‖^2) t 0 *
        (∫ x, (P.Phi x : ℂ) * complexWave z
          (inner ℝ p.1 (Model.center a - x) - inner ℝ p.2 (Model.center b - x))
          ∂Model.sourceMeasure P) *
        ((Model.V : ℂ) * Model.beta z p.1) * ((Model.V : ℂ) * Model.beta z p.2) := by
  unfold rawComplexDensity Geometric.r Geometric.q Geometric.time Geometric.ell
    Geometric.weight Model.spatialMeasure
  calc
    _ = (P.chi0 p.1 : ℂ) * (P.chi0 p.2 : ℂ) *
        kernel P.mu z (‖p.1‖^2) (‖p.2‖^2) t 0 *
        ∫ r : Model.SpatialSample,
          ((P.Phi r.1 : ℂ) * complexWave z
            (inner ℝ p.1 (Model.center a - r.1) - inner ℝ p.2 (Model.center b - r.1))) *
          (complexWave z (inner ℝ p.1 r.2.1) * complexWave z (-inner ℝ p.2 r.2.2))
          ∂(Model.sourceMeasure P).prod (Model.unitBallMeasure.prod Model.unitBallMeasure) := by
      try dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by try dsimp only; rw [rawSpatialKernel_split]; ring
    _ = _ := by
      try dsimp only
      rw [integral_prod_mul
        (fun x : Space => (P.Phi x:ℂ)*complexWave z
          (inner ℝ p.1 (Model.center a-x)-inner ℝ p.2 (Model.center b-x)))
        (fun y : Space × Space => complexWave z (inner ℝ p.1 y.1)*complexWave z (-inner ℝ p.2 y.2)),
        integral_prod_mul (fun y : Space => complexWave z (inner ℝ p.1 y))
          (fun y : Space => complexWave z (-inner ℝ p.2 y)),
        beta_open_positive,beta_open_negative]
      ring

theorem normal_slice_integral (P : Model.Primitives) (a b : ℝ) (z : ℂ)
    (t : ℝ) (p : Space × Space) :
    (∫ x, normalKernel P a b z ((t,p),x) * normalWeight P ((t,p),x)
      ∂Model.sourceMeasure P) =
      Model.radialFactor P.mu z p.1 p.2 t *
        (Model.fieldDensity P.chi0 p.1 : ℂ) * (Model.fieldDensity P.chi0 p.2 : ℂ) *
        sourceComplexExpectation P a b z p.1 p.2 := by
  unfold normalKernel normalWeight normalPhase sourceComplexExpectation complexWave
  try dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

/-- The single complex entry's packet/source contraction. All packet
integration is opened here once; its product/Cauchy uses import this return. -/
theorem rawSpatial_normalized (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    (a b : ℝ) (z : ℂ) (t : ℝ) (p : Space × Space) :
    (∫ r, rawComplexDensity P a b z ((t,p),r) ∂Model.spatialMeasure P) =
      (-P.mu * Model.V^2 * Model.potentialMass P.Phi * (Model.fieldMass P.chi0)^2 / 2 : ℝ) *
        ∫ x, normalKernel P a b z ((t,p),x) * normalWeight P ((t,p),x)
          ∂Model.sourceMeasure P := by
  try dsimp only
  rw [rawComplexDensity_spatial_split, sourceRawComplex_normalized P hW,
    normal_slice_integral, model_radialFactor_eq_kernel]
  unfold Model.fieldDensity
  have hmu : (P.mu : ℂ) ≠ 0 := by exact_mod_cast P.mu_pos.ne'
  have hIC : (Model.fieldMass P.chi0 : ℂ) ≠ 0 := by exact_mod_cast hI
  push_cast
  field_simp [hmu, hIC]
  <;> ring

theorem rawComplexIntegral_normalized (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    (a b : ℝ) {z : ℂ} (hz : z ∈ strip P.mu) :
    (∫ r, rawComplexDensity P a b z r ∂Model.sampleMeasure P) =
      (-P.mu * Model.V^2 * Model.potentialMass P.Phi * (Model.fieldMass P.chi0)^2 / 2 : ℝ) *
        ∫ r, normalKernel P a b z r * normalWeight P r ∂normalMeasure P := by
  have hr := rawComplexDensity_integrable P a b hz
  have hn := normalKernel_weight_integrable P a b hz
  change Integrable (rawComplexDensity P a b z)
    (((volume.restrict (Icc 0 P.tau)).prod Model.fixedMomentumMeasure).prod
      (Model.spatialMeasure P)) at hr
  change Integrable (fun r => normalKernel P a b z r * normalWeight P r)
    (((volume.restrict (Icc 0 P.tau)).prod Model.fixedMomentumMeasure).prod
      (Model.sourceMeasure P)) at hn
  try dsimp only
  delta Model.sampleMeasure normalMeasure
  rw [integral_prod _ hr, integral_prod _ hn, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => rawSpatial_normalized P hW hI a b z r.1 r.2

/-- Actual analytic.complexEntry, not a separate complex model, in the exact
normalized time/two-field/source expectation form needed by coefficient16. -/
theorem complexEntry_normalized (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    {z : ℂ} (hz : z ∈ strip P.mu) (a b : ℝ) :
    complexEntry P a b z = (Model.C P : ℂ) * z^6 * normalEntry P a b z := by
  have hr := rawComplexIntegral_normalized P hW hI a b hz
  try dsimp only
  rw [Model.sampleMeasure_eq_restrict] at hr
  unfold complexEntry Geometric.flatEntry
  have hV : Model.V = 4 * Real.pi / 3 := by
    delta Model.V FiniteTimeScalarAdapter.Source.ballVolume
    norm_num
  change (2 / ((4 * Real.pi / 3 : ℝ) : ℂ)) * z^6 *
    (∫ r in Model.sampleSet P, rawComplexDensity P a b z r ∂Model.sampleBaseMeasure) = _
  try dsimp only
  rw [← hV, hr]
  unfold Model.C normalEntry
  have hVC : (Model.V : ℂ) ≠ 0 := by exact_mod_cast Model.V_pos.ne'
  have htC : (P.tau : ℂ) ≠ 0 := by exact_mod_cast P.tau_pos.ne'
  push_cast
  field_simp [hVC, htC]
  <;> ring

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
end

/-! JOIN AFTER Analytic.ActualCompactParameterQuarticJet and all P6429
moment components. SOURCE CANDIDATE ONLY. Direct actual coefficient return;
no desired J jet/nonzero field is input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Metric
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
open Model ActualPhysicalSourceKernel FiniteTimeScalarAdapter

private theorem analytic_phaseFourth_eq (b d P Q L : ℝ) :
    Analytic.phaseFourth b d P Q L =
      branchDifference (fun a c => (totalPhase a c P Q L)^4/24) b d := by
  unfold Analytic.phaseFourth Analytic.phase00 Analytic.phase11 Analytic.phase01
    Analytic.phase10 branchDifference totalPhase
  ring

/-- P6431's actual Cauchy phase coefficient, evaluated by the independently
earned four-field moment contraction. -/
theorem actual_analytic_phaseFourth_contraction (P : Model.Primitives)
    (x y : Space) (b d : ℝ) :
    complexFourFieldExpectation P (fun u v up vp =>
      (Analytic.phaseFourth b d (u 0-up 0) (v 0-vp 0)
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y) : ℂ)) =
      ((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2) : ℝ) := by
  simp_rw (config := {congrConsts := false}) [analytic_phaseFourth_eq]
  try dsimp only
  rw [complexFourFieldExpectation_real,actual_four_momentum_quartic]

/-- The literal full-frequency primitive radialSecond supplies every
applicability fact for (**); no global contour regularity is assumed. -/
theorem actual_radial_second_correction_zero (P : Model.Primitives)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (s t : ℝ) :
    complexFourFieldExpectation P (fun u v up vp =>
      (((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*
        (Analytic.radialSecond P.mu rho u v s+
          Analytic.radialSecond P.mu rho vp up t))=0 := by
  apply actual_even_kernel_correction_zero_on P
    (fun z => Analytic.radialSecond P.mu rho z.1 z.2 s)
    (fun z => Analytic.radialSecond P.mu rho z.1 z.2 t)
    (Analytic.radialSecond_continuousOn P.mu_pos hrho hrhomu s)
    (Analytic.radialSecond_continuousOn P.mu_pos hrho hrhomu t)
  · intro u v
    exact Analytic.radialSecond_neg_left P.mu rho u v s
  · intro u v
    exact Analytic.radialSecond_neg_left P.mu rho u v t

/-- ACTUAL coefficient-four contraction. Pointwise full-R coefficient
extraction is P6431's earned theorem, and all momentum moment/cancellation
inputs are independently derived above from the literal normalized chi.
The source and two time variables remain arbitrary here. -/
theorem actual_four_momentum_cauchy_coefficient_four (P : Model.Primitives)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4)
    (s t : ℝ) (x y : Space) (b d : ℝ) :
    complexFourFieldExpectation P (fun u v up vp =>
      Analytic.cauchyCoefficient (fun z =>
        Analytic.actualRadialProduct P.mu u v up vp s t z*
          Analytic.branchExponential b d (u 0-up 0) (v 0-vp 0)
            (-inner ℝ (u-v) x+inner ℝ (up-vp) y) z) rho 4) =
      ((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2) : ℝ) := by
  let K : Space × Space → ℂ := fun z => Analytic.radialSecond P.mu rho z.1 z.2 s
  let L : Space × Space → ℂ := fun z => Analytic.radialSecond P.mu rho z.1 z.2 t
  obtain ⟨K',hK'c,hK'e,hK'eq⟩ := continuous_even_coefficient_extension K
    (Analytic.radialSecond_continuousOn P.mu_pos hrho hrhomu s)
    (fun u v => Analytic.radialSecond_neg_left P.mu rho u v s)
  obtain ⟨L',hL'c,hL'e,hL'eq⟩ := continuous_even_coefficient_extension L
    (Analytic.radialSecond_continuousOn P.mu_pos hrho hrhomu t)
    (fun u v => Analytic.radialSecond_neg_left P.mu rho u v t)
  have he := cFour_congr_on_field_support P
    (fun u v up vp => Analytic.cauchyCoefficient (fun z =>
      Analytic.actualRadialProduct P.mu u v up vp s t z*
        Analytic.branchExponential b d (u 0-up 0) (v 0-vp 0)
          (-inner ℝ (u-v) x+inner ℝ (up-vp) y) z) rho 4)
    (fun u v up vp =>
      (Analytic.phaseFourth b d (u 0-up 0) (v 0-vp 0)
        (-inner ℝ (u-v) x+inner ℝ (up-vp) y) : ℂ)+
      (b^2 : ℂ)*((((u 0-up 0 : ℝ) : ℂ)*((v 0-vp 0 : ℝ) : ℂ))*
        (K' (u,v)+L' (vp,up)))) (by
      intro u v up vp hu hv hup hvp
      try dsimp only
      rw [Analytic.actual_branch_coefficient_four P.mu_pos u v up vp hu hv hup hvp
        s t hrho hrhomu b d (u 0-up 0) (v 0-vp 0)
          (-inner ℝ (u-v) x+inner ℝ (up-vp) y),hK'eq u v hu hv,hL'eq vp up hvp hup]
      change (Analytic.phaseFourth _ _ _ _ _ : ℂ)+
        (K (u,v)+L (vp,up))*((b^2*(u 0-up 0)*(v 0-vp 0) : ℝ):ℂ)=_
      push_cast
      ring)
  try dsimp only
  rw [he,cFour_add P _ _ (by
      unfold Analytic.phaseFourth Analytic.phase00 Analytic.phase11 Analytic.phase01
        Analytic.phase10
      fun_prop) (by fun_prop),actual_analytic_phaseFourth_contraction,
    complexFourFieldExpectation_const_mul,actual_even_kernel_correction_zero P K' L'
      hK'c hL'c hK'e hL'e,mul_zero,add_zero]

/-- Actual coefficient-kernel integral including both normalized time
averages and the SAME compact source density. The analytic representation
and coefficient transport connect this explicitly defined integral to the
actual J invariant; that connection is not a field of this definition. -/
def literalActualCauchyMoment (P : Model.Primitives) (rho b d : ℝ) : ℂ :=
  (Model.C P : ℂ)^2 / (P.tau : ℂ)^2 *
    ∫ s in (0:ℝ)..P.tau, ∫ t in (0:ℝ)..P.tau,
      ∫ x, (∫ y, (complexFourFieldExpectation P (fun u v up vp =>
        Analytic.cauchyCoefficient (fun z =>
          Analytic.actualRadialProduct P.mu u v up vp s t z*
            Analytic.branchExponential b d (u 0-up 0) (v 0-vp 0)
              (-inner ℝ (u-v) x+inner ℝ (up-vp) y) z) rho 4))*
          (Model.sourceDensity P.Phi y : ℂ))*(Model.sourceDensity P.Phi x : ℂ)

/-- Direct full literal coefficient-kernel return to the independently
computed positive moment expression. Neither desired jets nor nonzero
outputs are premises. -/
theorem literalActualCauchyMoment_return (P : Model.Primitives)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4)
    (hW : Model.potentialMass P.Phi≠0) (b d : ℝ) :
    literalActualCauchyMoment P rho b d=(computedMixedCoefficient P b d : ℂ) := by
  let Q : ℝ := (Model.fieldMoment11 P.chi0)^2*b^2*sourcePairPhaseMoment P.Phi (b+d)
  have hs : (∫ x, (∫ y,
      (((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2) : ℝ):ℂ)*
        (Model.sourceDensity P.Phi y : ℂ))*(Model.sourceDensity P.Phi x : ℂ))=(Q : ℂ) := by
    have hi (x : Space) : (∫ y,
        (((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2):ℝ):ℂ)*
          (Model.sourceDensity P.Phi y:ℂ)) =
        ((∫ y, (Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2)*
          Model.sourceDensity P.Phi y:ℝ):ℂ) := by
      calc
        _ = ∫ y, (((Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2)*
            Model.sourceDensity P.Phi y:ℝ):ℂ) := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by push_cast; rfl
        _ = _ := integral_ofReal
    simp_rw (config := {congrConsts := false}) [hi]
    calc
      _ = ((∫ x, (∫ y, (Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2)*
          Model.sourceDensity P.Phi y)*Model.sourceDensity P.Phi x:ℝ):ℂ) := by
        calc
          _ = ∫ x, (((∫ y, (Model.fieldMoment11 P.chi0)^2*b^2*((x 0+y 0)^2-(b+d)^2)*
              Model.sourceDensity P.Phi y)*Model.sourceDensity P.Phi x:ℝ):ℂ) := by
            apply integral_congr_ae
            exact ae_of_all _ fun x => by push_cast; rfl
          _ = _ := integral_ofReal
      _ = (Q:ℂ) := by
        congr 1
        unfold Q sourcePairPhaseMoment
        simp only [mul_assoc,integral_const_mul]
  unfold literalActualCauchyMoment
  simp_rw (config := {congrConsts := false}) [actual_four_momentum_cauchy_coefficient_four P hrho hrhomu,hs]
  try dsimp only
  rw [computedMixedCoefficient_source_integral P hW b d]
  simp (config := {congrConsts := false}) only [intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  have ht : (P.tau : ℂ)≠0 := by exact_mod_cast P.tau_pos.ne'
  unfold Q
  push_cast
  field_simp [ht]
  <;> ring

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Moments
end

/-! JOIN AFTER ActualComplexSourceNormalization, QuarticJet and Moments.
P6431 SOURCE CANDIDATE. Actual normalized product, frozen four branches and
literal finite integral. ROOT alone checks. No coefficient field is data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
open ActualPhysicalSourceKernel

lemma inner_center (u : Space) (a : ℝ) : inner ℝ u (Model.center a) = a*(u 0) := by
  simp (config := {congrConsts := false}) only [Model.center,Model.e1,inner_smul_right,EuclideanSpace.inner_single_right,
    RCLike.conj_to_real,one_mul,mul_one]
  all_goals ring

abbrev NormalPair := NormalSample × NormalSample
def normalPairMeasure (P : Model.Primitives) : Measure NormalPair :=
  (normalMeasure P).prod (normalMeasure P)
def normalPairWeight (P : Model.Primitives) (p : NormalPair) : ℂ :=
  normalWeight P p.1*normalWeight P p.2
def normalPairP (p : NormalPair) : ℝ := p.1.1.2.1 0-p.2.1.2.2 0
def normalPairQ (p : NormalPair) : ℝ := p.1.1.2.2 0-p.2.1.2.1 0
def normalPairL (p : NormalPair) : ℝ :=
  -inner ℝ (p.1.1.2.1-p.1.1.2.2) p.1.2+
    inner ℝ (p.2.1.2.2-p.2.1.2.1) p.2.2

def normalPairRadial (P : Model.Primitives) (z : ℂ) (p : NormalPair) : ℂ :=
  actualRadialProduct P.mu p.1.1.2.1 p.1.1.2.2 p.2.1.2.2 p.2.1.2.1
    p.1.1.1 p.2.1.1 z

def normalPairBranchKernel (P : Model.Primitives) (b d : ℝ) (z : ℂ) (p : NormalPair) : ℂ :=
  normalPairRadial P z p*branchExponential b d (normalPairP p) (normalPairQ p) (normalPairL p) z

def normalPairInvariant (P : Model.Primitives) (b d : ℝ) (z : ℂ) : ℂ :=
  (P.tau:ℂ)⁻¹^2*∫ p, normalPairBranchKernel P b d z p*normalPairWeight P p ∂normalPairMeasure P

lemma normalPairPhase_identity (a b : ℝ) (p : NormalPair) :
    normalPhase a b p.1+normalPhase b a p.2 =
      a*normalPairP p-b*normalPairQ p+normalPairL p := by
  unfold normalPhase normalPairP normalPairQ normalPairL
  simp (config := {congrConsts := false}) only [inner_sub_right,inner_sub_left,inner_center]
  ring

lemma normalKernel_product_identity (P : Model.Primitives) (a b : ℝ) (z : ℂ) (p : NormalPair) :
    normalKernel P a b z p.1*normalKernel P b a z p.2 =
      normalPairRadial P z p * Complex.exp
        (Complex.I*z*((a*normalPairP p-b*normalPairQ p+normalPairL p):ℂ)) := by
  unfold normalKernel normalPairRadial actualRadialProduct
  try dsimp only
  rw [mul_mul_mul_comm,← Complex.exp_add]
  congr 1
  try dsimp only
  rw [← mul_add,← Complex.ofReal_add,normalPairPhase_identity]
  <;> push_cast <;> ring

/-- Exact multiplicative product representation. The source input is the
literal normalized integral, not a desired matrix coefficient field. -/
theorem normalEntry_product (P : Model.Primitives) (a b : ℝ) (z : ℂ) :
    normalEntry P a b z*normalEntry P b a z =
      (P.tau:ℂ)⁻¹^2*∫ p, normalPairRadial P z p*Complex.exp
        (Complex.I*z*((a*normalPairP p-b*normalPairQ p+normalPairL p):ℂ))*
          normalPairWeight P p ∂normalPairMeasure P := by
  unfold normalEntry normalPairMeasure
  try dsimp only
  rw [mul_mul_mul_comm,← integral_prod_mul]
  try dsimp only
  rw [← pow_two]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    try dsimp only
    try dsimp only
    rw [mul_mul_mul_comm,normalKernel_product_identity]
    rfl

/-- Once normalEntry's primitive integrability is earned by the source lane,
its four actual products may be combined under one integral. -/
theorem normalInvariant_product_integral (P : Model.Primitives) (b d : ℝ) {z : ℂ}
    (hz : z ∈ strip P.mu) :
    normalEntry P (-b-d/2) (d/2) z*normalEntry P (d/2) (-b-d/2) z+
    normalEntry P (-d/2) (b+d/2) z*normalEntry P (b+d/2) (-d/2) z-
    normalEntry P (-b-d/2) (b+d/2) z*normalEntry P (b+d/2) (-b-d/2) z-
    normalEntry P (-d/2) (d/2) z*normalEntry P (d/2) (-d/2) z =
      normalPairInvariant P b d z := by

  have hi (a c : ℝ) : Integrable
      (fun p : NormalPair => normalPairRadial P z p*Complex.exp
        (Complex.I*z*((a*normalPairP p-c*normalPairQ p+normalPairL p):ℂ))*
          normalPairWeight P p) (normalPairMeasure P) := by
    have h := (normalKernel_weight_integrable P a c hz).mul_prod
      (normalKernel_weight_integrable P c a hz)
    convert h using 1
    funext p
    try dsimp only
    rw [mul_mul_mul_comm,normalKernel_product_identity]
    rfl
  let F : ℝ → ℝ → NormalPair → ℂ := fun a c p => normalPairRadial P z p*
    Complex.exp (Complex.I*z*((a*normalPairP p-c*normalPairQ p+normalPairL p):ℂ))*normalPairWeight P p
  let F0 := F (-b-d/2) (d/2)
  let F1 := F (-d/2) (b+d/2)
  let F2 := F (-b-d/2) (b+d/2)
  let F3 := F (-d/2) (d/2)
  have h0 : Integrable F0 (normalPairMeasure P) := hi _ _
  have h1 : Integrable F1 (normalPairMeasure P) := hi _ _
  have h2 : Integrable F2 (normalPairMeasure P) := hi _ _
  have h3 : Integrable F3 (normalPairMeasure P) := hi _ _
  simp_rw (config := {congrConsts := false}) [normalEntry_product]
  change (P.tau:ℂ)⁻¹^2*(∫ p, F0 p ∂normalPairMeasure P)+
      (P.tau:ℂ)⁻¹^2*(∫ p, F1 p ∂normalPairMeasure P)-
      (P.tau:ℂ)⁻¹^2*(∫ p, F2 p ∂normalPairMeasure P)-
      (P.tau:ℂ)⁻¹^2*(∫ p, F3 p ∂normalPairMeasure P) = _
  calc
    _ = (P.tau:ℂ)⁻¹^2*((∫ p, F0 p ∂normalPairMeasure P)+
        (∫ p, F1 p ∂normalPairMeasure P)-(∫ p, F2 p ∂normalPairMeasure P)-
        (∫ p, F3 p ∂normalPairMeasure P)) := by ring
    _ = (P.tau:ℂ)⁻¹^2*∫ p, (F0 p+F1 p-F2 p-F3 p) ∂normalPairMeasure P := by
      rw [integral_sub (f := fun p => F0 p+F1 p-F2 p) (g := F3)
          ((h0.add h1).sub h2) h3,
        integral_sub (f := fun p => F0 p+F1 p) (g := F2) (h0.add h1) h2,
        integral_add h0 h1]
    _ = normalPairInvariant P b d z := by
      unfold normalPairInvariant
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        dsimp only [F0,F1,F2,F3,F]
        unfold normalPairBranchKernel branchExponential fourExp phase00 phase11 phase01 phase10
        push_cast
        ring_nf

/-- Return from the literal actual source entries to the normalized product
integral. The only premises are primitive nonzero normalizers independently
earned in Moments, and the allowed complex parameter strip. -/
theorem complexInvariant_normalPair (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    (b d : ℝ) {z : ℂ} (hz : z ∈ strip P.mu) :
    complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2) z =
      (Model.C P:ℂ)^2*z^12*normalPairInvariant P b d z := by
  unfold complexInvariant
  simp_rw (config := {congrConsts := false}) [complexEntry_normalized P hW hI hz]
  have hp := normalInvariant_product_integral P b d hz
  try dsimp only
  rw [← hp]
  ring

lemma normalPairBranchKernel_eq_products (P : Model.Primitives) (b d : ℝ) (z : ℂ) (p : NormalPair) :
    normalPairBranchKernel P b d z p =
      normalKernel P (-b-d/2) (d/2) z p.1*normalKernel P (d/2) (-b-d/2) z p.2+
      normalKernel P (-d/2) (b+d/2) z p.1*normalKernel P (b+d/2) (-d/2) z p.2-
      normalKernel P (-b-d/2) (b+d/2) z p.1*normalKernel P (b+d/2) (-b-d/2) z p.2-
      normalKernel P (-d/2) (d/2) z p.1*normalKernel P (d/2) (-d/2) z p.2 := by
  simp_rw (config := {congrConsts := false}) [normalKernel_product_identity]
  unfold normalPairBranchKernel branchExponential fourExp phase00 phase11 phase01 phase10
  push_cast
  simp (config := {congrConsts := false}) only [mul_add,mul_sub]
  ring_nf

def normalPairSet (P : Model.Primitives) : Set NormalPair := normalSet P ×ˢ normalSet P

lemma normalPairSet_compact (P : Model.Primitives) : IsCompact (normalPairSet P) :=
  (normalSet_compact P).prod (normalSet_compact P)

lemma normalPairMeasure_restrict (P : Model.Primitives) :
    (normalPairMeasure P).restrict (normalPairSet P) = normalPairMeasure P := by
  delta normalPairMeasure normalPairSet
  rw [← Measure.prod_restrict]
  have h : (normalMeasure P).restrict (normalSet P) = normalMeasure P := by
    rw [normalMeasure_eq_restrict,
      Measure.restrict_restrict (normalSet_compact P).measurableSet,inter_self]
  rw [h]

lemma normalPairWeight_integrable (P : Model.Primitives) :
    Integrable (normalPairWeight P) (normalPairMeasure P) :=
  (normalWeight_integrable P).mul_prod (normalWeight_integrable P)

/-- Joint compact circle applicability of the actual product integrand,
earned by its source kernels rather than inserted as a coefficient field. -/
lemma normalPairBranchKernel_joint (P : Model.Primitives) (b d : ℝ) :
    ContinuousOn (fun p : ℂ × normalPairSet P => normalPairBranchKernel P b d p.1 p.2)
      (strip P.mu ×ˢ univ) := by
  let fstN : normalPairSet P → normalSet P := fun p => ⟨p.val.1,p.property.1⟩
  let sndN : normalPairSet P → normalSet P := fun p => ⟨p.val.2,p.property.2⟩
  have hfst : Continuous fstN := by unfold fstN; fun_prop
  have hsnd : Continuous sndN := by unfold sndN; fun_prop
  have hK1 (a c : ℝ) : ContinuousOn
      (fun p : ℂ × normalPairSet P => normalKernel P a c p.1 p.2.val.1) (strip P.mu ×ˢ univ) :=
    ContinuousOn.comp
      (g := fun r : ℂ × normalSet P => normalKernel P a c r.1 r.2)
      (f := fun p : ℂ × normalPairSet P => (p.1,fstN p.2))
      (s := strip P.mu ×ˢ univ) (t := strip P.mu ×ˢ univ)
      (normalKernel_joint_continuousOn P a c)
      (continuous_fst.prodMk (hfst.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hK2 (a c : ℝ) : ContinuousOn
      (fun p : ℂ × normalPairSet P => normalKernel P a c p.1 p.2.val.2) (strip P.mu ×ˢ univ) :=
    ContinuousOn.comp
      (g := fun r : ℂ × normalSet P => normalKernel P a c r.1 r.2)
      (f := fun p : ℂ × normalPairSet P => (p.1,sndN p.2))
      (s := strip P.mu ×ˢ univ) (t := strip P.mu ×ˢ univ)
      (normalKernel_joint_continuousOn P a c)
      (continuous_fst.prodMk (hsnd.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,mem_univ _⟩)
  have h :=
    (((hK1 (-b-d/2) (d/2)).mul (hK2 (d/2) (-b-d/2))).add
      ((hK1 (-d/2) (b+d/2)).mul (hK2 (b+d/2) (-d/2))) |>.sub
      ((hK1 (-b-d/2) (b+d/2)).mul (hK2 (b+d/2) (-b-d/2))) |>.sub
      ((hK1 (-d/2) (d/2)).mul (hK2 (d/2) (-d/2))))
  apply h.congr
  intro p hp
  exact normalPairBranchKernel_eq_products P b d p.1 p.2

lemma cauchyCoefficient_const_mul (c : ℂ) (f : ℂ → ℂ) (rho : ℝ) (n : ℕ) :
    cauchyCoefficient (fun z => c*f z) rho n = c*cauchyCoefficient f rho n := by
  simp (config := {congrConsts := false}) only [cauchyCoefficient_eq,circleIntegral_def_Icc,smul_eq_mul]
  have he (z : ℂ) : z⁻¹^n*z⁻¹*(c*f z) = c*(z⁻¹^n*z⁻¹*f z) := by ring
  simp_rw (config := {congrConsts := false}) [he]
  try dsimp only
  rw [show (fun theta : ℝ => deriv (circleMap 0 rho) theta*
      (c*((circleMap 0 rho theta)⁻¹^n*(circleMap 0 rho theta)⁻¹*f (circleMap 0 rho theta)))) =
    (fun theta => c*(deriv (circleMap 0 rho) theta*
      ((circleMap 0 rho theta)⁻¹^n*(circleMap 0 rho theta)⁻¹*f (circleMap 0 rho theta)))) by
      funext theta; ring]
  try dsimp only
  rw [integral_const_mul]
  ring

lemma cauchyCoefficient_congr_circle {f g : ℂ → ℂ} {rho : ℝ} (hrho : 0 ≤ rho)
    (hfg : ∀ z ∈ sphere (0:ℂ) rho, f z=g z) (n : ℕ) :
    cauchyCoefficient f rho n = cauchyCoefficient g rho n := by
  try dsimp only
  rw [cauchyCoefficient_eq,cauchyCoefficient_eq]
  congr 1
  apply circleIntegral.integral_congr hrho
  intro z hz
  try dsimp only
  rw [hfg z hz]

/-- Actual coefficient16 reduces to the actual normalized pair-integral
coefficient4. Only primitive nonzero normalizers and the literal complex
source identity are used; no target coefficient has been supplied. -/
theorem actual_invariant_coefficient_reduce (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    (b d : ℝ) {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho<P.mu/4) :
    cauchyCoefficient (complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2)) rho 16 =
      (Model.C P:ℂ)^2*cauchyCoefficient (normalPairInvariant P b d) rho 4 := by
  have he : cauchyCoefficient
      (complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2)) rho 16 =
      cauchyCoefficient (fun z => (Model.C P:ℂ)^2*(z^12*normalPairInvariant P b d z)) rho 16 := by
    apply cauchyCoefficient_congr_circle hrho.le _ 16
    intro z hz
    have hzn : ‖z‖=rho := by simpa using hz
    have hzs : z∈strip P.mu := by
      change |z.im|<P.mu/4
      exact (Complex.abs_im_le_norm z).trans_lt (hzn ▸ hrhomu)
    try dsimp only
    rw [complexInvariant_normalPair P hW hI b d hzs]
    ring
  try dsimp only
  rw [he,cauchyCoefficient_const_mul]
  congr 1
  exact cauchyCoefficient_zpow_mul (normalPairInvariant P b d) hrho 4 12

/-- The actual product-integral Cauchy interchange. Compact support,
primitive weight integrability and joint circle continuity are all constructed
above for this source. One n law covers the actual degree4 extraction. -/
theorem normalPairInvariant_coefficient (P : Model.Primitives) (b d : ℝ)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (n : ℕ) :
    cauchyCoefficient (normalPairInvariant P b d) rho n =
      (P.tau:ℂ)⁻¹^2 * ∫ p, cauchyCoefficient
        (fun z => normalPairBranchKernel P b d z p) rho n *
          normalPairWeight P p ∂normalPairMeasure P := by
  try dsimp only
  rw [show normalPairInvariant P b d = (fun z => (P.tau:ℂ)⁻¹^2 *
      ∫ p, normalPairBranchKernel P b d z p*normalPairWeight P p ∂normalPairMeasure P) from rfl,
    cauchyCoefficient_const_mul]
  congr 1
  let K : Set NormalPair := normalPairSet P
  letI : CompactSpace K := isCompact_iff_compactSpace.1 (normalPairSet_compact P)
  letI : IsFiniteMeasure (normalPairMeasure P) := by
    delta normalPairMeasure
    infer_instance
  let nu : Measure K := Measure.comap Subtype.val (normalPairMeasure P)
  have hw : Integrable (fun p : K => normalPairWeight P p) nu :=
    (integrableOn_iff_comap_subtypeVal (normalPairSet_compact P).measurableSet).1
      (normalPairWeight_integrable P).integrableOn
  have hFC : ContinuousOn
      (fun p : ℂ × K => normalPairBranchKernel P b d p.1 p.2)
      (sphere (0:ℂ) rho ×ˢ univ) := by
    apply (normalPairBranchKernel_joint P b d).mono
    rintro ⟨z,p⟩ ⟨hz,hp⟩
    refine ⟨?_,hp⟩
    change |z.im|<P.mu/4
    have hn : ‖z‖=rho := by simpa using hz
    exact (Complex.abs_im_le_norm z).trans_lt (hn ▸ hrhomu)
  have h := cauchyCoefficient_weighted_integral
    (nu := nu) (fun z (p : K) => normalPairBranchKernel P b d z p)
    (fun p : K => normalPairWeight P p) hw hrho hFC n
  have he (f : NormalPair → ℂ) : (∫ p : K, f p ∂nu) = ∫ p, f p ∂normalPairMeasure P := by
    exact (integral_subtype_comap (normalPairSet_compact P).measurableSet f).trans
      (by rw [normalPairMeasure_restrict])
  have heF : (fun z => ∫ p : K, normalPairBranchKernel P b d z p*normalPairWeight P p ∂nu) =
      (fun z => ∫ p, normalPairBranchKernel P b d z p*normalPairWeight P p ∂normalPairMeasure P) := by
    funext z
    exact he (fun p => normalPairBranchKernel P b d z p*normalPairWeight P p)
  rw [heF,he (fun p => cauchyCoefficient (fun z => normalPairBranchKernel P b d z p) rho n*
    normalPairWeight P p)] at h
  exact h

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
end

/-! JOIN AFTER ActualNormalizedInvariantProduct. SOURCE CANDIDATE ONLY.
The one finite coordinate permutation needed to compare the actual source
pair integral with Moments' grouped four-field expectation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
open ActualPhysicalSourceKernel ActualPhysicalModeCompression

private def shuffleFour {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

private theorem shuffleFour_preserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (ma : Measure A) (mb : Measure B) (mc : Measure C) (md : Measure D)
    [SFinite ma] [SFinite mb] [SFinite mc] [SFinite md] :
    MeasurePreserving (shuffleFour : (A×B)×(C×D) ≃ᵐ (A×C)×(B×D))
      ((ma.prod mb).prod (mc.prod md)) ((ma.prod mc).prod (mb.prod md)) := by
  have h1 := measurePreserving_prodAssoc ma mb (mc.prod md)
  have h2 := (MeasurePreserving.id ma).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc mb mc md))
  have h3 := (MeasurePreserving.id ma).prod
    ((Measure.measurePreserving_swap (μ := mb) (ν := mc)).prod (MeasurePreserving.id md))
  have h4 := (MeasurePreserving.id ma).prod (measurePreserving_prodAssoc mc mb md)
  have h5 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc ma mc (mb.prod md))
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1 <;> rfl

/-- Moments uses s,t,x,y followed by U=(u,u') and V=(v,v').
The second actual source entry has momenta (v',u'), as required by J_ba. -/
abbrev GroupedSample := (ℝ × ℝ) × ((Space × Space) × ((Space × Space) × (Space × Space)))

def normalReorder : NormalPair ≃ᵐ GroupedSample where
  toFun p := ((p.1.1.1,p.2.1.1),((p.1.2,p.2.2),
    ((p.1.1.2.1,p.2.1.2.2),(p.1.1.2.2,p.2.1.2.1))))
  invFun p := (((p.1.1,(p.2.2.1.1,p.2.2.2.1)),p.2.1.1),
    ((p.1.2,(p.2.2.2.2,p.2.2.1.2)),p.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

def groupedMeasure (P : Model.Primitives) : Measure GroupedSample :=
  ((volume.restrict (Icc 0 P.tau)).prod (volume.restrict (Icc 0 P.tau))).prod
    (((Model.sourceMeasure P).prod (Model.sourceMeasure P)).prod
      (((cutMeasure 1).prod (cutMeasure 1)).prod ((cutMeasure 1).prod (cutMeasure 1))))

/-- This is an exact finite product-measure theorem; no limit, physical
identification or desired moment coefficient is a premise. -/
theorem normalReorder_measurePreserving (P : Model.Primitives) :
    MeasurePreserving normalReorder (normalPairMeasure P) (groupedMeasure P) := by
  let T : Measure ℝ := volume.restrict (Icc 0 P.tau)
  let M : Measure Space := cutMeasure 1
  let X : Measure Space := Model.sourceMeasure P
  let Q := M.prod M
  have h1 := shuffleFour_preserving (T.prod Q) X (T.prod Q) X
  have h2 := (shuffleFour_preserving T Q T Q).prod (MeasurePreserving.id (X.prod X))
  have hflip := (MeasurePreserving.id Q).prod (Measure.measurePreserving_swap (μ := M) (ν := M))
  have h3 := ((MeasurePreserving.id (T.prod T)).prod hflip).prod
    (MeasurePreserving.id (X.prod X))
  have h4 := ((MeasurePreserving.id (T.prod T)).prod
    (shuffleFour_preserving M M M M)).prod (MeasurePreserving.id (X.prod X))
  have h5 := measurePreserving_prodAssoc (T.prod T)
    ((M.prod M).prod (M.prod M)) (X.prod X)
  have h6 := (MeasurePreserving.id (T.prod T)).prod
    (Measure.measurePreserving_swap (μ := (M.prod M).prod (M.prod M)) (ν := X.prod X))
  convert h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))) using 1 <;> rfl

/-- The actual scalar parameters after the exact permutation are precisely
those in the independently constructed four-momentum contraction. -/
lemma normalReorder_kernel (P : Model.Primitives) (b d : ℝ) (z : ℂ) (p : GroupedSample) :
    normalPairBranchKernel P b d z (normalReorder.symm p) =
      actualRadialProduct P.mu p.2.2.1.1 p.2.2.2.1 p.2.2.1.2 p.2.2.2.2 p.1.1 p.1.2 z*
        branchExponential b d (p.2.2.1.1 0-p.2.2.1.2 0) (p.2.2.2.1 0-p.2.2.2.2 0)
          (-inner ℝ (p.2.2.1.1-p.2.2.2.1) p.2.1.1+
            inner ℝ (p.2.2.1.2-p.2.2.2.2) p.2.1.2) z := rfl

lemma normalReorder_weight (P : Model.Primitives) (p : GroupedSample) :
    normalPairWeight P (normalReorder.symm p) =
      (Model.fieldDensity P.chi0 p.2.2.1.1:ℂ)*(Model.fieldDensity P.chi0 p.2.2.1.2:ℂ)*
      (Model.fieldDensity P.chi0 p.2.2.2.1:ℂ)*(Model.fieldDensity P.chi0 p.2.2.2.2:ℂ)*
      (Model.sourceDensity P.Phi p.2.1.2:ℂ)*(Model.sourceDensity P.Phi p.2.1.1:ℂ) := by
  change ((Model.fieldDensity P.chi0 p.2.2.1.1:ℂ)*
      (Model.fieldDensity P.chi0 p.2.2.2.1:ℂ)*(Model.sourceDensity P.Phi p.2.1.1:ℂ))*
    ((Model.fieldDensity P.chi0 p.2.2.2.2:ℂ)*
      (Model.fieldDensity P.chi0 p.2.2.1.2:ℂ)*(Model.sourceDensity P.Phi p.2.1.2:ℂ)) = _
  ring

/-- Exact whole-product integral permutation, valid also for totalized
integrals. Subsequent nested Fubini still uses separately earned L1 bounds. -/
theorem normalPair_coefficient_reorder (P : Model.Primitives) (b d rho : ℝ) (n : ℕ) :
    (∫ p, cauchyCoefficient (fun z => normalPairBranchKernel P b d z p) rho n*
      normalPairWeight P p ∂normalPairMeasure P) =
    ∫ p, cauchyCoefficient (fun z => normalPairBranchKernel P b d z (normalReorder.symm p)) rho n*
      normalPairWeight P (normalReorder.symm p) ∂groupedMeasure P := by
  have h := (normalReorder_measurePreserving P).integral_comp
    normalReorder.measurableEmbedding
    (fun p => cauchyCoefficient (fun z => normalPairBranchKernel P b d z (normalReorder.symm p)) rho n*
      normalPairWeight P (normalReorder.symm p))
  simpa only [normalReorder.symm_apply_apply] using h

/-- Continuity of the actual Cauchy coefficient as a compact sample
readout. This earns the L1 input for the remaining nested finite Fubini. -/
private theorem cauchyCoefficient_continuous_parameter {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] [LocallyCompactSpace A]
    (F : ℂ → A → ℂ) {rho : ℝ} (hrho : 0<rho)
    (hF : ContinuousOn (Function.uncurry F) (sphere (0:ℂ) rho ×ˢ univ)) (n : ℕ) :
    Continuous (fun a => cauchyCoefficient (fun z => F z a) rho n) := by
  have hC : Continuous (fun p : A × ℝ => circleMap 0 rho p.2) :=
    (continuous_circleMap 0 rho).comp continuous_snd
  have hCi := hC.inv₀ (fun _ => circleMap_ne_center hrho.ne')
  have hCd : Continuous (fun p : A × ℝ => deriv (circleMap 0 rho) p.2) := by
    simpa only [deriv_circleMap,smul_eq_mul,mul_comm] using hC.const_smul Complex.I
  have hFC : Continuous (fun p : A × ℝ => F (circleMap 0 rho p.2) p.1) := by
    apply continuousOn_univ.mp
    exact hF.comp (hC.prodMk continuous_fst).continuousOn
      (fun p _ => ⟨circleMap_mem_sphere 0 hrho.le p.2,mem_univ p.1⟩)
  have hG := (((hCd.mul (hCi.pow n)).mul hCi).mul hFC)
  have hI := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (a : A) theta => deriv (circleMap 0 rho) theta *
      (circleMap 0 rho theta)⁻¹^n * (circleMap 0 rho theta)⁻¹ * F (circleMap 0 rho theta) a)
    hG (isCompact_Icc : IsCompact (Icc (0:ℝ) (2*Real.pi)))
  simpa only [cauchyCoefficient_eq,circleIntegral_def_Icc,smul_eq_mul,mul_assoc] using
    hI.const_smul (2*Real.pi*Complex.I:ℂ)⁻¹

lemma normalPair_coefficient_integrable (P : Model.Primitives) (b d : ℝ)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (n : ℕ) :
    Integrable (fun p => cauchyCoefficient (fun z => normalPairBranchKernel P b d z p) rho n*
      normalPairWeight P p) (normalPairMeasure P) := by
  let K : Set NormalPair := normalPairSet P
  letI : CompactSpace K := isCompact_iff_compactSpace.1 (normalPairSet_compact P)
  have hFC : ContinuousOn
      (fun p : ℂ × K => normalPairBranchKernel P b d p.1 p.2)
      (sphere (0:ℂ) rho ×ˢ univ) := by
    apply (normalPairBranchKernel_joint P b d).mono
    rintro ⟨z,p⟩ ⟨hz,hp⟩
    refine ⟨?_,hp⟩
    change |z.im|<P.mu/4
    have hn : ‖z‖=rho := by simpa using hz
    exact (Complex.abs_im_le_norm z).trans_lt (hn ▸ hrhomu)
  have hcoef : ContinuousOn
      (fun p : NormalPair => cauchyCoefficient (fun z => normalPairBranchKernel P b d z p) rho n) K := by
    apply continuousOn_iff_continuous_restrict.2
    exact cauchyCoefficient_continuous_parameter
      (fun z (p : K) => normalPairBranchKernel P b d z p) hrho hFC n
  have hw := (normalPairWeight_integrable P).integrableOn (s := K)
  have hi := compact_weighted_integrable (normalPairSet_compact P) _ _ hcoef hw
  simpa only [IntegrableOn,normalPairMeasure_restrict] using hi

/-- All L1 prerequisites for changing to the exact grouped moment variables
are earned BEFORE expansion into iterated source/time/field integrals. -/
lemma grouped_coefficient_integrable (P : Model.Primitives) (b d : ℝ)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (n : ℕ) :
    Integrable (fun p => cauchyCoefficient
      (fun z => normalPairBranchKernel P b d z (normalReorder.symm p)) rho n*
        normalPairWeight P (normalReorder.symm p)) (groupedMeasure P) := by
  exact (MeasurePreserving.symm normalReorder (normalReorder_measurePreserving P)).integrable_comp_of_integrable
    (normalPair_coefficient_integrable P b d hrho hrhomu n)

/-- Finite Fubini in the exact grouped measure. Section integrability is
obtained from the single earned joint L1 hypothesis at every expansion. -/
theorem grouped_integral_nested (P : Model.Primitives) (g : GroupedSample → ℂ)
    (hg : Integrable g (groupedMeasure P)) :
    (∫ p, g p ∂groupedMeasure P) =
      ∫ s, ∫ t,
        ∫ x, ∫ y,
          ∫ u, ∫ up, ∫ v, ∫ vp,
            g ((s,t),((x,y),((u,up),(v,vp)))) ∂cutMeasure 1 ∂cutMeasure 1
              ∂cutMeasure 1 ∂cutMeasure 1 ∂Model.sourceMeasure P ∂Model.sourceMeasure P
              ∂volume.restrict (Icc 0 P.tau) ∂volume.restrict (Icc 0 P.tau) := by
  let T : Measure ℝ := volume.restrict (Icc 0 P.tau)
  let X : Measure Space := Model.sourceMeasure P
  let M : Measure Space := cutMeasure 1
  let A := T.prod T
  let B := X.prod X
  let C := M.prod M
  let D := M.prod M
  change Integrable g (A.prod (B.prod (C.prod D))) at hg
  have hrest : (fun st => ∫ r, g (st,r) ∂B.prod (C.prod D)) =ᵐ[A]
      (fun st => ∫ x, ∫ y, ∫ u, ∫ up, ∫ v, ∫ vp,
        g (st,((x,y),((u,up),(v,vp)))) ∂M ∂M ∂M ∂M ∂X ∂X) := by
    filter_upwards [hg.prod_right_ae] with st hst
    have hfield : (fun xy => ∫ r, g (st,(xy,r)) ∂C.prod D) =ᵐ[B]
        (fun xy => ∫ u, ∫ up, ∫ v, ∫ vp,
          g (st,(xy,((u,up),(v,vp)))) ∂M ∂M ∂M ∂M) := by
      filter_upwards [hst.prod_right_ae] with xy hxy
      have hV : (fun U => ∫ V, g (st,(xy,(U,V))) ∂D) =ᵐ[C]
          (fun U => ∫ v, ∫ vp, g (st,(xy,(U,(v,vp)))) ∂M ∂M) := by
        filter_upwards [hxy.prod_right_ae] with U hU
        exact integral_prod _ hU
      have hVI := hxy.integral_prod_left.congr hV
      calc
        _ = ∫ U, ∫ V, g (st,(xy,(U,V))) ∂D ∂C := integral_prod _ hxy
        _ = ∫ U, (∫ v, ∫ vp, g (st,(xy,(U,(v,vp)))) ∂M ∂M) ∂C :=
          integral_congr_ae hV
        _ = _ := integral_prod _ hVI
    have hFI := hst.integral_prod_left.congr hfield
    calc
      _ = ∫ xy, ∫ r, g (st,(xy,r)) ∂C.prod D ∂B := integral_prod _ hst
      _ = ∫ xy, (∫ u, ∫ up, ∫ v, ∫ vp,
          g (st,(xy,((u,up),(v,vp)))) ∂M ∂M ∂M ∂M) ∂B := integral_congr_ae hfield
      _ = _ := integral_prod _ hFI
  have hRI := hg.integral_prod_left.congr hrest
  change (∫ p, g p ∂A.prod (B.prod (C.prod D))) = _
  calc
    _ = ∫ st, ∫ r, g (st,r) ∂B.prod (C.prod D) ∂A := integral_prod _ hg
    _ = ∫ st, (∫ x, ∫ y, ∫ u, ∫ up, ∫ v, ∫ vp,
        g (st,((x,y),((u,up),(v,vp)))) ∂M ∂M ∂M ∂M ∂X ∂X) ∂A := integral_congr_ae hrest
    _ = _ := integral_prod _ hRI

lemma time_restrict_interval (P : Model.Primitives) (F : ℝ → ℂ) :
    (∫ t, F t ∂volume.restrict (Icc 0 P.tau)) = ∫ t in (0:ℝ)..P.tau, F t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le P.tau_pos.le]

/-- Final finite adapter to Moments' ACTUAL literal coefficient integral.
Both time averages, both source densities, all four field weights and the
reverse second-entry orientation are retained. -/
theorem normalPair_coefficient_literalMoment (P : Model.Primitives)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (b d : ℝ) :
    (Model.C P:ℂ)^2*cauchyCoefficient (normalPairInvariant P b d) rho 4 =
      Moments.literalActualCauchyMoment P rho b d := by
  try dsimp only
  rw [normalPairInvariant_coefficient P b d hrho hrhomu 4,
    normalPair_coefficient_reorder]
  let G : GroupedSample → ℂ := fun p =>
    cauchyCoefficient (fun z => normalPairBranchKernel P b d z (normalReorder.symm p)) rho 4*
      normalPairWeight P (normalReorder.symm p)
  have hG : Integrable G (groupedMeasure P) := grouped_coefficient_integrable P b d hrho hrhomu 4
  have hf := grouped_integral_nested P G hG
  change (Model.C P:ℂ)^2*((P.tau:ℂ)⁻¹^2*∫ p, G p ∂groupedMeasure P) = _
  try dsimp only
  rw [hf]
  simp_rw (config := {congrConsts := false}) [G,normalReorder_kernel,normalReorder_weight]
  unfold Moments.literalActualCauchyMoment Moments.complexFourFieldExpectation
    Moments.complexPairExpectation Moments.complexFieldExpectation
  simp_rw (config := {congrConsts := false}) [← sourceDensity_restrict_integral P,← fieldDensity_restrict_integral P]
  simp_rw (config := {congrConsts := false}) [time_restrict_interval P]
  simp_rw (config := {congrConsts := false}) [← integral_mul_const]
  simp (config := {congrConsts := false}) only [mul_assoc,mul_comm,mul_left_comm]
  have ht : (P.tau:ℂ) ≠ 0 := by exact_mod_cast P.tau_pos.ne'
  field_simp [ht] <;> ring

/-- ACTUAL coefficient16 identification. This is the concrete required
return from primitive compact analyticity + Cauchy transport + actual phase/
moment contraction to the original sharp-packet source invariant. -/
theorem actual_invariant_coefficient_sixteen (P : Model.Primitives)
    (hW : Model.potentialMass P.Phi ≠ 0) (hI : Model.fieldMass P.chi0 ≠ 0)
    {rho : ℝ} (hrho : 0<rho) (hrhomu : rho<P.mu/4) (b d : ℝ) :
    cauchyCoefficient (complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2)) rho 16 =
      (Moments.computedMixedCoefficient P b d:ℂ) := by
  try dsimp only
  rw [actual_invariant_coefficient_reduce P hW hI b d hrho hrhomu,
    normalPair_coefficient_literalMoment P hrho hrhomu b d,
    Moments.literalActualCauchyMoment_return P hrho hrhomu hW b d]

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Analytic
end

/-! ROOT's return component for the SAME actual finite-regulator source.
Join after Model, Analytic, its Model return, and the actual moment component.
SOURCE ONLY until the single joined owner is qualified. No nonzero-source
instance is claimed merely from these conditional composition statements. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Return
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualConnectedSourceReturn

/-- Earn Hermiticity directly from the accepted literal coefficient law.
The positive interval permits the unconditional conjugate/Bochner identity. -/
theorem actualEntry_hermitian (P : Model.Primitives) {L : ℝ}
    (hL : 0 < L) (a b : ℝ) :
    Model.actualEntry P L hL.le b a = star (Model.actualEntry P L hL.le a b) := by
  unfold Model.actualEntry Model.actualCoefficients
  rw [Physical.sourceJ_numberCoefficient (c := 1) P.tau_pos.le P.mu_pos hL.le
    (Model.chiAt P L) (Model.chiAt_continuous P L) (Model.chiAt_range P L)
    1 P.Phi P.Phi_integrable (Model.sharpMode b) (Model.sharpMode a),
    Physical.sourceJ_numberCoefficient (c := 1) P.tau_pos.le P.mu_pos hL.le
    (Model.chiAt P L) (Model.chiAt_continuous P L) (Model.chiAt_range P L)
    1 P.Phi P.Phi_integrable (Model.sharpMode a) (Model.sharpMode b)]
  norm_num only [Complex.ofReal_one, div_one, one_mul]
  simp_rw (config := {congrConsts := false}) [intervalIntegral.integral_of_le P.tau_pos.le]
  change _ = (starRingEnd ℂ) (∫ t in Ioc 0 P.tau,
    numberCoefficient 1 1 P.mu L (Model.chiAt P L) P.Phi t
      (Model.sharpMode a) (Model.sharpMode b))
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun t => (numberCoefficient_hermitian 1 1 P.mu L
    (Model.chiAt P L) P.Phi t (Model.sharpMode a) (Model.sharpMode b)).symm

def actualNormInvariant (P : Model.Primitives) (L : ℝ) (hL : 0 ≤ L)
    (a0 a1 b0 b1 : ℝ) : ℝ :=
  ‖Model.actualEntry P L hL a0 b0‖^2 + ‖Model.actualEntry P L hL a1 b1‖^2 -
    ‖Model.actualEntry P L hL a0 b1‖^2 - ‖Model.actualEntry P L hL a1 b0‖^2

/-- On real positive regulators the holomorphic invariant is the actual
norm-square invariant. No conjugation of a complex parameter is used. -/
theorem complexInvariant_norm (P : Model.Primitives) {L : ℝ}
    (hL : 0 < L) (a0 a1 b0 b1 : ℝ) :
    Analytic.complexInvariant P a0 a1 b0 b1 (L : ℂ) =
      (actualNormInvariant P L hL.le a0 a1 b0 b1 : ℂ) := by
  unfold Analytic.complexInvariant
  simp_rw (config := {congrConsts := false}) [← Analytic.actualEntry_eq_complexEntry P hL]
  try dsimp only
  rw [actualEntry_hermitian P hL a0 b0, actualEntry_hermitian P hL a1 b1,
    actualEntry_hermitian P hL a0 b1, actualEntry_hermitian P hL a1 b0]
  simp (config := {congrConsts := false}) only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold actualNormInvariant
  push_cast
  rfl

/-- A single nonzero actual Cauchy coefficient is sufficient for real
nonzero points at arbitrary finite resolution. This avoids the stronger
requirement of proving a full asymptotic or all lower coefficients zero. -/
theorem real_nonzero_of_cauchyCoefficient {mu rho : ℝ} {F : ℂ → ℂ}
    (hmu : 0 < mu) (hrho : 0 < rho) (hrhomu : rho < mu / 4)
    (hF : AnalyticOnNhd ℂ F (Analytic.strip mu)) (n : ℕ)
    (hc : Analytic.cauchyCoefficient F rho n ≠ 0) (M : ℝ) :
    ∃ L ∈ Ioo M (M + 1), F (L : ℂ) ≠ 0 := by
  by_contra hn
  push_neg at hn
  let c : ℝ := M + 1/2
  have hcstrip : (c : ℂ) ∈ Analytic.strip mu := Analytic.real_mem_strip hmu c
  have hconvex : Convex ℝ (Analytic.strip mu) := by
    have he : Analytic.strip mu = Complex.imCLM ⁻¹' Ioo (-mu / 4) (mu / 4) := by
      ext z
      simp (config := {congrConsts := false}) only [Analytic.strip, mem_setOf_eq, mem_preimage, mem_Ioo,
        Complex.imCLM_apply, abs_lt]
      congr 1 <;> ring
    try dsimp only
    rw [he]
    exact (convex_Ioo (-mu / 4) (mu / 4)).linear_preimage Complex.imCLM.toLinearMap
  have hclosure : (c : ℂ) ∈ closure ({z | F z = 0} \ {(c : ℂ)}) := by
    try dsimp only
    rw [Metric.mem_closure_iff]
    intro e he
    let d : ℝ := min (e / 2) (1 / 4)
    have hd : 0 < d := lt_min (by positivity) (by norm_num)
    have hde : d < e := (min_le_left _ _).trans_lt (by linarith)
    have hdq : d ≤ 1 / 4 := min_le_right _ _
    refine ⟨((c + d : ℝ) : ℂ), ?_, ?_⟩
    · refine ⟨hn (c + d) ⟨?_, ?_⟩, ?_⟩
      · dsimp [c]
        linarith
      · dsimp [c]
        linarith
      · simpa only [mem_singleton_iff, Complex.ofReal_inj, add_eq_left] using hd.ne'
    · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa only [show c-(c+d) = -d by ring, add_sub_cancel_left, abs_neg, abs_of_pos hd] using hde
  have hall := hF.eqOn_zero_of_preconnected_of_mem_closure hconvex.isPreconnected
    hcstrip hclosure
  apply hc
  try dsimp only
  rw [Analytic.cauchyCoefficient_eq]
  have hz : (∮ z in C(0, rho), z⁻¹^n * z⁻¹ * F z) = 0 := by
    calc
      _ = ∮ _z in C(0, rho), (0 : ℂ) := by
        apply circleIntegral.integral_congr hrho.le
        intro z hz
        have hzn : ‖z‖ = rho := by simpa using hz
        have hzs : z ∈ Analytic.strip mu := by
          change |z.im| < mu / 4
          exact (Complex.abs_im_le_norm z).trans_lt (hzn ▸ hrhomu)
        try dsimp only
        rw [hall hzs]
        simp (config := {congrConsts := false}) only [Pi.zero_apply, mul_zero]
      _ = 0 := by simp (config := {congrConsts := false}) [circleIntegral_def_Icc]
  rw [hz, mul_zero]

/-- Exact return to the original real source invariant, conditional only on
the separately earned actual coefficient. The moment lane must pay hc. -/
theorem actual_nonzero_in_every_finite_interval (P : Model.Primitives)
    (a0 a1 b0 b1 : ℝ) {rho : ℝ} (hrho : 0 < rho) (hrhomu : rho < P.mu / 4)
    (n : ℕ) (hc : Analytic.cauchyCoefficient
      (Analytic.complexInvariant P a0 a1 b0 b1) rho n ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M + 1) ∧
      actualNormInvariant P L hL.le a0 a1 b0 b1 ≠ 0 := by
  obtain ⟨L, hLM, hLn⟩ := real_nonzero_of_cauchyCoefficient P.mu_pos hrho hrhomu
    (Analytic.complexInvariant_analytic P a0 a1 b0 b1) n hc M
  have hL : 0 < L := hM.trans_lt hLM.1
  refine ⟨L, hL, hLM, ?_⟩
  intro hz
  apply hLn
  try dsimp only
  rw [complexInvariant_norm P hL, hz, Complex.ofReal_zero]

def centeredCoordinates (b d : ℝ) : Fin 4 → ℝ :=
  ![-b-d/2, -d/2, d/2, b+d/2]

def physicalModes (b d : ℝ) (i : Fin 4) : OneParticle :=
  Model.sharpMode (centeredCoordinates b d i)

theorem centeredCoordinates_shift (b d : ℝ) (i : Fin 4) :
    centeredCoordinates b d i =
      FiniteTimeScalarAdapter.Counterexample.centerCoordinate b d i - (b+d/2) := by
  fin_cases i <;>
    norm_num [centeredCoordinates, FiniteTimeScalarAdapter.Counterexample.centerCoordinate] <;>
    ring

/-- The original four unfiltered sharp-packet modes are actually orthonormal.
The independent separation is checked before using the actual Born law. -/
theorem physicalModes_orthonormal {b d : ℝ} (hd : 2 < d) (hb : d ≤ b) :
    Orthonormal ℂ (physicalModes b d) := by
  apply ActualPhysicalFourierState.source_packet_modes_orthonormal
    (fun i => Model.center (centeredCoordinates b d i)) (by norm_num)
  intro i j hij
  have hl := FiniteTimeScalarAdapter.Counterexample.collinear_distance_lower
    (by linarith : 0 ≤ d) hb i j hij
  have he : dist (Model.center (centeredCoordinates b d i))
      (Model.center (centeredCoordinates b d j)) =
      dist (FiniteTimeScalarAdapter.Counterexample.collinearCenters b d i)
        (FiniteTimeScalarAdapter.Counterexample.collinearCenters b d j) := by
    simp (config := {congrConsts := false}) only [Model.center_eq_axis, FiniteTimeScalarAdapter.Counterexample.collinearCenters,
      FiniteTimeScalarAdapter.Counterexample.axis_dist, centeredCoordinates_shift]
    congr 1
    ring
  try dsimp only
  rw [he]
  norm_num only [mul_one]
  exact hd.trans_le hl

/-- Exact return from the four literal source entries to the already checked
connected coefficient. Full Fock evolution and all pair directions survive. -/
theorem connectedCoefficient_invariant (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N) :
    connectedCoefficient P.tau_pos.le 1 (Model.actualCoefficients P L hL.le)
      (physicalModes b d) N =
      -(N : ℂ)^2 * (actualNormInvariant P L hL.le
        (-b-d/2) (-d/2) (d/2) (b+d/2) : ℂ) := by
  try dsimp only
  rw [connectedCoefficient_actual_J P.tau_pos.le 1 _ _
    (physicalModes_orthonormal hd hb) N hN]
  congr 1
  simp (config := {congrConsts := false}) only [alt, physicalModes, centeredCoordinates, firstIndex, secondIndex,
    actualNormInvariant, Model.actualEntry]
  push_cast
  rfl

/-- The earned nonzero physical invariant makes the actual normalized native
g² response strictly positive. This is a conditional return, not its missing
source-coefficient applicability proof. -/
theorem actual_native_positive_of_invariant (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0) :
    0 < ‖connectedCoefficient P.tau_pos.le 1
      (Model.actualCoefficients P L hL.le) (physicalModes b d) N‖ / 4 ∧
    (∀ᶠ g : ℝ in 𝓝[≠] 0,
      0 < nativeNegativity P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (physicalModes b d) N g) := by
  have hN0 : (N:ℂ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hInvC : (actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2):ℂ) ≠ 0 := by
    exact_mod_cast hInv
  have heq := connectedCoefficient_invariant P hL hd hb N hN
  have hconn : connectedCoefficient P.tau_pos.le 1
      (Model.actualCoefficients P L hL.le) (physicalModes b d) N ≠ 0 := by
    intro hz
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hN0)) hInvC) (heq.symm.trans hz)
  have hpos : 0 < ‖connectedCoefficient P.tau_pos.le 1
      (Model.actualCoefficients P L hL.le) (physicalModes b d) N‖/4 :=
    div_pos (norm_pos_iff.mpr hconn) (by norm_num)
  refine ⟨hpos,?_⟩
  have hlim := actual_native_second_limit P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (physicalModes b d)
    (physicalModes_orthonormal hd hb) N hN
  have hevent := hlim.eventually (isOpen_Ioi.mem_nhds hpos)
  apply hevent.mono
  intro g hg
  rcases div_pos_iff.mp hg with h | h
  · exact h.1
  · exact (not_lt_of_ge (sq_nonneg g) h.2).elim

/-- Same fixed positive mass/time/source/B, original modes, and actual native
response at arbitrarily fine finite field regulators. The single remaining
coefficient premise is explicit; the actual moment/analytic construction must
discharge it before this is an unconditional source instance. -/
theorem actual_native_in_every_finite_interval (P : Model.Primitives) {b d rho : ℝ}
    (hd : 2 < d) (hb : d ≤ b) (hrho : 0 < rho) (hrhomu : rho < P.mu / 4)
    (n : ℕ) (hc : Analytic.cauchyCoefficient
      (Analytic.complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2)) rho n ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M+1) ∧
      (∀ᶠ g : ℝ in 𝓝[≠] 0,
        0 < ‖successfulSpin P.tau_pos.le 1 (by norm_num)
          (Model.actualCoefficients P L hL.le) (physicalModes b d) N g‖^2 ∧
        0 < nativeNegativity P.tau_pos.le 1 (by norm_num)
          (Model.actualCoefficients P L hL.le) (physicalModes b d) N g) := by
  obtain ⟨L, hL, hLM, hInv⟩ := actual_nonzero_in_every_finite_interval P
    (-b-d/2) (-d/2) (d/2) (b+d/2) hrho hrhomu n hc hM
  exact ⟨L, hL, hLM, (actual_success_eventually_positive P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (physicalModes b d)
    (physicalModes_orthonormal hd hb) N).and
      (actual_native_positive_of_invariant P hL hd hb N hN hInv).2⟩

/-- The actual sphere-source instance: choose a finite exterior above any
requested minimum, then a nonzero field regulator in every finite interval
above the requested UV minimum. The mass, time, exterior and original sharp
preparation stay fixed while that interval varies. Coupling g enters once
through the accepted source evolution; no supplied coefficient is a premise.

This does not assert cutoff removal, a uniform nonzero margin, a computed
large-regulator selector or the separate published approximation hierarchy. -/
theorem sphere_source_native_arbitrarily_fine {mu tau b d : ℝ}
    (hmu : 0 < mu) (htau : 0 < tau) (hd : 2 < d) (hb : d ≤ b)
    (Bminimum : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ B, ∃ hB : 0 < B, Bminimum ≤ B ∧
      ∀ M : ℝ, 0 ≤ M →
        ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M+1) ∧
          let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB
            Moments.standardExterior
          actualNormInvariant P L hL.le (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0 ∧
          (∀ᶠ g : ℝ in 𝓝[≠] 0,
            0 < ‖successfulSpin P.tau_pos.le 1 (by norm_num)
              (Model.actualCoefficients P L hL.le) (physicalModes b d) N g‖^2 ∧
            0 < nativeNegativity P.tau_pos.le 1 (by norm_num)
              (Model.actualCoefficients P L hL.le) (physicalModes b d) N g) := by
  let B := Moments.exteriorChoice b d Bminimum
  obtain ⟨hBmin, hB1, hA, hbig⟩ := Moments.exteriorChoice_bounds b d Bminimum
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hB1
  let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB
    Moments.standardExterior
  have hbp : 0 < b := (show 0 < d by linarith).trans_le hb
  have hdp : 0 ≤ d := by linarith
  obtain ⟨hWpos, _⟩ := Moments.actual_sourceMoment_strict hbp hdp hB1 hA hbig
    Moments.standardExterior
  have hW : Model.potentialMass P.Phi ≠ 0 := by
    change Model.potentialMass (Moments.spherePotential b d B Moments.standardExterior) ≠ 0
    try dsimp only
    rw [Moments.sourceMass_model]
    exact hWpos.ne'
  have hcpos : 0 < Moments.computedMixedCoefficient P b d :=
    Moments.actual_computedMixedCoefficient_pos hmu htau hbp hdp hB1 hA hbig
      Moments.standardExterior
  let rho : ℝ := mu / 8
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hrhomu : rho < P.mu / 4 := by change mu / 8 < mu / 4; linarith
  have hc : Analytic.cauchyCoefficient
      (Analytic.complexInvariant P (-b-d/2) (-d/2) (d/2) (b+d/2)) rho 16 ≠ 0 := by
    try dsimp only
    rw [Analytic.actual_invariant_coefficient_sixteen P hW
      (Moments.actual_fieldMass_pos P).ne' hrho hrhomu b d]
    exact_mod_cast hcpos.ne'
  refine ⟨B, hB, hBmin, ?_⟩
  intro M hM
  obtain ⟨L, hL, hLM, hInv⟩ := actual_nonzero_in_every_finite_interval P
    (-b-d/2) (-d/2) (d/2) (b+d/2) hrho hrhomu 16 hc hM
  exact ⟨L, hL, hLM, hInv,
    (actual_success_eventually_positive P.tau_pos.le 1 (by norm_num)
      (Model.actualCoefficients P L hL.le) (physicalModes b d)
      (physicalModes_orthonormal hd hb) N).and
        (actual_native_positive_of_invariant P hL hd hb N hN hInv).2⟩

end SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero.Return
end
