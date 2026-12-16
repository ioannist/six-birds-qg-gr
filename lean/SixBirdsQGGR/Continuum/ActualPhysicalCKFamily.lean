import SixBirdsQGGR.Continuum.ActualBoundedCKReturn
import SixBirdsQGGR.Continuum.ActualOriginalLocalReturn
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! P6717 proposed original-domain physical CK family. P6716 is a PROPOSED
dependency, not an accepted receipt. ROOT alone compiles/qualifies all sources.
All choices below precede the source. Compact annuli restrict approximation
ERROR, never the actual local Weyl profiles. The source/metric is the original
P6515/P6614 h/tau branch, not P6696/P6698 h_new/tau+Pi_R h_new.

Construction endpoint: bounded centered finite sums of genuine compact REAL
spacetime-test Weyl differences, on the actual same Fock, with ordinary source
slopes tending to the literal P6658Source.ckEnergy times pi/(hbar log3).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace Convolution SchwartzMap

namespace SixBirdsQGGR.Continuum.P6717
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR.Literature
open ActualPhysicalSourceKernel
open ActualFiniteModeFockIdentification hiding OneParticle

abbrev Coord := P6614.Coord
abbrev E4 := C2AmbientLorentzChartConnection.E4
abbrev Test := P6648.SpacetimeTest
abbrev Observable := P6716.Observable
private instance actualFockComplete : CompleteSpace SymmetricFock := by
  letI : ∀ k : ℕ, CompleteSpace (symmetricPower k) := fun k => symmetricComplete k
  change CompleteSpace (lp (fun k : ℕ => symmetricPower k) 2)
  exact lp.completeSpace
private abbrev actualObservableCStarAlgebra : CStarAlgebra Observable :=
  inferInstanceAs (CStarAlgebra (SymmetricFock →L[ℂ] SymmetricFock))
attribute [local instance] actualObservableCStarAlgebra

def complexTest (f : Test) : 𝓢(Coord,ℂ) :=
  (f.compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.smooth)

theorem complexTest_fderiv (f : Test) (x : Coord) :
    fderiv ℝ (complexTest f : Coord → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ f.value x) := by
  have hf := ((f.smooth.differentiable (by simp (config := {congrConsts := false}))).differentiableAt (x := x)).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hf
  change fderiv ℝ (fun y => (f.value y : ℂ)) x = _
  simpa (config := {congrConsts := false}) only [Function.comp_def] using hc.fderiv

def fourierPair : Coord →L[ℝ] Coord →L[ℝ] ℝ := -P6614.fourierPair
def numerator (f : Test) (P : Coord) : ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar volume fourierPair.toLinearMap₁₂
    (complexTest f) P

theorem numerator_eq (f : Test) (P : Coord) :
    numerator f P = ∫ x : Coord, (f.value x : ℂ) * star (P6614.physicalPhase P x) := by
  unfold numerator VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards with x
  have hpair : fourierPair x P =
      (∑ a, P6614.sign a*P a*x a)/(2*Real.pi) := by
    simp (config := {congrConsts := false}) only [fourierPair, P6614.fourierPair, P6614.minkowskiPair,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hs : (∑ a, P6614.sign a*(x a*P a)) =
        ∑ a, P6614.sign a*P a*x a := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hs]
    ring
  change Real.fourierChar (-(fourierPair x P)) • (f.value x : ℂ) = _
  rw [hpair]
  simp (config := {congrConsts := false}) only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul,
    P6614.physicalPhase, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  conv_lhs => rw [mul_comm]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem numerator_continuous (f : Test) : Continuous (numerator f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    fourierPair.continuous₂ (complexTest f).integrable

theorem realTestValue_eq (f : Test) (k : Space) :
    P6716.realTestValue f k = numerator f (P6648.onShell k)/(P6645.rootEnergy k : ℂ) := by
  delta P6716.realTestValue
  rw [numerator_eq]

private theorem momentum_ac_volume : momentumMeasure ≪ (volume : Measure Space) := by
  unfold momentumMeasure
  exact Measure.smul_absolutelyContinuous

/-- One general compact-test admission law, independent of the physical source.
The on-shell time coordinate is |k|, so three time integrations by parts pay
the ultraviolet tail. The generic Fourier derivative theorem supplies exactly
that estimate without requiring an entire Fourier--Schwartz equivalence. -/
private theorem actualNumeratorBoundsImplementation (f : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Space,
      ‖numerator f (P6648.onShell k)‖ ≤ C ∧
        ‖k‖^3*‖numerator f (P6648.onShell k)‖ ≤ C := by
  let S := complexTest f
  let D := (2*Real.pi)^3 * 2^3 *
    ∑ p ∈ Finset.range 1 ×ˢ Finset.range 4,
      ∫ x : Coord, ‖x‖^p.1 * ‖iteratedFDeriv ℝ p.2 S x‖
  let C := 1 + (∫ x : Coord, ‖S x‖) + |D|
  have h0 : 0 ≤ ∫ x : Coord, ‖S x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k
  have hb : ‖numerator f (P6648.onShell k)‖ ≤ ∫ x : Coord, ‖S x‖ := by
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
        simp (config := {congrConsts := false}) [numerator, VectorFourier.fourierIntegral, Circle.norm_smul, S])))
  have hd := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
    fourierPair (S.smooth 3)
    (fun a b _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume S a b)
    (K := (0 : ℕ∞)) (N := (3 : ℕ∞))
    (k := 0) (n := 3) (by simp (config := {congrConsts := false})) (by simp (config := {congrConsts := false}))
    (P6614.basis none) (P6648.onShell k)
  have hp : fourierPair (P6614.basis none) (P6648.onShell k) =
      -‖k‖/(2*Real.pi) := by
    have hs0 : P6614.sign (none : P6614.Index) = -1 := rfl
    have hs1 (i : Fin 3) : P6614.sign (some i) = 1 := rfl
    delta fourierPair P6614.fourierPair P6614.minkowskiPair P6648.onShell
    simp (config := {congrConsts := false}) [P6614.basis, Fintype.sum_option,hs0,hs1]
    ring
  have hn : ‖P6614.basis none‖ = 1 := by
    simp (config := {congrConsts := false}) [P6614.basis, Pi.norm_single]
  have hv : ‖k‖^3*‖numerator f (P6648.onShell k)‖ ≤ D := by
    simp (config := {congrConsts := false}) only [hp, hn, norm_iteratedFDeriv_zero, one_pow, pow_zero,
      one_mul, Nat.cast_zero, mul_zero, zero_add, abs_div, abs_neg,
      abs_of_nonneg (norm_nonneg _),
      abs_of_pos (by positivity : 0 < 2*Real.pi)] at hd
    change (‖k‖/(2*Real.pi))^3*‖numerator f (P6648.onShell k)‖ ≤
      (2 : ℝ)^3*∑ p ∈ Finset.range 1 ×ˢ Finset.range 4,
        ∫ x : Coord, ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 S x‖ at hd
    have hc : 0 < (2*Real.pi)^3 := by positivity
    calc
      _ = (2*Real.pi)^3*((‖k‖/(2*Real.pi))^3*
          ‖numerator f (P6648.onShell k)‖) := by
        field_simp [Real.pi_ne_zero]
        <;> ring
      _ ≤ (2*Real.pi)^3*((2 : ℝ)^3*
          ∑ p ∈ Finset.range 1 ×ˢ Finset.range 4,
            ∫ x : Coord, ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 S x‖) :=
        mul_le_mul_of_nonneg_left hd hc.le
      _ = D := by dsimp [D]; ring
  exact ⟨hb.trans (by dsimp [C]; linarith only [abs_nonneg D]),
    hv.trans (by dsimp [C]; linarith only [h0,le_abs_self D])⟩

theorem numerator_bounds (f : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Space,
      ‖numerator f (P6648.onShell k)‖ ≤ C ∧
        ‖k‖^3*‖numerator f (P6648.onShell k)‖ ≤ C := by
  exact actualNumeratorBoundsImplementation f

def radialEnvelope (r : ℝ) : ℝ := if r ≤ 1 then 1/r else 1/r^7

theorem radialEnvelope_integrable :
    Integrable (fun k : Space => radialEnvelope ‖k‖) volume := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space)).mpr
  have hnear : IntegrableOn (fun r : ℝ => r) (Ioc 0 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfar : IntegrableOn (fun r : ℝ => r^(-5 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hn : IntegrableOn (fun r : ℝ => r^2*radialEnvelope r) (Ioc 0 1) := by
    apply hnear.congr_fun _ measurableSet_Ioc
    intro r hr
    simp (config := {congrConsts := false}) only [radialEnvelope, if_pos hr.2]
    field_simp [ne_of_gt hr.1]
    <;> ring
  have hf : IntegrableOn (fun r : ℝ => r^2*radialEnvelope r) (Ioi 1) := by
    apply hfar.congr_fun _ measurableSet_Ioi
    intro r hr
    change 1 < r at hr
    simp (config := {congrConsts := false}) only [radialEnvelope, if_neg (not_le.mpr hr)]
    simp (config := {congrConsts := false}) only [Real.rpow_neg (le_trans zero_le_one hr.le), Real.rpow_ofNat]
    field_simp [ne_of_gt (lt_trans zero_lt_one hr)]
    <;> ring
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext r
    constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact lt_trans zero_lt_one (show 1 < r from hr)
    · intro hr
      by_cases h : r≤1
      · exact Or.inl ⟨hr,h⟩
      · exact Or.inr (lt_of_not_ge h)
  simpa (config := {congrConsts := false}) only [Space, finrank_euclideanSpace, Fintype.card_fin,
    Nat.reduceSub, smul_eq_mul, hu] using hn.union hf

theorem realTestValue_memLp (f : Test) :
    MemLp (P6716.realTestValue f) 2 momentumMeasure := by
  obtain ⟨C,hC,hB⟩ := numerator_bounds f
  have hm : Measurable (P6716.realTestValue f) := by
    have he : P6716.realTestValue f = fun k =>
        numerator f (P6648.onShell k)/(P6645.rootEnergy k : ℂ) :=
      funext (realTestValue_eq f)
    rw [he]
    apply ((numerator_continuous f).comp ?_).measurable.div
      (by unfold P6645.rootEnergy; fun_prop)
    apply continuous_pi
    intro a
    cases a <;> unfold P6648.onShell <;> fun_prop
  have hg : Integrable (fun k : Space => (C^2/2)*radialEnvelope ‖k‖) momentumMeasure := by
    unfold momentumMeasure
    apply (integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))).mpr
    exact radialEnvelope_integrable.const_mul _
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply hg.mono' (hm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [(momentum_ac_volume : momentumMeasure ≪ (volume : Measure Space)).ae_le
    ((volume : Measure Space).ae_ne 0)] with k hk
  have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hroot : (P6645.rootEnergy k)^2 = 2*‖k‖ :=
    Real.sq_sqrt (by positivity)
  have hnroot : ‖(P6645.rootEnergy k : ℂ)‖^2 = 2*‖k‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hroot]
  change |‖P6716.realTestValue f k‖^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _), realTestValue_eq, norm_div, div_pow, hnroot]
  obtain ⟨h0,h3⟩ := hB k
  by_cases hle : ‖k‖ ≤ 1
  · simp (config := {congrConsts := false}) only [radialEnvelope, if_pos hle]
    have hs : ‖numerator f (P6648.onShell k)‖^2 ≤ C^2 := by
      nlinarith only [h0,hC.le,norm_nonneg (numerator f (P6648.onShell k))]
    calc
      _ ≤ C^2/(2*‖k‖) := div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  · simp (config := {congrConsts := false}) only [radialEnvelope, if_neg hle]
    have hpow : 0 ≤ ‖k‖^3*‖numerator f (P6648.onShell k)‖ := by positivity
    have hs : ‖k‖^6*‖numerator f (P6648.onShell k)‖^2 ≤ C^2 := by nlinarith only [h3,hpow,hC.le]
    calc
      _ = (‖k‖^6*‖numerator f (P6648.onShell k)‖^2)/(2*‖k‖^7) := by
        field_simp [hr.ne']
        <;> ring
      _ ≤ C^2/(2*‖k‖^7) := div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by ring

def profile (f : Test) : OneParticle := (realTestValue_memLp f).toLp (P6716.realTestValue f)

theorem profile_ae (f : Test) : (profile f : Space → ℂ) =ᵐ[momentumMeasure] P6716.realTestValue f :=
  MemLp.coeFn_toLp (realTestValue_memLp f)

theorem profile_eq_original (f : Test) : profile f = P6716.realTestProfile f := by
  apply Lp.ext
  exact (profile_ae f).trans (P6716.realTestProfile_ae f (realTestValue_memLp f)).symm

def testAdd (f g : Test) : Test :=
  ⟨fun x => f.value x+g.value x, f.smooth.add g.smooth, f.compact.add g.compact⟩
def testSmul (c : ℝ) (f : Test) : Test :=
  ⟨fun x => c*f.value x, (contDiff_const.mul f.smooth), f.compact.mul_left⟩

/-- Distributional first derivative test, with the minus sign needed to
approximate the DERIVATIVE of the field, not its negative. -/
def derivativeTest (f : Test) (a : P6614.Index) : Test where
  value x := -(fderiv ℝ f.value x (P6614.basis a))
  smooth := ((f.smooth.fderiv_right (by simp (config := {congrConsts := false}))).clm_apply contDiff_const).neg
  compact := f.compact.of_isClosed_subset (isClosed_tsupport _) (by
    change tsupport (-(fun x : Coord =>
      fderiv ℝ f.value x (P6614.basis a))) ⊆ tsupport f.value
    rw [tsupport_neg]
    exact tsupport_fderiv_apply_subset (f := f.value) ℝ (P6614.basis a))

theorem derivativeTest_support (f : Test) (a : P6614.Index) :
    tsupport (derivativeTest f a).value ⊆ tsupport f.value := by
  change tsupport (-(fun x : Coord =>
    fderiv ℝ f.value x (P6614.basis a))) ⊆ tsupport f.value
  rw [tsupport_neg]
  exact tsupport_fderiv_apply_subset (f := f.value) ℝ (P6614.basis a)

theorem realTestValue_add (f g : Test) (k : Space) :
    P6716.realTestValue (testAdd f g) k = P6716.realTestValue f k + P6716.realTestValue g k := by
  have hp : AEStronglyMeasurable (fun x : Coord =>
      star (P6614.physicalPhase (P6648.onShell k) x)) volume := by
    apply Continuous.aestronglyMeasurable
    unfold P6614.physicalPhase
    fun_prop
  have hb : ∀ x : Coord,
      ‖star (P6614.physicalPhase (P6648.onShell k) x)‖ ≤ (1 : ℝ) := by
    intro x
    rw [norm_star]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  delta P6716.realTestValue
  simp (config := {congrConsts := false}) only [testAdd, Complex.ofReal_add, add_mul]
  rw [integral_add]
  · ring
  · exact ((complexTest f).integrable.mul_bdd
      hp (Filter.Eventually.of_forall hb))
  · exact ((complexTest g).integrable.mul_bdd
      hp (Filter.Eventually.of_forall hb))

theorem realTestValue_smul (c : ℝ) (f : Test) (k : Space) :
    P6716.realTestValue (testSmul c f) k = (c : ℂ)*P6716.realTestValue f k := by
  delta P6716.realTestValue
  simp (config := {congrConsts := false}) only [testSmul, Complex.ofReal_mul, mul_assoc,
    integral_const_mul]
  ring

private theorem actualRealTestDerivativeImplementation (f : Test) (a : P6614.Index) (k : Space) :
    P6716.realTestValue (derivativeTest f a) k =
      P6648.jetMultiplier (.first a) k * P6716.realTestValue f k := by
  let F := complexTest f
  have hi : Integrable (fderiv ℝ (F : Coord → ℂ)) := by
    have h := SchwartzMap.integrable_pow_mul_iteratedFDeriv volume F 0 1
    have hm : AEStronglyMeasurable (fderiv ℝ (F : Coord → ℂ)) volume :=
      ((F.smooth 1).continuous_fderiv (by norm_num)).aestronglyMeasurable
    apply (integrable_norm_iff hm).mp
    simpa (config := {congrConsts := false}) only [pow_zero, one_mul, norm_iteratedFDeriv_one] using h
  have hd := congrArg (fun G => G (P6648.onShell k) (P6614.basis a))
    (VectorFourier.fourierIntegral_fderiv fourierPair F.integrable
      ((F.smooth ⊤).differentiable (by simp (config := {congrConsts := false}))) hi)
  have hcomplex : ∀ x : Coord,
      fderiv ℝ (F : Coord → ℂ) x (P6614.basis a) =
        (fderiv ℝ f.value x (P6614.basis a) : ℂ) := by
    intro x
    rw [show fderiv ℝ (F : Coord → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ f.value x) from complexTest_fderiv f x]
    rfl
  have hp : fourierPair (P6614.basis a) (P6648.onShell k) =
      P6624.lowerMomentum k a/(2*Real.pi) := by
    have hdg : P6614.minkowskiPair (P6614.basis a) (P6648.onShell k) =
        P6614.sign a*P6648.onShell k a := by
      simp (config := {congrConsts := false}) only [P6614.minkowskiPair, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, P6614.basis, Pi.single_apply,
        smul_eq_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hl : P6614.sign a*P6648.onShell k a = P6624.lowerMomentum k a := by
      cases a <;> delta P6614.sign P6648.onShell P6624.lowerMomentum <;>
        simp (config := {congrConsts := false}) only [neg_one_mul,one_mul]
    simp (config := {congrConsts := false}) only [fourierPair,P6614.fourierPair,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hdg,hl]
    ring
  simp (config := {congrConsts := false}) only [VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.flip_apply, hp] at hd
  rw [realTestValue_eq, realTestValue_eq]
  rw [Real.fourierIntegral_continuousLinearMap_apply' hi] at hd
  simp_rw [hcomplex] at hd
  have hfun : (fun x : Coord => (fderiv ℝ f.value x (P6614.basis a) : ℂ)) =
      -(complexTest (derivativeTest f a) : Coord → ℂ) := by
    funext x
    change (fderiv ℝ f.value x (P6614.basis a) : ℂ) =
      -((-(fderiv ℝ f.value x (P6614.basis a)) : ℝ) : ℂ)
    push_cast
    ring
  rw [hfun] at hd
  simp (config := {congrConsts := false}) only [VectorFourier.fourierIntegral,Pi.neg_apply,smul_neg,integral_neg] at hd
  change -numerator (derivativeTest f a) (P6648.onShell k) =
    -(2*(Real.pi : ℂ)*Complex.I) •
      (-(P6624.lowerMomentum k a/(2*Real.pi))) •
        numerator f (P6648.onShell k) at hd
  simp (config := {congrConsts := false}) only [Complex.real_smul,smul_eq_mul] at hd
  have hc : -(2*(Real.pi : ℂ)*Complex.I)*
      ((-(P6624.lowerMomentum k a/(2*Real.pi)) : ℝ) : ℂ) =
        Complex.I*(P6624.lowerMomentum k a : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [← mul_assoc,hc] at hd
  have he : numerator (derivativeTest f a) (P6648.onShell k) =
      -Complex.I*(P6624.lowerMomentum k a : ℂ)*numerator f (P6648.onShell k) := by
    simpa (config := {congrConsts := false}) only [neg_neg,neg_mul] using congrArg (fun z : ℂ => -z) hd
  rw [he]
  delta P6648.jetMultiplier
  ring

theorem realTestValue_derivative (f : Test) (a : P6614.Index) (k : Space) :
    P6716.realTestValue (derivativeTest f a) k =
      P6648.jetMultiplier (.first a) k * P6716.realTestValue f k := by
  exact actualRealTestDerivativeImplementation f a k

theorem profile_add (f g : Test) : profile (testAdd f g) = profile f + profile g := by
  apply Lp.ext
  filter_upwards [profile_ae (testAdd f g), profile_ae f, profile_ae g,
    Lp.coeFn_add (profile f) (profile g)] with k h0 h1 h2 h3
  simp (config := {congrConsts := false}) only [h0,h3,Pi.add_apply,h1,h2,realTestValue_add]

theorem profile_smul (c : ℝ) (f : Test) : profile (testSmul c f) = (c : ℂ) • profile f := by
  apply Lp.ext
  filter_upwards [profile_ae (testSmul c f), profile_ae f,
    Lp.coeFn_smul (c : ℂ) (profile f)] with k h0 h1 h2
  simp (config := {congrConsts := false}) only [h0,h2,Pi.smul_apply,h1,realTestValue_smul,smul_eq_mul]

/-- Compact source-error carrier; it does not cut off physical profiles. -/
abbrev Annulus (N : ℕ) := {k : Space // k ∈ P6648.annulus N}
abbrev PairAnnulus (N : ℕ) := Annulus N × Annulus N

instance annulusCompact (N : ℕ) : CompactSpace (Annulus N) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Space) ((N : ℝ)+1)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  intro k hk
  simpa (config := {congrConsts := false}) only [Metric.mem_closedBall, dist_zero_right] using hk.2

theorem annulus_nonzero (N : ℕ) (k : Annulus N) : (k : Space) ≠ 0 := by
  intro hk
  have hp : 0 < 1/((N : ℝ)+1) := by positivity
  have hb := k.property.1
  rw [hk, norm_zero] at hb
  linarith only [hp,hb]

/-- Standard continuity arguments reused from accepted P6648. Private
implementation lemmas pay the SAME jet and local-kernel applicability. -/
private theorem actualShellContinuous : Continuous P6648.onShell := by
  apply continuous_pi
  intro mu
  cases mu <;> unfold P6648.onShell <;> fun_prop (maxSteps := 500)

private theorem actualJetMultiplierContinuous (j : P6648.FieldJet) :
    Continuous (P6648.jetMultiplier j) := by
  cases j with
  | scalar => exact continuous_const
  | first mu =>
    cases mu <;> delta P6648.jetMultiplier <;>
      delta P6624.lowerMomentum <;> fun_prop (maxSteps := 500)
  | second mu nu =>
    cases mu <;> cases nu <;> delta P6648.jetMultiplier <;>
      delta P6624.lowerMomentum <;> fun_prop (maxSteps := 500)

private theorem actualPhaseJointContinuous :
    Continuous (fun p : Coord × Space => P6614.physicalPhase (P6648.onShell p.2) p.1) := by
  have ho (a : P6614.Index) : Continuous (fun p : Coord × Space => P6648.onShell p.2 a) :=
    (continuous_apply a).comp (actualShellContinuous.comp continuous_snd)
  have hx (a : P6614.Index) : Continuous (fun p : Coord × Space => p.1 a) :=
    (continuous_apply a).comp continuous_fst
  unfold P6614.physicalPhase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_finset_sum _ (fun a _ => (continuous_const.mul (ho a)).mul (hx a)))).mul
        continuous_const)

private theorem actualFieldTestJointContinuous (j : P6648.FieldJet) (N : ℕ) :
    Continuous (fun p : Coord × Annulus N => P6648.fieldTest j p.1 p.2) := by
  have hj := (actualJetMultiplierContinuous j).comp
    (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : Coord × Annulus N → Annulus N)))
  have hp := actualPhaseJointContinuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : Coord × Annulus N → Annulus N))))
  have hr : Continuous (fun p : Coord × Annulus N => (P6645.rootEnergy (p.2 : Space) : ℂ)) := by
    unfold P6645.rootEnergy
    fun_prop
  apply (hj.mul hp.star).div hr
  intro p
  have hroot : 0 < P6645.rootEnergy (p.2 : Space) := by
    unfold P6645.rootEnergy
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (norm_pos_iff.mpr (annulus_nonzero N p.2)))
  exact_mod_cast hroot.ne'

theorem profileValue_continuous (f : Test) (N : ℕ) :
    Continuous (fun k : Annulus N => P6716.realTestValue f k) := by
  simp_rw [realTestValue_eq]
  have hon : Continuous (fun k : Annulus N => P6648.onShell (k : Space)) := by
    apply continuous_pi
    intro a
    cases a <;> unfold P6648.onShell <;> fun_prop
  apply ((numerator_continuous f).comp hon).div
    (by unfold P6645.rootEnergy; fun_prop)
  intro k
  have hp : 0 < P6645.rootEnergy (k : Space) := by
    unfold P6645.rootEnergy
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (norm_pos_iff.mpr (annulus_nonzero N k)))
  exact_mod_cast hp.ne'

def profileMap (f : Test) (N : ℕ) : C(Annulus N,ℂ) :=
  ⟨fun k => P6716.realTestValue f k, profileValue_continuous f N⟩

def squareKernel {N : ℕ} (h : C(Annulus N,ℂ)) : C(PairAnnulus N,ℂ) :=
  ⟨fun kp => star (h kp.1)*star (h kp.2), by fun_prop⟩

def symmetricKernel {N : ℕ} (f g : C(Annulus N,ℂ)) : C(PairAnnulus N,ℂ) :=
  (1/4 : ℝ) • (squareKernel (f+g)-squareKernel (f-g))

theorem symmetricKernel_apply {N : ℕ} (f g : C(Annulus N,ℂ)) (kp : PairAnnulus N) :
    symmetricKernel f g kp =
      (star (f kp.1)*star (g kp.2)+star (g kp.1)*star (f kp.2))/2 := by
  simp (config := {congrConsts := false}) [symmetricKernel, squareKernel, Complex.real_smul]
  ring

def localSquares (D : Set Coord) (N : ℕ) : Submodule ℝ C(PairAnnulus N,ℂ) :=
  (Submodule.span ℝ {K | ∃ f : Test, tsupport f.value ⊆ D ∧ K=squareKernel (profileMap f N)}).topologicalClosure

theorem localSquares_closed (D : Set Coord) (N : ℕ) :
    IsClosed (localSquares D N : Set C(PairAnnulus N,ℂ)) :=
  Submodule.isClosed_topologicalClosure _

def pointJet (j : P6648.FieldJet) (x : Coord) (N : ℕ) : C(Annulus N,ℂ) :=
  ⟨fun k => P6648.fieldTest j x k,
    (actualFieldTestJointContinuous j N).comp (continuous_const.prodMk continuous_id)⟩

def mollifierBump (n : ℕ) : ContDiffBump (0 : Coord) where
  rIn := 1/(2*((n : ℝ)+1))
  rOut := 1/((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

def mollifier (x : Coord) (n : ℕ) : Test where
  value y := (mollifierBump n).normed volume (x-y)
  smooth := (ContDiffBump.contDiff_normed _).comp (contDiff_const.sub contDiff_id)
  compact := by
    apply (isCompact_closedBall x (mollifierBump n).rOut).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hs : x-y ∈ Function.support ((mollifierBump n).normed volume) := hy
    rw [ContDiffBump.support_normed_eq] at hs
    have hs' : ‖x-y‖ < (mollifierBump n).rOut := by
      simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hs
    simpa (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hs'.le

theorem mollifier_support (x : Coord) (n : ℕ) :
    tsupport (mollifier x n).value ⊆ Metric.closedBall x (mollifierBump n).rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hs : x-y ∈ Function.support ((mollifierBump n).normed volume) := hy
  rw [ContDiffBump.support_normed_eq] at hs
  have hs' : ‖x-y‖ < (mollifierBump n).rOut := by
    simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hs
  simpa (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hs'.le

theorem mollifier_eventually_local {D : Set Coord} (hD : IsOpen D) {x : Coord}
    (hx : x ∈ D) : ∀ᶠ n in atTop, tsupport (mollifier x n).value ⊆ D := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hD x hx
  have ht : Tendsto (fun n : ℕ => (mollifierBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  exact (mollifier_support x n).trans (fun y hy => hsub (lt_of_le_of_lt hy hn))

def testJet : P6648.FieldJet → Test → Test
  | .scalar, f => f
  | .first a, f => derivativeTest f a
  | .second a b, f => derivativeTest (derivativeTest f a) b

theorem testJet_support (j : P6648.FieldJet) (f : Test) :
    tsupport (testJet j f).value ⊆ tsupport f.value := by
  cases j with
  | scalar => exact Subset.rfl
  | first a => exact derivativeTest_support f a
  | second a b => exact (derivativeTest_support _ b).trans (derivativeTest_support f a)

theorem testJet_value (j : P6648.FieldJet) (f : Test) (k : Space) :
    P6716.realTestValue (testJet j f) k =
      P6648.jetMultiplier j k * P6716.realTestValue f k := by
  cases j with
  | scalar =>
    change P6716.realTestValue f k = (1 : ℂ)*P6716.realTestValue f k
    exact (one_mul _).symm
  | first a => exact realTestValue_derivative f a k
  | second a b =>
    rw [testJet, realTestValue_derivative, realTestValue_derivative]
    delta P6648.jetMultiplier
    push_cast
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    ring_nf <;> norm_num [Complex.I_sq]

theorem pointJet_continuous (j : P6648.FieldJet) (N : ℕ) :
    Continuous (fun x : Coord => pointJet j x N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Coord × Annulus N => P6648.fieldTest j p.1 p.2)
  exact actualFieldTestJointContinuous j N

theorem mollifier_profile_convolution (x : Coord) (n N : ℕ) :
    profileMap (mollifier x n) N =
      ((mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : Coord => pointJet .scalar y N)) x := by
  ext k
  rw [convolution_def]
  rw [ContinuousMap.integral_apply]
  · change P6716.realTestValue (mollifier x n) k =
      ∫ y : Coord, (mollifierBump n).normed volume y • P6648.fieldTest .scalar (x-y) k
    delta P6716.realTestValue
    rw [← integral_div]
    have he := integral_sub_left_eq_self
      (fun y : Coord => (mollifierBump n).normed volume (x-y) *
        star (P6614.physicalPhase (P6648.onShell k) y)) volume x
    delta P6648.fieldTest P6648.jetMultiplier
    simpa (config := {congrConsts := false}) only [sub_sub_cancel, mollifier,
      one_mul, Complex.real_smul, div_eq_mul_inv,
      ← mul_assoc, integral_mul_const] using congrArg (fun z : ℂ => z/(P6645.rootEnergy k : ℂ)) he.symm
  · exact ((pointJet_continuous .scalar N).comp
      (continuous_const.sub continuous_id)).locallyIntegrable
        |>.integrable_smul_left_of_hasCompactSupport
          (ContDiffBump.continuous_normed (mollifierBump n))
          (ContDiffBump.hasCompactSupport_normed (mollifierBump n))

theorem mollifier_profile_tendsto (x : Coord) (N : ℕ) :
    Tendsto (fun n => profileMap (mollifier x n) N) atTop (𝓝 (pointJet .scalar x N)) := by
  simp_rw [mollifier_profile_convolution]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (φ := mollifierBump) tendsto_one_div_add_atTop_nhds_zero_nat
    (pointJet_continuous .scalar N) x

def multiplier (j : P6648.FieldJet) (N : ℕ) : C(Annulus N,ℂ) :=
  ⟨fun k => P6648.jetMultiplier j k,
    (actualJetMultiplierContinuous j).comp continuous_subtype_val⟩

theorem jet_profile_tendsto (j : P6648.FieldJet) (x : Coord) (N : ℕ) :
    Tendsto (fun n => profileMap (testJet j (mollifier x n)) N)
      atTop (𝓝 (pointJet j x N)) := by
  have he : ∀ n, profileMap (testJet j (mollifier x n)) N =
      multiplier j N * profileMap (mollifier x n) N := by
    intro n
    ext k
    exact testJet_value j (mollifier x n) k
  have hp : pointJet j x N = multiplier j N * pointJet .scalar x N := by
    ext k
    change (P6648.jetMultiplier j k *
      star (P6614.physicalPhase (P6648.onShell k) x))/(P6645.rootEnergy k : ℂ) =
        P6648.jetMultiplier j k *
          ((1 : ℂ)*star (P6614.physicalPhase (P6648.onShell k) x)/(P6645.rootEnergy k : ℂ))
    ring
  simp_rw [he, hp]
  exact tendsto_const_nhds.mul (mollifier_profile_tendsto x N)

theorem squareKernel_continuous (N : ℕ) :
    Continuous (squareKernel : C(Annulus N,ℂ) → C(PairAnnulus N,ℂ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Annulus N,ℂ) × PairAnnulus N =>
    star (p.1 p.2.1)*star (p.1 p.2.2))
  have h1 : Continuous (fun p : C(Annulus N,ℂ) × PairAnnulus N => p.1 p.2.1) :=
    continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
  have h2 : Continuous (fun p : C(Annulus N,ℂ) × PairAnnulus N => p.1 p.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
  exact h1.star.mul h2.star

theorem local_square_of_approx {D : Set Coord} (N : ℕ) (f : ℕ → Test)
    (hf : ∀ᶠ n in atTop, tsupport (f n).value ⊆ D)
    (h : C(Annulus N,ℂ)) (ht : Tendsto (fun n => profileMap (f n) N) atTop (𝓝 h)) :
    squareKernel h ∈ localSquares D N := by
  apply (localSquares_closed D N).mem_of_tendsto
    ((squareKernel_continuous N).continuousAt.tendsto.comp ht)
  filter_upwards [hf] with n hn
  exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨f n,hn,rfl⟩)

theorem local_point_square {D : Set Coord} (hD : IsOpen D) (N : ℕ)
    (j : P6648.FieldJet) (x : Coord) (hx : x ∈ D) :
    squareKernel (pointJet j x N) ∈ localSquares D N := by
  apply local_square_of_approx N (fun n => testJet j (mollifier x n)) _ _
    (jet_profile_tendsto j x N)
  filter_upwards [mollifier_eventually_local hD hx] with n hn
  exact (testJet_support j _).trans hn

theorem local_point_symmetric {D : Set Coord} (hD : IsOpen D) (N : ℕ)
    (j l : P6648.FieldJet) (x : Coord) (hx : x ∈ D) :
    symmetricKernel (pointJet j x N) (pointJet l x N) ∈ localSquares D N := by
  have hs (c : ℝ) : squareKernel (pointJet j x N + c • pointJet l x N) ∈ localSquares D N := by
    let f := fun n => testAdd (testJet j (mollifier x n))
      (testSmul c (testJet l (mollifier x n)))
    have he : (fun n => profileMap (f n) N) = (fun n =>
        profileMap (testJet j (mollifier x n)) N +
          c • profileMap (testJet l (mollifier x n)) N) := by
      funext n
      ext k
      simp (config := {congrConsts := false}) [f, profileMap, realTestValue_add, realTestValue_smul]
    have ht := (jet_profile_tendsto j x N).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul
        (jet_profile_tendsto l x N))
    rw [← he] at ht
    apply local_square_of_approx N f _ _ ht
    filter_upwards [mollifier_eventually_local hD hx] with n hn
    apply (tsupport_add _ _).trans
    apply union_subset
    · exact (testJet_support j _).trans hn
    · exact (tsupport_mul_subset_right).trans ((testJet_support l _).trans hn)
  exact (localSquares D N).smul_mem (1/4 : ℝ)
    ((localSquares D N).sub_mem (by simpa (config := {congrConsts := false}) using hs 1) (by simpa (config := {congrConsts := false}) using hs (-1)))

def lorentzEquiv (L : E4 →L[ℝ] E4) (hL : P6656.Lorentz L) :
    E4 ≃L[ℝ] E4 := by
  have hi : Function.Injective L := by
    intro x y hxy
    ext i
    have hx := hL x (P6656.basis i)
    have hy := hL y (P6656.basis i)
    rw [hxy] at hx
    have he := hx.symm.trans hy
    rw [P6656.eta_basis,P6656.eta_basis] at he
    have hs : P6656.sign i ≠ 0 := by
      unfold P6656.sign
      split_ifs <;> norm_num
    exact mul_left_cancel₀ hs he
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

def spatialPart : E4 →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj i.succ))

/-- Original geometric ball/frame parameters only. No source, metric response,
expected CK value or approximation-error field enters this data. -/
structure Ball where
  parameter : P6674.Family
  future : P6656.FutureLorentz parameter.2
  radius : ℝ
  radius_pos : 0 < radius

def Ball.origin (B : Ball) : Coord := P6674.referenceOrigin B.parameter
def Ball.time (B : Ball) : Coord := P6674.referenceTime B.parameter
def Ball.space (B : Ball) : Space →L[ℝ] Coord := P6674.referenceSpace B.parameter

def Ball.referenceCoordinates (B : Ball) (x : Coord) : E4 :=
  (lorentzEquiv B.parameter.2 B.future.1).symm
    (P6619.chart x-B.parameter.1.2)

def Ball.diamond (B : Ball) : Set Coord :=
  {x | |B.referenceCoordinates x 0|+‖spatialPart (B.referenceCoordinates x)‖ < B.radius}

theorem Ball.diamond_open (B : Ball) : IsOpen B.diamond := by
  apply isOpen_lt _ continuous_const
  unfold Ball.referenceCoordinates
  fun_prop

theorem Ball.referenceCoordinates_spatial (B : Ball) (y : Space) :
    B.referenceCoordinates (B.origin+B.space y) = P6656.euclideanSpatialInsertion y := by
  unfold Ball.referenceCoordinates Ball.origin Ball.space
    P6674.referenceOrigin P6674.referenceSpace
  simp (config := {congrConsts := false}) only [map_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left]
  change (lorentzEquiv B.parameter.2 B.future.1).symm
    (P6619.chart (P6619.chart.symm
      (B.parameter.2 (P6656.euclideanSpatialInsertion y)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (lorentzEquiv B.parameter.2 B.future.1).symm_apply_apply _

theorem Ball.spatial_mem_diamond (B : Ball) (y : Space) (hy : ‖y‖ < B.radius) :
    B.origin+B.space y ∈ B.diamond := by
  change |B.referenceCoordinates (B.origin+B.space y) 0| +
    ‖spatialPart (B.referenceCoordinates (B.origin+B.space y))‖ < _
  rw [B.referenceCoordinates_spatial]
  have he : spatialPart (P6656.euclideanSpatialInsertion y) = y := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).injective
    funext i
    rfl
  rw [he]
  change |(0 : ℝ)|+‖y‖ < B.radius
  simpa (config := {congrConsts := false}) only [abs_zero,zero_add] using hy

def canonicalKernel (N : ℕ) (x : Coord) (a b : P6614.Index) : C(PairAnnulus N,ℂ) :=
  symmetricKernel (pointJet (.first a) x N) (pointJet (.first b) x N) -
    (P6648.eta a b/2) • ∑ c : P6614.Index,
      P6614.sign c • squareKernel (pointJet (.first c) x N)

def contractedKernel (N : ℕ) (x u : Coord) : C(PairAnnulus N,ℂ) :=
  ∑ a : P6614.Index, ∑ b : P6614.Index, (u a*u b) • canonicalKernel N x a b

theorem canonicalKernel_continuous (N : ℕ) (a b : P6614.Index) :
    Continuous (fun x => canonicalKernel N x a b) := by
  have hs := squareKernel_continuous N
  have ha := pointJet_continuous (P6648.FieldJet.first a) N
  have hb := pointJet_continuous (P6648.FieldJet.first b) N
  unfold canonicalKernel symmetricKernel
  refine (continuous_const.smul
    ((hs.comp (ha.add hb)).sub (hs.comp (ha.sub hb)))).sub ?_
  apply continuous_const.smul
  apply continuous_finset_sum
  intro c hc
  exact continuous_const.smul (hs.comp (pointJet_continuous (P6648.FieldJet.first c) N))

theorem canonicalKernel_local {D : Set Coord} (hD : IsOpen D) (N : ℕ)
    (x : Coord) (hx : x ∈ D) (a b : P6614.Index) :
    canonicalKernel N x a b ∈ localSquares D N := by
  apply (localSquares D N).sub_mem (local_point_symmetric hD N _ _ x hx)
  apply (localSquares D N).smul_mem
  apply (localSquares D N).sum_mem
  intro c hc
  exact (localSquares D N).smul_mem _ (local_point_square hD N _ x hx)

theorem contractedKernel_continuous (N : ℕ) (u : Coord) :
    Continuous (fun x => contractedKernel N x u) := by
  apply continuous_finset_sum
  intro a ha
  apply continuous_finset_sum
  intro b hb
  exact continuous_const.smul (canonicalKernel_continuous N a b)

theorem contractedKernel_local {D : Set Coord} (hD : IsOpen D) (N : ℕ)
    (x : Coord) (hx : x ∈ D) (u : Coord) : contractedKernel N x u ∈ localSquares D N := by
  apply (localSquares D N).sum_mem
  intro a ha
  apply (localSquares D N).sum_mem
  intro b hb
  exact (localSquares D N).smul_mem _ (canonicalKernel_local hD N x hx a b)

/-- Generic integration law for a closed REAL submodule. The proof uses
the ordinary convex-average theorem and scalar closure, not an assumed
quadrature-error premise or operator-valued Weyl integral. -/
theorem closedSubmodule_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Submodule ℝ H)
    (hK : IsClosed (K : Set H)) (f : X → H) (hf : Integrable f μ)
    (hm : ∀ᵐ x ∂μ, f x ∈ K) : (∫ x, f x ∂μ) ∈ K := by
  by_cases hμ : μ=0
  · simp (config := {congrConsts := false}) [hμ]
  · letI : NeZero μ := ⟨hμ⟩
    have ha := K.convex.average_mem hK hm hf
    simpa (config := {congrConsts := false}) only [measure_smul_average] using K.smul_mem (μ.real univ) ha

def ballKernel (B : Ball) (N : ℕ) : C(PairAnnulus N,ℂ) :=
  ∫ y in Metric.closedBall (0 : Space) B.radius,
    P6658Source.ballWeight B.radius y • contractedKernel N (B.origin+B.space y) B.time

theorem ballKernel_integrable (B : Ball) (N : ℕ) :
    IntegrableOn (fun y : Space => P6658Source.ballWeight B.radius y •
      contractedKernel N (B.origin+B.space y) B.time)
        (Metric.closedBall 0 B.radius) := by
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply Continuous.continuousOn
  have hw : Continuous (fun y : Space => P6658Source.ballWeight B.radius y) := by
    unfold P6658Source.ballWeight
    fun_prop
  exact hw.smul
    ((contractedKernel_continuous N B.time).comp (continuous_const.add B.space.continuous))

theorem ballKernel_local (B : Ball) (N : ℕ) : ballKernel B N ∈ localSquares B.diamond N := by
  let μ := (volume : Measure Space).restrict (Metric.closedBall 0 B.radius)
  have hvol : (volume : Measure Space) (Metric.closedBall 0 B.radius) < (∞ : ℝ≥0∞) :=
    measure_closedBall_lt_top
  letI : IsFiniteMeasure μ := ⟨by
    simpa (config := {congrConsts := false}) only [μ,Measure.restrict_apply_univ] using hvol⟩
  apply closedSubmodule_integral μ _ (localSquares_closed _ _) _ (ballKernel_integrable B N)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  have hle : ‖y‖ ≤ B.radius := by simpa (config := {congrConsts := false}) only [Metric.mem_closedBall, dist_zero_right] using hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (localSquares B.diamond N).smul_mem _
      (contractedKernel_local B.diamond_open N _ (B.spatial_mem_diamond y hlt) B.time)
  · have hw : P6658Source.ballWeight B.radius y = 0 := by
      simp (config := {congrConsts := false}) [P6658Source.ballWeight, heq]
    simp (config := {congrConsts := false}) [hw]

abbrev LocalTest (D : Set Coord) := {f : Test // tsupport f.value ⊆ D}

def kernelSynthesis (D : Set Coord) (N : ℕ) :
    (LocalTest D →₀ ℝ) →ₗ[ℝ] C(PairAnnulus N,ℂ) :=
  Finsupp.linearCombination ℝ (fun f => squareKernel (profileMap f.1 N))

theorem kernelSynthesis_range (D : Set Coord) (N : ℕ) :
    (LinearMap.range (kernelSynthesis D N)).topologicalClosure = localSquares D N := by
  rw [kernelSynthesis, Finsupp.range_linearCombination]
  congr 1
  congr 1
  ext K
  simp (config := {congrConsts := false}) only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,hf,rfl⟩

theorem exists_finite_local_kernel (B : Ball) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : LocalTest B.diamond →₀ ℝ,
      ‖kernelSynthesis B.diamond N c-ballKernel B N‖ < ε := by
  have hk := ballKernel_local B N
  rw [← kernelSynthesis_range] at hk
  change ballKernel B N ∈ closure (Set.range (kernelSynthesis B.diamond N)) at hk
  obtain ⟨K,⟨c,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hk ε hε
  exact ⟨c, by simpa (config := {congrConsts := false}) only [dist_eq_norm, norm_sub_rev] using he⟩

/-- The actual source-free finite selector. Its existence proof is the
local-kernel closure law above, not a field assuming a CK response. -/
def coefficients (B : Ball) (d : ℕ) : LocalTest B.diamond →₀ ℝ :=
  Classical.choose (exists_finite_local_kernel B d (1/((d : ℝ)+1)) (by positivity))

theorem coefficients_error (B : Ball) (d : ℕ) :
    ‖kernelSynthesis B.diamond d (coefficients B d)-ballKernel B d‖ < 1/((d : ℝ)+1) :=
  Classical.choose_spec (exists_finite_local_kernel B d (1/((d : ℝ)+1)) (by positivity))

open ActualSourcePairKernel

theorem source_integrable (s : P6614.SpinTwoSource) :
    Integrable (P6645.weightedSource s) pairMeasure := by
  let R := (P6648.sourceAnnulus s : ℝ)+1
  let K := Metric.closedBall (0 : Space) R ×ˢ Metric.closedBall (0 : Space) R
  have hK : MeasurableSet K := measurableSet_closedBall.prod measurableSet_closedBall
  letI : IsFiniteMeasure (pairMeasure.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    unfold pairMeasure
    dsimp [K]
    rw [Measure.prod_prod]
    have hb : momentumMeasure (Metric.closedBall (0 : Space) R) < (∞ : ℝ≥0∞) := by
      simpa (config := {congrConsts := false}) only [ActualPhysicalModeCompression.cutBall, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        using ActualPhysicalModeCompression.cutBall_finite (R/2)
    exact ENNReal.mul_lt_top hb hb
  have hi : IntegrableOn (P6645.weightedSource s) K pairMeasure :=
    MemLp.integrable (by norm_num) ((P6645.weightedSource_memLp s).restrict K)
  have he : K.indicator (P6645.weightedSource s) = P6645.weightedSource s := by
    funext kp
    by_cases hz : P6645.weightedSource s kp=0
    · simp (config := {congrConsts := false}) [hz]
    · have hs := P6648.sourceAnnulus_support s kp hz
      have hk : kp∈K := by
        simpa (config := {congrConsts := false}) [K, R, Metric.mem_closedBall, dist_zero_right] using And.intro hs.1.2 hs.2.2
      exact Set.indicator_of_mem hk _
  rw [← he]
  exact (integrable_indicator_iff hK).mpr hi

def sourceL1 (s : P6614.SpinTwoSource) : ℝ := ∫ kp, ‖P6645.weightedSource s kp‖ ∂pairMeasure

theorem sourceL1_nonneg (s : P6614.SpinTwoSource) : 0 ≤ sourceL1 s :=
  integral_nonneg (fun _ => norm_nonneg _)

def extendKernel (N : ℕ) (K : C(PairAnnulus N,ℂ)) (kp : Space × Space) : ℂ :=
  if h : kp.1 ∈ P6648.annulus N ∧ kp.2 ∈ P6648.annulus N then
    K (⟨kp.1,h.1⟩,⟨kp.2,h.2⟩) else 0

theorem extendKernel_measurable (N : ℕ) (K : C(PairAnnulus N,ℂ)) :
    Measurable (extendKernel N K) := by
  have hm : MeasurableSet (P6648.annulus N ×ˢ P6648.annulus N) := by
    apply MeasurableSet.prod <;>
      exact ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
  have hfst : Measurable (fun kp :
      {kp : Space × Space | kp.1 ∈ P6648.annulus N ∧ kp.2 ∈ P6648.annulus N} =>
        (⟨kp.1.1,kp.2.1⟩ : Annulus N)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hsnd : Measurable (fun kp :
      {kp : Space × Space | kp.1 ∈ P6648.annulus N ∧ kp.2 ∈ P6648.annulus N} =>
        (⟨kp.1.2,kp.2.2⟩ : Annulus N)) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hf : Measurable (fun kp :
      {kp : Space × Space | kp.1 ∈ P6648.annulus N ∧ kp.2 ∈ P6648.annulus N} =>
        K (⟨kp.1.1,kp.2.1⟩,⟨kp.1.2,kp.2.2⟩)) :=
    K.continuous.measurable.comp (hfst.prodMk hsnd)
  unfold extendKernel
  exact hf.dite measurable_const hm

theorem extendKernel_norm (N : ℕ) (K : C(PairAnnulus N,ℂ)) (kp : Space × Space) :
    ‖extendKernel N K kp‖ ≤ ‖K‖ := by
  unfold extendKernel
  split_ifs with h
  · exact ContinuousMap.norm_coe_le_norm K _
  · simp (config := {congrConsts := false}) only [norm_zero]
    exact norm_nonneg K

theorem kernel_source_integrable (s : P6614.SpinTwoSource) (N : ℕ)
    (K : C(PairAnnulus N,ℂ)) :
    Integrable (fun kp => extendKernel N K kp*P6645.weightedSource s kp) pairMeasure := by
  apply ((source_integrable s).norm.const_mul ‖K‖).mono'
    (((extendKernel_measurable N K).mul (P6645.weightedSource_continuous s).measurable).aestronglyMeasurable)
  filter_upwards with kp
  simpa (config := {congrConsts := false}) only [norm_mul] using mul_le_mul_of_nonneg_right
    (extendKernel_norm N K kp) (norm_nonneg (P6645.weightedSource s kp))

def sourcePairLinear (s : P6614.SpinTwoSource) (N : ℕ) : C(PairAnnulus N,ℂ) →ₗ[ℝ] ℂ where
  toFun K := ∫ kp, extendKernel N K kp*P6645.weightedSource s kp ∂pairMeasure
  map_add' K L := by
    have he : ∀ kp, extendKernel N (K+L) kp = extendKernel N K kp+extendKernel N L kp := by
      intro kp; unfold extendKernel; split_ifs <;> simp (config := {congrConsts := false})
    simp_rw [he, add_mul]
    exact integral_add (kernel_source_integrable s N K) (kernel_source_integrable s N L)
  map_smul' c K := by
    have he : ∀ kp, extendKernel N (c • K) kp = c • extendKernel N K kp := by
      intro kp; unfold extendKernel; split_ifs <;> simp (config := {congrConsts := false})
    simp_rw [he, smul_mul_assoc, integral_smul]
    all_goals rfl

theorem sourcePairLinear_bound (s : P6614.SpinTwoSource) (N : ℕ)
    (K : C(PairAnnulus N,ℂ)) : ‖sourcePairLinear s N K‖ ≤ sourceL1 s*‖K‖ := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ kp, ‖K‖*‖P6645.weightedSource s kp‖ ∂pairMeasure := by
      apply integral_mono (kernel_source_integrable s N K).norm
        ((source_integrable s).norm.const_mul ‖K‖)
      intro kp
      change ‖extendKernel N K kp*P6645.weightedSource s kp‖ ≤
        ‖K‖*‖P6645.weightedSource s kp‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (extendKernel_norm N K kp) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; unfold sourceL1; ring

def sourcePair (s : P6614.SpinTwoSource) (N : ℕ) : C(PairAnnulus N,ℂ) →L[ℝ] ℂ :=
  (sourcePairLinear s N).mkContinuous (sourceL1 s) (sourcePairLinear_bound s N)

theorem sourcePair_bound (s : P6614.SpinTwoSource) (N : ℕ) (K : C(PairAnnulus N,ℂ)) :
    ‖sourcePair s N K‖ ≤ sourceL1 s*‖K‖ := sourcePairLinear_bound s N K

private theorem annihilate_zero (h : OneParticle) (v : symmetricPower 0) :
    annihilateFinite h (DFinsupp.single 0 v) = 0 := by
  simp (config := {congrConsts := false}) [annihilateFinite, lowerDegree, DFinsupp.lsum_single]
private theorem annihilate_succ (h : OneParticle) (n : ℕ) (v : symmetricPower (n+1)) :
    annihilateFinite h (DFinsupp.single (n+1) v) =
      DFinsupp.single n (annihilateDegree n h v) := by
  simp (config := {congrConsts := false}) only [annihilateFinite, DFinsupp.lsum_single, lowerDegree,
    LinearMap.comp_apply, DFinsupp.lsingle_apply, ContinuousLinearMap.coe_coe]

theorem wick_cross_kernel (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (f g : OneParticle) :
    P6648.wickQuadratic hbar f g P6648.vacuumFinite (P6648.sourceFinite s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) * ∫ kp,
        star (g kp.1)*star (f kp.2)*P6645.weightedSource s kp ∂pairMeasure := by
  have hc : P6648.wickQuadratic hbar f g P6648.vacuumFinite (P6648.sourceFinite s) =
      (hbar : ℂ)*inner ℂ P6645.vacuumDegree
        (annihilateDegree 0 f (annihilateDegree 1 g (P6645.sourceDegreeTwo s))) := by
    simp (config := {congrConsts := false}) only [P6648.wickQuadratic, P6648.field_normalization hbar hhbar,
      P6648.vacuumFinite, P6648.sourceFinite, annihilate_zero, annihilate_succ,
      map_zero, finiteEmbedding, DFinsupp.lsum_single, lp.lsingle_apply,
      lp.inner_single_left, lp.single_apply, Pi.single_eq_same,
      inner_zero_left, inner_zero_right, add_zero]
  rw [hc, P6645.sourceDegreeTwo_vacuum_contraction]
  push_cast
  ring

/-- Actual source-supported agreement law; the profile-agreement hypotheses
are instantiated below both for local tests and for the accepted proof-only
point cutoffs. They never supply a desired slope or final CK limit. -/
theorem wick_cross_annulus (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N)
    (f g : OneParticle) (F G : C(Annulus N,ℂ))
    (hf : ∀ᵐ k ∂momentumMeasure, ∀ hk : k∈P6648.annulus N, f k=F ⟨k,hk⟩)
    (hg : ∀ᵐ k ∂momentumMeasure, ∀ hk : k∈P6648.annulus N, g k=G ⟨k,hk⟩) :
    P6648.wickQuadratic hbar f g P6648.vacuumFinite (P6648.sourceFinite s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) * sourcePair s N (symmetricKernel F G) := by
  have he (f g : OneParticle) (F G : C(Annulus N,ℂ))
      (hf : ∀ᵐ k ∂momentumMeasure, ∀ hk : k∈P6648.annulus N, f k=F ⟨k,hk⟩)
      (hg : ∀ᵐ k ∂momentumMeasure, ∀ hk : k∈P6648.annulus N, g k=G ⟨k,hk⟩) :
      (∫ kp, star (g kp.1)*star (f kp.2)*P6645.weightedSource s kp ∂pairMeasure) =
        sourcePair s N
          ⟨fun kp => star (G kp.1)*star (F kp.2), by fun_prop⟩ := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := momentumMeasure)
      (ν := momentumMeasure)).ae hg,
      (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure)
        (ν := momentumMeasure)).ae hf] with kp hg0 hf0
    by_cases hz : P6645.weightedSource s kp=0
    · simp (config := {congrConsts := false}) [hz]
    · have hs := P6716.source_support_in_later_annulus s N hN kp hz
      simp (config := {congrConsts := false}) only [sourcePair, sourcePairLinear, LinearMap.mkContinuous_apply,
        extendKernel, dif_pos hs, hf0 hs.2, hg0 hs.1, ContinuousMap.coe_mk]
  have hf0 := wick_cross_kernel hbar hhbar s f g
  have hg0 := wick_cross_kernel hbar hhbar s g f
  rw [he f g F G hf hg] at hf0
  rw [he g f G F hg hf] at hg0
  have hp : symmetricKernel F G =
      (1/2 : ℝ) • (⟨fun kp => star (G kp.1)*star (F kp.2), by fun_prop⟩ +
        ⟨fun kp => star (F kp.1)*star (G kp.2), by fun_prop⟩) := by
    ext kp
    rw [symmetricKernel_apply]
    simp (config := {congrConsts := false})
    ring
  rw [hp, map_smul, map_add]
  have hs := P6648.wickQuadratic_symmetric hbar f g P6648.vacuumFinite (P6648.sourceFinite s)
  rw [hf0, hg0] at hs
  simp (config := {congrConsts := false}) only [Complex.real_smul]
  push_cast
  rw [hf0]
  push_cast at hs ⊢
  linear_combination (norm := ring_nf) (1/2 : ℂ)*hs

theorem symmetricKernel_self {N : ℕ} (F : C(Annulus N,ℂ)) :
    symmetricKernel F F = squareKernel F := by
  ext kp
  rw [symmetricKernel_apply]
  simp (config := {congrConsts := false}) [squareKernel]

theorem local_test_wick_kernel (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N) (f : Test) :
    P6648.wickQuadratic hbar (profile f) (profile f)
      P6648.vacuumFinite (P6648.sourceFinite s) =
        ((Real.sqrt 2*hbar : ℝ) : ℂ)*sourcePair s N (squareKernel (profileMap f N)) := by
  have hf : ∀ᵐ k ∂momentumMeasure, ∀ hk : k∈P6648.annulus N,
      profile f k=profileMap f N ⟨k,hk⟩ := by
    filter_upwards [profile_ae f] with k hk
    intro h
    exact hk
  simpa (config := {congrConsts := false}) only [symmetricKernel_self] using wick_cross_annulus hbar hhbar s N hN
    (profile f) (profile f) (profileMap f N) (profileMap f N) hf hf

theorem point_wick_kernel (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N)
    (j l : P6648.FieldJet) (x : Coord) :
    P6648.wickForm hbar j l x P6648.vacuumDomain (P6648.sourceDomain s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ)*sourcePair s N
        (symmetricKernel (pointJet j x N) (pointJet l x N)) := by
  have hv : P6648.localized (P6648.annulus N) P6648.vacuumFinite := by
    intro f g hfg
    simp (config := {congrConsts := false}) [P6648.vacuumFinite, annihilate_zero]
  have hs := P6648.localized_mono (P6648.annulus_mono hN) (P6648.sourceFinite_localized s)
  rw [P6648.wickForm_eq_cutoff hbar j l P6648.vacuumDomain (P6648.sourceDomain s) hv hs x]
  change P6648.wickQuadratic hbar (P6648.cutoffTest j N x) (P6648.cutoffTest l N x)
    P6648.vacuumFinite (P6648.sourceFinite s) = _
  apply wick_cross_annulus hbar hhbar s N hN
  · filter_upwards [P6648.cutoffTest_ae j N x] with k hk
    intro ha
    simpa (config := {congrConsts := false}) only [Set.indicator_of_mem ha] using hk
  · filter_upwards [P6648.cutoffTest_ae l N x] with k hk
    intro ha
    simpa (config := {congrConsts := false}) only [Set.indicator_of_mem ha] using hk

theorem canonicalForm_kernel (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N)
    (x : Coord) (a b : P6614.Index) :
    P6648.canonicalForm hbar a b x P6648.vacuumDomain (P6648.sourceDomain s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ)*sourcePair s N (canonicalKernel N x a b) := by
  have hw := P6648.wickForm_symmetric hbar (.first a) (.first b) x
    P6648.vacuumDomain (P6648.sourceDomain s)
  unfold P6648.canonicalForm
  rw [← hw]
  simp_rw [point_wick_kernel hbar hhbar s N hN]
  simp (config := {congrConsts := false}) only [canonicalKernel, map_sub, map_smul, map_sum,
    symmetricKernel_self, Complex.real_smul]
  push_cast
  ring_nf
  congr 1
  simp (config := {congrConsts := false}) only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def sourceResponse (s : P6614.SpinTwoSource) (hbar : ℝ) (N : ℕ) :
    C(PairAnnulus N,ℂ) →L[ℝ] ℝ :=
  (2*Real.sqrt 2*hbar) • (Complex.reCLM.comp (sourcePair s N))

theorem sourceResponse_bound (s : P6614.SpinTwoSource) (hbar : ℝ) (hhbar : 0 < hbar)
    (N : ℕ) (K : C(PairAnnulus N,ℂ)) :
    |sourceResponse s hbar N K| ≤ (2*Real.sqrt 2*hbar*sourceL1 s)*‖K‖ := by
  change |(2*Real.sqrt 2*hbar)*(sourcePair s N K).re| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt 2*hbar)]
  exact (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (sourcePair_bound s N K))
      (by positivity)).trans_eq (by ring)

theorem canonical_stress_return (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N)
    (x : Coord) (a b : P6614.Index) :
    sourceResponse s hbar N (canonicalKernel N x a b) = P6614.stress s hbar x a b := by
  have hs : 2*(P6648.canonicalForm hbar a b x
      P6648.vacuumDomain (P6648.sourceDomain s)).re = P6614.stress s hbar x a b :=
    P6648.variationDensity_eq_stress hbar hhbar s x a b
  rw [canonicalForm_kernel hbar hhbar s N hN] at hs
  simpa (config := {congrConsts := false}) only [sourceResponse, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc] using hs

theorem contracted_stress_return (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N)
    (x u : Coord) : sourceResponse s hbar N (contractedKernel N x u) =
      Matrix.toBilin' (P6614.stress s hbar x) u u := by
  simp (config := {congrConsts := false}) only [contractedKernel, map_sum, map_smul, smul_eq_mul,
    canonical_stress_return hbar hhbar s N hN,
    Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- This is exactly the ORIGINAL integral, not a newly named CK surrogate.
P6648's accepted scalar/improvement-zero law identifies the canonical cross
with the complete improved-stress first jet on this declared source class. -/
theorem literal_ck_return (B : Ball) (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N) :
    sourceResponse s hbar N (ballKernel B N) =
      P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius := by
  rw [ballKernel, ← (sourceResponse s hbar N).integral_comp_comm (ballKernel_integrable B N)]
  unfold P6658Source.ckEnergy
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul, smul_eq_mul, contracted_stress_return hbar hhbar s N hN]

structure SquareTerm (D : Set Coord) where
  test : LocalTest D
  coefficient : ℝ

def terms (B : Ball) (d : ℕ) : List (SquareTerm B.diamond) :=
  (coefficients B d).support.toList.map
    (fun f => ⟨f, coefficients B d f⟩)

def budgetTerms {D : Set Coord} (qs : List (SquareTerm D)) : List P6716.QuadraticTerm :=
  qs.map (fun q => ⟨q.coefficient, profile q.test.1, profile q.test.1⟩)

def momentBudget {D : Set Coord} (qs : List (SquareTerm D)) : ℝ :=
  (qs.map (fun q => |q.coefficient| * ‖profile q.test.1‖^4)).sum

theorem momentBudget_nonneg {D : Set Coord} (qs : List (SquareTerm D)) : 0 ≤ momentBudget qs := by
  induction qs with
  | nil => simp (config := {congrConsts := false}) [momentBudget]
  | cons q qs ih => simp (config := {congrConsts := false}) only [momentBudget, List.map_cons, List.sum_cons] at *; positivity

theorem momentBudget_le_fourthBudget {D : Set Coord} (qs : List (SquareTerm D)) :
    momentBudget qs ≤ P6716.fourthBudget (budgetTerms qs) := by
  induction qs with
  | nil => simp (config := {congrConsts := false}) [momentBudget, budgetTerms, P6716.fourthBudget]
  | cons q qs ih =>
    simp (config := {congrConsts := false}) only [momentBudget, budgetTerms, List.map_cons, List.sum_cons,
      P6716.fourthBudget] at *
    have hn : ‖profile q.test.1+profile q.test.1‖ = 2*‖profile q.test.1‖ := by
      rw [← two_smul ℂ (profile q.test.1), norm_smul]
      norm_num
    rw [hn]
    simp (config := {congrConsts := false}) only [sub_self, norm_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero]
    nlinarith only [ih,mul_nonneg (abs_nonneg q.coefficient) (pow_nonneg (norm_nonneg (profile q.test.1)) 4)]

def step (B : Ball) (hbar : ℝ) (d : ℕ) : ℝ :=
  P6716.differenceStep hbar d (budgetTerms (terms B d))

theorem step_pos (B : Ball) (hbar : ℝ) (d : ℕ) : 0 < step B hbar d :=
  P6716.differenceStep_pos hbar d _

def rawSquarePacket {D : Set Coord} (hbar a : ℝ) (qs : List (SquareTerm D)) : Observable :=
  (qs.map (fun q => (q.coefficient : ℂ) •
    P6716.squareDifference hbar a (profile q.test.1))).sum

theorem rawSquarePacket_selfAdjoint {D : Set Coord} (hbar a : ℝ) (qs : List (SquareTerm D)) :
    IsSelfAdjoint (rawSquarePacket hbar a qs) := by
  induction qs with
  | nil =>
    simpa (config := {congrConsts := false}) only [rawSquarePacket,List.map_nil,List.sum_nil] using
      (IsSelfAdjoint.zero Observable)
  | cons q qs ih =>
    change IsSelfAdjoint ((q.coefficient : ℂ) •
      P6716.squareDifference hbar a (profile q.test.1) + rawSquarePacket hbar a qs)
    have hc : IsSelfAdjoint (q.coefficient : ℂ) := by
      simp (config := {congrConsts := false}) only [isSelfAdjoint_iff,Complex.star_def,Complex.conj_ofReal]
    exact (hc.smul (P6716.squareDifference_selfAdjoint hbar a (profile q.test.1))).add ih

def kappa (hbar : ℝ) : ℝ := Real.pi/(hbar*Real.log 3)

def actualObservable (B : Ball) (hbar : ℝ) (d : ℕ) : Observable :=
  (kappa hbar : ℂ) • P6716.center (rawSquarePacket hbar (step B hbar d) (terms B d))

theorem actualObservable_selfAdjoint (B : Ball) (hbar : ℝ) (d : ℕ) :
    IsSelfAdjoint (actualObservable B hbar d) := by
  have hc : IsSelfAdjoint (kappa hbar : ℂ) := by
    simp (config := {congrConsts := false}) only [isSelfAdjoint_iff,Complex.star_def,Complex.conj_ofReal]
  exact hc.smul (P6716.center_selfAdjoint _
    (rawSquarePacket_selfAdjoint hbar (step B hbar d) (terms B d)))

theorem actualObservable_vacuum (B : Ball) (hbar : ℝ) (d : ℕ) :
    inner ℂ P6648.vacuumFock (actualObservable B hbar d P6648.vacuumFock) = 0 := by
  simp (config := {congrConsts := false}) only [actualObservable, ContinuousLinearMap.smul_apply, inner_smul_right,
    P6716.center_vacuum _ (rawSquarePacket_selfAdjoint _ _ _), mul_zero]

def regionalAlgebra (hbar : ℝ) (D : Set Coord) : StarSubalgebra ℂ Observable :=
  StarAlgebra.adjoin ℂ {A | ∃ f : LocalTest D, ∃ a : ℝ, A=P6716.weyl hbar a (profile f.1)}

theorem squareDifference_regional (hbar a : ℝ) {D : Set Coord} (f : LocalTest D) :
    P6716.squareDifference hbar a (profile f.1) ∈ regionalAlgebra hbar D := by
  have hw : P6716.weyl hbar a (profile f.1) ∈ regionalAlgebra hbar D :=
    StarAlgebra.mem_adjoin_of_mem (R := ℂ) ⟨f,a,rfl⟩
  have hs : (P6716.weyl hbar a (profile f.1)).adjoint ∈ regionalAlgebra hbar D :=
    star_mem hw
  exact (regionalAlgebra hbar D).smul_mem
    ((regionalAlgebra hbar D).sub_mem
      ((regionalAlgebra hbar D).sub_mem ((regionalAlgebra hbar D).smul_mem
        (regionalAlgebra hbar D).one_mem (2 : ℂ)) hw) hs) (1/a^2 : ℂ)

theorem actualObservable_regional (B : Ball) (hbar : ℝ) (d : ℕ) :
    actualObservable B hbar d ∈ regionalAlgebra hbar B.diamond := by
  have hr : rawSquarePacket hbar (step B hbar d) (terms B d) ∈ regionalAlgebra hbar B.diamond := by
    apply (regionalAlgebra hbar B.diamond).list_sum_mem
    intro A hA
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hA
    exact (regionalAlgebra hbar B.diamond).smul_mem
      (squareDifference_regional _ _ q.test) (q.coefficient : ℂ)
  apply (regionalAlgebra hbar B.diamond).smul_mem
  apply (regionalAlgebra hbar B.diamond).sub_mem hr
  exact (regionalAlgebra hbar B.diamond).smul_mem
    (regionalAlgebra hbar B.diamond).one_mem _

def sourceMoment (A : Observable) (s : P6614.SpinTwoSource) (e : ℝ) : ℝ :=
  (inner ℂ (P6648.stateFock s e) (A (P6648.stateFock s e))).re

def sourceSlope (A : Observable) (s : P6614.SpinTwoSource) : ℝ :=
  2*(inner ℂ P6648.vacuumFock (A (P6648.sourceFock s))).re

theorem actual_source_derivative (A : Observable) (hA : IsSelfAdjoint A)
    (s : P6614.SpinTwoSource) : HasDerivAt (sourceMoment A s) (sourceSlope A s) 0 := by
  have hψ := P6648.stateFock_first_jet s
  have hAψ := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hψ
  have hi := hψ.inner ℂ hAψ
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  have he : P6648.stateFock s 0 = P6648.vacuumFock := by
    simp (config := {congrConsts := false}) [P6648.stateFock, P6648.normalization]
  have hc : (inner ℂ (P6648.sourceFock s) (A P6648.vacuumFock)).re =
      (inner ℂ P6648.vacuumFock (A (P6648.sourceFock s))).re := by
    have hs : inner ℂ (A (P6648.sourceFock s)) P6648.vacuumFock =
        inner ℂ (P6648.sourceFock s) (A P6648.vacuumFock) :=
      hA.isSymmetric (P6648.sourceFock s) P6648.vacuumFock
    rw [← hs]
    exact inner_re_symm (𝕜 := ℂ) (A (P6648.sourceFock s)) P6648.vacuumFock
  change HasDerivAt (sourceMoment A s)
    ((inner ℂ (P6648.stateFock s 0) (A (P6648.sourceFock s))).re+
      (inner ℂ (P6648.sourceFock s) (A (P6648.stateFock s 0))).re) 0 at hr
  rw [he,hc] at hr
  simpa (config := {congrConsts := false}) only [sourceSlope,two_mul] using hr

def idealCross {D : Set Coord} (hbar : ℝ) (qs : List (SquareTerm D))
    (s : P6614.SpinTwoSource) : ℂ :=
  (qs.map (fun q => (q.coefficient : ℂ)*P6648.wickQuadratic hbar
    (profile q.test.1) (profile q.test.1) P6648.vacuumFinite (P6648.sourceFinite s))).sum

def idealSlope {D : Set Coord} (hbar : ℝ) (qs : List (SquareTerm D))
    (s : P6614.SpinTwoSource) : ℝ := 2*(idealCross hbar qs s).re

def finiteKernel {D : Set Coord} (qs : List (SquareTerm D)) (N : ℕ) : C(PairAnnulus N,ℂ) :=
  (qs.map (fun q => q.coefficient • squareKernel (profileMap q.test.1 N))).sum

theorem terms_finiteKernel (B : Ball) (d : ℕ) :
    finiteKernel (terms B d) d = kernelSynthesis B.diamond d (coefficients B d) := by
  simp (config := {congrConsts := false}) only [finiteKernel, terms, List.map_map, Function.comp_def,
    kernelSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_map_toList]

theorem idealSlope_kernel {D : Set Coord} (hbar : ℝ) (hhbar : 0 < hbar)
    (qs : List (SquareTerm D)) (s : P6614.SpinTwoSource)
    (N : ℕ) (hN : P6648.sourceAnnulus s ≤ N) :
    idealSlope hbar qs s = sourceResponse s hbar N (finiteKernel qs N) := by
  induction qs with
  | nil => simp (config := {congrConsts := false}) [idealSlope, idealCross, finiteKernel, sourceResponse]
  | cons q qs ih =>
    have hw := local_test_wick_kernel hbar hhbar s N hN q.test.1
    simp (config := {congrConsts := false}) only [idealSlope, idealCross, finiteKernel, List.map_cons, List.sum_cons,
      Complex.add_re, map_add, map_smul, smul_eq_mul] at *
    rw [hw]
    simp (config := {congrConsts := false}) only [sourceResponse, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_mul,smul_eq_mul] at *
    push_cast at *
    simp (config := {congrConsts := false}) only [Complex.mul_im,Complex.ofReal_im,
      zero_mul,mul_zero,add_zero,sub_zero] at *
    nlinarith only [ih]

theorem packet_cross_error {D : Set Coord} (hbar a : ℝ) (hhbar : 0 < hbar) (ha : a ≠ 0)
    (qs : List (SquareTerm D)) (s : P6614.SpinTwoSource) :
    ‖inner ℂ P6648.vacuumFock
      (P6716.center (rawSquarePacket hbar a qs) (P6648.sourceFock s)) -
        idealCross hbar qs s‖ ≤
          (Real.sqrt 2/2)*hbar^2*a^2*momentBudget qs := by
  induction qs with
  | nil => simp (config := {congrConsts := false}) [rawSquarePacket, P6716.center, P6716.vacuumValue, idealCross, momentBudget]
  | cons q qs ih =>
    let X := inner ℂ P6648.vacuumFock
      (P6716.center (P6716.squareDifference hbar a (profile q.test.1))
        (P6648.sourceFock s)) - P6648.wickQuadratic hbar (profile q.test.1)
          (profile q.test.1) P6648.vacuumFinite (P6648.sourceFinite s)
    let Y := inner ℂ P6648.vacuumFock
      (P6716.center (rawSquarePacket hbar a qs) (P6648.sourceFock s))-idealCross hbar qs s
    have he : inner ℂ P6648.vacuumFock
        (P6716.center (rawSquarePacket hbar a (q::qs)) (P6648.sourceFock s)) -
          idealCross hbar (q::qs) s = (q.coefficient : ℂ)*X+Y := by
      simp (config := {congrConsts := false}) only [X,Y, P6716.center_vacuum_source, rawSquarePacket,
        List.map_cons,List.sum_cons,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,inner_add_right,inner_smul_right,
        idealCross]
      ring
    rw [he]
    calc
      _ ≤ ‖(q.coefficient : ℂ)*X‖+‖Y‖ := norm_add_le _ _
      _ = |q.coefficient| *‖X‖+‖Y‖ := by simp (config := {congrConsts := false}) [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ |q.coefficient| *((Real.sqrt 2/2)*hbar^2*a^2*‖profile q.test.1‖^4) +
          (Real.sqrt 2/2)*hbar^2*a^2*momentBudget qs := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (P6716.squareDifference_actual_wick_error hbar a hhbar ha (profile q.test.1) s)
            (abs_nonneg _)) ih
      _ = _ := by simp (config := {congrConsts := false}) only [momentBudget,List.map_cons,List.sum_cons];ring

theorem packet_slope_error {D : Set Coord} (hbar a : ℝ) (hhbar : 0 < hbar) (ha : a ≠ 0)
    (qs : List (SquareTerm D)) (s : P6614.SpinTwoSource) :
    |sourceSlope (P6716.center (rawSquarePacket hbar a qs)) s-idealSlope hbar qs s| ≤
      Real.sqrt 2*hbar^2*a^2*momentBudget qs := by
  have he : sourceSlope (P6716.center (rawSquarePacket hbar a qs)) s-idealSlope hbar qs s =
      2*(inner ℂ P6648.vacuumFock
        (P6716.center (rawSquarePacket hbar a qs) (P6648.sourceFock s))-idealCross hbar qs s).re := by
    simp (config := {congrConsts := false}) [sourceSlope,idealSlope,Complex.sub_re];ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (packet_cross_error hbar a hhbar ha qs s)) (by norm_num)).trans_eq (by ring)

theorem source_free_step_bound (hbar t V W : ℝ) (ht : 0<t) (hV : 0≤V) (hW : V≤W) :
    hbar^2*(1/(t*(1+|hbar|)*(1+W)))^2*V ≤ 1/t^2 := by
  have hW0 : 0≤W := hV.trans hW
  have hh : hbar^2 ≤ (1+|hbar|)^2 := by nlinarith only [sq_abs hbar,abs_nonneg hbar]
  have hv : V ≤ (1+W)^2 := by nlinarith only [hW,hW0]
  have hi : hbar^2*V ≤ (1+|hbar|)^2*(1+W)^2 :=
    mul_le_mul hh hv hV (by positivity)
  calc
    _ = (hbar^2*V)/(t^2*((1+|hbar|)^2*(1+W)^2)) := by field_simp <;> ring
    _ ≤ ((1+|hbar|)^2*(1+W)^2)/(t^2*((1+|hbar|)^2*(1+W)^2)) :=
      div_le_div_of_nonneg_right hi (by positivity)
    _ = 1/t^2 := by field_simp <;> ring

theorem actual_step_slope_error (B : Ball) (hbar : ℝ) (hhbar : 0<hbar)
    (d : ℕ) (s : P6614.SpinTwoSource) :
    |sourceSlope (P6716.center (rawSquarePacket hbar (step B hbar d) (terms B d))) s-
      idealSlope hbar (terms B d) s| ≤ Real.sqrt 2/((d : ℝ)+1)^2 := by
  have hb := source_free_step_bound hbar ((d : ℝ)+1)
    (momentBudget (terms B d)) (P6716.fourthBudget (budgetTerms (terms B d)))
    (by positivity) (momentBudget_nonneg _) (momentBudget_le_fourthBudget _)
  apply (packet_slope_error hbar (step B hbar d) hhbar (step_pos B hbar d).ne' _ s).trans
  have hm := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)
  dsimp only [step]
  delta P6716.differenceStep
  simpa (config := {congrConsts := false}) only [div_eq_mul_inv,mul_assoc,one_mul,mul_one] using hm

theorem idealSlope_ck_error (B : Ball) (hbar : ℝ) (hhbar : 0<hbar)
    (s : P6614.SpinTwoSource) (d : ℕ) (hd : P6648.sourceAnnulus s≤d) :
    |idealSlope hbar (terms B d) s-
      P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius| ≤
        (2*Real.sqrt 2*hbar*sourceL1 s)/((d : ℝ)+1) := by
  rw [idealSlope_kernel hbar hhbar _ s d hd,terms_finiteKernel,
    ← literal_ck_return B hbar hhbar s d hd,← map_sub]
  apply (sourceResponse_bound s hbar hhbar d _).trans
  have hc : 0≤2*Real.sqrt 2*hbar*sourceL1 s := by
    exact mul_nonneg (by positivity) (sourceL1_nonneg s)
  exact (mul_le_mul_of_nonneg_left (coefficients_error B d).le hc).trans_eq (by ring)

theorem actual_ck_error (B : Ball) (hbar : ℝ) (hhbar : 0<hbar)
    (s : P6614.SpinTwoSource) (d : ℕ) (hd : P6648.sourceAnnulus s≤d) :
    |sourceSlope (actualObservable B hbar d) s-
      kappa hbar*P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius| ≤
        |kappa hbar| *(Real.sqrt 2/((d : ℝ)+1)^2 +
          (2*Real.sqrt 2*hbar*sourceL1 s)/((d : ℝ)+1)) := by
  have he : sourceSlope (actualObservable B hbar d) s =
      kappa hbar*sourceSlope (P6716.center
        (rawSquarePacket hbar (step B hbar d) (terms B d))) s := by
    simp (config := {congrConsts := false}) only [actualObservable,sourceSlope,ContinuousLinearMap.smul_apply,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  rw [he,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub_le _ (idealSlope hbar (terms B d) s) _).trans
    (add_le_add (actual_step_slope_error B hbar hhbar d s)
      (idealSlope_ck_error B hbar hhbar s d hd))

/-- FULL actual same-Fock physical source-slope return at the unchanged
original flat-reference first-order scope. No target convergence is an input. -/
theorem actual_ck_tendsto (B : Ball) (hbar : ℝ) (hhbar : 0<hbar)
    (s : P6614.SpinTwoSource) :
    Tendsto (fun d => sourceSlope (actualObservable B hbar d) s) atTop
      (𝓝 ((Real.pi/(hbar*Real.log 3))*
        P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  have ht : Tendsto (fun d : ℕ => 1/((d : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun d : ℕ => |kappa hbar| *(Real.sqrt 2/((d : ℝ)+1)^2 +
      (2*Real.sqrt 2*hbar*sourceL1 s)/((d : ℝ)+1))) atTop (𝓝 0) := by
    convert ((ht.pow 2).const_mul (Real.sqrt 2) |>.add
      (ht.const_mul (2*Real.sqrt 2*hbar*sourceL1 s))).const_mul |kappa hbar| using 1
    · funext d
      have hd : (d : ℝ)+1 ≠ 0 := by positivity
      field_simp [hd]
      <;> ring
    · simp (config := {congrConsts := false})
  have hz := squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (show ∀ᶠ d : ℕ in atTop,
      |sourceSlope (actualObservable B hbar d) s-kappa hbar*
        P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius| ≤
          |kappa hbar| *(Real.sqrt 2/((d : ℝ)+1)^2 +
            (2*Real.sqrt 2*hbar*sourceL1 s)/((d : ℝ)+1)) from by
      filter_upwards [eventually_ge_atTop (P6648.sourceAnnulus s)] with d hd
      exact actual_ck_error B hbar hhbar s d hd) hb
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,kappa] using hz

theorem actualObservable_source_derivative (B : Ball) (hbar : ℝ) (d : ℕ)
    (s : P6614.SpinTwoSource) :
    HasDerivAt (fun e => (inner ℂ (P6648.stateFock s e)
      (actualObservable B hbar d (P6648.stateFock s e))).re)
        (sourceSlope (actualObservable B hbar d) s) 0 :=
  actual_source_derivative _ (actualObservable_selfAdjoint B hbar d) s

theorem constructed_physical_family (B : Ball) (hbar : ℝ) (hhbar : 0<hbar) :
    ∃ A : ℕ → Observable,
      (∀ d, IsSelfAdjoint (A d)) ∧
      (∀ d, inner ℂ P6648.vacuumFock (A d P6648.vacuumFock)=0) ∧
      (∀ d, A d ∈ regionalAlgebra hbar B.diamond) ∧
      ∀ s : P6614.SpinTwoSource,
        (∀ d, HasDerivAt (fun e => (inner ℂ (P6648.stateFock s e)
          (A d (P6648.stateFock s e))).re) (sourceSlope (A d) s) 0) ∧
        Tendsto (fun d => sourceSlope (A d) s) atTop
          (𝓝 ((Real.pi/(hbar*Real.log 3))*
            P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  exact ⟨actualObservable B hbar, actualObservable_selfAdjoint B hbar,
    actualObservable_vacuum B hbar, actualObservable_regional B hbar,
    fun s => ⟨fun d => actualObservable_source_derivative B hbar d s,
      actual_ck_tendsto B hbar hhbar s⟩⟩

/-- Source-independent applicability of the original all-point/future-unit
frame selector. Its value and proof use only the given original reference u. -/
theorem original_frame_future (o u : Coord) (hu : P1484.FutureUnit u) :
    P6656.FutureLorentz (P6702.frameParameter o u).2 := by
  have hη : P6656.eta (P6619.chart u) (P6619.chart u) = -1 := by
    have hc0 : P6619.chart u 0 = u none := rfl
    have hcs (i : Fin 3) : P6619.chart u i.succ = u (some i) := rfl
    have hl := P1484.lorentz_future_unit hu
    rw [P1484.lorentz_apply] at hl
    norm_num [Fin.sum_univ_succ] at hl
    norm_num [P6656.eta,P6656.sign,Fin.sum_univ_succ,hc0,hcs]
    nlinarith only [hl]
  have ht : 0 < P6619.chart u 0 := hu.1
  exact P6656.referenceBoost_lorentz _ hη ht

def originalBall (o u : Coord) (hu : P1484.FutureUnit u) (r : ℝ) (hr : 0<r) : Ball :=
  ⟨P6702.frameParameter o u,original_frame_future o u hu,r,hr⟩

theorem originalBall_origin (o u : Coord) (hu : P1484.FutureUnit u) (r : ℝ) (hr : 0<r) :
    (originalBall o u hu r hr).origin = o := P6702.frameParameter_origin o u
theorem originalBall_time (o u : Coord) (hu : P1484.FutureUnit u) (r : ℝ) (hr : 0<r) :
    (originalBall o u hu r hr).time = u := P6702.frameParameter_time o u
theorem originalBall_space (o u : Coord) (hu : P1484.FutureUnit u) (r : ℝ) (hr : 0<r) :
    (originalBall o u hu r hr).space = P6702.spatialFrame o u := rfl

/-- Exact original every-center/future-frame weighted CK consumer. The
operator family is selected BEFORE the source; no source enters originalBall. -/
theorem original_physical_ck_return (o u : Coord) (hu : P1484.FutureUnit u)
    (r : ℝ) (hr : 0<r) (hbar : ℝ) (hhbar : 0<hbar)
    (s : P6614.SpinTwoSource) :
    Tendsto (fun d => sourceSlope
      (actualObservable (originalBall o u hu r hr) hbar d) s) atTop
        (𝓝 ((Real.pi/(hbar*Real.log 3))*
          P6658Source.ckEnergy s hbar o u (P6702.spatialFrame o u) r)) := by
  have h := actual_ck_tendsto (originalBall o u hu r hr) hbar hhbar s
  have he : P6658Source.ckEnergy s hbar
      (originalBall o u hu r hr).origin (originalBall o u hu r hr).time
      (originalBall o u hu r hr).space (originalBall o u hu r hr).radius =
        P6658Source.ckEnergy s hbar o u (P6702.spatialFrame o u) r := by
    exact congr
      (congr
        (congr
          (congrArg (P6658Source.ckEnergy s hbar) (originalBall_origin o u hu r hr))
          (originalBall_time o u hu r hr))
        (originalBall_space o u hu r hr))
      (show (originalBall o u hu r hr).radius = r from rfl)
  exact (congrArg
    (fun E : ℝ => Tendsto (fun d => sourceSlope
      (actualObservable (originalBall o u hu r hr) hbar d) s) atTop
        (𝓝 ((Real.pi/(hbar*Real.log 3))*E))) he).mp h

end SixBirdsQGGR.Continuum.P6717

end
