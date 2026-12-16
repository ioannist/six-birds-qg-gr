import SixBirdsQGGR.Continuum.ActualSpatialDictionaryReturn
import Mathlib.Analysis.SpecificLimits.Basic

/-!
P6715 SOURCE PROPOSAL. No compiler or axiom receipt accompanies this file.
P6712 is a proposed dependency, not silently accepted evidence.

Actual prepared material entropies are identified pointwise before source
differentiation. The exact Bernoulli KL identity supplies the Taylor remainder;
its value and first source jet use independent E and T laws from P6703.
No physical CK-approximant limit is an input to the native theorem below.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Filter Topology Set
open scoped BigOperators Matrix InnerProductSpace ComplexOrder

namespace SixBirdsQGGR.Continuum.P6715
open P6703 D3CountingMatter
open SixBirdsQGGR.Literature
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors

local instance localDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

private instance actualFockComplete : CompleteSpace Fock := by
  letI : ∀ k : ℕ,CompleteSpace (symmetricPower k) := fun k => symmetricComplete k
  change CompleteSpace (lp (fun k : ℕ => symmetricPower k) 2)
  exact lp.completeSpace

private abbrev actualObservableCStarAlgebra : CStarAlgebra Observable :=
  inferInstanceAs (CStarAlgebra (Fock →L[ℂ] Fock))
attribute [local instance] actualObservableCStarAlgebra
private instance actualObservableFunctionalCalculus :
    IsometricContinuousFunctionalCalculus ℝ Observable IsSelfAdjoint := inferInstance

def beta : ℝ := 2*Real.log 3

def referenceEntropy : MarginalKind → ℝ
  | .area => h (1/4)
  | .bulk => h (1/10)
  | .boundary => h (1/4)+h (1/10)

def responseCoefficient : MarginalKind → ℝ
  | .area => -beta
  | .bulk => beta
  | .boundary => 0

/-- Ordinary binary entropy Taylor formula with its EXACT remainder. The
reference is fixed before the source, native stage, or target is evaluated. -/
theorem binary_reference_taylor {x z : ℝ}
    (hx : 0<x ∧ x<1) (hz : 0<z ∧ z<1) :
    entropy (weight x)-h z-slope z*(x-z) = -kl (weight x) (weight z) := by
  simp (config := {congrConsts := false}) only [entropy,kl,weight,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons,safe_eq ⟨hx.1.le,hx.2.le⟩,
    safe_eq ⟨hz.1.le,hz.2.le⟩,SixBirdsQGGR.D3CountingMatter.h,
    SixBirdsQGGR.D3CountingMatter.slope,Real.negMulLog]
  ring

theorem original_reference_taylor (kind : MarginalKind) {y : ℝ}
    (hy : |y|≤1/40) :
    entropy (originalProbability kind y)-referenceEntropy kind-
      responseCoefficient kind*y =
        -kl (originalProbability kind y) (originalProbability kind 0) := by
  have hc := (original_uniform_chart hy).1
  have hg := binary_reference_taylor ⟨hc.1,hc.2.1⟩
    (show (0 : ℝ)<1/4 ∧ (1/4 : ℝ)<1 by norm_num)
  have hb := binary_reference_taylor ⟨hc.2.2.1,hc.2.2.2⟩
    (show (0 : ℝ)<1/10 ∧ (1/10 : ℝ)<1 by norm_num)
  rw [h_quarter_slope] at hg
  rw [h_tenth_slope] at hb
  cases kind with
  | area =>
    simpa (config := {congrConsts := false}) only [originalProbability,nativeParameter,referenceEntropy,
      responseCoefficient,beta,sub_zero,mul_sub,mul_one,mul_zero,zero_mul,add_zero] using
      (show entropy (weight (1/4-2*y))-h (1/4)-
        (-(2*Real.log 3))*y = -kl (weight (1/4-2*y)) (weight (1/4)) by
          convert hg using 1 <;> dsimp only [nativeParameter] <;> ring)
  | bulk =>
    simpa (config := {congrConsts := false}) only [originalProbability,nativeParameter,referenceEntropy,
      responseCoefficient,beta,zero_mul,add_zero] using
      (show entropy (weight (1/10+y))-h (1/10)-(2*Real.log 3)*y =
        -kl (weight (1/10+y)) (weight (1/10)) by
          convert hb using 1 <;> dsimp only [nativeParameter] <;> ring)
  | boundary =>
    rw [original_boundary_conditional_harlow]
    change entropy (weight (nativeParameter y).1)+
      entropy (weight (nativeParameter y).2)-(h (1/4)+h (1/10))-0*y =
        -kl (fun u : Q×Q => weight (nativeParameter y).2 u.1*
          weight (nativeParameter y).1 u.2)
          (fun u : Q×Q => weight (nativeParameter 0).2 u.1*
            weight (nativeParameter 0).1 u.2)
    rw [kl_product _ _ _ _
      (weight_positive ⟨hc.2.2.1,hc.2.2.2⟩)
      (weight_positive (by norm_num [nativeParameter]))
      (weight_positive ⟨hc.1,hc.2.1⟩)
      (weight_positive (by norm_num [nativeParameter]))
      (weight_sum _) (weight_sum _)]
    dsimp only [nativeParameter] at hg hb ⊢
    norm_num only [mul_zero,sub_zero,add_zero] at hg hb ⊢
    linarith

/-- This bounds the function itself on the earned collar. No source
parameter occurs in the remainder or in this independent scalar law. -/
theorem original_reference_taylor_bound (kind : MarginalKind) {y : ℝ}
    (hy : |y|≤1/40) :
    |entropy (originalProbability kind y)-referenceEntropy kind-
      responseCoefficient kind*y|≤200*y^2 := by
  rw [original_reference_taylor kind hy,abs_neg]
  have hn := kl_nonneg (originalProbability kind y) (originalProbability kind 0)
    (fun i => (by norm_num : (0 : ℝ)≤1/400).trans
      (original_probability_margin kind hy i))
    (fun i => lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/400)
      (original_probability_margin kind (by norm_num) i))
    (original_probability_normalized kind y) (original_probability_normalized kind 0)
  rw [abs_of_nonneg hn]
  simpa (config := {congrConsts := false}) only [sub_zero] using original_probability_pairwise kind (z := 0) hy (by norm_num)

def coordinate (A : Observable) : C(spectrum ℝ A,ℝ) :=
  (ContinuousMap.id ℝ).restrict (spectrum ℝ A)

def conditionalFunction (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) : C(spectrum ℝ A,ℝ) :=
  entropyFunction (actualWord kind A n hn hs)

def taylorRemainder (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) : C(spectrum ℝ A,ℝ) :=
  conditionalFunction kind A n hn hs-
    ContinuousMap.const _ ((n : ℝ)*referenceEntropy kind)-
      responseCoefficient kind • coordinate A

theorem conditional_function_apply (kind : MarginalKind) (A : Observable)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) (k : spectrum ℝ A) :
    conditionalFunction kind A n hn hs k =
      (n : ℝ)*entropy (originalProbability kind ((k : ℝ)/(n : ℝ))) := by
  change entropy (fun i => actualWord kind A n hn hs i k)=_
  simp (config := {congrConsts := false}) only [actualWord,wordFunction_apply,actualOneBlock]
  exact word_entropy _ (original_probability_normalized kind _) n

theorem taylor_remainder_pointwise (kind : MarginalKind) (A : Observable)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) (k : spectrum ℝ A) :
    |taylorRemainder kind A n hn hs k|≤200*‖A‖^2/(n : ℝ) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have h := original_reference_taylor_bound kind (actual_spectral_collar A n hn hs k)
  have hk : |(k : ℝ)|≤‖A‖ := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem k.property
  have hsq : (k : ℝ)^2≤‖A‖^2 := by
    nlinarith [sq_abs (k : ℝ),abs_nonneg (k : ℝ),norm_nonneg A]
  have he : taylorRemainder kind A n hn hs k = (n : ℝ)*
      (entropy (originalProbability kind ((k : ℝ)/(n : ℝ)))-
        referenceEntropy kind-responseCoefficient kind*((k : ℝ)/(n : ℝ))) := by
    simp (config := {congrConsts := false}) only [taylorRemainder,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      ContinuousMap.smul_apply,smul_eq_mul,coordinate,ContinuousMap.restrict_apply,
      ContinuousMap.id_apply,conditional_function_apply]
    field_simp [hnR.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos hnR]
  calc
    (n : ℝ)*|entropy (originalProbability kind ((k : ℝ)/(n : ℝ)))-
        referenceEntropy kind-responseCoefficient kind*((k : ℝ)/(n : ℝ))| ≤
      (n : ℝ)*(200*((k : ℝ)/(n : ℝ))^2) :=
        mul_le_mul_of_nonneg_left h hnR.le
    _ = 200*(k : ℝ)^2/(n : ℝ) := by field_simp [hnR.ne'] <;> ring
    _ ≤200*‖A‖^2/(n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hnR.le

theorem taylor_remainder_norm (kind : MarginalKind) (A : Observable)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) :
    ‖taylorRemainder kind A n hn hs‖≤200*‖A‖^2/(n : ℝ) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using taylor_remainder_pointwise kind A n hn hs k

def nativeMoment (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (e : ℝ) : ℝ := actualExpectation s A hA e (coordinate A)

def nativeMomentSlope (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) : ℝ := actualSigned s A hA (coordinate A)

private theorem actual_coordinate_readout
    (s : P6614.SpinTwoSource) (A : Observable) (hA : IsSelfAdjoint A) (e : ℝ) : nativeMoment s A hA e =
      (inner ℂ (P6648.stateFock s e)
        ((cfcL (R := ℝ) (A := Observable) (p := IsSelfAdjoint) (a := A) hA (coordinate A)) (P6648.stateFock s e))).re := by
  rfl

theorem native_moment_is_original_operator_expectation
    (s : P6614.SpinTwoSource) (A : Observable) (hA : IsSelfAdjoint A) (e : ℝ) :
    nativeMoment s A hA e =
      (inner ℂ (P6648.stateFock s e) (A (P6648.stateFock s e))).re := by
  have he := actual_coordinate_readout s A hA e
  have hc : cfcL (R := ℝ) (A := Observable) (p := IsSelfAdjoint) (a := A) hA (coordinate A) = A := by
    calc
      _ = cfcHom (R := ℝ) (A := Observable) (p := IsSelfAdjoint) (a := A) hA (coordinate A) :=
        cfcL_apply (R := ℝ) (A := Observable) (p := IsSelfAdjoint) (a := A) hA (coordinate A)
      _ = A := by simpa (config := {congrConsts := false}) only [coordinate] using (cfcHom_id (R := ℝ) (A := Observable) (p := IsSelfAdjoint) (a := A) hA)
  exact he.trans (congrArg
    (fun B : Observable => (inner ℂ (P6648.stateFock s e) (B (P6648.stateFock s e))).re) hc)

theorem native_moment_derivative (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) :
    HasDerivAt (nativeMoment s A hA) (nativeMomentSlope s A hA) 0 :=
  actual_expectation_derivative s A hA (coordinate A)

theorem actual_expectation_abs_bound (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (e : ℝ)
    (f : C(spectrum ℝ A,ℝ)) (C : ℝ) (hC : 0≤C) (hf : ∀ k,|f k|≤C) :
    |actualExpectation s A hA e f|≤C := by
  apply abs_le.mpr
  have hlo := functional_mono _ (actual_expectation_positive s A hA e)
    (ContinuousMap.const _ (-C)) f (fun k => (abs_le.mp (hf k)).1)
  have hhi := functional_mono _ (actual_expectation_positive s A hA e)
    f (ContinuousMap.const _ C) (fun k => (abs_le.mp (hf k)).2)
  simpa (config := {congrConsts := false}) only [functional_const _ (actual_expectation_one s A hA e)] using And.intro hlo hhi

/-- The derivative comes from the same fixed operator remainder evaluated by
the independently derived signed source functional, never from a value bound. -/
theorem actual_taylor_remainder_jet (kind : MarginalKind)
    (s : P6614.SpinTwoSource) (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) :
    (∀ e,|actualExpectation s A hA e (taylorRemainder kind A n hn hs)|≤
      200*‖A‖^2/(n : ℝ)) ∧
    HasDerivAt (fun e => actualExpectation s A hA e (taylorRemainder kind A n hn hs))
      (actualSigned s A hA (taylorRemainder kind A n hn hs)) 0 ∧
    |actualSigned s A hA (taylorRemainder kind A n hn hs)|≤400*‖A‖^2/(n : ℝ) := by
  refine ⟨fun e => actual_expectation_abs_bound s A hA e _ _ (by positivity)
    (taylor_remainder_pointwise kind A n hn hs),
    actual_expectation_derivative s A hA _,?_⟩
  exact (actual_signed_bound s A hA _).trans
    ((mul_le_mul_of_nonneg_left (taylor_remainder_norm kind A n hn hs)
      (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring))

/-! Literal actual prepared entropy. The ordinary real curve is extended
outside the earned physical collar only to state a derivative at zero.
Every point inside the collar uses the P6712 ORIGINAL prepared density. -/
def preparedEntropy (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) : ℝ :=
  match kind with
  | .area => vonNeumannEntropy
      ((P6712.originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).reindex
        (Equiv.prodComm _ _)).marginalRight.matrix
  | .bulk => vonNeumannEntropy
      (P6712.originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).marginalRight.matrix
  | .boundary => vonNeumannEntropy
      (P6712.originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).marginalRight.matrix

theorem prepared_entropy_return (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) :
    preparedEntropy kind s hbar GN e v4 hv4 he M hM A hA n hn hs =
      actualMaterialEntropy kind s A hA n hn hs e := by
  cases kind
  · exact P6712.original_area_entropy_return s hbar GN e v4 hv4 he M hM A hA n hn hs
  · exact P6712.original_bulk_entropy_return s hbar GN e v4 hv4 he M hM A hA n hn hs
  · exact P6712.original_boundary_entropy_return s hbar GN e v4 hv4 he M hM A hA n hn hs

def preparedEntropyCurve (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (e : ℝ) : ℝ :=
  if he : |e|≤P6639.sourceInterval s hbar GN then
    preparedEntropy kind s hbar GN e v4 hv4 he M hM A hA n hn hs
  else actualMaterialEntropy kind s A hA n hn hs e

theorem prepared_entropy_curve_return (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    preparedEntropyCurve kind s hbar GN v4 hv4 M hM A hA n hn hs e =
      actualMaterialEntropy kind s A hA n hn hs e := by
  delta preparedEntropyCurve
  by_cases he : |e|≤P6639.sourceInterval s hbar GN
  · rw [dif_pos he]
    exact prepared_entropy_return kind s hbar GN e v4 hv4 he M hM A hA n hn hs
  · rw [dif_neg he]

def comparedEntropy (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (offset e : ℝ) : ℝ :=
  preparedEntropyCurve kind s hbar GN v4 hv4 M hM A hA n hn hs e-
    (n : ℝ)*referenceEntropy kind+offset

def holevoSlope (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) : ℝ :=
  actualSigned s A hA (klFunction (actualWord kind A n hn hs)
    (fun i => actualExpectation s A hA 0 (actualWord kind A n hn hs i)))

def entropyErrorSlope (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) : ℝ :=
  actualSigned s A hA (taylorRemainder kind A n hn hs)+
    holevoSlope kind s A hA n hn hs

theorem compared_entropy_exact (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (offset e : ℝ) :
    comparedEntropy kind s hbar GN v4 hv4 M hM A hA n hn hs offset e =
      offset+responseCoefficient kind*nativeMoment s A hA e+
        actualExpectation s A hA e (taylorRemainder kind A n hn hs)+
          holevo (actualExpectation s A hA e) (actualWord kind A n hn hs) := by
  delta comparedEntropy
  rw [prepared_entropy_curve_return]
  delta actualMaterialEntropy holevo taylorRemainder
  rw [map_sub,map_sub,map_smul,functional_const _ (actual_expectation_one s A hA e)]
  change _=offset+responseCoefficient kind*nativeMoment s A hA e+
    (actualExpectation s A hA e (conditionalFunction kind A n hn hs)-
      (n : ℝ)*referenceEntropy kind-responseCoefficient kind*nativeMoment s A hA e)+_
  dsimp only [conditionalFunction]
  ring

theorem compared_entropy_hasDerivAt (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (offset : ℝ) :
    HasDerivAt (comparedEntropy kind s hbar GN v4 hv4 M hM A hA n hn hs offset)
      (responseCoefficient kind*nativeMomentSlope s A hA+
        entropyErrorSlope kind s A hA n hn hs) 0 := by
  have ht := actual_taylor_remainder_jet kind s A hA n hn hs
  have hh := actual_original_tensor_holevo_jet kind s A hA n hn hs
  have hd := (((native_moment_derivative s A hA).const_mul
    (responseCoefficient kind)).const_add offset).add ht.2.1
  have h := hd.add hh.2.2.1
  have he : (fun e => offset+responseCoefficient kind*nativeMoment s A hA e+
      actualExpectation s A hA e (taylorRemainder kind A n hn hs)+
        holevo (actualExpectation s A hA e) (actualWord kind A n hn hs)) =
      comparedEntropy kind s hbar GN v4 hv4 M hM A hA n hn hs offset := by
    funext e
    exact (compared_entropy_exact kind s hbar GN v4 hv4 M hM A hA n hn hs offset e).symm
  change HasDerivAt (fun e => offset+responseCoefficient kind*nativeMoment s A hA e+
    actualExpectation s A hA e (taylorRemainder kind A n hn hs)+
      holevo (actualExpectation s A hA e) (actualWord kind A n hn hs)) _ 0 at h
  rw [he] at h
  convert h using 1 <;> dsimp only [entropyErrorSlope,holevoSlope] <;> ring

/-- Every n at once, on the actual original prepared marginals. Vacuum
centering is an independent observable condition, not an entropy match. -/
theorem actual_native_reference_jet_bound (kind : MarginalKind)
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hv4 : 0<v4)
    (M : ℝ) (hM : 0<M) (A : Observable) (hA : IsSelfAdjoint A)
    (hz : nativeMoment s A hA 0=0) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) (offset : ℝ) :
    |comparedEntropy kind s hbar GN v4 hv4 M hM A hA n hn hs offset 0-offset|≤
      1000*‖A‖^2/(n : ℝ) ∧
    |deriv (comparedEntropy kind s hbar GN v4 hv4 M hM A hA n hn hs offset) 0-
      responseCoefficient kind*nativeMomentSlope s A hA|≤2000*‖A‖^2/(n : ℝ) := by
  have ht := actual_taylor_remainder_jet kind s A hA n hn hs
  have hh := actual_original_tensor_holevo_jet kind s A hA n hn hs
  constructor
  · rw [compared_entropy_exact,hz,mul_zero,add_zero]
    have he : offset+actualExpectation s A hA 0 (taylorRemainder kind A n hn hs)+
      holevo (actualExpectation s A hA 0) (actualWord kind A n hn hs)-offset =
        actualExpectation s A hA 0 (taylorRemainder kind A n hn hs)+
          holevo (actualExpectation s A hA 0) (actualWord kind A n hn hs) := by ring
    rw [he]
    exact (abs_add_le _ _).trans
      ((add_le_add (ht.1 0) (by simpa (config := {congrConsts := false}) only [abs_of_nonneg hh.1] using hh.2.1)).trans_eq (by ring))
  · rw [(compared_entropy_hasDerivAt kind s hbar GN v4 hv4 M hM A hA n hn hs offset).deriv]
    rw [add_sub_cancel_left]
    exact (abs_add_le _ _).trans
      ((add_le_add ht.2.2 hh.2.2.2).trans_eq (by ring))

/-- Selected moving Harlow/mincut comparison. This is NOT the entropy of
the noisy area marginal, which carries an additional Holevo correction. -/
def comparedSelectedArea (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ))
    (offset e : ℝ) : ℝ :=
  actualSelectedHarlow s A hA n hn hs e-
    areaDensity*((n : ℝ)*volumeReference)+offset

theorem selected_area_exact (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ))
    (offset e : ℝ) :
    comparedSelectedArea s A hA n hn hs offset e =
      offset-beta*nativeMoment s A hA e+
        actualExpectation s A hA e (taylorRemainder .area A n hn hs) := by
  unfold comparedSelectedArea
  rw [(reference_centering n).1]
  unfold actualSelectedHarlow taylorRemainder
  rw [map_sub,map_sub,map_smul,functional_const _ (actual_expectation_one s A hA e)]
  change _=offset-beta*nativeMoment s A hA e+
    (actualExpectation s A hA e (conditionalFunction .area A n hn hs)-
      (n : ℝ)*referenceEntropy .area-responseCoefficient .area*nativeMoment s A hA e)
  simp (config := {congrConsts := false}) only [referenceEntropy,responseCoefficient]
  dsimp only [conditionalFunction]
  ring

theorem selected_area_hasDerivAt (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ))
    (offset : ℝ) :
    HasDerivAt (comparedSelectedArea s A hA n hn hs offset)
      (-beta*nativeMomentSlope s A hA+
        actualSigned s A hA (taylorRemainder .area A n hn hs)) 0 := by
  have hd := (((native_moment_derivative s A hA).const_mul (-beta)).const_add offset).add
    (actual_expectation_derivative s A hA (taylorRemainder .area A n hn hs))
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall (fun e => by
    rw [selected_area_exact]
    simp (config := {congrConsts := false}) only [Pi.add_apply,neg_mul,sub_eq_add_neg])

theorem selected_area_reference_jet_bound (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (hz : nativeMoment s A hA 0=0)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) (offset : ℝ) :
    |comparedSelectedArea s A hA n hn hs offset 0-offset|≤200*‖A‖^2/(n : ℝ) ∧
    |deriv (comparedSelectedArea s A hA n hn hs offset) 0-
      (-beta*nativeMomentSlope s A hA)|≤400*‖A‖^2/(n : ℝ) := by
  have ht := actual_taylor_remainder_jet .area s A hA n hn hs
  constructor
  · simpa (config := {congrConsts := false}) only [selected_area_exact,hz,mul_zero,sub_zero,add_sub_cancel_left] using ht.1 0
  · rw [(selected_area_hasDerivAt s A hA n hn hs offset).deriv,add_sub_cancel_left]
    exact ht.2.2

/-! Exact fixed-reference modular readouts, including the lawful total
reference-modular cancellation. The reference word spectrum is the original
uncoupled apparatus reference; the interacting vacuum output is not replaced
by that reference state. -/
def referenceWord (kind : MarginalKind) (n : ℕ) : Word (OneAlphabet kind) n → ℝ :=
  wordProbability (originalProbability kind 0) n

def referenceModularFunction (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) : C(spectrum ℝ A,ℝ) :=
  -∑ i, Real.log (referenceWord kind n i) • actualWord kind A n hn hs i

theorem taylor_remainder_is_reference_kl (kind : MarginalKind) (A : Observable)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) :
    taylorRemainder kind A n hn hs =
      -klFunction (actualWord kind A n hn hs) (referenceWord kind n) := by
  ext k
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have ht := original_reference_taylor kind (actual_spectral_collar A n hn hs k)
  simp (config := {congrConsts := false}) only [taylorRemainder,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    ContinuousMap.smul_apply,smul_eq_mul,coordinate,ContinuousMap.restrict_apply,
    ContinuousMap.id_apply,conditional_function_apply,ContinuousMap.neg_apply,
    klFunction_apply]
  simp (config := {congrConsts := false}) only [actualWord,wordFunction_apply,actualOneBlock,ContinuousMap.coe_mk,referenceWord]
  change (n : ℝ)*entropy (originalProbability kind ((k : ℝ)/(n : ℝ)))-
      (n : ℝ)*referenceEntropy kind-responseCoefficient kind*(k : ℝ) =
    -kl (wordProbability (originalProbability kind ((k : ℝ)/(n : ℝ))) n)
      (wordProbability (originalProbability kind 0) n)
  rw [word_kl _ _
    (fun i => lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/400)
      (original_probability_margin kind (actual_spectral_collar A n hn hs k) i))
    (fun i => lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/400)
      (original_probability_margin kind (by norm_num) i))
    (original_probability_normalized kind _)]
  calc
    _ = (n : ℝ)*(entropy (originalProbability kind ((k : ℝ)/(n : ℝ)))-
        referenceEntropy kind-responseCoefficient kind*((k : ℝ)/(n : ℝ))) := by
      field_simp [hnR.ne'] <;> ring
    _ = _ := by rw [ht]; ring

theorem reference_modular_function_affine (kind : MarginalKind) (A : Observable)
    (n : ℕ) (hn : 0<n) (hs : 40*‖A‖≤(n : ℝ)) :
    referenceModularFunction kind A n hn hs =
      ContinuousMap.const _ ((n : ℝ)*referenceEntropy kind)+
        responseCoefficient kind • coordinate A := by
  have ht := taylor_remainder_is_reference_kl kind A n hn hs
  unfold taylorRemainder klFunction conditionalFunction at ht
  unfold referenceModularFunction
  linear_combination ht

/-- Literal prepared marginal matrices used for the reference operator.
All-n mixture identities are earned by P6712 before this readout is formed. -/
def preparedMarginalMatrix (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) : CMatrix (Word (OneAlphabet kind) n) (Word (OneAlphabet kind) n) :=
  match kind with
  | .area => ((P6712.originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).reindex
      (Equiv.prodComm _ _)).marginalRight.matrix
  | .bulk => (P6712.originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).marginalRight.matrix
  | .boundary => (P6712.originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).marginalRight.matrix

theorem prepared_marginal_matrix_return (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) :
    preparedMarginalMatrix kind s hbar GN e v4 hv4 he M hM A hA n hn hs =
      mixtureMatrix (actualExpectation s A hA e) (actualWord kind A n hn hs) := by
  cases kind
  · exact P6712.original_area_partial_trace_return s hbar GN e v4 hv4 he M hM A hA n hn hs
  · exact P6712.original_bulk_partial_trace_return s hbar GN e v4 hv4 he M hM A hA n hn hs
  · change (P6712.originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hs).marginalRight.matrix=_
    rw [P6712.original_prepared_density_return]
    exact actual_parent_material_partial_trace s A hA n hn hs e

/-- Diagonal expectation of the ACTUAL fixed product-reference modular
operator. This is Tr(rho K_ref), not the entropy of the interacting rho. -/
def preparedReferenceModular (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) : ℝ :=
  ∑ i, -Real.log (referenceWord kind n i)*
    (preparedMarginalMatrix kind s hbar GN e v4 hv4 he M hM A hA n hn hs i i).re

theorem actual_prepared_reference_modular_exact (kind : MarginalKind)
    (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0<v4)
    (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0<M)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hs : 40*‖A‖≤(n : ℝ)) :
    preparedReferenceModular kind s hbar GN e v4 hv4 he M hM A hA n hn hs-
      (n : ℝ)*referenceEntropy kind = responseCoefficient kind*nativeMoment s A hA e := by
  have hp : preparedReferenceModular kind s hbar GN e v4 hv4 he M hM A hA n hn hs =
      actualExpectation s A hA e (referenceModularFunction kind A n hn hs) := by
    unfold preparedReferenceModular
    rw [prepared_marginal_matrix_return]
    simp (config := {congrConsts := false}) only [mixtureMatrix,Matrix.diagonal_apply_eq,Complex.ofReal_re,
      referenceModularFunction,map_neg,map_sum,map_smul,smul_eq_mul,
      Finset.sum_neg_distrib,neg_mul]
  rw [hp,reference_modular_function_affine,map_add,map_smul,
    functional_const _ (actual_expectation_one s A hA e)]
  change (n : ℝ)*referenceEntropy kind+
    responseCoefficient kind*nativeMoment s A hA e-(n : ℝ)*referenceEntropy kind=_
  ring

/-! Construct an admissible cofinal stage instead of assuming the native
small-control collar holds eventually. No bound uniform in growing A is used. -/
def stage (A : Observable) (j : ℕ) : ℕ := Nat.ceil (40*‖A‖)+j+1

theorem stage_positive (A : Observable) (j : ℕ) : 0<stage A j := by
  unfold stage
  omega

theorem stage_scale (A : Observable) (j : ℕ) : 40*‖A‖≤(stage A j : ℝ) := by
  have h := Nat.le_ceil (40*‖A‖)
  unfold stage
  push_cast
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]

theorem stage_tendsto (A : Observable) : Tendsto (stage A) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  change j ≤ Nat.ceil (40*‖A‖)+j+1
  omega

theorem stage_budget_tendsto (A : Observable) (C : ℝ) :
    Tendsto (fun j => C*‖A‖^2/(stage A j : ℝ)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (stage_tendsto A) :
      Tendsto (fun j => (stage A j : ℝ)) atTop atTop)
  simpa (config := {congrConsts := false}) only [div_eq_mul_inv,mul_zero] using hi.const_mul (C*‖A‖^2)

/-- Actual n->infinity reference and ordinary-source-derivative limits for
each of the original correlated area, bulk, and boundary marginals. -/
theorem actual_native_reference_jet_limit (kind : MarginalKind)
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hv4 : 0<v4)
    (M : ℝ) (hM : 0<M) (A : Observable) (hA : IsSelfAdjoint A)
    (hz : nativeMoment s A hA 0=0) (offset : ℝ) :
    Tendsto (fun j => comparedEntropy kind s hbar GN v4 hv4 M hM A hA
      (stage A j) (stage_positive A j) (stage_scale A j) offset 0) atTop (𝓝 offset) ∧
    Tendsto (fun j => deriv (comparedEntropy kind s hbar GN v4 hv4 M hM A hA
      (stage A j) (stage_positive A j) (stage_scale A j) offset) 0) atTop
        (𝓝 (responseCoefficient kind*nativeMomentSlope s A hA)) := by
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (stage_budget_tendsto A 1000)
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using
      (actual_native_reference_jet_bound kind s hbar GN v4 hv4 M hM A hA hz
        (stage A j) (stage_positive A j) (stage_scale A j) offset).1
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (stage_budget_tendsto A 2000)
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using
      (actual_native_reference_jet_bound kind s hbar GN v4 hv4 M hM A hA hz
        (stage A j) (stage_positive A j) (stage_scale A j) offset).2

theorem selected_area_reference_jet_limit (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (hz : nativeMoment s A hA 0=0)
    (offset : ℝ) :
    Tendsto (fun j => comparedSelectedArea s A hA (stage A j)
      (stage_positive A j) (stage_scale A j) offset 0) atTop (𝓝 offset) ∧
    Tendsto (fun j => deriv (comparedSelectedArea s A hA (stage A j)
      (stage_positive A j) (stage_scale A j) offset) 0) atTop
        (𝓝 (-beta*nativeMomentSlope s A hA)) := by
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (stage_budget_tendsto A 200)
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using (selected_area_reference_jet_bound s A hA hz
      (stage A j) (stage_positive A j) (stage_scale A j) offset).1
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (stage_budget_tendsto A 400)
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using (selected_area_reference_jet_bound s A hA hz
      (stage A j) (stage_positive A j) (stage_scale A j) offset).2

/-! Fixed nV0 counterterms, physical energy unit, and the supplied physical
first-order consumer are recorded separately from the unconstructed CK A. -/
theorem original_counterterms (n : ℕ) :
    areaDensity*((n : ℝ)*volumeReference)=(n : ℝ)*referenceEntropy .area ∧
    bulkDensity*((n : ℝ)*volumeReference)=(n : ℝ)*referenceEntropy .bulk ∧
    (areaDensity+bulkDensity)*((n : ℝ)*volumeReference)=
      (n : ℝ)*referenceEntropy .boundary := by
  have h := reference_centering n
  exact ⟨h.1,h.2.1,by dsimp only [referenceEntropy]; rw [add_mul,h.1,h.2.1]; ring⟩

theorem original_energy_units (hbar m : ℝ) (hhbar : hbar≠0) :
    (2*Real.pi/hbar)*(energyUnit hbar*m)=beta*m :=
  exact_energy_modular_units hbar m hhbar

/-- The returned limiting total first derivative cancels independently of
the physical CK identification; this alone is not Einstein's equation. -/
theorem native_area_bulk_stationary (m : ℝ) : -beta*m+beta*m=0 := by ring

/-!
UNPAID PHYSICAL APPLICABILITY, not a record field or a theorem hypothesis:

For the actual reference ball B=(o,u,r), construct bounded selfadjoint SAME-Fock
A_(B,d), vacuum-centered before evaluating its source response, from the
regional stress preparation. Prove nativeMomentSlope(s,A_(B,d)) tends to
pi/(hbar*log3) times the ACTUAL P6702/P6680 weighted CK energy. Then compose
the literal P6702 fixed-volume area jet and original supplied B_i first law.
The completed fixed-A native n limit is proved above; no 'physical target
equality' field, arbitrary norm-limit premise, or postulated approximant closes
the missing applicability. P6515 section6 is the accepted analytic route.

The original contract needs a bounded regional approximation with that return,
not a full field-net construction. A sufficient Weyl finite-difference route
and bounded compressions of the actual local stress forms are distinct possible
realizations; neither is asserted implemented here. A finite-rank operator
chosen from the desired CK scalar would encode the target and is excluded.

Finite old-sampler source-jet exchange, canonical new sampler differentiation,
required full RN/Haar outside the prepared span, uniform unbounded-region
families, generalMSS/nonzeroLambda, nonlinear/global and finite relative-entropy
returns retain their original scope. No stronger GLOBAL prerequisite is added
to the original supplied-B_i/named-flatLambda0 LOCAL first-order branch.

SOURCE/METRIC LEDGER: physical comments refer to original P6515/P6614 h,tau
and P6708 LOCAL. P6696/P6698 h_new and stress tau+Pi_R h_new are different;
their new-h native/geometric/entropy identification remains unpaid. No old
geometry instance is reused as h_new, and no such bridge is assumed above.
-/

end SixBirdsQGGR.Continuum.P6715

end
