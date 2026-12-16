import SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain
import SixBirdsQGGR.Continuum.ActualCoefficientBrick
import SixBirdsQGGR.Continuum.ActualNativeNormalVariation
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Logic.Denumerable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-! P6563 fused candidate: actual smooth coefficients and primitive geometry,
with the finite native-module structural argument generalized over V and
explicitly specialized to the ENTIRE original completed K at the end.
UNCOMPILED / UNAUDITED. ROOT owns qualification. Original C3 remains open. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain
private theorem actualPrimitiveGraph {B Y Z : Type*}
    [TopologicalSpace B] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (base : C(B,Y)) (q : C(B,Z)) (b : B) :
    Primitive.graph base q b = (base b,q b) := rfl
end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain


/-!
P6557 SOURCE FRAGMENT, fused AFTER ActualSmoothFiniteJetDomainSource008/009.
ROOT is the sole compiler. This is one genuine countable bijection with the
nonredundant real source labels. Its order is not a shell order, and none of
the constructions below needs shell order. The literal original j-th delta
is always computed from this ONE fixed enumeration.
-/
noncomputable section
open Function Set
open scoped Classical

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation
open ActualSmoothFiniteJetDomain.SmoothTangent
open NativeCommonFourierEnvelope

private theorem actualPhaseFormula (k : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    phase k x = ∑ i : Fin 3, (k i : ℝ) * x i := rfl

private theorem actualNormalizationFormula (k : Fin 3 → ℤ) :
    normalization k = if k = 0 then (Real.sqrt ((2 * Real.pi)^3))⁻¹
      else Real.sqrt 2 / Real.sqrt ((2 * Real.pi)^3) := rfl

private theorem actualFrequencyFormula (m : Mode) :
    frequencySize m = ‖(WithLp.toLp 2 (fun i : Fin 3 => (m.frequency i : ℝ)) :
      EuclideanSpace ℝ (Fin 3))‖ := rfl

private theorem actualHalfFormula (k : Fin 3 → ℤ) :
    PositiveHalf k ↔ 0 < k 0 ∨ (k 0 = 0 ∧ 0 < k 1) ∨
      (k 0 = 0 ∧ k 1 = 0 ∧ 0 < k 2) := Iff.rfl

private theorem actualClosedCubeFormula :
    closedCube = Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ => Real.pi) := rfl

def modeCode (m : Mode) : (Fin 3 → ℤ) × Bool × Fin 4 :=
  (m.frequency, (match m.wave with | .cosine => false | .sine => true), m.component)

theorem modeCode_injective : Injective modeCode := by
  rintro ⟨k,w,A⟩ ⟨l,v,B⟩ h
  have hk : k = l := congrArg Prod.fst h
  have hw := congrArg (fun q : (Fin 3 → ℤ) × Bool × Fin 4 => q.2.1) h
  have hA : A = B := congrArg (fun q : (Fin 3 → ℤ) × Bool × Fin 4 => q.2.2) h
  cases w <;> cases v <;> simp (config := {congrConsts := false}) [modeCode] at hw <;> subst_vars <;> rfl

instance modeCountable : Countable Mode := modeCode_injective.countable

def increasingLabel (n : ℕ) : RealBasisLabel :=
  ⟨⟨![((n+1 : ℕ) : ℤ),0,0], .cosine, 0⟩,
    Or.inr (Or.inl (by simp (config := {congrConsts := false})))⟩

theorem increasingLabel_injective : Injective increasingLabel := by
  intro n m h
  have h0 := congrArg (fun q : RealBasisLabel => q.val.frequency 0) h
  simpa (config := {congrConsts := false}) [increasingLabel] using h0

instance labelInfinite : Infinite RealBasisLabel :=
  Infinite.of_injective increasingLabel increasingLabel_injective

instance labelDenumerable : Denumerable RealBasisLabel :=
  Classical.choice (nonempty_denumerable RealBasisLabel)

/-- Constants cosine only; all positive-half lattice cos/sin; all four TX
components. This equivalence supplies both no repetition and no omission. -/
def realBasisEnumeration : ℕ ≃ RealBasisLabel := (Denumerable.eqv RealBasisLabel).symm

def modes (j : ℕ) : Mode := (realBasisEnumeration j).val

theorem modes_canonical (j : ℕ) : CanonicalMode (modes j) :=
  (realBasisEnumeration j).property

theorem modes_injective : Injective modes := by
  intro i j h
  exact realBasisEnumeration.injective (Subtype.ext h)

theorem modes_complete (m : Mode) (hm : CanonicalMode m) : ∃ j, modes j = m := by
  obtain ⟨j,hj⟩ := realBasisEnumeration.surjective ⟨m,hm⟩
  exact ⟨j,congrArg Subtype.val hj⟩

theorem positiveHalf_nonzero {k : Fin 3 → ℤ} (hk : PositiveHalf k) : k ≠ 0 := by
  intro h
  subst k
  simp (config := {congrConsts := false}) [actualHalfFormula] at hk

theorem positiveHalf_not_negative {k : Fin 3 → ℤ} (hk : PositiveHalf k) :
    ¬ PositiveHalf (-k) := by
  simp (config := {congrConsts := false}) only [actualHalfFormula, Pi.neg_apply] at hk ⊢
  omega

theorem canonical_zero_cosine {m : Mode} (hm : CanonicalMode m) (hk : m.frequency = 0) :
    m.wave = .cosine := by
  rcases hm with h | h
  · exact h.2
  · exact (positiveHalf_nonzero h hk).elim

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT, fused after the actual F carrier. ROOT compiles.
Every estimate here concerns the actual source functions, not the native
cutoff derivatives or chosen Lipschitz constants. No polynomial bound on
modeLipschitz is used. ONE formula is quantified over EVERY derivative n.
-/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

def phaseCLM (k : Fin 3 → ℤ) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] ℝ :=
  ∑ i : Fin 3, (k i : ℝ) • ContinuousLinearMap.proj i

@[simp] theorem phaseCLM_apply (k : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    phaseCLM k x = phase k x := by
  simp (config := {congrConsts := false}) [phaseCLM, actualPhaseFormula]

def rawWave (w : Wave) : ℝ → ℝ := match w with
  | .cosine => Real.cos
  | .sine => Real.sin

theorem rawWave_smooth (w : Wave) : ContDiff ℝ ∞ (rawWave w) := by
  cases w
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

theorem rawWave_derivative_bound (w : Wave) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (rawWave w) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases w
  · exact Real.abs_iteratedDeriv_cos_le_one n t
  · exact Real.abs_iteratedDeriv_sin_le_one n t

/-- SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source carries its MAX norm, whereas frequencySize is Euclidean.
The factor 3 keeps that distinction explicit without any norm replacement. -/
theorem phaseCLM_norm_le (m : Mode) : ‖phaseCLM m.frequency‖ ≤ 3 * frequencySize m := by
  have hr : 0 ≤ frequencySize m := by delta frequencySize; exact norm_nonneg _
  have hcoord (i : Fin 3) : |(m.frequency i : ℝ)| ≤ frequencySize m := by
    simpa (config := {congrConsts := false}) [actualFrequencyFormula, Real.norm_eq_abs] using
      (PiLp.norm_apply_le
        (WithLp.toLp 2 (fun i : Fin 3 => (m.frequency i : ℝ)) :
          EuclideanSpace ℝ (Fin 3)) i)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    ‖phaseCLM m.frequency x‖ = ‖∑ i : Fin 3, (m.frequency i : ℝ) * x i‖ := by
      rw [phaseCLM_apply]; rfl
    _ ≤ ∑ i : Fin 3, ‖(m.frequency i : ℝ) * x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, frequencySize m * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hcoord i) (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
    _ = (3 * frequencySize m) * ‖x‖ := by simp (config := {congrConsts := false}); ring

/-- Finite fixed normalization bound, retaining the literal source factors. -/
def amplitudeBound : ℝ :=
  |(Real.sqrt ((2 * Real.pi)^3))⁻¹| +
    |Real.sqrt 2 / Real.sqrt ((2 * Real.pi)^3)|

theorem amplitudeBound_nonneg : 0 ≤ amplitudeBound := by unfold amplitudeBound; positivity

theorem normalization_abs_le (k : Fin 3 → ℤ) : |normalization k| ≤ amplitudeBound := by
  rw [actualNormalizationFormula]
  unfold amplitudeBound
  split_ifs <;> linarith [abs_nonneg ((Real.sqrt ((2 * Real.pi)^3))⁻¹),
    abs_nonneg (Real.sqrt 2 / Real.sqrt ((2 * Real.pi)^3))]

/-- The actual mode derivative bound, valid at EVERY source point and EVERY
order, including n=0 and zero frequency. 0^0=1 gives the right constant case. -/
theorem actual_mode_derivative_bound (m : Mode) (n : ℕ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    ‖iteratedFDeriv ℝ n (txModeFunction m) x‖ ≤
      amplitudeBound * (3 * frequencySize m)^n := by
  let g : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ := rawWave m.wave ∘ phaseCLM m.frequency
  have hg : ContDiff ℝ ∞ g := (rawWave_smooth m.wave).comp (phaseCLM m.frequency).contDiff
  have hraw : ‖iteratedFDeriv ℝ n g x‖ ≤ (3 * frequencySize m)^n := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (rawWave_smooth m.wave) x
      (WithTop.coe_le_coe.mpr le_top)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (rawWave m.wave) (phaseCLM m.frequency x)‖ *
          ∏ _i : Fin n, ‖phaseCLM m.frequency‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * (3 * frequencySize m)^n := by
        simpa (config := {congrConsts := false}) only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          mul_le_mul (rawWave_derivative_bound m.wave n _)
            (pow_le_pow_left₀ (norm_nonneg _) (phaseCLM_norm_le m) n)
            (by positivity) zero_le_one
      _ = _ := one_mul _
  let v : TX := normalization m.frequency • (Pi.single m.component (1 : ℝ) : TX)
  have hv : ‖v‖ ≤ amplitudeBound := by
    calc
      ‖v‖ = |normalization m.frequency| := by simp (config := {congrConsts := false}) [v, norm_smul, Pi.norm_single]
      _ ≤ _ := normalization_abs_le _
  have heq : txModeFunction m = fun y => g y • v := by
    funext y
    cases hw : m.wave <;>
      simp (config := {congrConsts := false}) [txModeFunction, scalarMode, g, rawWave, hw, v, smul_smul, mul_comm]
  rw [heq, iteratedFDeriv_smul_const_apply
    ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _ ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ * ‖iteratedFDeriv ℝ n g x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ = ‖v‖ * ‖iteratedFDeriv ℝ n g x‖ := by simp (config := {congrConsts := false}) [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id]
    _ ≤ _ := mul_le_mul hv hraw (norm_nonneg _) amplitudeBound_nonneg

/-- An explicit all-n Gaussian absorption bound. No maximum/existence
constant and no restriction on frequency or on enumeration order is used. -/
theorem gaussian_absorption (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (-(r^2)) * (3*r)^n ≤
      (3 : ℝ)^n * Real.exp 1 * (n.factorial : ℝ) := by
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hr' : r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1/2)]
  have hpoly : (1+r^2)^n ≤ Real.exp (1+r^2) * (n.factorial : ℝ) := by
    exact (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1+r^2) (by positivity) n)
  calc
    Real.exp (-(r^2)) * (3*r)^n =
        (3 : ℝ)^n * (Real.exp (-(r^2)) * r^n) := by rw [mul_pow]; ring
    _ ≤ (3 : ℝ)^n * (Real.exp (-(r^2)) * (1+r^2)^n) := by gcongr
    _ ≤ (3 : ℝ)^n * (Real.exp (-(r^2)) *
          (Real.exp (1+r^2) * (n.factorial : ℝ))) := by gcongr
    _ = (3 : ℝ)^n * Real.exp 1 * (n.factorial : ℝ) := by
      have hexp : Real.exp (-(r^2)) * Real.exp (1+r^2) = Real.exp 1 := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        (3 : ℝ)^n * (Real.exp (-(r^2)) *
            (Real.exp (1+r^2) * (n.factorial : ℝ))) =
            (3 : ℝ)^n * (Real.exp (-(r^2)) * Real.exp (1+r^2)) *
              (n.factorial : ℝ) := by ring
        _ = _ := by rw [hexp]

def orderConstant (n : ℕ) : ℝ :=
  amplitudeBound * (3 : ℝ)^n * Real.exp 1 * (n.factorial : ℝ)

theorem orderConstant_nonneg (n : ℕ) : 0 ≤ orderConstant n := by
  unfold orderConstant
  have ha := amplitudeBound_nonneg
  positivity

/-- The EXACT old checked radius, with its chosen Lipschitz denominator,
earns one geometric bound for every derivative order. -/
theorem coefficient_derivative_bound {T0 ell epsilon : ℝ} (c : Cutoff T0 ell)
    (m : ℕ → Mode) (hepsilon : 0 < epsilon)
    (a : Coefficients c m epsilon) (n j : ℕ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    ‖iteratedFDeriv ℝ n (fun y => a.val j • txModeFunction (m j) y) x‖ ≤
      (epsilon * orderConstant n) * (1/2 : ℝ)^j := by
  have ha := amplitudeBound_nonneg
  rw [iteratedFDeriv_const_smul_apply'
    (((txMode_smooth (m j)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
    norm_smul, Real.norm_eq_abs]
  have hd := (delta_pointwise c m hepsilon j).2.1
  calc
    _ ≤ oldDelta m epsilon j * (amplitudeBound * (3 * frequencySize (m j))^n) :=
      mul_le_mul ((a.property j).trans hd) (actual_mode_derivative_bound (m j) n x)
        (norm_nonneg _) (by unfold oldDelta; positivity)
    _ = (epsilon * (1/2 : ℝ)^j * amplitudeBound) *
          (Real.exp (-(frequencySize (m j))^2) * (3 * frequencySize (m j))^n) := by
      unfold oldDelta; ring
    _ ≤ (epsilon * (1/2 : ℝ)^j * amplitudeBound) *
          ((3 : ℝ)^n * Real.exp 1 * (n.factorial : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (gaussian_absorption n _ (norm_nonneg _)) (by positivity)
    _ = _ := by unfold orderConstant; ring

theorem geometric_majorant_summable (epsilon : ℝ) (n : ℕ) :
    Summable (fun j : ℕ => (epsilon * orderConstant n) * (1/2 : ℝ)^j) :=
  hasSum_geometric_two.summable.mul_left _

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after actual F, CanonicalEnumeration, ActualModeBounds.
ROOT alone compiles. S is the ACTUAL function tsum with the LITERAL old
coefficient carrier/radius. No norm on F, no completed formal jet carrier,
no assumed existence of S or smoothness/series identity is used.
-/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (m : ℕ → Mode)
  (hepsilon : 0 < epsilon)

def seriesFunction (a : Coefficients c m epsilon) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : TX :=
  ∑' j : ℕ, a.val j • txModeFunction (m j) x

include hepsilon in
theorem series_summable (a : Coefficients c m epsilon) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    Summable (fun j : ℕ => a.val j • txModeFunction (m j) x) := by
  apply Summable.of_norm_bounded (geometric_majorant_summable epsilon 0)
  intro j
  simpa (config := {congrConsts := false}) only [norm_iteratedFDeriv_zero] using
    coefficient_derivative_bound c m hepsilon a 0 j x

include hepsilon in
theorem series_smooth (a : Coefficients c m epsilon) :
    ContDiff ℝ ∞ (seriesFunction c m a) := by
  exact contDiff_tsum (N := (⊤ : ℕ∞))
    (fun j => (txMode_smooth (m j)).const_smul (a.val j))
    (fun n hn => geometric_majorant_summable epsilon n)
    (fun n j x hn => coefficient_derivative_bound c m hepsilon a n j x)

include hepsilon in
/-- ONE actual derivative interchange, quantified over all n. -/
theorem series_derivative (a : Coefficients c m epsilon) (n : ℕ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    iteratedFDeriv ℝ n (seriesFunction c m a) x =
      ∑' j : ℕ, a.val j • iteratedFDeriv ℝ n (txModeFunction (m j)) x := by
  have h := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
    (fun j => (txMode_smooth (m j)).const_smul (a.val j))
    (fun n hn => geometric_majorant_summable epsilon n)
    (fun n j x hn => coefficient_derivative_bound c m hepsilon a n j x)
    (k := n) le_top x
  change iteratedFDeriv ℝ n (seriesFunction c m a) x = _ at h
  rw [h]
  apply tsum_congr
  intro j
  exact iteratedFDeriv_const_smul_apply'
    (((txMode_smooth (m j)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem series_periodic (a : Coefficients c m epsilon) :
    IsPeriodic (seriesFunction c m a) := by
  intro z x
  apply tsum_congr
  intro j
  change a.val j • (txMode (m j)).val (x+latticeShift z) =
    a.val j • (txMode (m j)).val x
  rw [(txMode (m j)).property.2 z x]

/-- The actual full smooth periodic map. The domain is exactly the unchanged
NativeCommonFourierEnvelope.Coefficients, not a surrogate decay carrier. -/
def S (hepsilon : 0 < epsilon) (a : Coefficients c m epsilon) : F :=
  ⟨seriesFunction c m a, series_smooth c m hepsilon a, series_periodic c m a⟩

@[simp] theorem S_apply (a : Coefficients c m epsilon) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (S c m hepsilon a).val x = ∑' j : ℕ, a.val j • txModeFunction (m j) x := rfl

def jetTerm (n j : ℕ) (a : Coefficients c m epsilon) : C(Cube, Tensor n) :=
  a.val j • derivativeOnCube n (txMode (m j))

include hepsilon in
theorem jetTerm_bound (n j : ℕ) (a : Coefficients c m epsilon) :
    ‖jetTerm c m n j a‖ ≤ (epsilon * orderConstant n) * (1/2 : ℝ)^j := by
  have hn := orderConstant_nonneg n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖a.val j • iteratedFDeriv ℝ n (txModeFunction (m j)) x.val‖ ≤ _
  rw [← iteratedFDeriv_const_smul_apply'
    (((txMode_smooth (m j)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  exact coefficient_derivative_bound c m hepsilon a n j x.val

include hepsilon in
theorem jetTerm_summable (n : ℕ) (a : Coefficients c m epsilon) :
    Summable (fun j : ℕ => jetTerm c m n j a) :=
  Summable.of_norm_bounded (E := C(Cube, Tensor n))
    (f := fun j : ℕ => jetTerm c m n j a) (geometric_majorant_summable epsilon n)
    (fun j => jetTerm_bound c m hepsilon n j a)

/-- Literal equality in the compact actual n-th-derivative observation. -/
theorem S_derivativeOnCube (a : Coefficients c m epsilon) (n : ℕ) :
    derivativeOnCube n (S c m hepsilon a) = ∑' j : ℕ, jetTerm c m n j a := by
  apply ContinuousMap.ext
  intro x
  rw [show derivativeOnCube n (S c m hepsilon a) x =
      iteratedFDeriv ℝ n (seriesFunction c m a) x.val by rfl,
    series_derivative c m hepsilon a n x.val]
  exact ((ContinuousMap.evalCLM ℝ x).map_tsum (jetTerm_summable c m hepsilon n a)).symm

theorem S_derivative_continuous (n : ℕ) :
    Continuous (fun a : Coefficients c m epsilon => derivativeOnCube n (S c m hepsilon a)) := by
  simp_rw [S_derivativeOnCube c m hepsilon]
  apply continuous_tsum (F := C(Cube, Tensor n))
    (f := fun j a => jetTerm c m n j a) _ (geometric_majorant_summable epsilon n)
    (fun j a => jetTerm_bound c m hepsilon n j a)
  intro j
  exact ((continuous_apply j).comp continuous_subtype_val).smul continuous_const

/-- Continuity into the original topology of ALL actual derivatives. No norm
on F or smooth-series topology is installed to make this theorem true. -/
theorem S_continuous : Continuous (S c m hepsilon) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  exact S_derivative_continuous c m hepsilon n

/-- Uniform partial-sum convergence, simultaneous in ALL coefficient points,
for any requested derivative n. This is stronger than pointwise S continuity. -/
theorem jets_uniform_prefix (n : ℕ) :
    TendstoUniformly
      (fun N (a : Coefficients c m epsilon) =>
        ∑ j ∈ Finset.range N, jetTerm c m n j a)
      (fun a => derivativeOnCube n (S c m hepsilon a)) atTop := by
  simp_rw [S_derivativeOnCube c m hepsilon]
  exact tendstoUniformly_tsum_nat (F := C(Cube, Tensor n))
    (f := fun j a => jetTerm c m n j a) (geometric_majorant_summable epsilon n)
    (fun j a => jetTerm_bound c m hepsilon n j a)

/-- ONE explicit uniform ALL-ORDER tail inequality on the original actual
derivative observations. It holds for every n,N and every brick point a. -/
theorem S_derivative_tail (a : Coefficients c m epsilon) (n N : ℕ) :
    ‖derivativeOnCube n (S c m hepsilon a) -
      ∑ j ∈ Finset.range N, jetTerm c m n j a‖ ≤
        (2 * epsilon * orderConstant n) * (1/2 : ℝ)^N := by
  have hs := jetTerm_summable c m hepsilon n a
  have hd := hs.sum_add_tsum_nat_add N
  rw [← S_derivativeOnCube c m hepsilon a n] at hd
  have heq : derivativeOnCube n (S c m hepsilon a) -
      ∑ j ∈ Finset.range N, jetTerm c m n j a =
        ∑' j : ℕ, jetTerm c m n (j+N) a := by
    apply sub_eq_iff_eq_add.mpr
    simpa (config := {congrConsts := false}) only [add_comm] using hd.symm
  have hg : HasSum (fun j : ℕ => (epsilon * orderConstant n) * (1/2 : ℝ)^(j+N))
      ((2 * epsilon * orderConstant n) * (1/2 : ℝ)^N) := by
    convert hasSum_geometric_two.mul_left ((epsilon * orderConstant n) * (1/2 : ℝ)^N) using 1
    · funext j
      rw [pow_add]
      ring
    · ring
  rw [heq]
  exact tsum_of_norm_bounded (E := C(Cube, Tensor n))
    (f := fun j : ℕ => jetTerm c m n (j+N) a) hg
    (fun j => jetTerm_bound c m hepsilon n (j+N) a)


def truncateCoefficient (hepsilon : 0 < epsilon) (N : ℕ) (a : Coefficients c m epsilon) : Coefficients c m epsilon :=
  ⟨fun j => if j < N then a.val j else 0, by
    intro j
    dsimp only
    split_ifs
    · exact a.property j
    · simpa (config := {congrConsts := false}) only [abs_zero] using (delta_pointwise c m hepsilon j).1.le⟩

theorem S_truncate (N : ℕ) (a : Coefficients c m epsilon) :
    S c m hepsilon (truncateCoefficient c m hepsilon N a) =
      finiteDirection (fun j : Fin N => m j.val) (fun j : Fin N => a.val j.val) := by
  apply Subtype.ext
  funext x
  rw [S_apply]
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
    simp (config := {congrConsts := false}) only [truncateCoefficient, Finset.mem_range, not_lt] at hj ⊢
    simp (config := {congrConsts := false}) [Nat.not_lt.mpr hj])]
  rw [finiteDirection_apply]
  unfold oldFourierDisplacement
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (a.val j * scalarMode (m j) x) • (Pi.single (m j).component (1 : ℝ) : TX))]
  apply Finset.sum_congr rfl
  intro j hj
  simp (config := {congrConsts := false}) only [truncateCoefficient, Finset.mem_range.mp hj, if_true, txModeFunction, smul_smul]

/-- The actual finite geometry is literally the original native prefix, not
an unnamed isomorphic polynomial. Every coefficient radius is unchanged. -/
theorem S_truncate_native (N : ℕ) (a : Coefficients c m epsilon)
    (z : C2GlobalSphere.StereoCoordinates) :
    extendNative c (S c m hepsilon (truncateCoefficient c m hepsilon N a)) z =
      displacement c (fun j : Fin N => m j.val) (fun j : Fin N => a.val j.val) z := by
  rw [S_truncate c m hepsilon]
  exact finiteDirection_native c _ _ z

theorem S_truncate_original_parameter (hsmall : epsilon ≤ 1/8) (N : ℕ)
    (a : Coefficients c m epsilon) :
    extendNative c (S c m hepsilon (truncateCoefficient c m hepsilon N a)) =
      NativePerturbationRegionReturn.fourierDisplacement c (1/2)
        (prefixParameter c m hepsilon hsmall a N) := by
  funext z
  rw [prefixParameter_displacement]
  exact S_truncate_native c m hepsilon N a z

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after ActualSmoothSeries; ROOT alone compiles.
Interiority means every INDIVIDUAL coefficient is strict. The infinite
brick has no ambient topological interior in the full smooth tangent.
The support I is any finite subset of the one fixed enumeration.
-/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (m : ℕ → Mode)
  (hepsilon : 0 < epsilon)

def Strict (a : Coefficients c m epsilon) : Prop := ∀ j, |a.val j| < delta c m epsilon j

def finiteVector (I : Finset ℕ) (b : ℕ → ℝ) : F := ∑ j ∈ I, b j • txMode (m j)

def lineCoordinate (I : Finset ℕ) (b : ℕ → ℝ) (a : Coefficients c m epsilon)
    (t : ℝ) (j : ℕ) : ℝ := a.val j + if j ∈ I then t * b j else 0

/-- Every fixed finite Fourier direction has a genuine legal interval through
every coefficientwise strict point; the interval can depend on I,b,a. -/
theorem finite_line_eventually_legal (a : Coefficients c m epsilon)
    (ha : Strict c m a) (I : Finset ℕ) (b : ℕ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, |lineCoordinate c m I b a t j| ≤ delta c m epsilon j := by
  have hin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ I,
      |a.val j + t * b j| < delta c m epsilon j := by
    apply (eventually_all_finset I).mpr
    intro j hj
    have hc : Continuous (fun t : ℝ => |a.val j + t * b j|) := by fun_prop
    have h0 : |a.val j + (0 : ℝ) * b j| < delta c m epsilon j := by simpa (config := {congrConsts := false}) using ha j
    exact (isOpen_Iio.preimage hc).mem_nhds h0
  filter_upwards [hin] with t ht j
  by_cases hj : j ∈ I
  · exact le_of_lt (by simpa (config := {congrConsts := false}) [lineCoordinate, hj] using ht j hj)
  · simpa (config := {congrConsts := false}) [lineCoordinate, hj] using a.property j

def lineCoefficient (I : Finset ℕ) (b : ℕ → ℝ) (a : Coefficients c m epsilon)
    (t : ℝ) (ht : ∀ j, |lineCoordinate c m I b a t j| ≤ delta c m epsilon j) :
    Coefficients c m epsilon := ⟨lineCoordinate c m I b a t, ht⟩

/-- Literal equality of actual smooth functions, including every derivative
by equality in F. It is not an abstract affine brick structure. -/
theorem S_lineCoefficient (I : Finset ℕ) (b : ℕ → ℝ)
    (a : Coefficients c m epsilon) (t : ℝ)
    (ht : ∀ j, |lineCoordinate c m I b a t j| ≤ delta c m epsilon j) :
    S c m hepsilon (lineCoefficient c m I b a t ht) =
      S c m hepsilon a + t • finiteVector m I b := by
  apply Subtype.ext
  funext x
  have hfin : Summable (fun j : ℕ =>
      if j ∈ I then (t*b j) • txModeFunction (m j) x else 0) :=
    summable_of_ne_finset_zero (s := I) (fun j hj => if_neg hj)
  change (∑' j : ℕ, (a.val j + if j ∈ I then t*b j else 0) • txModeFunction (m j) x) = _
  have hexp : (fun j : ℕ =>
      (a.val j + if j ∈ I then t*b j else 0) • txModeFunction (m j) x) =
      (fun j => a.val j • txModeFunction (m j) x +
        if j ∈ I then (t*b j) • txModeFunction (m j) x else 0) := by
    funext j
    split_ifs <;> simp (config := {congrConsts := false}) [add_smul]
  rw [hexp, (series_summable c m hepsilon a x).tsum_add hfin,
    tsum_eq_sum (s := I) (fun j hj => if_neg hj)]
  congr 1
  simp (config := {congrConsts := false}) only [finiteVector, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, txMode, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro j hj
  simp (config := {congrConsts := false}) [hj]

def BrickImage : Set F := Set.range (S c m hepsilon)

theorem finite_line_in_image (a : Coefficients c m epsilon)
    (ha : Strict c m a) (I : Finset ℕ) (b : ℕ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      S c m hepsilon a + t • finiteVector m I b ∈ BrickImage c m hepsilon := by
  filter_upwards [finite_line_eventually_legal c m a ha I b] with t ht
  exact ⟨lineCoefficient c m I b a t ht, S_lineCoefficient c m hepsilon I b a t ht⟩

include hepsilon in
/-- The CHECKED joint-interiority probability law is consumed once, before
arbitrary finite supports and coefficients. No countable intersection over
the uncountable b-family is needed: strictness is a pointwise universal law. -/
theorem strict_ae :
    ∀ᵐ a ∂ActualCoefficientBrick.actualCoefficientMeasure c m epsilon, Strict c m a := by
  filter_upwards [ActualCoefficientBrick.actualCoefficientMeasure_strict_ae c m epsilon hepsilon] with a ha
  intro j
  exact abs_lt.mpr (ha j)

theorem all_finite_lines_ae :
    ∀ᵐ a ∂ActualCoefficientBrick.actualCoefficientMeasure c m epsilon,
      ∀ (I : Finset ℕ) (b : ℕ → ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
        S c m hepsilon a + t • finiteVector m I b ∈ BrickImage c m hepsilon := by
  filter_upwards [strict_ae c m hepsilon] with a ha I b
  exact finite_line_in_image c m hepsilon a ha I b

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after CanonicalEnumeration and ActualFiniteLines.
This returns legal lines from the nonredundant enumeration to the ROOT-owned
density theorem stated using ALL constructor Mode labels. No density premise
or new kernel/Fejer construction is introduced here. ROOT alone compiles.
-/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

theorem half_lattice_alternative {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    PositiveHalf k ∨ PositiveHalf (-k) := by
  have hn : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hk
    ext i
    fin_cases i <;> simp_all (config := {congrConsts := false})
  simp (config := {congrConsts := false}) only [actualHalfFormula, Pi.neg_apply]
  omega

theorem normalization_neg (k : Fin 3 → ℤ) : normalization (-k) = normalization k := by
  simp (config := {congrConsts := false}) [actualNormalizationFormula]

theorem phase_neg (k : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : phase (-k) x = -phase k x := by
  simp (config := {congrConsts := false}) [actualPhaseFormula, Finset.sum_neg_distrib]

def reverseMode (m : Mode) : Mode := ⟨-m.frequency,m.wave,m.component⟩

def reverseSign (w : Wave) : ℝ := match w with
  | .cosine => 1
  | .sine => -1

theorem txMode_reverse (m : Mode) : txMode m = reverseSign m.wave • txMode (reverseMode m) := by
  apply Subtype.ext
  funext x
  cases hw : m.wave <;>
    simp (config := {congrConsts := false}) [reverseMode, reverseSign, txMode, txModeFunction, scalarMode,
      hw, normalization_neg, phase_neg, smul_smul]

/-- Every possibly redundant constructor mode is a scalar multiple of one
enumerated canonical mode. The zero sine gets scalar ZERO, not a fake label. -/
theorem actual_mode_canonicalization (m : Mode) :
    ∃ (j : ℕ) (r : ℝ), txMode m = r • txMode (modes j) := by
  by_cases hk : m.frequency = 0
  · let n : Mode := ⟨0,.cosine,m.component⟩
    obtain ⟨j,hj⟩ := modes_complete n (Or.inl ⟨rfl,rfl⟩)
    cases hw : m.wave
    · refine ⟨j,1,?_⟩
      rw [one_smul,hj]
      congr 1
      cases m
      simp_all (config := {congrConsts := false}) [n]
    · refine ⟨j,0,?_⟩
      rw [zero_smul]
      apply Subtype.ext
      funext x
      simp (config := {congrConsts := false}) [txMode,txModeFunction,scalarMode,hw,hk,actualPhaseFormula]
  · rcases half_lattice_alternative hk with hp | hn
    · obtain ⟨j,hj⟩ := modes_complete m (Or.inr hp)
      exact ⟨j,1,by rw [one_smul,hj]⟩
    · obtain ⟨j,hj⟩ := modes_complete (reverseMode m) (Or.inr hn)
      exact ⟨j,reverseSign m.wave,by rw [hj]; exact txMode_reverse m⟩

def canonicalDirections : Submodule ℝ F :=
  Submodule.span ℝ (Set.range (fun j : ℕ => txMode (modes j)))

/-- The dense-direction submodule is IDENTICAL before and after deleting
the redundant/zero source labels; no consumer loses a Fourier direction. -/
theorem canonicalDirections_eq_all :
    canonicalDirections = Submodule.span ℝ (Set.range txMode) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨j,rfl⟩
    exact Submodule.subset_span ⟨modes j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro u ⟨m,rfl⟩
    obtain ⟨j,r,h⟩ := actual_mode_canonicalization m
    rw [h]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨j,rfl⟩)

theorem canonicalDirection_finite (u : F) (hu : u ∈ canonicalDirections) :
    ∃ (I : Finset ℕ) (b : ℕ → ℝ), u = finiteVector modes I b := by
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  refine ⟨b.support,b,?_⟩
  simpa (config := {congrConsts := false}) [Finsupp.linearCombination_apply, Finsupp.sum, finiteVector] using hb.symm

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Pointwise legal lines now cover the ENTIRE algebraic Fourier direction
space used by the independently constructed actual smooth density result. -/
theorem full_Fourier_line_in_image (a : Coefficients c modes epsilon)
    (ha : Strict c modes a) (u : F) (hu : u ∈ Submodule.span ℝ (Set.range txMode)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), S c modes hepsilon a + t • u ∈ BrickImage c modes hepsilon := by
  rw [← canonicalDirections_eq_all] at hu
  obtain ⟨I,b,rfl⟩ := canonicalDirection_finite u hu
  exact finite_line_in_image c modes hepsilon a ha I b

theorem all_full_Fourier_lines_ae :
    ∀ᵐ a ∂ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon,
      ∀ u ∈ Submodule.span ℝ (Set.range txMode), ∀ᶠ t in 𝓝 (0 : ℝ),
        S c modes hepsilon a + t • u ∈ BrickImage c modes hepsilon := by
  filter_upwards [strict_ae c modes hepsilon] with a ha u hu
  exact full_Fourier_line_in_image c hepsilon a ha u hu

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after actual F, ActualModeBounds and ActualSmoothSeries.
ROOT alone compiles. Literal raw Lebesgue coefficient readouts on the full
smooth carrier, with their actual continuous linear maps. TX has max norm;
component pairing is written explicitly rather than assuming an inner product
instance or replacing the norm with Euclidean norm.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

def sourceMeasure : Measure SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source :=
  Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))

instance sourceMeasure_finite : IsFiniteMeasure sourceMeasure := by
  unfold sourceMeasure
  infer_instance

theorem sourceMeasure_eq_restrict :
    sourceMeasure = (volume : Measure SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source).restrict closedCube := by
  rw [sourceMeasure, ← Measure.restrict_pi_pi]
  simp (config := {congrConsts := false}) only [actualClosedCubeFormula, Set.pi_univ_Icc, ← MeasureTheory.volume_pi]

def sourceVolume : ℝ := (2 * Real.pi)^3

theorem sourceVolume_pos : 0 < sourceVolume := by unfold sourceVolume; positivity

theorem sourceMeasure_real_univ : sourceMeasure.real univ = sourceVolume := by
  rw [sourceMeasure_eq_restrict]
  simp (config := {congrConsts := false}) only [Measure.real, Measure.restrict_apply_univ, actualClosedCubeFormula]
  rw [Real.volume_Icc_pi_toReal (by intro i; linarith [Real.pi_pos])]
  simp (config := {congrConsts := false}) only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold sourceVolume
  congr 1
  ring

theorem source_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → W} (hf : Continuous f) : Integrable f sourceMeasure := by
  rw [sourceMeasure_eq_restrict]
  exact hf.continuousOn.integrableOn_compact closedCube_compact

def coefficient (m : Mode) (u : F) : ℝ :=
  ∫ x, u.val x m.component * scalarMode m x ∂sourceMeasure

theorem coefficient_integrable (m : Mode) (u : F) :
    Integrable (fun x => u.val x m.component * scalarMode m x) sourceMeasure :=
  source_integrable (((continuous_apply m.component).comp (smooth u).continuous).mul
    (scalarMode_smooth m).continuous)

def coefficientLinear (m : Mode) : F →ₗ[ℝ] ℝ where
  toFun := coefficient m
  map_add' u v := by
    change (∫ x, (u.val x m.component + v.val x m.component) * scalarMode m x
      ∂sourceMeasure) = _
    simp_rw [add_mul]
    exact integral_add (coefficient_integrable m u) (coefficient_integrable m v)
  map_smul' a u := by
    change (∫ x, (a * u.val x m.component) * scalarMode m x ∂sourceMeasure) = _
    simp_rw [mul_assoc]
    exact integral_const_mul _ _

theorem scalarMode_abs_le (m : Mode) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : |scalarMode m x| ≤ amplitudeBound := by
  cases hw : m.wave <;> simp (config := {congrConsts := false}) only [scalarMode, hw, abs_mul]
  · exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa (config := {congrConsts := false}) using normalization_abs_le m.frequency)
  · exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      (by simpa (config := {congrConsts := false}) using normalization_abs_le m.frequency)

theorem coefficient_bound (m : Mode) (u : F) :
    |coefficient m u| ≤ (amplitudeBound * sourceVolume) * ‖derivativeOnCube 0 u‖ := by
  have hg (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : ‖u.val x‖ ≤ ‖derivativeOnCube 0 u‖ := by
    simpa (config := {congrConsts := false}) only [norm_iteratedFDeriv_zero] using derivative_global_bound 0 u x
  have hb : ∀ᵐ x ∂sourceMeasure,
      ‖u.val x m.component * scalarMode m x‖ ≤ ‖derivativeOnCube 0 u‖ * amplitudeBound := by
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul ((norm_le_pi_norm (u.val x) m.component).trans (hg x))
      (scalarMode_abs_le m x) (abs_nonneg _) (norm_nonneg (derivativeOnCube 0 u))
  have h := norm_integral_le_of_norm_le_const hb
  rw [sourceMeasure_real_univ] at h
  simpa (config := {congrConsts := false}) only [coefficient, Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

/-- Continuity follows from the actual compact zeroth derivative observation
on NONNORMED F, with an explicit finite constant. -/
def coefficientCLM (m : Mode) : F →L[ℝ] ℝ :=
  ⟨coefficientLinear m, by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let C : ℝ := amplitudeBound * sourceVolume
    have hC : 0 ≤ C := mul_nonneg amplitudeBound_nonneg sourceVolume_pos.le
    have hη' : 0 < η / (C+1) := div_pos hη (by linarith)
    have hn := (Metric.tendsto_nhds (α := C(Cube,Tensor 0)) (β := F)
      (u := fun v : F => derivativeCLM 0 v) (f := 𝓝 u) (a := derivativeCLM 0 u)).mp
      ((derivativeCLM 0).continuous.tendsto u)
      (η/(C+1)) hη'
    filter_upwards [hn] with v hv
    calc
      dist (coefficientLinear m v) (coefficientLinear m u) =
          |coefficient m (v-u)| := by rw [Real.dist_eq, ← map_sub]; rfl
      _ ≤ C * ‖derivativeOnCube 0 (v-u)‖ := coefficient_bound m (v-u)
      _ = C * dist (derivativeCLM 0 v) (derivativeCLM 0 u) := by
        congr 1
        change ‖derivativeCLM 0 (v-u)‖ = dist (derivativeCLM 0 v) (derivativeCLM 0 u)
        rw [map_sub]
        exact (dist_eq_norm (derivativeCLM 0 v) (derivativeCLM 0 u)).symm
      _ < (C+1) * (η/(C+1)) := by
        have hd : 0 ≤ dist (derivativeCLM 0 v) (derivativeCLM 0 u) := dist_nonneg
        nlinarith
      _ = η := by field_simp⟩

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after ActualCoefficientFunctionals. ROOT compiles.
Raw-cube orthogonality is derived from the literal integer exponentials.
No orthogonality, Fourier completeness, coefficient extraction or density
assumption is introduced. Proposed source has NOT been typechecked here.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

def character (k : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : ℂ :=
  Complex.exp ((phase k x : ℂ) * Complex.I)

theorem phase_continuous (k : Fin 3 → ℤ) : Continuous (phase k) := by
  exact (phaseCLM k).continuous

theorem character_continuous (k : Fin 3 → ℤ) : Continuous (character k) := by
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (phase_continuous k)).mul continuous_const)

theorem phase_add (k l : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    phase (k+l) x = phase k x + phase l x := by
  simp (config := {congrConsts := false}) only [actualPhaseFormula, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem phase_sub (k l : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    phase (k-l) x = phase k x - phase l x := by
  simp (config := {congrConsts := false}) only [actualPhaseFormula, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem character_product (k : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    character k x = ∏ i : Fin 3,
      Complex.exp ((((k i : ℝ) * x i : ℝ) : ℂ) * Complex.I) := by
  simp (config := {congrConsts := false}) only [character, actualPhaseFormula, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem integer_character_integral (k : ℤ) :
    (∫ t in -Real.pi..Real.pi,
      Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
        if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp (config := {congrConsts := false}) [hk] <;> ring
  rw [if_neg hk]
  let z : ℂ := (k : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hf : (fun t : ℝ => Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      (fun t : ℝ => Complex.exp (z*t)) := by
    funext t
    congr 1
    dsimp [z]
    push_cast
    ring
  rw [hf, integral_exp_mul_complex hz]
  have hend : Complex.exp (z * (Real.pi : ℂ)) = Complex.exp (z * (-Real.pi : ℂ)) := by
    have hexp : z * (Real.pi : ℂ) =
        z * (-Real.pi : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [z]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp (config := {congrConsts := false}) [hend]

theorem integer_character_setIntegral (k : ℤ) :
    (∫ t, Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)
      ∂((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))) =
        if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact integer_character_integral k

theorem character_integral (k : Fin 3 → ℤ) :
    (∫ x, character k x ∂sourceMeasure) =
      if k = 0 then (sourceVolume : ℂ) else 0 := by
  simp_rw [character_product]
  rw [sourceMeasure]
  rw [show (∫ x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source, ∏ i : Fin 3,
      Complex.exp ((((k i : ℝ) * x i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))) =
      ∏ i : Fin 3, ∫ t, Complex.exp ((((k i : ℝ) * t : ℝ) : ℂ) * Complex.I)
        ∂((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) from
    integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 =>
      (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))
      (fun (i : Fin 3) (t : ℝ) => Complex.exp ((((k i : ℝ) * t : ℝ) : ℂ) * Complex.I))]
  simp_rw [integer_character_setIntegral]
  by_cases hk : k = 0
  · simp (config := {congrConsts := false}) [hk, sourceVolume]
  · rw [if_neg hk]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp (config := {congrConsts := false}) [hi])

def zeroIndicator (k : Fin 3 → ℤ) : ℝ := if k = 0 then 1 else 0

theorem cosine_integral (k : Fin 3 → ℤ) :
    (∫ x, Real.cos (phase k x) ∂sourceMeasure) = sourceVolume * zeroIndicator k := by
  have h := congrArg Complex.re (character_integral k)
  change RCLike.re (∫ x, character k x ∂sourceMeasure) = _ at h
  rw [← integral_re (source_integrable (character_continuous k))] at h
  by_cases hk : k = 0 <;>
    simpa (config := {congrConsts := false}) [character, Complex.exp_re, zeroIndicator, hk] using h

theorem sine_integral (k : Fin 3 → ℤ) :
    (∫ x, Real.sin (phase k x) ∂sourceMeasure) = 0 := by
  have h := congrArg Complex.im (character_integral k)
  change RCLike.im (∫ x, character k x ∂sourceMeasure) = _ at h
  rw [← integral_im (source_integrable (character_continuous k))] at h
  by_cases hk : k = 0 <;>
    simpa (config := {congrConsts := false}) [character, Complex.exp_im, hk] using h

theorem cosine_cosine_integral (k l : Fin 3 → ℤ) :
    (∫ x, Real.cos (phase k x) * Real.cos (phase l x) ∂sourceMeasure) =
      sourceVolume / 2 * (zeroIndicator (k-l) + zeroIndicator (k+l)) := by
  have h : 2 * (∫ x, Real.cos (phase k x) * Real.cos (phase l x) ∂sourceMeasure) =
      sourceVolume * zeroIndicator (k-l) + sourceVolume * zeroIndicator (k+l) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x, Real.cos (phase (k-l) x) + Real.cos (phase (k+l) x) ∂sourceMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        rw [phase_sub, phase_add]
        nlinarith [Real.two_mul_cos_mul_cos (phase k x) (phase l x)]
      _ = _ := by
        rw [integral_add
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.cos (phase (k-l) x))
            (Real.continuous_cos.comp (phase_continuous (k-l))))
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.cos (phase (k+l) x))
            (Real.continuous_cos.comp (phase_continuous (k+l)))),
          cosine_integral, cosine_integral]
  linarith

theorem sine_sine_integral (k l : Fin 3 → ℤ) :
    (∫ x, Real.sin (phase k x) * Real.sin (phase l x) ∂sourceMeasure) =
      sourceVolume / 2 * (zeroIndicator (k-l) - zeroIndicator (k+l)) := by
  have h : 2 * (∫ x, Real.sin (phase k x) * Real.sin (phase l x) ∂sourceMeasure) =
      sourceVolume * zeroIndicator (k-l) - sourceVolume * zeroIndicator (k+l) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x, Real.cos (phase (k-l) x) - Real.cos (phase (k+l) x) ∂sourceMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        rw [phase_sub, phase_add]
        nlinarith [Real.two_mul_sin_mul_sin (phase k x) (phase l x)]
      _ = _ := by
        rw [integral_sub
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.cos (phase (k-l) x))
            (Real.continuous_cos.comp (phase_continuous (k-l))))
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.cos (phase (k+l) x))
            (Real.continuous_cos.comp (phase_continuous (k+l)))),
          cosine_integral, cosine_integral]
  linarith

theorem sine_cosine_integral (k l : Fin 3 → ℤ) :
    (∫ x, Real.sin (phase k x) * Real.cos (phase l x) ∂sourceMeasure) = 0 := by
  have h : 2 * (∫ x, Real.sin (phase k x) * Real.cos (phase l x) ∂sourceMeasure) = 0 := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x, Real.sin (phase (k-l) x) + Real.sin (phase (k+l) x) ∂sourceMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        rw [phase_sub, phase_add]
        nlinarith [Real.two_mul_sin_mul_cos (phase k x) (phase l x)]
      _ = _ := by
        rw [integral_add
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.sin (phase (k-l) x))
            (Real.continuous_sin.comp (phase_continuous (k-l))))
          (source_integrable (f := fun x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => Real.sin (phase (k+l) x))
            (Real.continuous_sin.comp (phase_continuous (k+l)))),
          sine_integral, sine_integral, add_zero]
  linarith

theorem cosine_sine_integral (k l : Fin 3 → ℤ) :
    (∫ x, Real.cos (phase k x) * Real.sin (phase l x) ∂sourceMeasure) = 0 := by
  simpa (config := {congrConsts := false}) only [mul_comm] using sine_cosine_integral l k

theorem normalization_square (k : Fin 3 → ℤ) :
    (normalization k)^2 = if k = 0 then 1/sourceVolume else 2/sourceVolume := by
  rw [actualNormalizationFormula]
  unfold sourceVolume
  split_ifs <;> simp (config := {congrConsts := false}) only [div_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (2*Real.pi)^3),
    Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), one_div]

theorem canonical_nonzero_positive {m : Mode} (hm : CanonicalMode m)
    (hk : m.frequency ≠ 0) : PositiveHalf m.frequency := by
  rcases hm with hm | hm
  · exact (hk hm.1).elim
  · exact hm

theorem canonical_sum_eq_zero {m n : Mode} (hm : CanonicalMode m) (hn : CanonicalMode n)
    (hs : m.frequency + n.frequency = 0) : m.frequency = 0 ∧ n.frequency = 0 := by
  by_cases hk : m.frequency = 0
  · exact ⟨hk, by simpa (config := {congrConsts := false}) [hk] using hs⟩
  have hl : n.frequency ≠ 0 := by intro h; apply hk; simpa (config := {congrConsts := false}) [h] using hs
  have heq : m.frequency = -n.frequency := eq_neg_of_add_eq_zero_left hs
  have hp := canonical_nonzero_positive hm hk
  rw [heq] at hp
  exact ((positiveHalf_not_negative (canonical_nonzero_positive hn hl)) hp).elim

theorem canonical_distinct_frequency_indicators {m n : Mode}
    (hm : CanonicalMode m) (hn : CanonicalMode n) (hk : m.frequency ≠ n.frequency) :
    zeroIndicator (m.frequency-n.frequency) = 0 ∧
      zeroIndicator (m.frequency+n.frequency) = 0 := by
  constructor
  · simp (config := {congrConsts := false}) [zeroIndicator, sub_ne_zero.mpr hk]
  · have hs : m.frequency + n.frequency ≠ 0 := by
      intro hs
      obtain ⟨h0,h1⟩ := canonical_sum_eq_zero hm hn hs
      exact hk (h0.trans h1.symm)
    simp (config := {congrConsts := false}) [zeroIndicator, hs]

theorem scalarMode_as_raw (m : Mode) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    scalarMode m x = normalization m.frequency * rawWave m.wave (phase m.frequency x) := by
  cases hw : m.wave <;> simp (config := {congrConsts := false}) [scalarMode, rawWave, hw]

theorem scalar_pairing_factor (m n : Mode) :
    (∫ x, scalarMode n x * scalarMode m x ∂sourceMeasure) =
      (normalization n.frequency * normalization m.frequency) *
        (∫ x, rawWave n.wave (phase n.frequency x) *
          rawWave m.wave (phase m.frequency x) ∂sourceMeasure) := by
  calc
    _ = ∫ x, (normalization n.frequency * normalization m.frequency) *
        (rawWave n.wave (phase n.frequency x) * rawWave m.wave (phase m.frequency x))
          ∂sourceMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      rw [scalarMode_as_raw, scalarMode_as_raw]
      ring
    _ = _ := integral_const_mul _ _

/-- Off-diagonal raw normalized scalar pairing is zero; no basis or
completeness theorem is supplied as a hypothesis. -/
theorem scalar_pairing_off_frequency {m n : Mode}
    (hm : CanonicalMode m) (hn : CanonicalMode n) (hk : m.frequency ≠ n.frequency) :
    (∫ x, scalarMode n x * scalarMode m x ∂sourceMeasure) = 0 := by
  have h := canonical_distinct_frequency_indicators hn hm (Ne.symm hk)
  rw [scalar_pairing_factor]
  cases hw : m.wave <;> cases hv : n.wave <;> simp (config := {congrConsts := false}) only [rawWave, hw, hv]
  · rw [cosine_cosine_integral, h.1, h.2]; ring
  · rw [sine_cosine_integral]; ring
  · rw [cosine_sine_integral]; ring
  · rw [sine_sine_integral, h.1, h.2]; ring

theorem scalar_pairing_diag (m : Mode) (hm : CanonicalMode m) :
    (∫ x, scalarMode m x * scalarMode m x ∂sourceMeasure) = 1 := by
  have hV := sourceVolume_pos
  rw [scalar_pairing_factor]
  by_cases hk : m.frequency = 0
  · have hw := canonical_zero_cosine hm hk
    simp (config := {congrConsts := false}) only [hk, hw, rawWave, actualPhaseFormula, Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, Real.cos_zero, mul_one]
    rw [integral_const, sourceMeasure_real_univ, smul_eq_mul]
    have hn := normalization_square (0 : Fin 3 → ℤ)
    rw [if_pos rfl] at hn
    rw [← pow_two, hn]
    field_simp [ne_of_gt hV]
  · have hsum : m.frequency + m.frequency ≠ 0 := by
      intro h
      exact hk (canonical_sum_eq_zero hm hm h).1
    cases hw : m.wave <;> simp (config := {congrConsts := false}) only [rawWave, hw]
    · rw [cosine_cosine_integral]
      simp (config := {congrConsts := false}) only [sub_self, zeroIndicator, if_pos rfl, if_neg hsum, add_zero]
      have hn := normalization_square m.frequency
      rw [if_neg hk] at hn
      rw [← pow_two, hn]
      field_simp [ne_of_gt hV]
      <;> simp (config := {congrConsts := false}) <;> ring
    · rw [sine_sine_integral]
      simp (config := {congrConsts := false}) only [sub_self, zeroIndicator, if_pos rfl, if_neg hsum, sub_zero]
      have hn := normalization_square m.frequency
      rw [if_neg hk] at hn
      rw [← pow_two, hn]
      field_simp [ne_of_gt hV]
      <;> simp (config := {congrConsts := false}) <;> ring

theorem scalar_pairing_mixed (m n : Mode) (hk : m.frequency = n.frequency)
    (hw : m.wave ≠ n.wave) :
    (∫ x, scalarMode n x * scalarMode m x ∂sourceMeasure) = 0 := by
  rw [scalar_pairing_factor]
  cases hm : m.wave <;> cases hn : n.wave <;> simp_all (config := {congrConsts := false}) only [ne_eq, not_true_eq_false]
  all_goals simp (config := {congrConsts := false}) only [rawWave, hm, hn]
  · rw [sine_cosine_integral]; ring
  · rw [cosine_sine_integral]; ring

/-- Full real L2 orthonormality with the actual source normalization and all
four TX components, expressed as the literal coefficient functional. -/
theorem actual_mode_orthogonality (m n : Mode) (hm : CanonicalMode m) (hn : CanonicalMode n) :
    coefficient m (txMode n) = if m = n then 1 else 0 := by
  by_cases hA : n.component = m.component
  · have hreduce : coefficient m (txMode n) =
        ∫ x, scalarMode n x * scalarMode m x ∂sourceMeasure := by
      simp (config := {congrConsts := false}) [coefficient, txMode, txModeFunction, Pi.single_apply, hA]
    rw [hreduce]
    by_cases heq : m = n
    · subst n
      rw [if_pos rfl]
      exact scalar_pairing_diag m hm
    rw [if_neg heq]
    by_cases hk : m.frequency = n.frequency
    · have hw : m.wave ≠ n.wave := by
        intro hw
        apply heq
        cases m
        cases n
        simp_all (config := {congrConsts := false})
      exact scalar_pairing_mixed m n hk hw
    · exact scalar_pairing_off_frequency hm hn hk
  · have heq : m ≠ n := by intro h; subst n; exact hA rfl
    simp (config := {congrConsts := false}) [coefficient, txMode, txModeFunction, Pi.single_apply, hA, Ne.symm hA, heq]

theorem enumeration_orthogonality (i j : ℕ) :
    coefficient (modes i) (txMode (modes j)) = if i = j then 1 else 0 := by
  rw [actual_mode_orthogonality _ _ (modes_canonical i) (modes_canonical j)]
  simp (config := {congrConsts := false}) only [modes_injective.eq_iff]

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after ActualOrthogonality, ActualSmoothSeries,
ActualCoefficientFunctionals, ActualFiniteLines; ROOT alone compiles.
No S/extraction/homeomorphism assumption. The actual coefficient integral
is continuous, the actual finite sums converge in F, and orthogonality
returns each literal a_j. The sole enumeration is the constructed bijection.
-/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def finitePrefix (N : ℕ) (a : Coefficients c modes epsilon) : F :=
  ∑ j ∈ Finset.range N, a.val j • txMode (modes j)

theorem finitePrefix_derivative (N n : ℕ) (a : Coefficients c modes epsilon) :
    derivativeOnCube n (finitePrefix c N a) =
      ∑ j ∈ Finset.range N, jetTerm c modes n j a := by
  change derivativeLinear n (∑ j ∈ Finset.range N, a.val j • txMode (modes j)) = _
  simp (config := {congrConsts := false}) only [map_sum, map_smul]
  rfl

/-- Actual finite sums converge in the independently defined ALL-derivative
topology on F, with no norm or artificial series carrier. -/
theorem finitePrefix_tendsto (a : Coefficients c modes epsilon) :
    Tendsto (fun N => finitePrefix c N a) atTop (𝓝 (S c modes hepsilon a)) := by
  change Tendsto (fun N => finitePrefix c N a) atTop
    (@nhds F (TopologicalSpace.induced allDerivativesLinear inferInstance) (S c modes hepsilon a))
  rw [nhds_induced]
  apply tendsto_comap_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro n
  change Tendsto (fun N => derivativeOnCube n (finitePrefix c N a)) atTop
    (𝓝 (derivativeOnCube n (S c modes hepsilon a)))
  simp_rw [finitePrefix_derivative, S_derivativeOnCube c modes hepsilon]
  exact (jetTerm_summable c modes hepsilon n a).hasSum.tendsto_sum_nat

theorem finitePrefix_coefficient (N i : ℕ) (a : Coefficients c modes epsilon) :
    coefficient (modes i) (finitePrefix c N a) = if i < N then a.val i else 0 := by
  change coefficientLinear (modes i) (∑ j ∈ Finset.range N, a.val j • txMode (modes j)) = _
  simp (config := {congrConsts := false}) only [map_sum, map_smul, RingHom.id_apply]
  change (∑ j ∈ Finset.range N, a.val j * coefficient (modes i) (txMode (modes j))) = _
  simp_rw [enumeration_orthogonality]
  simp (config := {congrConsts := false}) [Finset.mem_range, eq_comm]

/-- Literal coordinate extraction for the actual smooth series. This does
not infer injectivity from countability, a formal jet tower, or density. -/
theorem coefficient_extract (a : Coefficients c modes epsilon) (j : ℕ) :
    coefficient (modes j) (S c modes hepsilon a) = a.val j := by
  have hlim := ((coefficientCLM (modes j)).continuous.tendsto
    (S c modes hepsilon a)).comp (finitePrefix_tendsto c hepsilon a)
  have hev : (fun N => coefficient (modes j) (finitePrefix c N a)) =ᶠ[atTop]
      (fun _N => a.val j) := by
    filter_upwards [eventually_gt_atTop j] with N hN
    rw [finitePrefix_coefficient c N j a, if_pos hN]
  have hconst : Tendsto (fun N => coefficient (modes j) (finitePrefix c N a)) atTop
      (𝓝 (a.val j)) := tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique hlim hconst

theorem S_injective : Injective (S c modes hepsilon) := by
  intro a b hab
  apply Subtype.ext
  funext j
  calc
    a.val j = coefficient (modes j) (S c modes hepsilon a) :=
      (coefficient_extract c hepsilon a j).symm
    _ = coefficient (modes j) (S c modes hepsilon b) := congrArg (coefficient (modes j)) hab
    _ = b.val j := coefficient_extract c hepsilon b j

def imageCoefficient (u : BrickImage c modes hepsilon) : Coefficients c modes epsilon :=
  ⟨fun j => coefficient (modes j) u.val, by
    intro j
    change |coefficient (modes j) u.val| ≤ delta c modes epsilon j
    obtain ⟨a,ha⟩ := u.property
    rw [← ha, coefficient_extract c hepsilon a j]
    exact a.property j⟩

theorem imageCoefficient_S (a : Coefficients c modes epsilon) :
    imageCoefficient c hepsilon ⟨S c modes hepsilon a, ⟨a,rfl⟩⟩ = a := by
  apply Subtype.ext
  funext j
  exact coefficient_extract c hepsilon a j

/-- An actual homeomorphism onto the actual smooth image. Its inverse is
the concrete raw-cube Fourier coefficient map, not Classical.choose. -/
def seriesHomeomorph : Coefficients c modes epsilon ≃ₜ BrickImage c modes hepsilon where
  toFun a := ⟨S c modes hepsilon a, ⟨a,rfl⟩⟩
  invFun := imageCoefficient c hepsilon
  left_inv := imageCoefficient_S c hepsilon
  right_inv u := by
    apply Subtype.ext
    obtain ⟨a,ha⟩ := u.property
    have hcoeff : imageCoefficient c hepsilon u = a := by
      apply Subtype.ext
      funext j
      change coefficient (modes j) u.val = a.val j
      rw [← ha, coefficient_extract c hepsilon a j]
    change S c modes hepsilon (imageCoefficient c hepsilon u) = u.val
    rw [hcoeff]
    exact ha
  continuous_toFun := (S_continuous c modes hepsilon).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (coefficientCLM (modes j)).continuous.comp continuous_subtype_val

/-- Every original Fin N coefficient readout is returned LITERALLY, for
arbitrary N, with neither permutation nor subsequent rescaling. -/
theorem coefficient_prefix_return (N : ℕ) (a : Coefficients c modes epsilon) :
    (fun j : Fin N => coefficient (modes j.val) (S c modes hepsilon a)) =
      (fun j : Fin N => a.val j.val) := by
  funext j
  exact coefficient_extract c hepsilon a j.val

theorem coefficient_subtype_prefix_return (N : ℕ) (a : Coefficients c modes epsilon) :
    ActualCoefficientBrick.actualPrefix c modes epsilon N
      (imageCoefficient c hepsilon ⟨S c modes hepsilon a,⟨a,rfl⟩⟩) =
        ActualCoefficientBrick.actualPrefix c modes epsilon N a := by
  rw [imageCoefficient_S c hepsilon a]

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end


/-!
P6557 SOURCE FRAGMENT after ActualSmoothSeries. ROOT alone compiles.
Compactness is earned from the actual coefficient product and the constructed
continuous S, with no boundedness axiom or norm on F.
-/
noncomputable section
open Set Function Filter
open scoped Topology Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent

instance coefficientIntervalCompact (r : ℝ) : CompactSpace (ActualCoefficientBrick.Interval r) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (m : ℕ → Mode)

theorem coefficientCarrier_isCompact : IsCompact (Set.univ : Set (Coefficients c m epsilon)) := by
  have hp : IsCompact (Set.univ : Set (ActualCoefficientBrick.ActualBrick c m epsilon)) :=
    isCompact_univ
  have h := hp.image (ActualCoefficientBrick.toActualCoefficients_continuous c m epsilon)
  have hs : Surjective (ActualCoefficientBrick.toActualCoefficients c m epsilon) :=
    (ActualCoefficientBrick.actualCoefficientsEquiv c m epsilon).surjective
  simpa (config := {congrConsts := false}) only [Set.image_univ, hs.range_eq] using h

theorem actualBrickImage_isCompact (hepsilon : 0 < epsilon) :
    IsCompact (BrickImage c m hepsilon) := by
  simpa (config := {congrConsts := false}) only [Set.image_univ, BrickImage] using
    (coefficientCarrier_isCompact c m).image (S_continuous c m hepsilon)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Brick
end

/-!
P6558 / original V2.C3.BRACKETS. APPEND FRAGMENT, NOT COMPILED.
Append after ActualSmoothFiniteJetDomainSource008 (or its repaired successor).
Add import SixBirdsQGGR.Continuum.ActualNativeNormalVariation in the owner header.
ROOT alone compiles. No norm on F, no supplied prolongation or closure record.
The zero-collar source gluing, joint periodic density/open locus, and actual
native specialization are supplied in companion fragments. Nothing here is
compiler-qualified; this file alone does not close original C3.
-/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.JetProlongation
open SmoothTangent
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical

abbrev Carrier (s : ℕ) := SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × FiniteJet s

/-- Actual full ordered tensor tower, at any source point. -/
def jetAt (s : ℕ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : FiniteJet s :=
  fun i => iteratedFDeriv ℝ i.val u.val x

def restrictJet (a b : ℕ) (hab : a ≤ b) : FiniteJet b →L[ℝ] FiniteJet a :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (⟨i.val, by omega⟩ : Fin (b+1))

@[simp] theorem restrictJet_actual (a b : ℕ) (hab : a ≤ b) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    restrictJet a b hab (jetAt b u x) = jetAt a u x := rfl

/-- Currying the NEXT tensor supplies the derivative of each lower slot.
This is linear in the supplied tensor tower; no integrability condition on
arbitrary formal jets is imposed. Actual jets are substituted in the theorem. -/
def shiftLinear (s : ℕ) : FiniteJet (s+1) →ₗ[ℝ] (SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] FiniteJet s) where
  toFun z := ContinuousLinearMap.pi fun i : Fin (s+1) =>
    (z (⟨i.val+1,by omega⟩ : Fin ((s+1)+1))).curryLeft
  map_add' z w := by ext v i a; rfl
  map_smul' c z := by ext v i a; rfl

def shift (s : ℕ) : FiniteJet (s+1) →L[ℝ] (SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] FiniteJet s) :=
  { toLinearMap := shiftLinear s
    cont := by
      change Continuous (fun z : FiniteJet (s+1) => shiftLinear s z)
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
        (E := FiniteJet (s+1)) (F' := SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] FiniteJet s) (shiftLinear s) }

def dropJet (s : ℕ) : Carrier (s+1) →L[ℝ] Carrier s :=
  (ContinuousLinearMap.fst ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source (FiniteJet (s+1))).prod
    ((restrictJet s (s+1) (Nat.le_succ s)).comp
      (ContinuousLinearMap.snd ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source (FiniteJet (s+1))))

def tangentLift (s : ℕ) (q : Carrier (s+1)) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] Carrier s :=
  (ContinuousLinearMap.id ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source).prod (shift s q.2)

@[simp] theorem dropJet_actual (s : ℕ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    dropJet s (x,jetAt (s+1) u x) = (x,jetAt s u x) := rfl

theorem tangentLift_smooth (s : ℕ) : ContDiff ℝ ∞ (tangentLift s) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact contDiff_const.prodMk
    (((shift s).contDiff.comp contDiff_snd).clm_apply contDiff_const)

theorem jetAt_smooth (s : ℕ) (u : F) : ContDiff ℝ ∞ (jetAt s u) := by
  apply contDiff_pi.mpr
  intro i
  exact (smooth u).iteratedFDeriv_right
    (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

/-- Actual derivative of the actual jet map, by Mathlib's defining recursion. -/
theorem jetAt_hasFDerivAt (s : ℕ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    HasFDerivAt (jetAt s u) (shift s (jetAt (s+1) u x)) x := by
  change HasFDerivAt (fun (y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (i : Fin (s+1)) => iteratedFDeriv ℝ i.val u.val y)
    (ContinuousLinearMap.pi (fun i : Fin (s+1) =>
      (iteratedFDeriv ℝ (i.val+1) u.val x).curryLeft)) x
  apply hasFDerivAt_pi.mpr
  intro i
  have hc : ContDiff ℝ ∞ (iteratedFDeriv ℝ i.val u.val) :=
    (smooth u).iteratedFDeriv_right
      (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have h : HasFDerivAt (iteratedFDeriv ℝ i.val u.val)
      (fderiv ℝ (iteratedFDeriv ℝ i.val u.val) x) x :=
    (hc.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  simpa (config := {congrConsts := false}) only [fderiv_iteratedFDeriv] using h


theorem graph_hasFDerivAt (s : ℕ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    HasFDerivAt (fun y => (y,jetAt s u y))
      (tangentLift s (x,jetAt (s+1) u x)) x :=
  (hasFDerivAt_id x).prodMk (jetAt_hasFDerivAt s u x)

/-- One recurrence constructs every order. It is an ordinary finite-dimensional
fderiv followed by the independently constructed tangent lift. -/
def prolong (ell : ℕ) : (n : ℕ) → (Carrier ell → TX) → Carrier (ell+n) → Tensor n :=
  Nat.rec (motive := fun n => (Carrier ell → TX) → Carrier (ell+n) → Tensor n)
    (fun V q => (continuousMultilinearCurryFin0 ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source TX).symm (V q))
    (fun n previous V q =>
      ((fderiv ℝ (previous V) (dropJet (ell+n) q)).comp
        (tangentLift (ell+n) q)).uncurryLeft)

/-- The locus is only pulled back along actual jet truncation. No assertion
about smoothness of totalized derivatives outside the admitted locus. -/
def prolongLocus (ell : ℕ) : (n : ℕ) → Set (Carrier ell) → Set (Carrier (ell+n)) :=
  Nat.rec (motive := fun n => Set (Carrier ell) → Set (Carrier (ell+n)))
    (fun Ω => Ω)
    (fun n previous Ω => (dropJet (ell+n)) ⁻¹' previous Ω)

theorem prolongLocus_open (ell n : ℕ) (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) :
    IsOpen (prolongLocus ell n Ω) := by
  induction n with
  | zero => exact hΩ
  | succ n ih => exact ih.preimage (dropJet (ell+n)).continuous

@[simp] theorem prolongLocus_actual (ell n : ℕ) (Ω : Set (Carrier ell))
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (x,jetAt (ell+n) u x) ∈ prolongLocus ell n Ω ↔ (x,jetAt ell u x) ∈ Ω := by
  induction n with
  | zero => rfl
  | succ n ih => simpa (config := {congrConsts := false}) only [prolongLocus, mem_preimage, dropJet_actual] using ih

/-- Finite-dimensional smoothness is a theorem of the construction. -/
theorem prolong_smooth (ell n : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (prolong ell n V) (prolongLocus ell n Ω) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source TX).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hV
  | succ n ih =>
    have hd := ih.fderiv_of_isOpen (m := ∞) (prolongLocus_open ell n Ω hΩ)
      (show (∞ : WithTop ℕ∞)+1 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    have hc := hd.comp (dropJet (ell+n)).contDiff.contDiffOn (fun _ h => h)
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) TX).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hc.clm_comp (tangentLift_smooth (ell+n)).contDiffOn)

def localField (ell : ℕ) (V : Carrier ell → TX) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : TX :=
  V (x,jetAt ell u x)

/-- ONE theorem for every finite derivative order of the ACTUAL function.
Its only geometric premise is local admission to the independent smooth V.
The derivative/jet equality, finite-jet order and smooth prolongation are not inputs. -/
theorem prolong_actual (ell n : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hx : (x,jetAt ell u x) ∈ Ω) :
    iteratedFDeriv ℝ n (localField ell V u) x =
      prolong ell n V (x,jetAt (ell+n) u x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hnear : ∀ᶠ y in 𝓝 x, (y,jetAt ell u y) ∈ Ω :=
      ((continuous_id.prodMk (jetAt_smooth ell u).continuous).continuousAt)
        (hΩ.mem_nhds hx)
    have heq : (fun y => prolong ell n V (y,jetAt (ell+n) u y)) =ᶠ[𝓝 x]
        iteratedFDeriv ℝ n (localField ell V u) :=
      hnear.mono (fun y hy => (ih y hy).symm)
    have hmem : (x,jetAt (ell+n) u x) ∈ prolongLocus ell n Ω :=
      (prolongLocus_actual ell n Ω u x).mpr hx
    have hp := (((prolong_smooth ell n V Ω hΩ hV).contDiffAt
      ((prolongLocus_open ell n Ω hΩ).mem_nhds hmem)).differentiableAt
        (by simp (config := {congrConsts := false}))).hasFDerivAt.comp x (graph_hasFDerivAt (ell+n) u x)
    change HasFDerivAt (fun y => prolong ell n V (y,jetAt (ell+n) u y)) _ x at hp
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_left, ← heq.fderiv_eq, hp.fderiv]
    rfl

/-- Put every prolonged tensor through m on ONE finite-dimensional tower. -/
def prolongedJet (ell m : ℕ) (V : Carrier ell → TX)
    (q : Carrier (ell+m)) : FiniteJet m := fun i =>
  prolong ell i.val V
    (q.1, restrictJet (ell+i.val) (ell+m) (by omega) q.2)

@[simp] theorem prolongedJet_actual (ell m : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hx : (x,jetAt ell u x) ∈ Ω) :
    (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val (localField ell V u) x) =
      prolongedJet ell m V (x,jetAt (ell+m) u x) := by
  funext i
  exact prolong_actual ell i.val V Ω hΩ hV u x hx

/-- All finitely many subtowers used by prolongedJet, on ONE open locus. -/
def subtower (ell m : ℕ) (i : Fin (m+1)) : Carrier (ell+m) →L[ℝ] Carrier (ell+i.val) :=
  (ContinuousLinearMap.fst ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source (FiniteJet (ell+m))).prod
    ((restrictJet (ell+i.val) (ell+m) (by omega)).comp
      (ContinuousLinearMap.snd ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source (FiniteJet (ell+m))))

def jetLocus (ell m : ℕ) (Ω : Set (Carrier ell)) : Set (Carrier (ell+m)) :=
  {q | ∀ i : Fin (m+1), subtower ell m i q ∈ prolongLocus ell i.val Ω}

theorem jetLocus_open (ell m : ℕ) (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) :
    IsOpen (jetLocus ell m Ω) := by
  unfold jetLocus
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (prolongLocus_open ell i.val Ω hΩ).preimage (subtower ell m i).continuous

@[simp] theorem jetLocus_actual (ell m : ℕ) (Ω : Set (Carrier ell))
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (x,jetAt (ell+m) u x) ∈ jetLocus ell m Ω ↔ (x,jetAt ell u x) ∈ Ω := by
  simp (config := {congrConsts := false}) only [jetLocus, mem_setOf_eq, subtower, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', restrictJet_actual, prolongLocus_actual, forall_const]

theorem prolongedJet_smooth (ell m : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (prolongedJet ell m V) (jetLocus ell m Ω) := by
  apply contDiffOn_pi.mpr
  intro i
  exact (prolong_smooth ell i.val V Ω hΩ hV).comp
    (subtower ell m i).contDiff.contDiffOn (fun q hq => hq i)

section IntegralReturn
variable {B Y W : Type*}
variable [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
variable [MeasurableSpace B] [BorelSpace B]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def jetAlong (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)) (m : ℕ) : F →L[ℝ] C(B,FiniteJet m) :=
  (assembleProfilesCLM m).comp
    (ContinuousLinearMap.pi fun i : Fin (m+1) => derivativeAlongCLM r i.val)

@[simp] theorem jetAlong_apply (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)) (m : ℕ) (u : F) (b : B) :
    jetAlong r m u b = jetAt m u (r b) := rfl

/-- Constructed closure density. Its order is ell+m, with no extra derivative.
The first variable is (the original base datum, the observation point). -/
def derivedDensity (ell m : ℕ) (V : Carrier ell → TX)
    (g : Y × FiniteJet m → W) : (Y × SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) × FiniteJet (ell+m) → W := fun q =>
  (fderiv ℝ g (q.1.1, restrictJet m (ell+m) (by omega) q.2))
    (0, prolongedJet ell m V (q.1.2,q.2))

def densityLocus (ell m : ℕ) (Γ : Set (Y × FiniteJet m))
    (Ω : Set (Carrier ell)) : Set ((Y × SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) × FiniteJet (ell+m)) :=
  {q | (q.1.1, restrictJet m (ell+m) (by omega) q.2) ∈ Γ ∧
    (q.1.2,q.2) ∈ jetLocus ell m Ω}

theorem densityLocus_open (ell m : ℕ) (Γ : Set (Y × FiniteJet m))
    (Ω : Set (Carrier ell)) (hΓ : IsOpen Γ) (hΩ : IsOpen Ω) :
    IsOpen (densityLocus ell m Γ Ω) :=
  (hΓ.preimage ((continuous_fst.fst).prodMk
    ((restrictJet m (ell+m) (by omega)).continuous.comp continuous_snd))).inter
      ((jetLocus_open ell m Ω hΩ).preimage
        (continuous_fst.snd.prodMk continuous_snd))

@[simp] theorem densityLocus_actual (ell m : ℕ) (Γ : Set (Y × FiniteJet m))
    (Ω : Set (Carrier ell)) (u : F) (y : Y) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    ((y,x),jetAt (ell+m) u x) ∈ densityLocus ell m Γ Ω ↔
      (y,jetAt m u x) ∈ Γ ∧ (x,jetAt ell u x) ∈ Ω := by
  simp (config := {congrConsts := false}) only [densityLocus, mem_setOf_eq, restrictJet_actual, jetLocus_actual]

/-- Smooth finite-dimensional closure density, independently earned from g,V. -/
theorem derivedDensity_smooth (ell m : ℕ) (V : Carrier ell → TX)
    (g : Y × FiniteJet m → W) (Γ : Set (Y × FiniteJet m))
    (Ω : Set (Carrier ell)) (hΓ : IsOpen Γ) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Γ) (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (derivedDensity ell m V g) (densityLocus ell m Γ Ω) := by
  have hp : ContDiff ℝ ∞ (fun q : (Y × SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) × FiniteJet (ell+m) =>
      (q.1.1,restrictJet m (ell+m) (by omega) q.2)) :=
    (contDiff_fst.fst).prodMk
      ((restrictJet m (ell+m) (by omega)).contDiff.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ (fun q : (Y × SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) × FiniteJet (ell+m) =>
      (q.1.2,q.2)) := (contDiff_fst.snd).prodMk contDiff_snd
  exact ((hg.fderiv_of_isOpen hΓ (by simp (config := {congrConsts := false}))).comp hp.contDiffOn
      (fun q hq => hq.1)).clm_apply
    (contDiffOn_const.prodMk
      ((prolongedJet_smooth ell m V Ω hΩ hV).comp hq.contDiffOn
        (fun q hq => hq.2)))

/-- The primitive CLM differential, evaluated on the actual geometric direction,
is the ACTUAL higher-order integral, by the already established integral rule.
The equality h.val=localField identifies a concrete direction in F; it is
not a supplied prolongation or closure hypothesis. Actual native realization
by zero-collar periodization remains the separate adapter in DERIVATION §5. -/
theorem primitive_direction_is_integral
    (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (base : C(B,Y)) (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)) (ell m : ℕ)
    (g : Y × FiniteJet m → W) (Γ : Set (Y × FiniteJet m))
    (hΓ : IsOpen Γ) (hg : ContDiffOn ℝ ∞ g Γ)
    (V : Carrier ell → TX) (Ω : Set (Carrier ell))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hh : h.val = localField ell V u)
    (hadmit : ∀ b, (base b,jetAt m u (r b)) ∈ Γ)
    (hfield : ∀ b, (r b,jetAt ell u (r b)) ∈ Ω) :
    HasLineDerivAt ℝ
      (Primitive.primitive μ w base (0 : C(B,FiniteJet m)) (jetAlong r m) g)
      (∫ b, w b • derivedDensity ell m V g
        ((base b,r b),jetAt (ell+m) u (r b)) ∂μ) u h := by
  have hd := Primitive.primitive_hasLineDerivAt μ w hw base
    (0 : C(B,FiniteJet m)) (jetAlong r m) g Γ hΓ hg u h
    (by simpa (config := {congrConsts := false}) only [zero_add, jetAlong_apply] using hadmit)
  have heq : Primitive.primitiveDifferential μ w hw base
      (0 : C(B,FiniteJet m)) (jetAlong r m) g Γ hΓ hg u
        (by simpa (config := {congrConsts := false}) only [zero_add, jetAlong_apply] using hadmit) h =
      ∫ b, w b • derivedDensity ell m V g
        ((base b,r b),jetAt (ell+m) u (r b)) ∂μ := by
    rw [Primitive.primitiveDifferential_apply]
    congr 1
    funext b
    have hj : jetAt m h (r b) = prolongedJet ell m V
        (r b,jetAt (ell+m) u (r b)) := by
      change (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val h.val (r b)) = _
      rw [hh]
      exact prolongedJet_actual ell m V Ω hΩ hV u (r b) (hfield b)
    delta Primitive.graph
    simp (config := {congrConsts := false}) only [zero_add, jetAlong_apply, derivedDensity,
      restrictJet_actual, hj]
  rw [heq] at hd
  exact hd

end IntegralReturn
end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.JetProlongation

/-!
P6558. Append after ActualJetProlongation.fragment.lean.
Owner header additionally imports Mathlib.Topology.MetricSpace.ProperSpace.Lemmas.
SOURCE ONLY, ROOT alone compiles. This constructs periodicity; it is not an input.
-/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ZeroCollar
open SmoothTangent
open Set Function Filter Metric
open scoped Topology ContDiff Classical

private theorem actualRepresentativeFormula (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    cubeRepresentative x = x-latticeShift (latticeIndex x) := rfl

/-- The actual open source cube, equivalent to the sup-norm ball. -/
def openCube : Set SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source := Metric.ball 0 Real.pi

def periodize (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : TX := f (cubeRepresentative x)

theorem representative_bounds (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (i : Fin 3) :
    -Real.pi ≤ cubeRepresentative x i ∧ cubeRepresentative x i < Real.pi := by
  have hp : 0 < 2*Real.pi := by positivity
  constructor
  · exact (cubeRepresentative_mem x).1 i
  · have h := (div_lt_iff₀ hp).mp
      (Int.lt_floor_add_one ((x i+Real.pi)/(2*Real.pi)))
    change x i-(Int.floor ((x i+Real.pi)/(2*Real.pi)) : ℝ)*(2*Real.pi)<Real.pi
    nlinarith only [h]

/-- Lattice index is actually constant on the interior of each cell. -/
theorem latticeIndex_eq_of_cell (z : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hx : ∀ i, -Real.pi < x i-latticeShift z i ∧
      x i-latticeShift z i < Real.pi) : latticeIndex x = z := by
  ext i
  apply Int.floor_eq_iff.mpr
  have hp : 0 < 2*Real.pi := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    have := (hx i).1
    change -Real.pi < x i-(z i : ℝ)*(2*Real.pi) at this
    linarith
  · apply (div_lt_iff₀ hp).mpr
    have := (hx i).2
    change x i-(z i : ℝ)*(2*Real.pi)<Real.pi at this
    nlinarith

theorem latticeIndex_shift (z : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    latticeIndex (x+latticeShift z) = latticeIndex x+z := by
  ext i
  change Int.floor ((x i+(z i : ℝ)*(2*Real.pi)+Real.pi)/(2*Real.pi)) =
    Int.floor ((x i+Real.pi)/(2*Real.pi))+z i
  have h : (x i+(z i : ℝ)*(2*Real.pi)+Real.pi)/(2*Real.pi) =
      (x i+Real.pi)/(2*Real.pi)+(z i : ℝ) := by
    field_simp
    <;> ring
  rw [h, Int.floor_add_intCast]

theorem representative_shift (z : Fin 3 → ℤ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    cubeRepresentative (x+latticeShift z) = cubeRepresentative x := by
  ext i
  simp (config := {congrConsts := false}) only [actualRepresentativeFormula, latticeIndex_shift, latticeShift,
    Pi.sub_apply, Pi.add_apply, Int.cast_add]
  ring

theorem periodize_periodic (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) : IsPeriodic (periodize f) := by
  intro z x
  unfold periodize
  rw [representative_shift]

/-- Near any seam the representative lies close to one of the TWO boundary
faces. This does not assert continuity of the floor representative. -/
theorem seam_estimate (x y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (i : Fin 3) (ε : ℝ)
    (he : 0 < ε) (hep : ε < Real.pi)
    (hx : cubeRepresentative x i = -Real.pi)
    (hy : |y i-x i| < ε) : Real.pi-ε < |cubeRepresentative y i| := by
  let k : ℤ := latticeIndex x i
  have hp : 0 < 2*Real.pi := by positivity
  have hxi : x i-(k : ℝ)*(2*Real.pi) = -Real.pi := hx
  have hdiff := abs_lt.mp hy
  by_cases hxy : x i ≤ y i
  · have hk : latticeIndex y i = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hp).mpr
        linarith
      · apply (div_lt_iff₀ hp).mpr
        nlinarith
    have hr : cubeRepresentative y i = y i-(k : ℝ)*(2*Real.pi) := by
      simp (config := {congrConsts := false}) only [actualRepresentativeFormula, Pi.sub_apply, latticeShift, hk]
    rw [hr]
    have hab : -(y i-(k : ℝ)*(2*Real.pi)) ≤ |y i-(k : ℝ)*(2*Real.pi)| :=
      neg_le_abs _
    linarith
  · have hk : latticeIndex y i = k-1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hp).mpr
        simp (config := {congrConsts := false}) only [Int.cast_sub, Int.cast_one]
        nlinarith
      · apply (div_lt_iff₀ hp).mpr
        simp (config := {congrConsts := false}) only [Int.cast_sub, Int.cast_one]
        linarith
    have hr : cubeRepresentative y i = y i-((k : ℝ)-1)*(2*Real.pi) := by
      simp (config := {congrConsts := false}) only [actualRepresentativeFormula, Pi.sub_apply, latticeShift, hk,
        Int.cast_sub, Int.cast_one]
    rw [hr]
    have hab : y i-((k : ℝ)-1)*(2*Real.pi) ≤ |y i-((k : ℝ)-1)*(2*Real.pi)| :=
      le_abs_self _
    linarith

/-- Compact support in the original OPEN cube earns a single positive collar.
This scalar radius is a source-coordinate bound, not a norm on F. -/
theorem support_collar (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) (hsub : tsupport f ⊆ openCube) :
    ∃ R ∈ Ioo (0:ℝ) Real.pi, ∀ x, R ≤ ‖x‖ → f x = 0 := by
  obtain ⟨R,hR,hK⟩ := exists_pos_lt_subset_ball Real.pi_pos (isClosed_tsupport f) hsub
  refine ⟨R,hR,?_⟩
  intro x hx
  by_contra hne
  have hmem : x ∈ tsupport f := subset_closure hne
  have hb := hK hmem
  have hn : ‖x‖ < R := by simpa (config := {congrConsts := false}) only [mem_ball, dist_zero_right] using hb
  exact (not_lt_of_ge hx) hn

/-- The local gluing proof has two cases, independent of derivative order.
In a cell the representative is an affine translation; at a seam the SAME
collar makes the periodization identically zero on a neighborhood. -/
theorem periodize_smooth (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) (hf : ContDiff ℝ ∞ f)
    (hsub : tsupport f ⊆ openCube) : ContDiff ℝ ∞ (periodize f) := by
  obtain ⟨R,hR,hzero⟩ := support_collar f hsub
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hinter : ∀ i, -Real.pi < cubeRepresentative x i
  · let z := latticeIndex x
    let U : Set SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source := {y | ∀ i, -Real.pi < y i-latticeShift z i ∧
      y i-latticeShift z i < Real.pi}
    have hU : IsOpen U := by
      change IsOpen {y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source | ∀ i : Fin 3, -Real.pi < y i-latticeShift z i ∧ y i-latticeShift z i < Real.pi}
      simp only [Set.setOf_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_lt continuous_const ((continuous_apply i).sub continuous_const)).inter
        (isOpen_lt ((continuous_apply i).sub continuous_const) continuous_const)
    have hxU : x ∈ U := fun i => ⟨hinter i,(representative_bounds x i).2⟩
    have heq : periodize f =ᶠ[𝓝 x] (fun y => f (y-latticeShift z)) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      have hi := latticeIndex_eq_of_cell z y hy
      simp (config := {congrConsts := false}) only [periodize, actualRepresentativeFormula, hi]
    exact (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq heq
  · push_neg at hinter
    obtain ⟨i,hi⟩ := hinter
    have hseam : cubeRepresentative x i = -Real.pi :=
      le_antisymm hi (representative_bounds x i).1
    let ε := (Real.pi-R)/2
    have he : 0 < ε := by dsimp [ε]; linarith [hR.2]
    have hep : ε < Real.pi := by dsimp [ε]; linarith [hR.1,Real.pi_pos]
    have hn : ∀ᶠ y in 𝓝 x, |y i-x i| < ε := by
      have hc : Continuous (fun y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source => |y i-x i|) :=
        ((continuous_apply i).sub continuous_const).abs
      exact (isOpen_lt hc continuous_const).mem_nhds (by simpa (config := {congrConsts := false}) using he)
    have heq : periodize f =ᶠ[𝓝 x] (fun _ => (0 : TX)) := by
      filter_upwards [hn] with y hy
      apply hzero
      have hs := seam_estimate x y i ε he hep hseam hy
      have hcoord : |cubeRepresentative y i| ≤ ‖cubeRepresentative y‖ := by
        simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using norm_le_pi_norm (cubeRepresentative y) i
      dsimp [ε] at hs
      linarith [hR.2]
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- Actual member of the FULL smooth periodic tangent, with earned periodicity. -/
def periodicField (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) (hf : ContDiff ℝ ∞ f)
    (hsub : tsupport f ⊆ openCube) : F :=
  ⟨periodize f, periodize_smooth f hf hsub, periodize_periodic f⟩

/-- On the OPEN cube no representative branch is changed. -/
theorem periodize_eq_on_openCube (f : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → TX) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hx : x ∈ openCube) :
    periodize f x = f x := by
  have hn : ‖x‖ < Real.pi := by simpa (config := {congrConsts := false}) only [openCube, mem_ball, dist_zero_right] using hx
  have hi : latticeIndex x = 0 := by
    apply latticeIndex_eq_of_cell
    intro i
    have hc0 : |x i| ≤ ‖x‖ := by
      simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hc : |x i| < Real.pi := hc0.trans_lt hn
    simpa (config := {congrConsts := false}) only [latticeShift, Pi.zero_apply, Int.cast_zero, zero_mul, sub_zero] using abs_lt.mp hc
  have hz : latticeShift (0 : Fin 3 → ℤ) = 0 := by
    funext i
    simp (config := {congrConsts := false}) only [latticeShift, Pi.zero_apply, Int.cast_zero, zero_mul]
  change f (x-latticeShift (latticeIndex x)) = f x
  rw [hi,hz,sub_zero]

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ZeroCollar

/-! P6558, SOURCE ONLY: actual moving native point/three-frame fields, with
zero-collar periodization into full F. Add the canonical normal import.
The companion JointDensityPeriodization and NativeOpenLocus fragments give
the joint finite-jet periodic-density/open-locus adapter; none is compiled. -/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields
open SmoothTangent JetProlongation ZeroCollar
open Set Function Filter
open scoped Topology ContDiff Classical
namespace N
abbrev E := C2GlobalSphere.StereoCoordinates
abbrev J := ActualNativeNormalVariation.Jet
end N

/-- Inverse of the SAME fixed four-component TX-to-native map. -/
def nativeToTXLinear : N.E →ₗ[ℝ] TX where
  toFun z := ![(z.1 0+z.1 1)/2,(z.1 1-z.1 0)/2,z.2 0,z.2 1]
  map_add' u v := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) <;> ring
  map_smul' a u := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) <;> ring

def nativeToTX : N.E →L[ℝ] TX := nativeToTXLinear.toContinuousLinearMap

theorem nativeToTX_txToNative (u : TX) :
    nativeToTX (NativeCutoffFourierPerturbation.txToNative u) = u := by
  ext i
  fin_cases i <;>
    simp (config := {congrConsts := false}) [nativeToTX,nativeToTXLinear,NativeCutoffFourierPerturbation.txToNative_apply,
      C2GlobalSphere.angles] <;> ring

theorem txToNative_nativeToTX (u : N.E) :
    NativeCutoffFourierPerturbation.txToNative (nativeToTX u) = u := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp (config := {congrConsts := false}) [nativeToTX,nativeToTXLinear,NativeCutoffFourierPerturbation.txToNative_apply,
      C2GlobalSphere.angles] <;> ring

def embedding (T0 ell : ℝ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : N.E :=
  NativeCutoffFourierPerturbation.reference T0 ell x +
    NativeCutoffFourierPerturbation.txToNative (u.val x)

theorem embedding_smooth (T0 ell : ℝ) (u : F) :
    ContDiff ℝ ∞ (embedding T0 ell u) :=
  (NativeCutoffFourierPerturbation.reference_smooth T0 ell).add
    (NativeCutoffFourierPerturbation.txToNative.contDiff.comp (smooth u))

/-- Native point and ALL three actual source derivatives, never a frozen normal. -/
def actualJet (T0 ell : ℝ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : N.J :=
  (embedding T0 ell u x, fderiv ℝ (embedding T0 ell u) x)

theorem actualJet_smooth (T0 ell : ℝ) (u : F) :
    ContDiff ℝ ∞ (actualJet T0 ell u) :=
  (embedding_smooth T0 ell u).prodMk
    ((embedding_smooth T0 ell u).fderiv_right (by simp (config := {congrConsts := false})))

/-- The finite-dimensional point/three-frame density includes the actual
AFFINE reference and fixed TX/native adapter in both value and derivative. -/
def jetDensity (T0 ell : ℝ) (q : Carrier 1) : N.J :=
  (NativeCutoffFourierPerturbation.reference T0 ell q.1 +
      NativeCutoffFourierPerturbation.txToNative (extractValue q.2),
    fderiv ℝ (NativeCutoffFourierPerturbation.reference T0 ell) q.1 +
      NativeCutoffFourierPerturbation.txToNative.comp (extractDerivative q.2))

theorem jetDensity_smooth (T0 ell : ℝ) : ContDiff ℝ ∞ (jetDensity T0 ell) := by
  have href := NativeCutoffFourierPerturbation.reference_smooth T0 ell
  exact ((href.comp contDiff_fst).add
      (NativeCutoffFourierPerturbation.txToNative.contDiff.comp
        (extractValue.contDiff.comp contDiff_snd))).prodMk
    (((href.fderiv_right (by simp (config := {congrConsts := false}))).comp contDiff_fst).add
      (contDiff_const.clm_comp (extractDerivative.contDiff.comp contDiff_snd)))

theorem jetDensity_actual (T0 ell : ℝ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    jetDensity T0 ell (x,jetAt 1 u x) = actualJet T0 ell u x := by
  apply Prod.ext
  · rfl
  · have h := (((NativeCutoffFourierPerturbation.reference_smooth T0 ell).contDiffAt.differentiableAt
        (by simp (config := {congrConsts := false}))).hasFDerivAt.add
      (NativeCutoffFourierPerturbation.txToNative.hasFDerivAt.comp x
        (((smooth u).contDiffAt.differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt))).fderiv
    have h1 : extractDerivative (jetAt 1 u x) = fderiv ℝ u.val x := by
      apply ContinuousLinearMap.ext
      intro v
      change continuousMultilinearCurryFin1 ℝ SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source TX (iteratedFDeriv ℝ 1 u.val x) v = _
      rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
      rfl
    change _ + NativeCutoffFourierPerturbation.txToNative.comp (extractDerivative (jetAt 1 u x)) = _
    rw [h1]
    exact h.symm

/-- Actual native lapse density. The full moving metric is inside normal. -/
def normalDensity (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (q : Carrier 1) : TX :=
  N q.1 • nativeToTX (ActualNativeNormalVariation.normal M hM (jetDensity T0 ell q))

def shiftDensity (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (q : Carrier 1) : TX :=
  nativeToTX ((jetDensity T0 ell q).2 (Y q.1))

theorem normalDensity_smoothAt (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (q : Carrier 1)
    (hq : ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell q)) :
    ContDiffAt ℝ ∞ (normalDensity M hM T0 ell N) q :=
  (hN.contDiffAt.comp q contDiff_fst.contDiffAt).smul
    (nativeToTX.contDiff.contDiffAt.comp _
      ((ActualNativeNormalVariation.normal_smoothAt M hM _ hq).comp q
        (jetDensity_smooth T0 ell).contDiffAt))

theorem shiftDensity_smooth (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (shiftDensity T0 ell Y) :=
  nativeToTX.contDiff.comp
    (((jetDensity_smooth T0 ell).snd).clm_apply (hY.comp contDiff_fst))

def rawNormal (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : TX :=
  N x • nativeToTX (ActualNativeNormalVariation.normal M hM (actualJet T0 ell u x))

def rawShift (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) : TX :=
  nativeToTX ((actualJet T0 ell u x).2 (Y x))

/-- Local spacelike admission is required ONLY on the original smearing
support. At every other point a neighborhood is identically zero. -/
theorem rawNormal_smooth (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (u : F)
    (hadmit : ∀ x ∈ tsupport N,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) :
    ContDiff ℝ ∞ (rawNormal M hM T0 ell N u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport N
  · exact hN.contDiffAt.smul
      (nativeToTX.contDiff.contDiffAt.comp _
        ((ActualNativeNormalVariation.normal_smoothAt M hM _ (hadmit x hx)).comp x
          (actualJet_smooth T0 ell u).contDiffAt))
  · have hn : ∀ᶠ y in 𝓝 x, y ∉ tsupport N := (isClosed_tsupport N).isOpen_compl.mem_nhds hx
    have heq : rawNormal M hM T0 ell N u =ᶠ[𝓝 x] (fun _ => (0 : TX)) := by
      filter_upwards [hn] with y hy
      have hz : N y = 0 := by
        by_contra hne
        exact hy (subset_closure hne)
      simp (config := {congrConsts := false}) only [rawNormal,hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem rawNormal_support (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (u : F) :
    tsupport (rawNormal M hM T0 ell N u) ⊆ tsupport N :=
  tsupport_smul_subset_left _ _

theorem rawShift_smooth (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (u : F) : ContDiff ℝ ∞ (rawShift T0 ell Y u) :=
  nativeToTX.contDiff.comp (((actualJet_smooth T0 ell u).snd).clm_apply hY)

theorem rawShift_support (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (u : F) :
    tsupport (rawShift T0 ell Y u) ⊆ tsupport Y := by
  apply closure_mono
  intro x hx
  by_contra hy
  have hy0 : Y x = 0 := by simpa (config := {congrConsts := false}) only [Function.mem_support,not_not] using hy
  exact hx (by simp (config := {congrConsts := false}) only [rawShift,hy0,map_zero])

/-- BOTH are actual full-F elements; no periodicity/prolongation input. -/
def normalField (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ tsupport N,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) : F :=
  periodicField (rawNormal M hM T0 ell N u)
    (rawNormal_smooth M hM T0 ell N hN u hadmit)
    ((rawNormal_support M hM T0 ell N u).trans hNs)

def shiftField (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) (u : F) : F :=
  periodicField (rawShift T0 ell Y u) (rawShift_smooth T0 ell Y hY u)
    ((rawShift_support T0 ell Y u).trans hYs)

/-- Exact original lapse/shift return on the original open cube. -/
theorem normalField_return (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ tsupport N,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x))
    (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hx : x ∈ openCube) :
    NativeCutoffFourierPerturbation.txToNative
      ((normalField M hM T0 ell N hN hNs u hadmit).val x) =
        N x • ActualNativeNormalVariation.normal M hM (actualJet T0 ell u x) := by
  change NativeCutoffFourierPerturbation.txToNative
    (periodize (rawNormal M hM T0 ell N u) x) = _
  rw [periodize_eq_on_openCube _ x hx]
  simp (config := {congrConsts := false}) only [rawNormal,map_smul,txToNative_nativeToTX]

theorem shiftField_return (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube)
    (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hx : x ∈ openCube) :
    NativeCutoffFourierPerturbation.txToNative ((shiftField T0 ell Y hY hYs u).val x) =
      (actualJet T0 ell u x).2 (Y x) := by
  change NativeCutoffFourierPerturbation.txToNative
    (periodize (rawShift T0 ell Y u) x) = _
  rw [periodize_eq_on_openCube _ x hx]
  exact txToNative_nativeToTX _

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields

/-! P6558 joint source/jet gluing. SOURCE ONLY. Append after ZeroCollar.
The OPEN locus contains ALL parameter jets in the source collar. -/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.JointPeriodization
open SmoothTangent ZeroCollar JetProlongation
open Set Function Filter Metric
open scoped Topology ContDiff Classical

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def wrap (q : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z := (cubeRepresentative q.1,q.2)
def density (V : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z → TX) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z → TX := V ∘ wrap

def cell (z : Fin 3 → ℤ) : Set SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source :=
  {x | ∀ i, -Real.pi < x i-latticeShift z i ∧ x i-latticeShift z i < Real.pi}

theorem cell_open (z : Fin 3 → ℤ) : IsOpen (cell z) := by
  unfold cell
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const ((continuous_apply i).sub continuous_const)).inter
    (isOpen_lt ((continuous_apply i).sub continuous_const) continuous_const)

/-- The same locally affine model works jointly with EVERY jet parameter. -/
theorem wrap_local (q : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z)
    (hint : ∀ i, -Real.pi < cubeRepresentative q.1 i) :
    wrap =ᶠ[𝓝 q] (fun p : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z => (p.1-latticeShift (latticeIndex q.1),p.2)) := by
  have hmem : q.1 ∈ cell (latticeIndex q.1) :=
    fun i => ⟨hint i,(representative_bounds q.1 i).2⟩
  have hn := continuous_fst.continuousAt
    ((cell_open (latticeIndex q.1)).mem_nhds hmem)
  filter_upwards [hn] with p hp
  have hi := latticeIndex_eq_of_cell (latticeIndex q.1) p.1 hp
  simp (config := {congrConsts := false}) only [wrap,ZeroCollar.actualRepresentativeFormula,hi]

/-- A seam collar is a neighborhood in the PRODUCT space; it imposes NO
condition on the jet coordinate. This is the missing jointness bridge. -/
theorem wrap_collar_near (q : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z) (R : ℝ) (hR : R ∈ Ioo (0:ℝ) Real.pi)
    (hseam : ¬∀ i, -Real.pi < cubeRepresentative q.1 i) :
    ∀ᶠ p in 𝓝 q, R ≤ ‖cubeRepresentative p.1‖ := by
  push_neg at hseam
  obtain ⟨i,hi⟩ := hseam
  have hs : cubeRepresentative q.1 i = -Real.pi :=
    le_antisymm hi (representative_bounds q.1 i).1
  let ε := (Real.pi-R)/2
  have he : 0 < ε := by dsimp [ε]; linarith [hR.2]
  have hep : ε < Real.pi := by dsimp [ε]; linarith [hR.1,Real.pi_pos]
  have hc : Continuous (fun p : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z => |p.1 i-q.1 i|) :=
    (((continuous_apply i).comp continuous_fst).sub continuous_const).abs
  have hn : ∀ᶠ p in 𝓝 q, |p.1 i-q.1 i| < ε :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa (config := {congrConsts := false}) using he)
  filter_upwards [hn] with p hp
  have he := seam_estimate q.1 p.1 i ε he hep hs hp
  have hb : |cubeRepresentative p.1 i| ≤ ‖cubeRepresentative p.1‖ := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using norm_le_pi_norm (cubeRepresentative p.1) i
  dsimp [ε] at he
  linarith [hR.2]

/-- Pullback of the local admissible locus through wrap is ACTUALLY open,
although wrap itself is discontinuous on seams. -/
theorem locus_open (Ω : Set (SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z)) (hΩ : IsOpen Ω)
    (R : ℝ) (hR : R ∈ Ioo (0:ℝ) Real.pi)
    (hcollar : ∀ x z, R ≤ ‖x‖ → (x,z) ∈ Ω) : IsOpen (wrap ⁻¹' Ω) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  by_cases hint : ∀ i, -Real.pi < cubeRepresentative q.1 i
  · have hl := wrap_local q hint
    let A : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z :=
      fun p => (p.1-latticeShift (latticeIndex q.1),p.2)
    have hA : Continuous A := (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hAq : A q ∈ Ω := by
      simpa (config := {congrConsts := false}) only [A,wrap,ZeroCollar.actualRepresentativeFormula] using hq
    have hn : ∀ᶠ p in 𝓝 q, A p ∈ Ω := hA.continuousAt (hΩ.mem_nhds hAq)
    filter_upwards [hn,hl] with p hp heq
    change wrap p ∈ Ω
    rw [heq]
    exact hp
  · filter_upwards [wrap_collar_near q R hR hint] with p hp
    exact hcollar _ _ hp

/-- Smoothness JOINTLY in the spatial point and finite jet. At seams the
function is zero on a product neighborhood; inside cells it is one affine
pullback of the independently smooth local density. -/
theorem density_smooth (V : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z → TX) (Ω : Set (SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (R : ℝ) (hR : R ∈ Ioo (0:ℝ) Real.pi)
    (hcollarΩ : ∀ x z, R ≤ ‖x‖ → (x,z) ∈ Ω)
    (hzero : ∀ x z, R ≤ ‖x‖ → V (x,z) = 0) :
    ContDiffOn ℝ ∞ (density V) (wrap ⁻¹' Ω) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hint : ∀ i, -Real.pi < cubeRepresentative q.1 i
  · have hl := wrap_local q hint
    let A : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source × Z :=
      fun p => (p.1-latticeShift (latticeIndex q.1),p.2)
    have hA : ContDiff ℝ ∞ A := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hAq : A q ∈ Ω := by simpa (config := {congrConsts := false}) only [A,wrap,ZeroCollar.actualRepresentativeFormula] using hq
    have heq : density V =ᶠ[𝓝 q] (V ∘ A) := hl.mono (fun p hp => congrArg V hp)
    exact (((hV.contDiffAt (hΩ.mem_nhds hAq)).comp q hA.contDiffAt)).congr_of_eventuallyEq heq
  · have heq : density V =ᶠ[𝓝 q] (fun _ => (0 : TX)) :=
      (wrap_collar_near q R hR hint).mono (fun p hp => hzero _ _ hp)
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- All derivative slots are periodic; the affine reference is never moved
through this equality. -/
theorem jetAt_representative (ell : ℕ) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    jetAt ell u (cubeRepresentative x) = jetAt ell u x := by
  funext i
  have h := derivative_periodic i.val u (latticeIndex x) (cubeRepresentative x)
  have hx : cubeRepresentative x+latticeShift (latticeIndex x)=x :=
    sub_add_cancel x _
  rw [hx] at h
  exact h.symm

/-- Identification with the actual periodized field, at EVERY source point,
including observation points outside the original cube/native cutoff support. -/
theorem density_actual (ell : ℕ) (V : Carrier ell → TX) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    density V (x,jetAt ell u x) =
      periodize (localField ell V u) x := by
  change V (cubeRepresentative x,jetAt ell u x) =
    V (cubeRepresentative x,jetAt ell u (cubeRepresentative x))
  rw [jetAt_representative]

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.JointPeriodization

/-! P6558 final applicability. SOURCE ONLY. Append after all four fragments.
Safe admission is open and contains every actual spacelike point/three-frame.
It is used only locally, and no global spacelike field is assumed. -/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields
open SmoothTangent JetProlongation ZeroCollar JointPeriodization
open ActualNativeNormalVariation
open Set Function Filter
open scoped Topology ContDiff Classical

/-- The positive expression under the actual normal square root. -/
def normalQuadratic (M : ℝ) (hM : 0 < M) (j : N.J) : ℝ :=
  -metric M hM j.1 (timePerp M hM j) (timePerp M hM j)

def normalSafe (M : ℝ) (hM : 0 < M) : Set N.J :=
  {j | j.1 ∈ C2GlobalSphere.coordinateDomain ∧
    (gram M hM j).IsInvertible ∧ 0 < normalQuadratic M hM j}

theorem quadratic_smoothAt (M : ℝ) (hM : 0 < M) (j : N.J)
    (hz : j.1 ∈ C2GlobalSphere.coordinateDomain)
    (hi : (gram M hM j).IsInvertible) :
    ContDiffAt ℝ ∞ (normalQuadratic M hM) j := by
  have hg := ((metric_smooth M hM).contDiffAt
    (C2GlobalSphere.coordinateDomain_open.mem_nhds hz)).comp j contDiff_fst.contDiffAt
  have hq := (gram_smooth M hM).contDiffAt (nativeJetDomain_open.mem_nhds hz)
  have hinv := hi.contDiffAt_map_inverse.comp j hq
  have hb : ContDiffAt ℝ ∞ (timeCovector M hM) j :=
    (hg.clm_apply contDiffAt_const).clm_comp contDiff_snd.contDiffAt
  have hp : ContDiffAt ℝ ∞ (timePerp M hM) j :=
    contDiffAt_const.sub (contDiff_snd.contDiffAt.clm_apply (hinv.clm_apply hb))
  exact ((hg.clm_apply hp).clm_apply hp).neg

theorem normalSafe_open (M : ℝ) (hM : 0 < M) : IsOpen (normalSafe M hM) := by
  apply isOpen_iff_mem_nhds.mpr
  intro j hj
  have hgram := ((gram_smooth M hM).contDiffAt
    (nativeJetDomain_open.mem_nhds hj.1)).continuousAt
  have hInvOpen : IsOpen {A : SourceMetric | A.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  have hInv : ∀ᶠ k in 𝓝 j, (gram M hM k).IsInvertible :=
    hgram (hInvOpen.mem_nhds hj.2.1)
  have hpos : ∀ᶠ k in 𝓝 j, 0 < normalQuadratic M hM k :=
    (quadratic_smoothAt M hM j hj.1 hj.2.1).continuousAt
      (Ioi_mem_nhds hj.2.2)
  have hdom : ∀ᶠ k in 𝓝 j, k.1 ∈ C2GlobalSphere.coordinateDomain :=
    nativeJetDomain_open.mem_nhds hj.1
  filter_upwards [hdom,hInv,hpos] with k hk hi hp
  exact ⟨hk,hi,hp⟩

theorem spacelike_mem_normalSafe (M : ℝ) (hM : 0 < M) (j : N.J)
    (hj : Spacelike M hM j) : j ∈ normalSafe M hM :=
  ⟨hj.1,gram_isInvertible M hM j hj,neg_pos.mpr (timePerp_timelike M hM j hj)⟩

/-- Extends the accepted smooth normal law only to the explicit OPEN domain
needed by the primitive. It uses exactly its inverse/sqrt construction. -/
theorem normal_safe_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (normal M hM) (normalSafe M hM) := by
  intro j hj
  have hg := ((metric_smooth M hM).contDiffAt
    (C2GlobalSphere.coordinateDomain_open.mem_nhds hj.1)).comp j contDiff_fst.contDiffAt
  have hq := (gram_smooth M hM).contDiffAt (nativeJetDomain_open.mem_nhds hj.1)
  have hi := hj.2.1.contDiffAt_map_inverse.comp j hq
  have hb : ContDiffAt ℝ ∞ (timeCovector M hM) j :=
    (hg.clm_apply contDiffAt_const).clm_comp contDiff_snd.contDiffAt
  have hp : ContDiffAt ℝ ∞ (timePerp M hM) j :=
    contDiffAt_const.sub (contDiff_snd.contDiffAt.clm_apply (hi.clm_apply hb))
  have hd := quadratic_smoothAt M hM j hj.1 hj.2.1
  have hs : ContDiffAt ℝ ∞ (normalScale M hM) j := hd.sqrt (ne_of_gt hj.2.2)
  have hn : normalScale M hM j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hj.2.2)
  exact ((hs.inv hn).smul hp).contDiffWithinAt

/-- The collar admits EVERY finite jet. Only near the smearing support is
actual moving-native spacelike/safe geometry consumed. -/
def normalLocus (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) :
    Set (Carrier 1) :=
  {q | q.1 ∉ tsupport N ∨ jetDensity T0 ell q ∈ normalSafe M hM}

theorem normalLocus_open (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) :
    IsOpen (normalLocus M hM T0 ell N) :=
  ((isClosed_tsupport N).isOpen_compl.preimage continuous_fst).union
    ((normalSafe_open M hM).preimage (jetDensity_smooth T0 ell).continuous)

theorem normalDensity_smoothOn (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) :
    ContDiffOn ℝ ∞ (normalDensity M hM T0 ell N) (normalLocus M hM T0 ell N) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  rcases hq with hq | hq
  · have hn : ∀ᶠ p in 𝓝 q, p.1 ∉ tsupport N :=
      continuous_fst.continuousAt ((isClosed_tsupport N).isOpen_compl.mem_nhds hq)
    have heq : normalDensity M hM T0 ell N =ᶠ[𝓝 q] (fun _ => (0 : TX)) := by
      filter_upwards [hn] with p hp
      have hz : N p.1 = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp (config := {congrConsts := false}) only [normalDensity,hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (hN.contDiffAt.comp q contDiff_fst.contDiffAt).smul
      (nativeToTX.contDiff.contDiffAt.comp _
        (((normal_safe_smooth M hM).contDiffAt
          ((normalSafe_open M hM).mem_nhds hq)).comp q
            (jetDensity_smooth T0 ell).contDiffAt))

/-- The ACTUAL normal field has ONE jointly smooth finite-dimensional density
on an earned OPEN locus and is therefore in scope of prolong_actual for ALL m.
All parameters/jets are unrestricted on the seam collar. -/
theorem normal_periodic_density (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) :
    IsOpen (JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N) ∧
    ContDiffOn ℝ ∞ (JointPeriodization.density (normalDensity M hM T0 ell N))
      (JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N) := by
  obtain ⟨R,hR,hK⟩ := exists_pos_lt_subset_ball Real.pi_pos (isClosed_tsupport N) hNs
  have hout : ∀ x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source, R ≤ ‖x‖ → x ∉ tsupport N := by
    intro x hx hk
    have h := hK hk
    have hh : ‖x‖ < R := by simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using h
    exact (not_lt_of_ge hx) hh
  have hcollar : ∀ x z, R ≤ ‖x‖ →
      (x,z) ∈ normalLocus M hM T0 ell N := fun x z hx => Or.inl (hout x hx)
  have hzero : ∀ x z, R ≤ ‖x‖ → normalDensity M hM T0 ell N (x,z)=0 := by
    intro x z hx
    have hz : N x=0 := by
      by_contra hne
      exact hout x hx (subset_closure hne)
    simp (config := {congrConsts := false}) only [normalDensity,hz,zero_smul]
  exact ⟨JointPeriodization.locus_open _ (normalLocus_open M hM T0 ell N) R hR hcollar,
    JointPeriodization.density_smooth _ _ (normalLocus_open M hM T0 ell N)
      (normalDensity_smoothOn M hM T0 ell N hN) R hR hcollar hzero⟩

theorem normal_density_actual (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ tsupport N, Spacelike M hM (actualJet T0 ell u x))
    (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (normalField M hM T0 ell N hN hNs u hadmit).val x =
      JointPeriodization.density (normalDensity M hM T0 ell N) (x,jetAt 1 u x) := by
  rw [JointPeriodization.density_actual]
  change periodize (rawNormal M hM T0 ell N u) x = periodize (localField 1 (normalDensity M hM T0 ell N) u) x
  change rawNormal M hM T0 ell N u (cubeRepresentative x) =
    localField 1 (normalDensity M hM T0 ell N) u (cubeRepresentative x)
  simp (config := {congrConsts := false}) only [localField,normalDensity,rawNormal,jetDensity_actual]

theorem normal_density_admitted (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (u : F)
    (hadmit : ∀ x ∈ tsupport N, Spacelike M hM (actualJet T0 ell u x))
    (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (x,jetAt 1 u x) ∈ JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N := by
  change cubeRepresentative x ∉ tsupport N ∨
    jetDensity T0 ell (cubeRepresentative x,jetAt 1 u x) ∈ normalSafe M hM
  by_cases hx : cubeRepresentative x ∈ tsupport N
  · apply Or.inr
    rw [← JointPeriodization.jetAt_representative 1 u x,jetDensity_actual]
    exact spacelike_mem_normalSafe M hM _ (hadmit _ hx)
  · exact Or.inl hx

/-- Shift density is globally smooth before wrapping, with the same source
collar. Its first-order point/three-frame is the actual native derivative. -/
theorem shift_periodic_density (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) :
    ContDiff ℝ ∞ (JointPeriodization.density (shiftDensity T0 ell Y)) := by
  obtain ⟨R,hR,hK⟩ := exists_pos_lt_subset_ball Real.pi_pos (isClosed_tsupport Y) hYs
  have hzero : ∀ x z, R ≤ ‖x‖ → shiftDensity T0 ell Y (x,z)=0 := by
    intro x z hx
    have hz : Y x=0 := by
      by_contra hne
      have h := hK (subset_closure hne)
      have hh : ‖x‖ < R := by simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using h
      exact (not_lt_of_ge hx) hh
    simp (config := {congrConsts := false}) only [shiftDensity,hz,map_zero]
  have h := JointPeriodization.density_smooth (shiftDensity T0 ell Y) Set.univ isOpen_univ
    (shiftDensity_smooth T0 ell Y hY).contDiffOn R hR (fun _ _ _ => mem_univ _) hzero
  simpa (config := {congrConsts := false}) only [preimage_univ,contDiffOn_univ] using h

theorem shift_density_actual (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    (shiftField T0 ell Y hY hYs u).val x =
      JointPeriodization.density (shiftDensity T0 ell Y) (x,jetAt 1 u x) := by
  rw [JointPeriodization.density_actual]
  change rawShift T0 ell Y u (cubeRepresentative x) =
    localField 1 (shiftDensity T0 ell Y) u (cubeRepresentative x)
  simp (config := {congrConsts := false}) only [localField,shiftDensity,rawShift,jetDensity_actual]

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields

/-! P6558 direct actual return. SOURCE ONLY; ROOT owns compilation/audit. -/
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields
open SmoothTangent JetProlongation ZeroCollar JointPeriodization
open ActualNativeNormalVariation
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical

/-- EVERY finite jet of the ACTUAL full-F lapse field, with one theorem. -/
theorem normal_all_jets (m : ℕ) (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ tsupport N, Spacelike M hM (actualJet T0 ell u x))
    (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    jetAt m (normalField M hM T0 ell N hN hNs u hadmit) x =
      prolongedJet 1 m (JointPeriodization.density (normalDensity M hM T0 ell N))
        (x,jetAt (1+m) u x) := by
  have hp := normal_periodic_density M hM T0 ell N hN hNs
  have heq : (normalField M hM T0 ell N hN hNs u hadmit).val =
      localField 1 (JointPeriodization.density (normalDensity M hM T0 ell N)) u :=
    funext (normal_density_actual M hM T0 ell N hN hNs u hadmit)
  change (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val _ x) = _
  rw [heq]
  exact prolongedJet_actual 1 m
    (JointPeriodization.density (normalDensity M hM T0 ell N))
    (JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N) hp.1 hp.2 u x
      (normal_density_admitted M hM T0 ell N u hadmit x)

theorem shift_all_jets (m : ℕ) (T0 ell : ℝ) (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) (u : F) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    jetAt m (shiftField T0 ell Y hY hYs u) x =
      prolongedJet 1 m (JointPeriodization.density (shiftDensity T0 ell Y))
        (x,jetAt (1+m) u x) := by
  have heq : (shiftField T0 ell Y hY hYs u).val =
      localField 1 (JointPeriodization.density (shiftDensity T0 ell Y)) u :=
    funext (shift_density_actual T0 ell Y hY hYs u)
  change (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val _ x) = _
  rw [heq]
  exact prolongedJet_actual 1 m
    (JointPeriodization.density (shiftDensity T0 ell Y)) Set.univ isOpen_univ
    (shift_periodic_density T0 ell Y hY hYs).contDiffOn u x (mem_univ _)

section PrimitiveReturn
variable {B Y W : Type*}
variable [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
variable [MeasurableSpace B] [BorelSpace B]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem actualBasePair (base : C(B,Y)) (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)) (b : B) :
    (base.prodMk r) b = (base b,r b) := rfl

/-- The original m-jet integral has its ACTUAL full-F line derivative equal
to a constructed smooth primitive of order 1+m, for EVERY original lapse.
The same μ,w,base,r are retained, including rough fixed native cell weights. -/
theorem normal_primitive_closed
    (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (base : C(B,Y)) (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)) (m : ℕ)
    (g : Y × FiniteJet m → W) (Γ : Set (Y × FiniteJet m))
    (hΓ : IsOpen Γ) (hg : ContDiffOn ℝ ∞ g Γ)
    (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ tsupport N, Spacelike M hM (actualJet T0 ell u x))
    (hgadmit : ∀ b, (base b,jetAt m u (r b)) ∈ Γ) :
    HasLineDerivAt ℝ
      (Primitive.primitive μ w base (0 : C(B,FiniteJet m)) (jetAlong r m) g)
      (∫ b, w b • derivedDensity 1 m
        (JointPeriodization.density (normalDensity M hM T0 ell N)) g
        ((base b,r b),jetAt (1+m) u (r b)) ∂μ)
      u (normalField M hM T0 ell N hN hNs u hadmit) := by
  have hp := normal_periodic_density M hM T0 ell N hN hNs
  exact primitive_direction_is_integral μ w hw base r 1 m g Γ hΓ hg
    (JointPeriodization.density (normalDensity M hM T0 ell N))
    (JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N) hp.1 hp.2 u
    (normalField M hM T0 ell N hN hNs u hadmit)
    (funext (normal_density_actual M hM T0 ell N hN hNs u hadmit))
    hgadmit (fun b => normal_density_admitted M hM T0 ell N u hadmit (r b))

/-- The closure value is literally another existing Primitive.primitive;
no second integration theorem or closure record is introduced. -/
theorem closed_value_is_primitive
    (μ : Measure B) (w : B → ℝ) (base : C(B,Y)) (r : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source))
    (ell m : ℕ) (V : Carrier ell → TX) (g : Y × FiniteJet m → W) (u : F) :
    (∫ b, w b • derivedDensity ell m V g
      ((base b,r b),jetAt (ell+m) u (r b)) ∂μ) =
      Primitive.primitive μ w (base.prodMk r) (0 : C(B,FiniteJet (ell+m)))
        (jetAlong r (ell+m)) (derivedDensity ell m V g) u := by
  delta Primitive.primitive Primitive.graph
  simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply,
    actualBasePair, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.zero_apply]

/-- A literal higher-order primitive, not a new formal derivative symbol. -/
theorem normal_closed_density_smooth (m : ℕ)
    (g : Y × FiniteJet m → W) (Γ : Set (Y × FiniteJet m))
    (hΓ : IsOpen Γ) (hg : ContDiffOn ℝ ∞ g Γ)
    (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) :
    ContDiffOn ℝ ∞
      (derivedDensity 1 m (JointPeriodization.density (normalDensity M hM T0 ell N)) g)
      (densityLocus 1 m Γ
        (JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N)) := by
  have hp := normal_periodic_density M hM T0 ell N hN hNs
  exact derivedDensity_smooth 1 m _ g Γ _ hΓ hp.1 hg hp.2

end PrimitiveReturn
end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ActualNativeFields

end

/-!
P6562 SOURCE ONLY, append after ActualSmoothConstraintDomain.Brick and
JetProlongation. ROOT sole compiler. This finite syntax contains INTEGRALS
and ordinary finite-dimensional smooth maps, never a supplied derivative,
domain closure, invariant submodule, or density field. All topology on F is
the canonical ALL-derivative topology; no norm on F is introduced.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain
open SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation

/-- Each primitive keeps its original compact carrier, measure, rough L1
weight and finite-dimensional base. Native carrier and cube instances are
specified in DERIVATION, not replaced by an abstract state-space function. -/
structure Atom where
  B : Type
  [topologyB : TopologicalSpace B]
  [compactB : CompactSpace B]
  [secondCountableB : SecondCountableTopology B]
  [measurableB : MeasurableSpace B]
  [borelB : BorelSpace B]
  Y : Type
  [normY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  measure : Measure B
  weight : B → ℝ
  integrable : Integrable weight measure
  base : C(B,Y)
  point : C(B,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source)
  order : ℕ
  density : Y × FiniteJet order → ℝ
  locus : Set (Y × FiniteJet order)
  open_locus : IsOpen locus
  smooth_density : ContDiffOn ℝ ∞ density locus

attribute [instance] Atom.topologyB Atom.compactB Atom.secondCountableB
  Atom.measurableB Atom.borelB Atom.normY Atom.spaceY Atom.finiteY

namespace Atom

def eval (p : Atom) : F → ℝ :=
  Primitive.primitive p.measure p.weight p.base 0 (jetAlong p.point p.order) p.density

def Admit (p : Atom) (u : F) : Prop :=
  ∀ b, (p.base b,jetAt p.order u (p.point b)) ∈ p.locus

def differential (p : Atom) (u : F) (hu : p.Admit u) : F →L[ℝ] ℝ :=
  Primitive.primitiveDifferential p.measure p.weight p.integrable p.base 0
    (jetAlong p.point p.order) p.density p.locus p.open_locus p.smooth_density u
    (by simpa (config := {congrConsts := false}) only [actualPrimitiveGraph,zero_add,jetAlong_apply] using hu)

theorem line_rule (p : Atom) (u h : F) (hu : p.Admit u) :
    HasLineDerivAt ℝ p.eval (p.differential u hu h) u h :=
  Primitive.primitive_hasLineDerivAt p.measure p.weight p.integrable p.base 0
    (jetAlong p.point p.order) p.density p.locus p.open_locus p.smooth_density u h
    (by simpa (config := {congrConsts := false}) only [actualPrimitiveGraph,zero_add,jetAlong_apply] using hu)

/-- Admission is an OPEN condition derived from the compact actual profile,
rather than stored as an independently assumed neighborhood/derivative fact. -/
theorem admission_open (p : Atom) : IsOpen {u : F | p.Admit u} := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  obtain ⟨δ,hδ,T,hT,hTO,hprofile,htube⟩ :=
    Primitive.compact_profile_tube p.base (jetAlong p.point p.order u)
      p.locus p.open_locus
      (by simpa (config := {congrConsts := false}) only [actualPrimitiveGraph,jetAlong_apply] using hu)
  have hnear : ∀ᶠ v : F in 𝓝 u,
      ‖jetAlong p.point p.order v - jetAlong p.point p.order u‖ < δ := by
    have hn := (Metric.tendsto_nhds (α := C(p.B,FiniteJet p.order)) (β := F)
      (u := fun v : F => jetAlong p.point p.order v) (f := 𝓝 u)
      (a := jetAlong p.point p.order u)).mp
      (jetAlong p.point p.order).continuous.continuousAt δ hδ
    filter_upwards [hn] with v hv
    rw [dist_eq_norm (jetAlong p.point p.order v) (jetAlong p.point p.order u)] at hv
    exact hv
  filter_upwards [hnear] with v hv b
  exact hTO (htube (jetAlong p.point p.order v) hv b)

/-- One ACTUAL constructed higher primitive. B, μ,w and r are unchanged;
the base only acquires the actual spatial observation point. -/
def derive (p : Atom) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) : Atom where
  B := p.B
  topologyB := inferInstance
  compactB := inferInstance
  secondCountableB := inferInstance
  measurableB := inferInstance
  borelB := inferInstance
  Y := p.Y × SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source
  normY := inferInstance
  spaceY := inferInstance
  finiteY := inferInstance
  measure := p.measure
  weight := p.weight
  integrable := p.integrable
  base := p.base.prodMk p.point
  point := p.point
  order := ell+p.order
  density := derivedDensity ell p.order V p.density
  locus := densityLocus ell p.order p.locus Ω
  open_locus := densityLocus_open ell p.order p.locus Ω p.open_locus hΩ
  smooth_density := derivedDensity_smooth ell p.order V p.density p.locus Ω
    p.open_locus hΩ p.smooth_density hV

theorem derive_admit (p : Atom) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u : F) (hu : p.Admit u)
    (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    (p.derive ell V Ω hΩ hV).Admit u := by
  intro b
  exact (densityLocus_actual ell p.order p.locus Ω u (p.base b) (p.point b)).mpr
    ⟨hu b,hfield (p.point b)⟩

/-- Equality with the actual differential comes from TWO proved line laws
and uniqueness, not a formal interpretation field on Atom. -/
theorem derive_eval (p : Atom) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hu : p.Admit u) (hh : h.val = localField ell V u)
    (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    (p.derive ell V Ω hΩ hV).eval u = p.differential u hu h := by
  have hd := primitive_direction_is_integral p.measure p.weight p.integrable
    p.base p.point ell p.order p.density p.locus p.open_locus p.smooth_density
    V Ω hΩ hV u h hh hu (fun b => hfield (p.point b))
  have heq := ActualSmoothConstraintDomain.ActualNativeFields.closed_value_is_primitive
    p.measure p.weight p.base p.point ell p.order V p.density u
  rw [heq] at hd
  exact hd.unique (p.line_rule u h hu)

end Atom

/-- Flat finite compositions suffice: a derivative appends one finite list of
higher primitives and changes only this ordinary finite-dimensional outer map. -/
structure Expr where
  I : Type
  [finiteI : Fintype I]
  atoms : I → Atom
  outer : (I → ℝ) → ℝ
  outerLocus : Set (I → ℝ)
  open_outerLocus : IsOpen outerLocus
  smooth_outer : ContDiffOn ℝ ∞ outer outerLocus

attribute [instance] Expr.finiteI
namespace Expr

def values (e : Expr) (u : F) : e.I → ℝ := fun i => (e.atoms i).eval u
def eval (e : Expr) (u : F) : ℝ := e.outer (e.values u)
def Admit (e : Expr) (u : F) : Prop :=
  (∀ i, (e.atoms i).Admit u) ∧ e.values u ∈ e.outerLocus

def differential (e : Expr) (u : F) (hu : e.Admit u) : F →L[ℝ] ℝ :=
  (fderiv ℝ e.outer (e.values u)).comp
    (ContinuousLinearMap.pi (fun i => (e.atoms i).differential u (hu.1 i)))

theorem line_rule (e : Expr) (u h : F) (hu : e.Admit u) :
    HasLineDerivAt ℝ e.eval (e.differential u hu h) u h := by
  have hi : HasDerivAt (fun t : ℝ => e.values (u+t•h))
      (fun i => (e.atoms i).differential u (hu.1 i) h) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (e.atoms i).line_rule u h (hu.1 i)
  have ho := ((e.smooth_outer.contDiffAt
    (e.open_outerLocus.mem_nhds hu.2)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have ho0 : HasFDerivAt e.outer (fderiv ℝ e.outer (e.values u))
      (e.values (u+(0:ℝ)•h)) := by
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using ho
  simpa (config := {congrConsts := false}) only [eval,values,differential,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply,zero_smul,add_zero] using ho0.comp_hasDerivAt 0 hi

def left (e : Expr) : ((e.I ⊕ e.I) → ℝ) →L[ℝ] (e.I → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inl i))
def right (e : Expr) : ((e.I ⊕ e.I) → ℝ) →L[ℝ] (e.I → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inr i))

def derive (e : Expr) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) : Expr where
  I := e.I ⊕ e.I
  finiteI := inferInstance
  atoms := Sum.elim e.atoms (fun i => (e.atoms i).derive ell V Ω hΩ hV)
  outer q := (fderiv ℝ e.outer (e.left q)) (e.right q)
  outerLocus := e.left ⁻¹' e.outerLocus
  open_outerLocus := e.open_outerLocus.preimage e.left.continuous
  smooth_outer := ((e.smooth_outer.fderiv_of_isOpen e.open_outerLocus (by simp (config := {congrConsts := false}))).comp
    e.left.contDiff.contDiffOn (fun q hq => hq)).clm_apply e.right.contDiff.contDiffOn

theorem derive_admit (e : Expr) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u : F) (hu : e.Admit u) (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    (e.derive ell V Ω hΩ hV).Admit u := by
  constructor
  · intro i
    cases i with
    | inl i => exact hu.1 i
    | inr i => exact (e.atoms i).derive_admit ell V Ω hΩ hV u (hu.1 i) hfield
  · exact hu.2

theorem derive_eval (e : Expr) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hu : e.Admit u) (hh : h.val = localField ell V u)
    (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    (e.derive ell V Ω hΩ hV).eval u = e.differential u hu h := by
  change (fderiv ℝ e.outer (e.values u))
    (fun i => ((e.atoms i).derive ell V Ω hΩ hV).eval u) =
      (fderiv ℝ e.outer (e.values u))
        (fun i => (e.atoms i).differential u (hu.1 i) h)
  congr 1
  funext i
  exact (e.atoms i).derive_eval ell V Ω hΩ hV u h (hu.1 i) hh hfield

/-- Pointwise ALL-tangent actual line rule for the constructed derived syntax.
It raises a FINITE jet order; it imposes no fixed order on arbitrary words. -/
theorem derived_is_actual_lineDeriv (e : Expr) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hu : e.Admit u) (hh : h.val = localField ell V u)
    (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    lineDeriv ℝ e.eval u h = (e.derive ell V Ω hΩ hV).eval u := by
  rw [(e.line_rule u h hu).lineDeriv]
  exact (e.derive_eval ell V Ω hΩ hV u h hu hh hfield).symm

end Expr
end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
end


/-! P6562 source-only continuity and actual brick eligibility. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

namespace Atom

/-- Full-topology continuity is obtained by factoring through the NORMED
finite-jet profile space, so F itself need not be metrized or normed here. -/
theorem continuousAt_eval (p : Atom) (u : F) (hu : p.Admit u) :
    ContinuousAt p.eval u := by
  let q0 := jetAlong p.point p.order u
  obtain ⟨δ,hδ,T,hT,hTO,hq0,hqt⟩ :=
    Primitive.compact_profile_tube p.base q0 p.locus p.open_locus
      (by simpa (config := {congrConsts := false}) only [q0,actualPrimitiveGraph,jetAlong_apply] using hu)
  have hgc : ContinuousOn p.density T :=
    p.smooth_density.continuousOn.mono hTO
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn hgc
  let C0 := max C 0
  have hs : {q : C(p.B,FiniteJet p.order) | ‖q-q0‖ < δ} ∈ 𝓝 q0 := by
    have hn : ∀ᶠ q : C(p.B,FiniteJet p.order) in 𝓝 q0, dist q q0 < δ :=
      Metric.ball_mem_nhds q0 hδ
    filter_upwards [hn] with q hq
    rw [dist_eq_norm q q0] at hq
    exact hq
  have hmem : ∀ q : C(p.B,FiniteJet p.order), ‖q-q0‖ < δ →
      ∀ b, Primitive.graph p.base q b ∈ T :=
    fun q hq b => hqt q hq b
  have hc (q : C(p.B,FiniteJet p.order)) (hq : ‖q-q0‖ < δ) :
      Continuous (fun b => p.density (Primitive.graph p.base q b)) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact ((p.smooth_density.contDiffAt
      (p.open_locus.mem_nhds (hTO (hmem q hq b)))).continuousAt).comp
        (Primitive.graph_continuous p.base q).continuousAt
  have hprof : ContinuousAt
      (fun q : C(p.B,FiniteJet p.order) =>
        ∫ b, p.weight b • p.density (Primitive.graph p.base q b) ∂p.measure) q0 := by
    apply continuousAt_of_dominated
      (bound := fun b => ‖p.weight b‖ * C0)
    · filter_upwards [hs] with q hq
      exact p.integrable.aestronglyMeasurable.smul (hc q hq).aestronglyMeasurable
    · filter_upwards [hs] with q hq
      exact ae_of_all _ (fun b => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hC _ (hmem q hq b)).trans (le_max_left C 0)) (norm_nonneg _))
    · exact p.integrable.norm.mul_const C0
    · exact ae_of_all _ (fun b => by
        have hd : ContinuousAt p.density (p.base b,q0 b) :=
          (p.smooth_density.contDiffAt
            (p.open_locus.mem_nhds (hTO (hq0 b)))).continuousAt
        have hp : ContinuousAt
            (fun q : C(p.B,FiniteJet p.order) => (p.base b,q b)) q0 :=
          (continuous_const.prodMk (ContinuousMap.evalCLM ℝ b).continuous).continuousAt
        exact (ContinuousAt.comp
          (f := fun q : C(p.B,FiniteJet p.order) => (p.base b,q b))
          (g := p.density) hd hp).const_smul (p.weight b))
  unfold eval
  delta Primitive.primitive
  simp only [zero_add]
  exact ContinuousAt.comp
    (f := fun v : F => jetAlong p.point p.order v)
    (g := fun q : C(p.B,FiniteJet p.order) =>
      ∫ b, p.weight b • p.density (Primitive.graph p.base q b) ∂p.measure)
    hprof (jetAlong p.point p.order).continuous.continuousAt

end Atom

namespace Expr

theorem continuousAt_values (e : Expr) (u : F) (hu : e.Admit u) :
    ContinuousAt e.values u := by
  apply continuousAt_pi.mpr
  intro i
  exact (e.atoms i).continuousAt_eval u (hu.1 i)

theorem continuousAt_eval (e : Expr) (u : F) (hu : e.Admit u) :
    ContinuousAt e.eval u :=
  ((e.smooth_outer.contDiffAt
    (e.open_outerLocus.mem_nhds hu.2)).continuousAt).comp
      (e.continuousAt_values u hu)

/-- A finite expression has a genuine open germ neighborhood at EVERY
admitted point. It is not assigned a global projection-invariant O0. -/
theorem admission_open (e : Expr) : IsOpen {u : F | e.Admit u} := by
  let O : Set F := {u | ∀ i, (e.atoms i).Admit u}
  have hO : IsOpen O := by
    change IsOpen {u : F | ∀ i : e.I, (e.atoms i).Admit u}
    simp (config := {congrConsts := false}) only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (e.atoms i).admission_open
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have h1 : O ∈ 𝓝 u := hO.mem_nhds hu.1
  have h2 : ∀ᶠ v in 𝓝 u, e.values v ∈ e.outerLocus :=
    (e.continuousAt_values u hu) (e.open_outerLocus.mem_nhds hu.2)
  filter_upwards [h1,h2] with v hv1 hv2
  exact ⟨hv1,hv2⟩

end Expr

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Eligibility checks ONLY independent smooth finite-jet/open-locus input
on the literal actual smooth brick. No derivative/closure/density fields. -/
def Eligible : Type 1 := {e : Expr // ∀ a : Coefficients c modes epsilon,
  e.Admit (S c modes hepsilon a)}

namespace Eligible

def eval (e : Eligible c hepsilon) (u : F) : ℝ := Expr.eval e.val u

theorem restriction_continuous (e : Eligible c hepsilon) :
    Continuous (fun a : Coefficients c modes epsilon => Eligible.eval c hepsilon e (S c modes hepsilon a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (e.val.continuousAt_eval _ (e.property a)).comp
    (S_continuous c modes hepsilon).continuousAt

/-- The open neighborhood of the ENTIRE brick is EARNED; intersections of
finitely many such neighborhoods give the original compact-germ convention. -/
theorem has_open_germ (e : Eligible c hepsilon) :
    ∃ O : Set F, IsOpen O ∧ BrickImage c modes hepsilon ⊆ O ∧
      ∀ u ∈ O, e.val.Admit u := by
  refine ⟨{u | e.val.Admit u}, e.val.admission_open, ?_, fun _ h => h⟩
  rintro u ⟨a,rfl⟩
  exact e.property a

/-- Constructive closure on THIS actual brick. hfield is precisely the
independent geometric smooth-locus admission owned by P6559. -/
def derive (e : Eligible c hepsilon) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hfield : ∀ (a : Coefficients c modes epsilon) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source),
      (x,jetAt ell (S c modes hepsilon a) x) ∈ Ω) : Eligible c hepsilon :=
  ⟨e.val.derive ell V Ω hΩ hV,
    fun a => e.val.derive_admit ell V Ω hΩ hV _ (e.property a) (hfield a)⟩

end Eligible
end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
end


/-! P6562 finite-dimensional families ONLY; source candidate. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

namespace Atom

def familyDifferential (p : Atom) (u : F) (L : P →L[ℝ] F) : P →L[ℝ] ℝ :=
  ∫ b, Primitive.familyIntegrandDerivative p.weight p.base
    (jetAlong p.point p.order u) ((jetAlong p.point p.order).comp L) p.density 0 b ∂p.measure

/-- Direct application of the accepted integral theorem. P is explicitly
finite-dimensional; neither F nor C(B,FiniteJet m) is used as P. -/
theorem family_rule (p : Atom) (u : F) (L : P →L[ℝ] F) (hu : p.Admit u) :
    HasFDerivAt (fun t : P => p.eval (u+L t)) (p.familyDifferential u L) 0 := by
  have hp := Primitive.family_hasFDerivAt p.measure p.weight p.integrable
    p.base (jetAlong p.point p.order u) ((jetAlong p.point p.order).comp L)
    p.density p.locus p.open_locus p.smooth_density
      (by simpa (config := {congrConsts := false}) only [actualPrimitiveGraph,jetAlong_apply] using hu)
  have heq : (fun t : P => p.eval (u+L t)) =
      Primitive.familyFunction p.measure p.weight p.base
        (jetAlong p.point p.order u) ((jetAlong p.point p.order).comp L) p.density := by
    funext t
    delta eval Primitive.primitive Primitive.familyFunction Primitive.graph
    simp only [map_add,ContinuousLinearMap.comp_apply,zero_add,ContinuousMap.add_apply]
  rw [heq]
  exact hp
end Atom

namespace Expr
def familyDifferential (e : Expr) (u : F) (L : P →L[ℝ] F) : P →L[ℝ] ℝ :=
  (fderiv ℝ e.outer (e.values u)).comp
    (ContinuousLinearMap.pi (fun i => (e.atoms i).familyDifferential u L))

theorem family_rule (e : Expr) (u : F) (L : P →L[ℝ] F) (hu : e.Admit u) :
    HasFDerivAt (fun t : P => e.eval (u+L t)) (e.familyDifferential u L) 0 := by
  have hi : HasFDerivAt (fun t : P => e.values (u+L t))
      (ContinuousLinearMap.pi (fun i => (e.atoms i).familyDifferential u L)) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (e.atoms i).family_rule u L (hu.1 i)
  have ho := ((e.smooth_outer.contDiffAt
    (e.open_outerLocus.mem_nhds hu.2)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have ho0 : HasFDerivAt e.outer (fderiv ℝ e.outer (e.values u))
      (e.values (u+L (0:P))) := by
    simpa (config := {congrConsts := false}) only [map_zero,add_zero] using ho
  simpa (config := {congrConsts := false}) only [eval,familyDifferential,map_zero,add_zero] using ho0.comp 0 hi

/-- The normed finite-family differential agrees with the genuinely continuous
full-F linear differential. No fderiv on nonnormed F is introduced. -/
theorem familyDifferential_eq (e : Expr) (u : F) (L : P →L[ℝ] F) (hu : e.Admit u) :
    e.familyDifferential u L = (e.differential u hu).comp L := by
  ext v
  have hf := (e.family_rule u L hu).hasLineDerivAt v
  have hg := e.line_rule u (L v) hu
  have heq : (fun t : ℝ => e.eval (u+L ((0 : P)+t•v))) =
      (fun t : ℝ => e.eval (u+t•L v)) := by
    funext t
    simp (config := {congrConsts := false}) only [zero_add,map_smul]
  change HasDerivAt (fun t : ℝ => e.eval (u+L ((0 : P)+t•v)))
    (e.familyDifferential u L v) 0 at hf
  rw [heq] at hf
  exact hf.unique hg
end Expr

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
end


/-!
P6562 SOURCE ONLY. Algebra closure, full-K density containment and actual
quotient-to-Hilbert return. Requires preceding P6562 fragments, plus
Mathlib.LinearAlgebra.Isomorphisms. No W-family multiplication is asserted.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

namespace Expr

def const (r : ℝ) : Expr where
  I := PEmpty
  finiteI := inferInstance
  atoms := PEmpty.elim
  outer := fun _ => r
  outerLocus := univ
  open_outerLocus := isOpen_univ
  smooth_outer := contDiffOn_const

def leftPair (e f : Expr) : ((e.I ⊕ f.I) → ℝ) →L[ℝ] (e.I → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inl i))
def rightPair (e f : Expr) : ((e.I ⊕ f.I) → ℝ) →L[ℝ] (f.I → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inr i))

/-- Independent grammar operation for ordinary smooth outer composition. -/
def binary (e f : Expr) (b : ℝ × ℝ → ℝ) (hb : ContDiff ℝ ∞ b) : Expr where
  I := e.I ⊕ f.I
  finiteI := inferInstance
  atoms := Sum.elim e.atoms f.atoms
  outer q := b (e.outer (leftPair e f q),f.outer (rightPair e f q))
  outerLocus := (leftPair e f ⁻¹' e.outerLocus) ∩ (rightPair e f ⁻¹' f.outerLocus)
  open_outerLocus := (e.open_outerLocus.preimage (leftPair e f).continuous).inter
    (f.open_outerLocus.preimage (rightPair e f).continuous)
  smooth_outer := hb.comp_contDiffOn
    (((e.smooth_outer.comp (leftPair e f).contDiff.contDiffOn (fun _ h => h.1)).prodMk
      (f.smooth_outer.comp (rightPair e f).contDiff.contDiffOn (fun _ h => h.2))))

theorem binary_admit (e f : Expr) (b : ℝ × ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (u : F) (he : e.Admit u) (hf : f.Admit u) : (e.binary f b hb).Admit u := by
  refine ⟨?_,he.2,hf.2⟩
  intro i
  cases i with
  | inl i => exact he.1 i
  | inr i => exact hf.1 i

end Expr

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

namespace Eligible

def const (r : ℝ) : Eligible c hepsilon :=
  ⟨Expr.const r,fun _ => ⟨fun i => PEmpty.elim i,mem_univ _⟩⟩

def add (e f : Eligible c hepsilon) : Eligible c hepsilon :=
  ⟨e.val.binary f.val (fun q => q.1+q.2) (contDiff_fst.add contDiff_snd),
    fun a => Expr.binary_admit _ _ _ _ _ (e.property a) (f.property a)⟩
def mul (e f : Eligible c hepsilon) : Eligible c hepsilon :=
  ⟨e.val.binary f.val (fun q => q.1*q.2) (contDiff_fst.mul contDiff_snd),
    fun a => Expr.binary_admit _ _ _ _ _ (e.property a) (f.property a)⟩

def restriction (e : Eligible c hepsilon) :
    C(Coefficients c modes epsilon,ℝ) :=
  ⟨fun a => Eligible.eval c hepsilon e (S c modes hepsilon a),Eligible.restriction_continuous c hepsilon e⟩

end Eligible

/-- Constructed scalar algebra of actual eligible primitive expressions
restricted to the actual old coefficient carrier. -/
def scalarAlgebra : Subalgebra ℝ C(Coefficients c modes epsilon,ℝ) where
  carrier := {f | ∃ e : Eligible c hepsilon, f = Eligible.restriction c hepsilon e}
  zero_mem' := ⟨Eligible.const c hepsilon 0,rfl⟩
  one_mem' := ⟨Eligible.const c hepsilon 1,rfl⟩
  add_mem' := by
    rintro f g ⟨e,rfl⟩ ⟨d,rfl⟩
    exact ⟨Eligible.add c hepsilon e d,rfl⟩
  mul_mem' := by
    rintro f g ⟨e,rfl⟩ ⟨d,rfl⟩
    exact ⟨Eligible.mul c hepsilon e d,rfl⟩
  algebraMap_mem' r := ⟨Eligible.const c hepsilon r,rfl⟩

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
end

/-!
P6563 SOURCE ONLY actual finite-expression/null quotient. The independent
finite structural proof below is over an arbitrary complete complex normed V,
with canonical real restriction. Coefficient carrier, measure, expressions,
geometry and tangent are the original ones. NativeReturn specializes this
same proof to LITERALLY the entire original completed K. ROOT owns compiler
and acceptance. W multiplication remains outside this file.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
/- The real action throughout this core is Mathlib's canonical
NormedSpace.complexToReal = NormedSpace.restrictScalars ℝ ℂ V.
There is NO independently supplied real module/action/topology. -/
abbrev A := Coefficients c modes epsilon
def μ (hepsilon : 0 < epsilon) : Measure (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon
abbrev H := Lp (V) 2 (μ c (epsilon := epsilon) hepsilon)

local instance coefficientTopology : TopologicalSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsTopologicalSpace c modes epsilon
local instance coefficientMeasurable : MeasurableSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsMeasurableSpace c modes epsilon
local instance coefficientBorel : BorelSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsBorelSpace c modes epsilon
local instance coefficientT2 : T2Space (A c (epsilon := epsilon)) :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
local instance coefficientSecondCountable : SecondCountableTopology (A c (epsilon := epsilon)) := by
  exact TopologicalSpace.secondCountableTopology_induced (A c (epsilon := epsilon)) (ℕ → ℝ) Subtype.val
local instance coefficientFiniteMeasure : IsFiniteMeasure (μ c (epsilon := epsilon) hepsilon) := by
  letI : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
    ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
  infer_instance

local instance coefficientCompact : CompactSpace (A c (epsilon := epsilon)) :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance coefficientProbability : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
local instance coefficientOpenPos : (μ c (epsilon := epsilon) hepsilon).IsOpenPosMeasure :=
  ActualCoefficientBrick.actualCoefficientMeasure_isOpenPos c modes epsilon hepsilon
local instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- The ACTUAL free module over the unchanged eligible primitive grammar.
Its values are arbitrary V vectors; NativeReturn uses the whole original K. -/
abbrev Coeff := Eligible c hepsilon →₀ V

def value (s : Coeff c hepsilon V) (u : F) : V :=
  s.sum (fun e v => Eligible.eval c hepsilon e u • v)

def differential (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) : F →L[ℝ] V :=
  s.sum (fun e v => (e.val.differential (S c modes hepsilon a) (e.property a)).smulRight v)

theorem value_line_rule (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) (h : F) :
    HasLineDerivAt ℝ (value c hepsilon V s)
      (differential c hepsilon V s a h) (S c modes hepsilon a) h := by
  change HasDerivAt
    (fun t : ℝ => s.sum (fun e v => Eligible.eval c hepsilon e (S c modes hepsilon a+t•h) • v)) _ 0
  unfold differential Finsupp.sum
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  apply HasDerivAt.fun_sum
  intro e he
  exact (e.val.line_rule _ h (e.property a)).smul_const (s e)

def generatorEvaluation (e : Eligible c hepsilon) : V →ₗ[ℂ] C(A c (epsilon := epsilon),V) where
  toFun v := ⟨fun a => Eligible.eval c hepsilon e (S c modes hepsilon a) • v,
    (ContinuousLinearMap.toSpanSingleton ℝ v).continuous.comp
      (Eligible.restriction_continuous c hepsilon e)⟩
  map_add' v w := by ext a; exact smul_add _ _ _
  map_smul' z v := by ext a; exact smul_comm _ _ _

def continuousEvaluation : Coeff c hepsilon V →ₗ[ℂ] C(A c (epsilon := epsilon),V) :=
  Finsupp.lsum ℂ (generatorEvaluation c hepsilon V)

theorem continuousEvaluation_apply (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) :
    continuousEvaluation c hepsilon V s a =
      value c hepsilon V s (S c modes hepsilon a) := by
  simp (config := {congrConsts := false}) only [continuousEvaluation,Finsupp.lsum_apply,Finsupp.sum,
    ContinuousMap.sum_apply,generatorEvaluation,value]
  rfl

def evaluation : Coeff c hepsilon V →ₗ[ℂ] H c (epsilon := epsilon) hepsilon V :=
  (ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℂ).toLinearMap.comp
    (continuousEvaluation c hepsilon V)

def nullSubmodule : Submodule ℂ (Coeff c hepsilon V) :=
  LinearMap.ker (evaluation c hepsilon V)

def actualDomain : Submodule ℂ (H c (epsilon := epsilon) hepsilon V) :=
  LinearMap.range (evaluation c hepsilon V)

/-- FULL SUPPORT is used only to recover zero values on the brick. It is
not used by itself to assert zero derivatives in transverse directions. -/
theorem null_value_zero (s : Coeff c hepsilon V)
    (hs : s ∈ nullSubmodule c hepsilon V) (a : A c (epsilon := epsilon)) :
    value c hepsilon V s (S c modes hepsilon a) = 0 := by
  have h0 : ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℂ (continuousEvaluation c hepsilon V s) = 0 := hs
  have hcont : continuousEvaluation c hepsilon V s = 0 :=
    (ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) (μ := μ c (epsilon := epsilon) hepsilon)) (by simpa (config := {congrConsts := false}) using h0)
  rw [← continuousEvaluation_apply]
  exact congrFun (congrArg (fun f : C(A c (epsilon := epsilon),V) => (f : A c (epsilon := epsilon) → V)) hcont) a

/-- Actual legal lines + actual smooth-F density + constructed CLM differential.
The joint strict event is taken ONCE; h ranges over the whole nonnormed F. -/
theorem null_differential_zero (s : Coeff c hepsilon V)
    (hs : s ∈ nullSubmodule c hepsilon V) :
    ∀ᵐ a ∂μ c (epsilon := epsilon) hepsilon, ∀ h : F, differential c hepsilon V s a h = 0 := by
  filter_upwards [all_full_Fourier_lines_ae c hepsilon] with a ha
  let L := differential c hepsilon V s a
  have hz : ∀ h ∈ FourierDirections, L h = 0 := by
    intro h hh
    have hline := ha h hh
    have heq : (fun _ : ℝ => (0 : V)) =ᶠ[𝓝 0]
        (fun t : ℝ => value c hepsilon V s (S c modes hepsilon a+t•h)) := by
      filter_upwards [hline] with t ht
      obtain ⟨b,hb⟩ := ht
      rw [← hb]
      exact (null_value_zero c hepsilon V s hs b).symm
    have hdline : HasDerivAt
        (fun t : ℝ => value c hepsilon V s (S c modes hepsilon a+t•h)) (L h) 0 :=
      value_line_rule c hepsilon V s a h
    have hd : HasDerivAt (fun _ : ℝ => (0 : V)) (L h) 0 :=
      hdline.congr_of_eventuallyEq heq
    exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : V))
  have hclosed : IsClosed {h : F | L h = 0} :=
    isClosed_eq L.continuous continuous_const
  have hsub : (FourierDirections : Set F) ⊆ {h : F | L h = 0} := hz
  have hcl := hclosed.closure_subset_iff.mpr hsub
  intro h
  exact hcl (actual_finite_real_source_Fourier_dense h)

/-- A smooth finite-order density and independent admitted jet locus are DATA
for one local generator, not a supplied invariance/null/density theorem.
The actual normal and shift constructors are the P6558 specializations.
P6559 owns the common native admission input. -/
structure LocalGenerator where
  order : ℕ
  density : Carrier order → TX
  locus : Set (Carrier order)
  open_locus : IsOpen locus
  smooth_density : ContDiffOn ℝ ∞ density locus
  admitted : ∀ (a : A c (epsilon := epsilon)) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source),
    (x,jetAt order (S c modes hepsilon a) x) ∈ locus

private theorem realWeightedSumMapDomain {ι E : Type*}
    [AddCommMonoid E] [Module ℝ E] (f : ι → ι) (w : ι → ℝ) (s : ι →₀ E) :
    (s.mapDomain f).sum (fun e v => w e • v) =
      s.sum (fun e v => w (f e) • v) :=
  Finsupp.sum_mapDomain_index
    (fun e => smul_zero (w e)) (fun e v v' => smul_add (w e) v v')

private theorem realWeightedSum_mul {ι E : Type*}
    [AddCommMonoid E] [Module ℝ E] (r : ℝ) (w : ι → ℝ) (s : ι →₀ E) :
    s.sum (fun e v => (r*w e) • v) = r • s.sum (fun e v => w e • v) := by
  unfold Finsupp.sum
  simp only [mul_smul,Finset.smul_sum]

private theorem realRankDifferentialSum {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ι →₀ V) (L : ι → F →L[ℝ] ℝ) (h : F) :
    (s.sum (fun e v => (L e).smulRight v)) h =
      s.sum (fun e v => L e h • v) := by
  unfold Finsupp.sum
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

namespace LocalGenerator

def deriveExpr (X : LocalGenerator c hepsilon) :
    Eligible c hepsilon → Eligible c hepsilon :=
  fun e => Eligible.derive c hepsilon e X.order X.density X.locus X.open_locus X.smooth_density X.admitted

def deriveCoefficients (X : LocalGenerator c hepsilon) :
    Coeff c hepsilon V →ₗ[ℂ] Coeff c hepsilon V :=
  Finsupp.lmapDomain (V) ℂ (X.deriveExpr c hepsilon)

theorem derived_value (X : LocalGenerator c hepsilon)
    (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) (h : F)
    (hh : h.val = localField X.order X.density (S c modes hepsilon a)) :
    value c hepsilon V (X.deriveCoefficients c hepsilon V s)
        (S c modes hepsilon a) =
      differential c hepsilon V s a h := by
  unfold deriveCoefficients
  rw [Finsupp.lmapDomain_apply]
  unfold value
  rw [realWeightedSumMapDomain (X.deriveExpr c hepsilon)
    (fun e : Eligible c hepsilon => Eligible.eval c hepsilon e (S c modes hepsilon a)) s]
  unfold differential
  rw [realRankDifferentialSum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro e he
  exact congrArg (fun q : ℝ => q • s e)
    (e.val.derive_eval X.order X.density X.locus X.open_locus X.smooth_density
      _ h (e.property a) hh (X.admitted a))

/-- This source endpoint retains an explicit FULL-F realization of X at each
brick point. It is supplied by P6558 normalField/shiftField, not a demand that
a geometric flow preserve the brick. -/
theorem null_invariant (X : LocalGenerator c hepsilon)
    (field : A c (epsilon := epsilon) → F)
    (hfield : ∀ a, (field a).val = localField X.order X.density (S c modes hepsilon a)) :
    nullSubmodule c hepsilon V ≤
      (nullSubmodule c hepsilon V).comap (X.deriveCoefficients c hepsilon V) := by
  intro s hs
  have hz := null_differential_zero c hepsilon V s hs
  have hae : (continuousEvaluation c hepsilon V
      (X.deriveCoefficients c hepsilon V s) : A c (epsilon := epsilon) → V) =ᵐ[μ c (epsilon := epsilon) hepsilon] 0 := by
    filter_upwards [hz] with a ha
    rw [continuousEvaluation_apply,X.derived_value c hepsilon V s a (field a) (hfield a)]
    exact ha (field a)
  change evaluation c hepsilon V (X.deriveCoefficients c hepsilon V s) = 0
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (μ c (epsilon := epsilon) hepsilon)
    (continuousEvaluation c hepsilon V
      (X.deriveCoefficients c hepsilon V s))).trans
        (hae.trans (Lp.coeFn_zero (V) 2
          (μ c (epsilon := epsilon) hepsilon)).symm)

def quotientOperator (X : LocalGenerator c hepsilon) (field : A c (epsilon := epsilon) → F)
    (hfield : ∀ a, (field a).val = localField X.order X.density (S c modes hepsilon a)) :
    (Coeff c hepsilon V ⧸ nullSubmodule c hepsilon V) →ₗ[ℂ]
      (Coeff c hepsilon V ⧸ nullSubmodule c hepsilon V) :=
  (nullSubmodule c hepsilon V).mapQ (nullSubmodule c hepsilon V)
    (X.deriveCoefficients c hepsilon V) (X.null_invariant c hepsilon V field hfield)

end LocalGenerator

/-- Actual realized local generator; only finite-dimensional smooth data,
earned admission and its concrete F realization are carried. -/
structure Generator extends LocalGenerator c hepsilon where
  field : A c (epsilon := epsilon) → F
  field_eq : ∀ a, (field a).val = localField order density (S c modes hepsilon a)


/-- Finite expression-weighted local fields include ALL finite Fourier
regulators; their scalar coefficients are differentiated on the next word.
This record stores only the finite expression DATA and local generators. -/
structure WeightedGenerator where
  count : ℕ
  coefficients : Fin count → Eligible c hepsilon
  directions : Fin count → Generator c hepsilon

private theorem actualProductExpressionValue
    (a e : Eligible c hepsilon) (u : F) :
    Eligible.eval c hepsilon (Eligible.mul c hepsilon a e) u =
      Eligible.eval c hepsilon a u * Eligible.eval c hepsilon e u := rfl

def multiplyCoefficients (a : Eligible c hepsilon) :
    Coeff c hepsilon V →ₗ[ℂ] Coeff c hepsilon V :=
  Finsupp.lmapDomain (V) ℂ (Eligible.mul c hepsilon a)

theorem multiply_value (a : Eligible c hepsilon) (s : Coeff c hepsilon V) (u : F) :
    value c hepsilon V (multiplyCoefficients c hepsilon V a s) u =
      Eligible.eval c hepsilon a u • value c hepsilon V s u := by
  unfold multiplyCoefficients
  rw [Finsupp.lmapDomain_apply]
  unfold value
  rw [realWeightedSumMapDomain (Eligible.mul c hepsilon a)
    (fun e : Eligible c hepsilon => Eligible.eval c hepsilon e u) s]
  simp_rw [actualProductExpressionValue]
  exact realWeightedSum_mul (Eligible.eval c hepsilon a u)
    (fun e : Eligible c hepsilon => Eligible.eval c hepsilon e u) s

namespace WeightedGenerator
def single (X : Generator c hepsilon) : WeightedGenerator c hepsilon where
  count := 1
  coefficients := fun _ => Eligible.const c hepsilon 1
  directions := fun _ => X

def field (X : WeightedGenerator c hepsilon) (a : A c (epsilon := epsilon)) : F :=
  ∑ i, Eligible.eval c hepsilon (X.coefficients i) (S c modes hepsilon a) • (X.directions i).field a

/-- A fully computed finite expression map, not a closure input. -/
def deriveCoefficients (X : WeightedGenerator c hepsilon) :
    Coeff c hepsilon V →ₗ[ℂ] Coeff c hepsilon V :=
  ∑ i, (multiplyCoefficients c hepsilon V (X.coefficients i)).comp
    ((X.directions i).toLocalGenerator.deriveCoefficients c hepsilon V)

theorem derived_value (X : WeightedGenerator c hepsilon)
    (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) :
    value c hepsilon V (X.deriveCoefficients c hepsilon V s)
        (S c modes hepsilon a) =
      differential c hepsilon V s a (X.field c hepsilon a) := by
  have hev : ∀ t : Coeff c hepsilon V,
      value c hepsilon V t (S c modes hepsilon a) =
        continuousEvaluation c hepsilon V t a :=
    fun t => (continuousEvaluation_apply c hepsilon V t a).symm
  have hlocal (i : Fin X.count) :
      value c hepsilon V
        ((X.directions i).toLocalGenerator.deriveCoefficients c hepsilon V s)
        (S c modes hepsilon a) =
      differential c hepsilon V s a ((X.directions i).field a) :=
    LocalGenerator.derived_value c hepsilon V
      (X.directions i).toLocalGenerator s a ((X.directions i).field a)
      ((X.directions i).field_eq a)
  have hterm (i : Fin X.count) :
      continuousEvaluation c hepsilon V
        (multiplyCoefficients c hepsilon V (X.coefficients i)
          ((X.directions i).toLocalGenerator.deriveCoefficients c hepsilon V s)) a =
      Eligible.eval c hepsilon (X.coefficients i) (S c modes hepsilon a) •
        differential c hepsilon V s a ((X.directions i).field a) := by
    rw [continuousEvaluation_apply]
    exact (multiply_value c hepsilon V (X.coefficients i)
      ((X.directions i).toLocalGenerator.deriveCoefficients c hepsilon V s)
      (S c modes hepsilon a)).trans
        (congrArg (fun v : V =>
          Eligible.eval c hepsilon (X.coefficients i) (S c modes hepsilon a) • v)
          (hlocal i))
  rw [hev,deriveCoefficients,LinearMap.sum_apply,map_sum,ContinuousMap.sum_apply]
  simp only [field,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  exact hterm i

theorem null_invariant (X : WeightedGenerator c hepsilon) :
    nullSubmodule c hepsilon V ≤
      (nullSubmodule c hepsilon V).comap (X.deriveCoefficients c hepsilon V) := by
  intro s hs
  have hz := null_differential_zero c hepsilon V s hs
  have hae : (continuousEvaluation c hepsilon V
      (X.deriveCoefficients c hepsilon V s) : A c (epsilon := epsilon) → V) =ᵐ[μ c (epsilon := epsilon) hepsilon] 0 := by
    filter_upwards [hz] with a ha
    rw [continuousEvaluation_apply,X.derived_value c hepsilon V s a]
    exact ha (X.field c hepsilon a)
  change evaluation c hepsilon V (X.deriveCoefficients c hepsilon V s) = 0
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (μ c (epsilon := epsilon) hepsilon)
    (continuousEvaluation c hepsilon V
      (X.deriveCoefficients c hepsilon V s))).trans
        (hae.trans (Lp.coeFn_zero (V) 2
          (μ c (epsilon := epsilon) hepsilon)).symm)

end WeightedGenerator

abbrev Q := Coeff c hepsilon V ⧸ nullSubmodule c hepsilon V

def operator (X : WeightedGenerator c hepsilon) : Q c hepsilon V →ₗ[ℂ] Q c hepsilon V :=
  (nullSubmodule c hepsilon V).mapQ (nullSubmodule c hepsilon V)
    (X.deriveCoefficients c hepsilon V) (X.null_invariant c hepsilon V)

def coefficientWord : List (WeightedGenerator c hepsilon) → Coeff c hepsilon V → Coeff c hepsilon V :=
  List.rec (motive := fun _ => Coeff c hepsilon V → Coeff c hepsilon V)
    (fun s => s)
    (fun X _ previous s => X.deriveCoefficients c hepsilon V (previous s))

def quotientWord : List (WeightedGenerator c hepsilon) → Q c hepsilon V → Q c hepsilon V :=
  List.rec (motive := fun _ => Q c hepsilon V → Q c hepsilon V)
    (fun q => q)
    (fun X _ previous q => operator c hepsilon V X (previous q))

/-- ONE all-finite-word return, on the SAME actual quotient. No word/cutoff
case queue and no target-equivalent common-domain field. -/
theorem all_finite_words (w : List (WeightedGenerator c hepsilon)) (s : Coeff c hepsilon V) :
    quotientWord c hepsilon V w ((nullSubmodule c hepsilon V).mkQ s) =
      (nullSubmodule c hepsilon V).mkQ (coefficientWord c hepsilon V w s) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
      change operator c hepsilon V X
        (quotientWord c hepsilon V w ((nullSubmodule c hepsilon V).mkQ s)) =
        (nullSubmodule c hepsilon V).mkQ
          (X.deriveCoefficients c hepsilon V (coefficientWord c hepsilon V w s))
      rw [ih]
      exact Submodule.mapQ_apply _ _ _ _

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
end


/-! P6562 actual primitive and original normal/shift constructors. SOURCE ONLY. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

def cubeMeasure : Measure Cube := Measure.comap Subtype.val sourceMeasure
instance cubeMeasureFinite : IsFiniteMeasure cubeMeasure := by unfold cubeMeasure; infer_instance

def cubePoint : C(Cube,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Literal source Fourier coefficient as a compact-profile primitive.
Order 1 is convenient because it reuses canonical extractValue; the density
ignores all derivative slots. SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source measure and normalization are unchanged. -/
def fourierAtom (m : Mode) : Atom where
  B := Cube
  topologyB := inferInstance
  compactB := inferInstance
  secondCountableB := inferInstance
  measurableB := inferInstance
  borelB := inferInstance
  Y := SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source
  normY := inferInstance
  spaceY := inferInstance
  finiteY := inferInstance
  measure := cubeMeasure
  weight := fun _ => 1
  integrable := integrable_const _
  base := cubePoint
  point := cubePoint
  order := 1
  density := fun q => extractValue q.2 m.component * scalarMode m q.1
  locus := Set.univ
  open_locus := isOpen_univ
  smooth_density := (by
    exact (((contDiff_apply ℝ ℝ m.component).comp
      (extractValue.contDiff.comp contDiff_snd)).mul
        ((scalarMode_smooth m).comp contDiff_fst)).contDiffOn)

theorem fourierAtom_admit (m : Mode) (u : F) : (fourierAtom m).Admit u :=
  fun _ => mem_univ _

/-- The actual raw cube integral returns the accepted coefficientCLM value,
including its original mode normalization. -/
theorem fourierAtom_eval (m : Mode) (u : F) :
    (fourierAtom m).eval u = coefficient m u := by
  delta Atom.eval fourierAtom Primitive.primitive Primitive.graph
  simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply,one_smul,ContinuousMap.coe_mk,cubePoint]
  change (∫ x : Cube, u.val x.val m.component * scalarMode m x.val ∂cubeMeasure) =
    ∫ x, u.val x m.component * scalarMode m x ∂sourceMeasure
  rw [cubeMeasure]
  change (∫ x : closedCube, u.val x.val m.component * scalarMode m x.val
    ∂Measure.comap Subtype.val sourceMeasure) = _
  rw [integral_subtype_comap closedCube_compact.measurableSet
    (fun x => u.val x m.component * scalarMode m x)]
  rw [sourceMeasure_eq_restrict]
  simp (config := {congrConsts := false}) only [Measure.restrict_restrict closedCube_compact.measurableSet,inter_self]

def fourierExpr (m : Mode) : Expr where
  I := Fin 1
  finiteI := inferInstance
  atoms := fun _ => fourierAtom m
  outer := fun q => q 0
  outerLocus := univ
  open_outerLocus := isOpen_univ
  smooth_outer := (contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def coordinateExpr (j : ℕ) : Eligible c hepsilon :=
  ⟨fourierExpr (modes j),fun a => ⟨fun _ => fourierAtom_admit _ _,mem_univ _⟩⟩

theorem coordinateExpr_return (j : ℕ) (a : Coefficients c modes epsilon) :
    Eligible.eval c hepsilon (coordinateExpr c hepsilon j) (S c modes hepsilon a) = a.val j := by
  rw [show Eligible.eval c hepsilon (coordinateExpr c hepsilon j) (S c modes hepsilon a) =
      (fourierAtom (modes j)).eval (S c modes hepsilon a) from rfl,
    fourierAtom_eval,coefficient_extract]

/-- Smoothness of the ACTUAL native cutoff jet transform, jointly in z and
the finite jet. This retains Dchi and the native spatial projection derivative. -/
theorem nativeTransform_smooth :
    ContDiff ℝ ∞ (fun q : NativeE × FiniteJet 1 => (q.1,nativeJetTransform c q.1 q.2)) := by
  have hchi := c.smooth
  have hdc := c.smooth.fderiv_right (show (∞ : WithTop ℕ∞)+1 ≤ ∞ by simp (config := {congrConsts := false}))
  have hdr := (spatial_smooth ell).fderiv_right
    (show (∞ : WithTop ℕ∞)+1 ≤ ∞ by simp (config := {congrConsts := false}))
  apply contDiff_fst.prodMk
  change ContDiff ℝ ∞ (fun q : NativeE × FiniteJet 1 =>
    ((c.chi q.1) • txToNative (extractValue q.2),
      (c.chi q.1) • txToNative.comp
        ((extractDerivative q.2).comp (fderiv ℝ (spatial ell) q.1)) +
      (fderiv ℝ c.chi q.1).smulRight (txToNative (extractValue q.2))))
  exact ((hchi.comp contDiff_fst).smul
      (txToNative.contDiff.comp (extractValue.contDiff.comp contDiff_snd))).prodMk
    (((hchi.comp contDiff_fst).smul
      (contDiff_const.clm_comp ((extractDerivative.contDiff.comp contDiff_snd).clm_comp
        (hdr.comp contDiff_fst)))).add
      ((hdc.comp contDiff_fst).smulRight
        (txToNative.contDiff.comp (extractValue.contDiff.comp contDiff_snd))))

/-- Literal FOUR-dimensional native integration measure on the unchanged
compact cutoff support. Rough original region/cell indicators stay in weight. -/
def nativeCompactMeasure (M : ℝ) (hM : 0 < M) : Measure (NativeCompactSupport c) :=
  Measure.comap Subtype.val (C2GlobalSphereVolume.stereoCoordinateMeasure M hM)

def nativeAtom (M : ℝ) (hM : 0 < M)
    (w : NativeCompactSupport c → ℝ)
    (hw : Integrable w (nativeCompactMeasure c M hM)) : Atom where
  B := NativeCompactSupport c
  topologyB := inferInstance
  compactB := inferInstance
  secondCountableB := inferInstance
  measurableB := inferInstance
  borelB := inferInstance
  Y := NativeE
  normY := inferInstance
  spaceY := inferInstance
  finiteY := inferInstance
  measure := nativeCompactMeasure c M hM
  weight := w
  integrable := hw
  base := nativeBaseProfile c
  point := ⟨fun z => spatial ell z.val,(spatial_smooth ell).continuous.comp continuous_subtype_val⟩
  order := 1
  density q := actualJacobianDensity M hM (q.1,nativeJetTransform c q.1 q.2)
  locus := (fun q => (q.1,nativeJetTransform c q.1 q.2)) ⁻¹' actualJacobianLocus
  open_locus := actualJacobianLocus_open.preimage (nativeTransform_smooth c).continuous
  smooth_density := (actualJacobianDensity_smooth M hM).comp
    (nativeTransform_smooth c).contDiffOn (fun _ h => h)

/-- Same native primitive already checked in P6555; no replacement 3-volume,
fixed-normal map, or cell-boundary differentiation. -/
theorem nativeAtom_eval (M : ℝ) (hM : 0 < M)
    (w : NativeCompactSupport c → ℝ)
    (hw : Integrable w (nativeCompactMeasure c M hM)) (u : F) :
    (nativeAtom c M hM w hw).eval u =
      actualNativeJacobianPrimitive c M hM (nativeCompactMeasure c M hM) w u := by
  delta Atom.eval nativeAtom actualNativeJacobianPrimitive Primitive.primitive Primitive.graph
  simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply]
  congr 1

def atomExpr (p : Atom) : Expr where
  I := Fin 1
  finiteI := inferInstance
  atoms := fun _ => p
  outer := fun q => q 0
  outerLocus := univ
  open_outerLocus := isOpen_univ
  smooth_outer := (contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn

/-- Exact native eligibility interface. The premise is the ORIGINAL
nonsingular native first-jet admission, not expression smoothness/closure. -/
def nativeExpression (M : ℝ) (hM : 0 < M)
    (w : NativeCompactSupport c → ℝ)
    (hw : Integrable w (nativeCompactMeasure c M hM))
    (hadmit : ∀ (a : Coefficients c modes epsilon) (z : NativeCompactSupport c),
      Primitive.graph (nativeBaseProfile c)
        (0+nativeJacobianJetProfile c (S c modes hepsilon a)) z ∈ actualJacobianLocus) :
    Eligible c hepsilon := by
  refine ⟨atomExpr (nativeAtom c M hM w hw),?_⟩
  intro a
  refine ⟨fun i z => ?_,mem_univ _⟩
  have hz : (nativeBaseProfile c z,nativeJacobianJetProfile c (S c modes hepsilon a) z)
      ∈ actualJacobianLocus := by
    simpa only [actualPrimitiveGraph,zero_add] using hadmit a z
  exact hz

/-- Original mass = reference mass + integral w*(j-1). The actual region/cell
weight and reference mass are inserted by the native-volume owner; this
function does not assume that mass identity as a new record field. -/
def nativeMassExpression (M : ℝ) (hM : 0 < M) (referenceMass : ℝ)
    (w : NativeCompactSupport c → ℝ)
    (hw : Integrable w (nativeCompactMeasure c M hM))
    (hadmit : ∀ (a : Coefficients c modes epsilon) (z : NativeCompactSupport c),
      Primitive.graph (nativeBaseProfile c)
        (0+nativeJacobianJetProfile c (S c modes hepsilon a)) z ∈ actualJacobianLocus) :
    Eligible c hepsilon :=
  Eligible.add c hepsilon
    (Eligible.const c hepsilon (referenceMass-∫ z, w z ∂nativeCompactMeasure c M hM))
    (nativeExpression c hepsilon M hM w hw hadmit)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.ActualNativeFields
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Original lapse alphabet, with exactly P6559's independent actual spacelike
admission interface. This input has NOT been claimed compiler-qualified. -/
def normalGenerator (M : ℝ) (hM : 0 < M)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ ZeroCollar.openCube)
    (hadmit : ∀ (a : Coefficients c modes epsilon) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source), x ∈ tsupport N →
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell (S c modes hepsilon a) x)) :
    Generator c hepsilon where
  order := 1
  density := JointPeriodization.density (normalDensity M hM T0 ell N)
  locus := JointPeriodization.wrap ⁻¹' normalLocus M hM T0 ell N
  open_locus := (normal_periodic_density M hM T0 ell N hN hNs).1
  smooth_density := (normal_periodic_density M hM T0 ell N hN hNs).2
  admitted a x := normal_density_admitted M hM T0 ell N _ (hadmit a) x
  field a := normalField M hM T0 ell N hN hNs _ (hadmit a)
  field_eq a := funext (normal_density_actual M hM T0 ell N hN hNs _ (hadmit a))

/-- Original three-dimensional shift alphabet, all smearings, no spacelike
premise added to its independently global finite-jet density. -/
def shiftGenerator (Y : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) (hY : ContDiff ℝ ∞ Y)
    (hYs : tsupport Y ⊆ ZeroCollar.openCube) : Generator c hepsilon where
  order := 1
  density := JointPeriodization.density (shiftDensity T0 ell Y)
  locus := univ
  open_locus := isOpen_univ
  smooth_density := (shift_periodic_density T0 ell Y hY hYs).contDiffOn
  admitted _ _ := mem_univ _
  field a := shiftField T0 ell Y hY hYs (S c modes hepsilon a)
  field_eq a := funext (shift_density_actual T0 ell Y hY hYs _)

/-- Every original real Fourier direction is a constructed local generator;
finite expression-weighted sums therefore admit all finite regulators once
their independently smooth finite-coordinate coefficient expressions are
identified by the owner stage adapter. -/
def fixedFourierGenerator (m : Mode) : Generator c hepsilon where
  order := 0
  density q := txModeFunction m q.1
  locus := univ
  open_locus := isOpen_univ
  smooth_density := ((txMode_smooth m).comp contDiff_fst).contDiffOn
  admitted _ _ := mem_univ _
  field _ := txMode m
  field_eq _ := rfl

def finiteFourierProtocol {n : ℕ} (labels : Fin n → Mode)
    (coefficients : Fin n → Expressions.Eligible c hepsilon) : WeightedGenerator c hepsilon where
  count := n
  coefficients := coefficients
  directions i := fixedFourierGenerator c hepsilon (labels i)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
end


/-!
P6563 SOURCE ONLY. The unchanged scalar approximation is reused and the
Bochner finite-value law is uniform in the complete complex normed V.
Imports required in owner header:
 Mathlib.Topology.ContinuousMap.StoneWeierstrass
 Mathlib.MeasureTheory.Function.ContinuousMapDense
 Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
 Mathlib.MeasureTheory.Function.LpSpace.Indicator
No compiler, no axiom audit, no new original credit. The final specialization
is LITERALLY the original completed K. No global separability premise on V
or K is introduced.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ExpressionDensity
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent
open ActualSmoothConstraintDomain.Brick

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
abbrev A := Coefficients c modes epsilon
def μ (hepsilon : 0 < epsilon) : Measure (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon

local instance coefficientTopology : TopologicalSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsTopologicalSpace c modes epsilon
local instance coefficientMeasurable : MeasurableSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsMeasurableSpace c modes epsilon
local instance coefficientBorel : BorelSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsBorelSpace c modes epsilon
local instance coefficientT2 : T2Space (A c (epsilon := epsilon)) :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
local instance coefficientSecondCountable : SecondCountableTopology (A c (epsilon := epsilon)) := by
  exact TopologicalSpace.secondCountableTopology_induced (A c (epsilon := epsilon)) (ℕ → ℝ) Subtype.val
local instance coefficientFiniteMeasure : IsFiniteMeasure (μ c (epsilon := epsilon) hepsilon) := by
  letI : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
    ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
  infer_instance

local instance coefficientCompact : CompactSpace (A c (epsilon := epsilon)) :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)

local instance coefficientProbability : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon

local instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

def coordinate (j : ℕ) : C(A c (epsilon := epsilon), ℝ) :=
  ⟨fun a => a.val j, (continuous_apply j).comp continuous_subtype_val⟩

/-- Constructed algebra of finite polynomials in the literal old coordinates. -/
def coordinatePolynomial : Subalgebra ℝ C(A c (epsilon := epsilon),ℝ) :=
  Algebra.adjoin ℝ (Set.range (coordinate c (epsilon := epsilon)))

theorem coordinatePolynomial_separates :
    (coordinatePolynomial c (epsilon := epsilon)).SeparatesPoints := by
  intro a b hab
  have hn : ∃ j, a.val j ≠ b.val j := by
    by_contra hn
    push_neg at hn
    exact hab (Subtype.ext (funext hn))
  obtain ⟨j,hj⟩ := hn
  refine ⟨coordinate c j, ⟨coordinate c j, ?_, rfl⟩, hj⟩
  exact Algebra.subset_adjoin ⟨j,rfl⟩

theorem coordinatePolynomial_dense :
    Dense (coordinatePolynomial c (epsilon := epsilon) : Set C(A c (epsilon := epsilon),ℝ)) := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (coordinatePolynomial c (epsilon := epsilon)) (coordinatePolynomial_separates c)
  apply dense_iff_closure_eq.mpr
  change ((coordinatePolynomial c (epsilon := epsilon)).topologicalClosure :
    Set C(A c (epsilon := epsilon),ℝ)) = Set.univ
  rw [h]
  rfl

def scalarPolynomialLp (p : coordinatePolynomial c (epsilon := epsilon)) :
    Lp ℝ 2 (μ c (epsilon := epsilon) hepsilon) :=
  ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℝ p.val

/-- Scalar density is earned from the compact product's separating coordinate
algebra and regular finite measure, NOT from prefix pullback isometries. -/
theorem scalarPolynomialLp_denseRange :
    DenseRange (scalarPolynomialLp c hepsilon) := by
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hpoly : DenseRange
      (fun p : coordinatePolynomial c (epsilon := epsilon) => (p : C(A c (epsilon := epsilon),ℝ))) := by
    simpa (config := {congrConsts := false}) only [DenseRange, Subtype.range_coe_subtype, Set.setOf_mem_eq] using
      coordinatePolynomial_dense c
  exact (ContinuousMap.toLp_denseRange ℝ (μ c (epsilon := epsilon) hepsilon) ℝ (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤)).comp
    hpoly (ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℝ).continuous

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
/- The real action throughout this core is Mathlib's canonical
NormedSpace.complexToReal = NormedSpace.restrictScalars ℝ ℂ V.
There is NO independently supplied real module/action/topology. -/
abbrev H := Lp (V) 2 (μ c (epsilon := epsilon) hepsilon)

def nativeCylinder (p : coordinatePolynomial c (epsilon := epsilon)) (v : V) :
    H c (epsilon := epsilon) hepsilon V :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLp (scalarPolynomialLp c hepsilon p)

/-- A COMPLEX submodule of Lp V 2 on the unchanged coefficient measure.
The specialization retains arbitrary original K values, including all Aux. -/
def nativeCylinderDomain : Submodule ℂ (H c (epsilon := epsilon) hepsilon V) :=
  Submodule.span ℂ (Set.range (fun q : coordinatePolynomial c × V =>
    nativeCylinder c hepsilon V q.1 q.2))

theorem all_scalar_K_values_mem_closure (v : V) (f : Lp ℝ 2 (μ c (epsilon := epsilon) hepsilon)) :
    (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f ∈
      (nativeCylinderDomain c hepsilon V).topologicalClosure := by
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let L := (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 (μ c (epsilon := epsilon) hepsilon)
  let C := (nativeCylinderDomain c hepsilon V).topologicalClosure
  have hclosed : IsClosed {f : Lp ℝ 2 (μ c (epsilon := epsilon) hepsilon) | L f ∈ C} :=
    (nativeCylinderDomain c hepsilon V).isClosed_topologicalClosure.preimage L.continuous
  have hsub : Set.range (scalarPolynomialLp c hepsilon) ⊆ {f | L f ∈ C} := by
    rintro _ ⟨p,rfl⟩
    exact (nativeCylinderDomain c hepsilon V).le_topologicalClosure
      (Submodule.subset_span ⟨(p,v),rfl⟩)
  exact hclosed.closure_subset_iff.mpr hsub ((scalarPolynomialLp_denseRange c hepsilon) f)

private theorem denseOfAllRealScalarValues {α V : Type*}
    [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V]
    (ν : Measure α) (C : Submodule ℂ (Lp V 2 ν))
    (hall : ∀ (v : V) (f : Lp ℝ 2 ν),
      (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f ∈ C.topologicalClosure) :
    Dense (C : Set (Lp V 2 ν)) := by
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro f hf
  refine Lp.induction (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
    (fun g : Lp V 2 ν => g ∈ C.topologicalClosure) ?_ ?_ ?_ f
  · intro v s hs hμs
    change indicatorConstLp 2 hs hμs.ne v ∈ _
    rw [indicatorConstLp_eq_toSpanSingleton_compLp hs hμs.ne v]
    exact hall v _
  · intro f g hf hg hdisj ihf ihg
    exact C.topologicalClosure.add_mem ihf ihg
  · exact C.isClosed_topologicalClosure

/-- BOCHNER simple-function induction upgrades scalar approximation to
ALL V-valued Lp functions. No global V separability is used. At the literal
K specialization this includes every original native value and factor. -/
theorem nativeCylinderDomain_dense :
    Dense (nativeCylinderDomain c hepsilon V : Set (H c (epsilon := epsilon) hepsilon V)) := by
  exact denseOfAllRealScalarValues (μ c (epsilon := epsilon) hepsilon)
    (nativeCylinderDomain c hepsilon V)
    (all_scalar_K_values_mem_closure c hepsilon V)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.ExpressionDensity
end


/-!
P6562 SOURCE ONLY. Algebra closure, full-K density containment and actual
quotient-to-Hilbert return. Requires preceding P6562 fragments, plus
Mathlib.LinearAlgebra.Isomorphisms. No W-family multiplication is asserted.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

theorem coordinatePolynomial_le :
    ExpressionDensity.coordinatePolynomial c (epsilon := epsilon) ≤ scalarAlgebra c hepsilon := by
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  refine ⟨coordinateExpr c hepsilon j,?_⟩
  apply ContinuousMap.ext
  intro a
  exact (coordinateExpr_return c hepsilon j a).symm

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.Expressions

namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
/- The real action throughout this core is Mathlib's canonical
NormedSpace.complexToReal = NormedSpace.restrictScalars ℝ ℂ V.
There is NO independently supplied real module/action/topology. -/

local instance coefficientTopologyReturn : TopologicalSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsTopologicalSpace c modes epsilon
local instance coefficientMeasurableReturn : MeasurableSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsMeasurableSpace c modes epsilon
local instance coefficientBorelReturn : BorelSpace (A c (epsilon := epsilon)) :=
  ActualCoefficientBrick.actualCoefficientsBorelSpace c modes epsilon
local instance coefficientT2Return : T2Space (A c (epsilon := epsilon)) :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
local instance coefficientSecondCountableReturn : SecondCountableTopology (A c (epsilon := epsilon)) := by
  exact TopologicalSpace.secondCountableTopology_induced (A c (epsilon := epsilon)) (ℕ → ℝ) Subtype.val
local instance coefficientFiniteMeasureReturn : IsFiniteMeasure (μ c (epsilon := epsilon) hepsilon) := by
  letI : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
    ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
  infer_instance

local instance coefficientCompactReturn : CompactSpace (A c (epsilon := epsilon)) :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance coefficientProbabilityReturn : IsProbabilityMeasure (μ c (epsilon := epsilon) hepsilon) :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
local instance exponentAtLeastOneReturn : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

private theorem continuousRealScalarToLp {α V : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [CompactSpace α]
    [SecondCountableTopology α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    (ν : Measure α) [IsFiniteMeasure ν] (f : C(α,ℝ)) (v : V) :
    ContinuousMap.toLp 2 ν ℂ
      (⟨fun a => f a • v,
        (ContinuousLinearMap.toSpanSingleton ℝ v).continuous.comp f.continuous⟩ : C(α,V)) =
    (ContinuousLinearMap.toSpanSingleton ℝ v).compLp (ContinuousMap.toLp 2 ν ℝ f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν
      (⟨fun a => f a • v,
        (ContinuousLinearMap.toSpanSingleton ℝ v).continuous.comp f.continuous⟩ : C(α,V)),
    (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp (ContinuousMap.toLp 2 ν ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f] with a ha hb hc
  rw [ha,hb,hc,ContinuousLinearMap.toSpanSingleton_apply]
  rfl

theorem nativeCylinder_mem_actualDomain
    (p : ExpressionDensity.coordinatePolynomial c (epsilon := epsilon)) (v : V) :
    ExpressionDensity.nativeCylinder c hepsilon V p v ∈ actualDomain c hepsilon V := by
  have hp : (p : C(A c (epsilon := epsilon),ℝ)) ∈ scalarAlgebra c hepsilon :=
    coordinatePolynomial_le c hepsilon p.property
  obtain ⟨e,he⟩ := hp
  refine ⟨Finsupp.single e v,?_⟩
  change ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℂ
    (continuousEvaluation c hepsilon V (Finsupp.single e v)) = _
  rw [continuousEvaluation,Finsupp.lsum_single]
  change ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℂ
      (⟨fun a => Eligible.eval c hepsilon e (S c modes hepsilon a) • v,_⟩ : C(A c (epsilon := epsilon),V)) =
    (ContinuousLinearMap.toSpanSingleton ℝ v).compLp
      (ContinuousMap.toLp 2 (μ c (epsilon := epsilon) hepsilon) ℝ p.val)
  rw [he]
  exact continuousRealScalarToLp (μ c (epsilon := epsilon) hepsilon)
    (Eligible.restriction c hepsilon e) v

/-- The ACTUAL finite-expression image is dense in all of Lp V 2 on the
original measure, by scalar approximation and Bochner simple functions. -/
theorem actualDomain_dense :
    Dense (actualDomain c hepsilon V : Set (H c (epsilon := epsilon) hepsilon V)) := by
  apply (ExpressionDensity.nativeCylinderDomain_dense c hepsilon V).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p,v⟩,rfl⟩
  exact nativeCylinder_mem_actualDomain c hepsilon V p v

/-- Exact algebraic quotient identification with the original Hilbert subspace;
no new Hilbert carrier and no quotient-isometry density inference. -/
def quotientToActualDomain :
    Q c hepsilon V ≃ₗ[ℂ] actualDomain c hepsilon V :=
  (evaluation c hepsilon V).quotKerEquivRange

def actualDomainWord (w : List (WeightedGenerator c hepsilon)) :
    actualDomain c hepsilon V → actualDomain c hepsilon V :=
  fun d => quotientToActualDomain c hepsilon V
    (quotientWord c hepsilon V w
      ((quotientToActualDomain c hepsilon V).symm d))

/-- The SINGLE word induction from ActualNullQuotient now lands in the same
dense submodule of the literal original H. Invariance and representative
independence hold simultaneously for EVERY finite word in this alphabet. -/
theorem actual_all_finite_words (w : List (WeightedGenerator c hepsilon))
    (s : Coeff c hepsilon V) :
    actualDomainWord c hepsilon V w
      (quotientToActualDomain c hepsilon V ((nullSubmodule c hepsilon V).mkQ s)) =
    quotientToActualDomain c hepsilon V
      ((nullSubmodule c hepsilon V).mkQ (coefficientWord c hepsilon V w s)) := by
  simp (config := {congrConsts := false}) only [actualDomainWord,LinearEquiv.symm_apply_apply]
  rw [all_finite_words]


/-- The computed quotient really returns evaluation in the literal Lp carrier. -/
theorem quotientToActualDomain_mk_coe (s : Coeff c hepsilon V) :
    (quotientToActualDomain c hepsilon V
      ((nullSubmodule c hepsilon V).mkQ s) : H c (epsilon := epsilon) hepsilon V) =
    evaluation c hepsilon V s := rfl

/-- Explicit evaluation return in the very same Bochner L2 carrier. -/
theorem actual_word_value (w : List (WeightedGenerator c hepsilon))
    (s : Eligible c hepsilon →₀ V) :
    ((actualDomainWord c hepsilon V w
      (quotientToActualDomain c hepsilon V ((nullSubmodule c hepsilon V).mkQ s))).val :
        Lp V 2 (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon)) =
      evaluation c hepsilon V (coefficientWord c hepsilon V w s) := by
  rw [actual_all_finite_words]
  exact quotientToActualDomain_mk_coe c hepsilon V _

/-- All finite words are independent of the original Lp representative.
This is a RETURN of the single list induction, not another induction. -/
theorem word_representative_independent (w : List (WeightedGenerator c hepsilon))
    (s t : Coeff c hepsilon V)
    (hst : evaluation c hepsilon V s = evaluation c hepsilon V t) :
    evaluation c hepsilon V (coefficientWord c hepsilon V w s) =
      evaluation c hepsilon V (coefficientWord c hepsilon V w t) := by
  have hq : (nullSubmodule c hepsilon V).mkQ s =
      (nullSubmodule c hepsilon V).mkQ t := by
    apply (quotientToActualDomain c hepsilon V).injective
    apply Subtype.ext
    exact hst
  have hw := congrArg (quotientWord c hepsilon V w) hq
  rw [all_finite_words, all_finite_words] at hw
  exact congrArg
    (fun q => (quotientToActualDomain c hepsilon V q :
      H c (epsilon := epsilon) hepsilon V)) hw

/-- ONE finite structural law: its density, kernel invariance and quotient
return are derived above from the actual expressions and actual measure.
These conclusions are THEOREMS, not fields of a supplied domain record. -/
theorem structural_return :
    Dense ((actualDomain c hepsilon V).carrier :
      Set (Lp V 2 (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon))) ∧
    (∀ X : WeightedGenerator c hepsilon,
      nullSubmodule c hepsilon V ≤
        (nullSubmodule c hepsilon V).comap (X.deriveCoefficients c hepsilon V)) ∧
    (∀ (w : List (WeightedGenerator c hepsilon)) (s : Eligible c hepsilon →₀ V),
      ((actualDomainWord c hepsilon V w
        (quotientToActualDomain c hepsilon V ((nullSubmodule c hepsilon V).mkQ s))).val :
          Lp V 2 (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon)) =
        evaluation c hepsilon V (coefficientWord c hepsilon V w s)) ∧
    (∀ (w : List (WeightedGenerator c hepsilon)) (s t : Eligible c hepsilon →₀ V),
      evaluation c hepsilon V s = evaluation c hepsilon V t →
      evaluation c hepsilon V (coefficientWord c hepsilon V w s) =
        evaluation c hepsilon V (coefficientWord c hepsilon V w t)) := by
  exact ⟨actualDomain_dense c hepsilon V,
    fun X => X.null_invariant c hepsilon V,
    actual_word_value c hepsilon V,
    word_representative_independent c hepsilon V⟩

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NullQuotient
end


/-! Exact original-carrier applicability and return. There is no new carrier,
new norm, new topology, real-action parameter, or domain-closure premise here.
The only structural typeclasses are inherited from the already imported
C2D3CompletedFieldReturn.K completed Hilbert construction. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NativeReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable (M : ℝ) (hM : 0 < M)

/- Actual coefficient data aliases. They are exactly the P6552 inherited
instances already used by the generic proof, not new topological assumptions. -/
local instance nativeCoefficientTopology :
    TopologicalSpace (Coefficients c modes epsilon) :=
  ActualCoefficientBrick.actualCoefficientsTopologicalSpace c modes epsilon
local instance nativeCoefficientMeasurable :
    MeasurableSpace (Coefficients c modes epsilon) :=
  ActualCoefficientBrick.actualCoefficientsMeasurableSpace c modes epsilon
local instance nativeCoefficientBorel : BorelSpace (Coefficients c modes epsilon) :=
  ActualCoefficientBrick.actualCoefficientsBorelSpace c modes epsilon
local instance nativeCoefficientSecondCountable :
    SecondCountableTopology (Coefficients c modes epsilon) :=
  TopologicalSpace.secondCountableTopology_induced
    (Coefficients c modes epsilon) (ℕ → ℝ) Subtype.val
local instance nativeCoefficientCompact : CompactSpace (Coefficients c modes epsilon) :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance nativeCoefficientProbability : IsProbabilityMeasure
    (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
local instance nativeExponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- This alias is literally the old completed Hilbert tensor, with every
native factor, both source registers and the whole Aux space. -/
abbrev NativeK := C2D3CompletedFieldReturn.K M hM
/- One shared inherited-data prelude, following the accepted
ActualOriginalSourceFrames opNormedGroup/opComplexSpace/opRealSpace pattern.
These are reducible aliases of inherited original-K data, never new data. -/
private abbrev nativeNormedGroup :
    NormedAddCommGroup (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeNormedGroup
private abbrev nativeComplexSpace :
    NormedSpace ℂ (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeComplexSpace
private abbrev nativeRealSpace :
    NormedSpace ℝ (C2D3CompletedFieldReturn.K M hM) := NormedSpace.complexToReal
attribute [local instance] nativeRealSpace
private abbrev nativeComplete : CompleteSpace (C2D3CompletedFieldReturn.K M hM) :=
  inferInstance
attribute [local instance] nativeComplete

abbrev NativeCoeff := Eligible c hepsilon →₀ C2D3CompletedFieldReturn.K M hM
abbrev NativeH := Lp (C2D3CompletedFieldReturn.K M hM) 2
  (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon)

/-- The actual complex action supplies the real action by restriction.
This theorem exposes the compatibility consumed in the generic proof. -/
theorem native_real_scalar_law (r : ℝ) (v : C2D3CompletedFieldReturn.K M hM) :
    r • v = (r : ℂ) • v :=
  RCLike.real_smul_eq_coe_smul r v

/-- Concrete evaluation is the generic computed evaluation at the old K.
All needed complete/normed complex module instances are resolved HERE;
there is no new user-supplied instance or mathematical assumption. -/
def nativeEvaluation : NativeCoeff c hepsilon M hM →ₗ[ℂ] NativeH c (epsilon := epsilon) M hM :=
  NullQuotient.evaluation c hepsilon (C2D3CompletedFieldReturn.K M hM)

def nativeNullSubmodule : Submodule ℂ (NativeCoeff c hepsilon M hM) :=
  LinearMap.ker (nativeEvaluation c hepsilon M hM)

def nativeDomain : Submodule ℂ (NativeH c (epsilon := epsilon) M hM) :=
  LinearMap.range (nativeEvaluation c hepsilon M hM)

/-- Literal continuousMap-toLp evaluation, with the original coefficient
measure; this is definitional equality, not transport to another L2. -/
theorem nativeEvaluation_literal :
    nativeEvaluation c hepsilon M hM =
      (letI : IsFiniteMeasure
          (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) := by
        letI : IsProbabilityMeasure
            (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) :=
          ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes epsilon hepsilon
        infer_instance
       (ContinuousMap.toLp 2
          (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) ℂ).toLinearMap.comp
        (NullQuotient.continuousEvaluation c hepsilon
          (C2D3CompletedFieldReturn.K M hM))) := rfl

/-- All original Hilbert data are inherited without transport or renorming. -/
theorem native_carriers_literal :
    NativeCoeff c hepsilon M hM =
      (Eligible c hepsilon →₀ C2D3CompletedFieldReturn.K M hM) ∧
    NativeH c (epsilon := epsilon) M hM = Lp (C2D3CompletedFieldReturn.K M hM) 2
      (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) ∧
    nativeNullSubmodule c hepsilon M hM =
      LinearMap.ker (nativeEvaluation c hepsilon M hM) ∧
    nativeDomain c hepsilon M hM =
      LinearMap.range (nativeEvaluation c hepsilon M hM) := ⟨rfl,rfl,rfl,rfl⟩

/-- Full original-K applicability of the ONE generic structural law.
The alphabet is exactly the unchanged actual WeightedGenerator, whose
normal/shift constructors retain P6559's separate geometric admission.
No physical W/coupled bracket return is asserted by this coefficient theorem. -/
theorem native_structural_return :
    Dense ((nativeDomain c hepsilon M hM).carrier :
      Set (Lp (C2D3CompletedFieldReturn.K M hM) 2
        (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon))) ∧
    (∀ X : NullQuotient.WeightedGenerator c hepsilon,
      nativeNullSubmodule c hepsilon M hM ≤
        (nativeNullSubmodule c hepsilon M hM).comap
          (X.deriveCoefficients c hepsilon (C2D3CompletedFieldReturn.K M hM))) ∧
    (∀ (w : List (NullQuotient.WeightedGenerator c hepsilon))
      (s : Eligible c hepsilon →₀ C2D3CompletedFieldReturn.K M hM),
      ((NullQuotient.actualDomainWord c hepsilon (C2D3CompletedFieldReturn.K M hM) w
        (NullQuotient.quotientToActualDomain c hepsilon
          (C2D3CompletedFieldReturn.K M hM)
          ((nativeNullSubmodule c hepsilon M hM).mkQ s))).val :
        Lp (C2D3CompletedFieldReturn.K M hM) 2
          (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon)) =
      nativeEvaluation c hepsilon M hM
        (NullQuotient.coefficientWord c hepsilon
          (C2D3CompletedFieldReturn.K M hM) w s)) ∧
    (∀ (w : List (NullQuotient.WeightedGenerator c hepsilon))
      (s t : Eligible c hepsilon →₀ C2D3CompletedFieldReturn.K M hM),
      nativeEvaluation c hepsilon M hM s = nativeEvaluation c hepsilon M hM t →
      nativeEvaluation c hepsilon M hM
        (NullQuotient.coefficientWord c hepsilon
          (C2D3CompletedFieldReturn.K M hM) w s) =
      nativeEvaluation c hepsilon M hM
        (NullQuotient.coefficientWord c hepsilon
          (C2D3CompletedFieldReturn.K M hM) w t)) :=
  NullQuotient.structural_return c hepsilon (C2D3CompletedFieldReturn.K M hM)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain.NativeReturn
end
