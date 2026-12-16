import SixBirdsQGGR.Continuum.ActualResponseConfinement
import SixBirdsQGGR.Continuum.ActualFiniteConstraintCore
import SixBirdsQGGR.Continuum.ActualNativeStrongFamily
import SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
import SixBirdsQGGR.Continuum.ActualConstraintBrackets
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import SixBirdsQGGR.Continuum.ActualCoefficientBrick
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsQGGR.Continuum.ActualConstraintBrackets
open SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
open SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open SixBirdsQGGR.Continuum.ActualResponseConfinement
open SixBirdsQGGR.Continuum.ActualFiniteConstraintCore
noncomputable section

/- Frozen input: ActualBareNativeReadout.lean -/

/-! P6580 SOURCE ONLY. Bare native observations, sampled Source coherence,
and the adjoint strong shell tail on the SAME actual compact brick.
No operator-norm continuity or global K separability is invoked. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Uniformity ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualBareNativeReadout
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open ActualFiniteProfileAdmission ActualFinitePhysicalReturn
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualSampledConstraintReturn C2D3CompletedFieldReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

section HilbertLaw
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem bounded_native_readout_error (O : V →L[ℂ] V) (v w : V) :
    ‖inner ℂ v (O v)-inner ℂ w (O w)‖ ≤
      ‖O‖ * (‖v‖+‖w‖) * ‖v-w‖ := by
  have he : inner ℂ v (O v)-inner ℂ w (O w) =
      inner ℂ (v-w) (O v)+inner ℂ w (O (v-w)) := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [he]
  calc
    _ ≤ ‖inner ℂ (v-w) (O v)‖+‖inner ℂ w (O (v-w))‖ := norm_add_le _ _
    _ ≤ ‖v-w‖*‖O v‖+‖w‖*‖O (v-w)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖v-w‖*(‖O‖*‖v‖)+‖w‖*(‖O‖*‖v-w‖) := by
      gcongr
      · exact O.le_opNorm v
      · exact O.le_opNorm (v-w)
    _ = _ := by ring
private theorem bounded_function_readout_error
    (T : V → V) (hsub : ∀ v w, T (v-w) = T v-T w)
    (B : ℝ) (hbound : ∀ v, ‖T v‖ ≤ B*‖v‖) (v w : V) :
    ‖inner ℂ v (T v)-inner ℂ w (T w)‖ ≤ B*(‖v‖+‖w‖)*‖v-w‖ := by
  have he : inner ℂ v (T v)-inner ℂ w (T w) =
      inner ℂ (v-w) (T v)+inner ℂ w (T (v-w)) := by
    rw [hsub,inner_sub_left,inner_sub_right]
    abel
  rw [he]
  calc
    _ ≤ ‖inner ℂ (v-w) (T v)‖+‖inner ℂ w (T (v-w))‖ := norm_add_le _ _
    _ ≤ ‖v-w‖*‖T v‖+‖w‖*‖T (v-w)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖v-w‖*(B*‖v‖)+‖w‖*(B*‖v-w‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hbound v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hbound (v-w)) (norm_nonneg _))
    _ = _ := by ring

private theorem bounded_function_lp_readout_error
    {A : Type*} [MeasurableSpace A] [Fact (1 ≤ (2 : ENNReal))]
    (μ : Measure A) (T : V → V) (hT : Continuous T)
    (hsub : ∀ v w, T (v-w) = T v-T w)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ v, ‖T v‖ ≤ B*‖v‖) :
    (∀ ψ φ : Lp V 2 μ,
      ‖(∫ a, inner ℂ (ψ a) (T (ψ a)) ∂μ)-
        (∫ a, inner ℂ (φ a) (T (φ a)) ∂μ)‖ ≤
        B*(‖ψ‖+‖φ‖)*‖ψ-φ‖) ∧
    Continuous (fun ψ : Lp V 2 μ => ∫ a, inner ℂ (ψ a) (T (ψ a)) ∂μ) := by
  -- The sole auxiliary quotient is scalar REAL L2, built from norm functions.
  -- Its norm uses only eLpNorm_norm; no scalar structure on Lp V is compared.
  let N (ψ : Lp V 2 μ) : Lp ℝ 2 μ :=
    ((Lp.memLp ψ).norm).toLp (fun a => ‖ψ a‖)
  have hNae (ψ : Lp V 2 μ) : N ψ =ᵐ[μ] (fun a => ‖ψ a‖) :=
    ((Lp.memLp ψ).norm).coeFn_toLp
  have hNnorm (ψ : Lp V 2 μ) : ‖N ψ‖ = ‖ψ‖ := by
    change ‖((Lp.memLp ψ).norm).toLp (fun a => ‖ψ a‖)‖ = ‖ψ‖
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have hprodInt (ψ φ : Lp V 2 μ) :
      Integrable (fun a => ‖ψ a‖*‖φ a‖) μ :=
    ((Lp.memLp ψ).norm).integrable_mul ((Lp.memLp φ).norm)
  have hprod (ψ φ : Lp V 2 μ) :
      (∫ a, ‖ψ a‖*‖φ a‖ ∂μ) ≤ ‖ψ‖*‖φ‖ := by
    have he : (∫ a, ‖ψ a‖*‖φ a‖ ∂μ) = inner ℝ (N ψ) (N φ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hNae ψ,hNae φ] with a hψ hφ
      rw [RCLike.inner_apply',hψ,hφ]
      simp (config := {congrConsts := false})
    rw [he]
    simpa (config := {congrConsts := false}) only [hNnorm] using real_inner_le_norm (N ψ) (N φ)
  have hreadInt (ψ : Lp V 2 μ) :
      Integrable (fun a => inner ℂ (ψ a) (T (ψ a))) μ := by
    apply ((hprodInt ψ ψ).const_mul B).mono'
      ((Lp.aestronglyMeasurable ψ).inner
        (hT.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)))
    exact Eventually.of_forall (fun a => by
      calc
        ‖inner ℂ (ψ a) (T (ψ a))‖ ≤ ‖ψ a‖*‖T (ψ a)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ a‖*(B*‖ψ a‖) :=
          mul_le_mul_of_nonneg_left (hbound (ψ a)) (norm_nonneg _)
        _ = B*(‖ψ a‖*‖ψ a‖) := by ring)
  have herror (ψ φ : Lp V 2 μ) :
      ‖(∫ a, inner ℂ (ψ a) (T (ψ a)) ∂μ)-
        (∫ a, inner ℂ (φ a) (T (φ a)) ∂μ)‖ ≤
        B*(‖ψ‖+‖φ‖)*‖ψ-φ‖ := by
    have hmajor : Integrable
        (fun a => B*(‖ψ a‖*‖(ψ-φ) a‖+‖φ a‖*‖(ψ-φ) a‖)) μ :=
      ((hprodInt ψ (ψ-φ)).add (hprodInt φ (ψ-φ))).const_mul B
    rw [← integral_sub (hreadInt ψ) (hreadInt φ)]
    calc
      _ ≤ ∫ a, B*(‖ψ a‖*‖(ψ-φ) a‖+‖φ a‖*‖(ψ-φ) a‖) ∂μ := by
        apply norm_integral_le_of_norm_le hmajor
        filter_upwards [Lp.coeFn_sub ψ φ] with a ha
        have ha' : (ψ-φ) a = ψ a-φ a := ha
        rw [ha']
        calc
          _ ≤ B*(‖ψ a‖+‖φ a‖)*‖ψ a-φ a‖ :=
            bounded_function_readout_error T hsub B hbound (ψ a) (φ a)
          _ = _ := by ring
      _ = B*((∫ a, ‖ψ a‖*‖(ψ-φ) a‖ ∂μ)+
          (∫ a, ‖φ a‖*‖(ψ-φ) a‖ ∂μ)) := by
        rw [integral_const_mul,integral_add (hprodInt ψ (ψ-φ)) (hprodInt φ (ψ-φ))]
      _ ≤ B*(‖ψ‖*‖ψ-φ‖+‖φ‖*‖ψ-φ‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hprod ψ (ψ-φ)) (hprod φ (ψ-φ))) hB
      _ = _ := by ring
  refine ⟨herror,continuous_iff_continuousAt.2 (fun φ => ?_)⟩
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm (fun ψ => herror ψ φ)
  have hlim : Tendsto
      (fun ψ : Lp V 2 μ => B*(‖ψ‖+‖φ‖)*‖ψ-φ‖) (𝓝 φ)
      (𝓝 (B*(‖φ‖+‖φ‖)*‖φ-φ‖)) :=
    ((continuous_const.mul (continuous_norm.add continuous_const)).mul
      ((continuous_id.sub continuous_const).norm)).tendsto φ
  simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using hlim

private theorem actual_lp_readout_error
    {A : Type*} [MeasurableSpace A] [CompleteSpace V] [Fact (1 ≤ (2 : ENNReal))]
    (μ : Measure A) (O : V →L[ℂ] V) :
    (∀ ψ φ : Lp V 2 μ,
      ‖(∫ a, inner ℂ (ψ a) (O (ψ a)) ∂μ)-
        (∫ a, inner ℂ (φ a) (O (φ a)) ∂μ)‖ ≤
        ‖O‖*(‖ψ‖+‖φ‖)*‖ψ-φ‖) ∧
    Continuous (fun ψ : Lp V 2 μ => ∫ a, inner ℂ (ψ a) (O (ψ a)) ∂μ) := by
  exact bounded_function_lp_readout_error μ (fun v => O v) O.continuous
    (fun v w => map_sub O v w) ‖O‖ (norm_nonneg O) (fun v => O.le_opNorm v)
end HilbertLaw

private theorem coordinate_retention_uniform
    {S : Set (ℕ → ℝ)} (F : ℕ → S → S)
    (hF : ∀ j, ∀ᶠ n in atTop, ∀ a : S, (F n a).val j = a.val j) :
    TendstoUniformly F id atTop := by
  rw [tendstoUniformly_iff_tendsto,uniformity_subtype,tendsto_comap_iff,
    Pi.uniformity,tendsto_iInf]
  intro j
  rw [tendsto_comap_iff]
  intro U hU
  apply eventually_prod_iff.mpr
  refine ⟨fun n : ℕ => ∀ a : S, (F n a).val j = a.val j,hF j,
    fun _ : S => True,Eventually.of_forall (fun _ => trivial),?_⟩
  intro n hn a _
  have ha := hn a
  simpa (config := {congrConsts := false}) only [Function.comp_apply,Prod.map_apply,ha] using
    (refl_mem_uniformity hU : (a.val j,a.val j) ∈ U)

private theorem uniform_norm_tail
    {A V : Type*} [NormedAddCommGroup V]
    (f : ℕ → A → V) (g : A → V) (h : TendstoUniformly f g atTop)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ a : A, ‖f n a-g a‖ < e := by
  have ht := Metric.tendstoUniformly_iff.mp h e he
  filter_upwards [ht] with n hn
  intro a
  simpa only [dist_eq_norm,norm_sub_rev] using hn a

private theorem metric_preparation_bound
    {F V : Type*} [NormedAddCommGroup F] [NormedAddCommGroup V]
    (q i : F → V) (R : F → F) (f g t : V → V)
    (hback : ∀ x, g (f x) = x)
    (hforward : ∀ w, f (q w) = i (R w))
    (hg : ∀ x y, ‖g x-g y‖ = ‖x-y‖)
    (hi : ∀ x y, ‖i x-i y‖ = ‖x-y‖)
    (B : ℝ) (hR : ∀ w, ‖R w-w‖ ≤ B*‖w‖) (w : F) (v : V) :
    ‖q w-t v‖ ≤ B*‖w‖+‖i w-v‖+‖g v-t v‖ := by
  have hq : q w = g (i (R w)) :=
    (hback (q w)).symm.trans (congrArg g (hforward w))
  rw [hq]
  calc
    _ ≤ ‖g (i (R w))-g v‖+‖g v-t v‖ := by
      simpa (config := {congrConsts := false}) only [dist_eq_norm] using
        (dist_triangle (g (i (R w))) (g v) (t v))
    _ = ‖i (R w)-v‖+‖g v-t v‖ := by rw [hg]
    _ ≤ (‖i (R w)-i w‖+‖i w-v‖)+‖g v-t v‖ :=
      add_le_add
        (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using
          (dist_triangle (i (R w)) (i w) v)) le_rfl
    _ = (‖R w-w‖+‖i w-v‖)+‖g v-t v‖ := by rw [hi]
    _ ≤ _ := add_le_add (add_le_add (hR w) le_rfl) le_rfl

section Original
variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η
local notation "W₀" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W c M hM pole z hz hT hell

private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ (K M hM) :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete
/-- The existing coefficient subtype carries its inherited product uniformity. -/
local instance coefficientUniform : UniformSpace A₀ := by
  unfold Coefficients
  infer_instance
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- Literal I tensor O on the original coefficient/native L2 product,
with its norm estimate proved directly by actual_lp_readout_error. -/
def bareExpectation (O : K M hM →L[ℂ] K M hM) (ψ : Lp (K M hM) 2 μ₀) : ℂ :=
  ∫ a, inner ℂ (ψ a) (O (ψ a)) ∂μ₀

theorem bareExpectation_actual (O : K M hM →L[ℂ] K M hM) (ψ : Lp (K M hM) 2 μ₀) :
    bareExpectation c M hM pole z hz hT hell O ψ = ∫ a, inner ℂ (ψ a) (O (ψ a)) ∂μ₀ := by
  rfl

theorem bareExpectation_error (O : K M hM →L[ℂ] K M hM) (ψ φ : Lp (K M hM) 2 μ₀) :
    ‖bareExpectation c M hM pole z hz hT hell O ψ-bareExpectation c M hM pole z hz hT hell O φ‖ ≤
      ‖O‖*(‖ψ‖+‖φ‖)*‖ψ-φ‖ := by
  exact (actual_lp_readout_error (V := K M hM) μ₀ O).1 ψ φ

/-- Literal Euclidean-radius shells converge uniformly in the original
product coefficient topology. Each fixed coordinate is eventually
retained EXACTLY; no enumeration prefix is identified with a shell. -/
theorem shell_restriction_uniform :
    TendstoUniformly (fun (r : ℕ) (a : A₀) => restrictCoefficient c modes hη (shellIndices r) a) id atTop := by
  apply coordinate_retention_uniform
  intro j
  obtain ⟨r,hr⟩ := shellIndices_exhaust j
  filter_upwards [eventually_ge_atTop r] with n hn
  intro a
  have hj := shellIndices_mono hn hr
  simp (config := {congrConsts := false}) only [restrictCoefficient,if_pos hj]

/-- The adjoint native transport tail required for ordinary finite
physical cylinder lifting. It is strong for EACH fixed native vector,
uniform over the compact brick; never operator-norm continuous. -/
theorem adjoint_shell_uniform (v : K M hM) :
    TendstoUniformly
      (fun r (a : A₀) => (W₀ (restrictCoefficient c modes hη (shellIndices r) a)).symm v)
      (fun a => (W₀ a).symm v) atTop :=
  (CompactSpace.uniformContinuous_of_continuous
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_orbit_continuous c M hM pole z hz hT hell v)).comp_tendstoUniformly
      (shell_restriction_uniform c M hM pole z hz hT hell)

theorem adjoint_shell_tail (v : K M hM) (e : ℝ) (he : 0 < e) :
    ∀ᶠ r in atTop, ∀ a : A₀,
      ‖(W₀ (restrictCoefficient c modes hη (shellIndices r) a)).symm v-(W₀ a).symm v‖ < e := by
  exact uniform_norm_tail
    (fun r (a : A₀) => (W₀ (restrictCoefficient c modes hη (shellIndices r) a)).symm v)
    (fun a : A₀ => (W₀ a).symm v)
    (adjoint_shell_uniform c M hM pole z hz hT hell v) e he

/-- Actual finite physical state error before any scalar readout. Its
three terms are original native preparation, actual recovered-source
frame error, and the adjoint strong shell discrepancy. -/
theorem bare_native_pointwise_error (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) (w : EuclideanSpace ℂ (FiniteSource M hM n)) (v : K M hM) :
    ‖Qat c M hM pole z hz hT hell I n hn a w-(W₀ a).symm v‖ ≤
      ‖actualFiniteSourceRelative M hM pole c (labels I) z hz n
        (parameter c M hM pole z hz hT hell I a)-ContinuousLinearMap.id ℂ _‖*‖w‖+
      ‖fieldIsometry M hM n w-v‖+
      ‖(W₀ (restrictCoefficient c modes hη I a)).symm v-(W₀ a).symm v‖ := by
  let U := W₀ (restrictCoefficient c modes hη I a)
  let R : EuclideanSpace ℂ (FiniteSource M hM n) →L[ℂ] EuclideanSpace ℂ (FiniteSource M hM n) :=
    actualFiniteSourceRelative M hM pole c (labels I) z hz n
    (parameter c M hM pole z hz hT hell I a)
  apply metric_preparation_bound
    (fun ξ => Qat c M hM pole z hz hT hell I n hn a ξ)
    (fun ξ => fieldIsometry M hM n ξ) (fun ξ => R ξ)
    (fun x => U x) (fun x => U.symm x) (fun x => (W₀ a).symm x)
    (fun x => U.symm_apply_apply x)
    (fun ξ => Qat_untwist c M hM pole z hz hT hell I n hn a ξ)
    ?_ ?_ ‖R-ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (FiniteSource M hM n))‖ ?_ w v
  · intro x y
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using
      U.symm.isometry.dist_eq x y
  · intro ξ ζ
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using
      (fieldIsometry M hM n).isometry.dist_eq ξ ζ
  · intro ξ
    have he : R ξ-ξ = (R-ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (FiniteSource M hM n))) ξ := rfl
    rw [he]
    exact (R-ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (FiniteSource M hM n))).le_opNorm ξ

end Original
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualBareNativeReadout
end



/- Frozen input: ActualSampledSourceReadout.lean -/

/-! P6580 literal sampled source/native return. All source indices and
all old zero-cell labels are retained. SOURCE ONLY, ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualSampledSourceReadout
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualSampledConstraintReturn ActualFiniteProfileAdmission ActualFinitePhysicalReturn
open C2D3CompletedFieldReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

theorem native_inverse_pure (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (p : NativePerturbationHilbertTransport.Perturbation)
    (v : InternalHilbert) (b d e : C2D3CompletedFieldReturn.H M hM) :
    (NativePerturbationHilbertTransport.fieldUnitary M hM pole p).symm
      (C2CompletedHilbertTensor.pure v b d e) =
    C2CompletedHilbertTensor.pure v
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm b)
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm d)
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm e) := by
  apply (NativePerturbationHilbertTransport.fieldUnitary M hM pole p).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change _ = NativePerturbationHilbertTransport.fieldIsometry M hM pole p _
  rw [NativePerturbationHilbertTransport.fieldIsometry_pure]
  simp (config := {congrConsts := false}) only [LinearIsometryEquiv.apply_symm_apply]

section Finite
variable {J : Type*} [Fintype J] {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (a : J → ℝ) (ha : a ∈ ActualNativeVolumeFirstDerivative.coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0))

private abbrev sampledModeGroup : NormedAddCommGroup (H M hM) := inferInstance
attribute [local instance] sampledModeGroup
private abbrev sampledModeInner : InnerProductSpace ℂ (H M hM) := inferInstance
attribute [local instance] sampledModeInner
private abbrev sampledModeComplex : NormedSpace ℂ (H M hM) :=
  (sampledModeInner M hM).toNormedSpace
attribute [local instance] sampledModeComplex
private abbrev sampledModeComplete : CompleteSpace (H M hM) := inferInstance
attribute [local instance] sampledModeComplete

private abbrev sampledNativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] sampledNativeGroup
private abbrev sampledNativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] sampledNativeInner
private abbrev sampledNativeComplex : NormedSpace ℂ (K M hM) :=
  (sampledNativeInner M hM).toNormedSpace
attribute [local instance] sampledNativeComplex
private abbrev sampledNativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] sampledNativeComplete

/-- Exact physical finiteKet return. The source factor is the ACTUAL
sampled transported WHOLE-CELL mass; the original three native mode/marker
factors move by the same half-density inverse. They are not replaced by a
fresh preparation at the new mass parameter. -/
theorem actual_Q_finiteKet :
    Qvalue M hM pole c m z hz n a ha hc hb (finiteKet M hM z hz n) =
    C2CompletedHilbertTensor.pure
      (sourceKet (sampledMass M hM pole c m z hz n a))
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole
        (ActualInfiniteNativeReturn.ofFinite c m a ha)).symm (embeddedMode M hM z hz n 0))
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole
        (ActualInfiniteNativeReturn.ofFinite c m a ha)).symm (embeddedMode M hM z hz n 1))
      ((NativePerturbationHilbertTransport.modeUnitary M hM pole
        (ActualInfiniteNativeReturn.ofFinite c m a ha)).symm (embeddedMarker M hM z hz n)) := by
  let p : NativePerturbationHilbertTransport.Perturbation := ActualInfiniteNativeReturn.ofFinite c m a ha
  let P : K M hM ≃ₗᵢ[ℂ] K M hM := NativePerturbationHilbertTransport.fieldUnitary M hM pole p
  let S : K M hM ≃ₗᵢ[ℂ] K M hM := ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary M hM
    (sampledMass M hM pole c m z hz n a) (sampledMass M hM pole c m z hz n 0) hc hb
  let v : InternalHilbert := sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n)
  let b : H M hM := embeddedMode M hM z hz n 0
  let d : H M hM := embeddedMode M hM z hz n 1
  let t : H M hM := embeddedMarker M hM z hz n
  have hbase : D3CountingMatter.chart (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n) := by
    simpa (config := {congrConsts := false}) only [sampledMass_zero] using hb
  have hprep : fieldIsometry M hM n (finiteKet M hM z hz n) =
      C2CompletedHilbertTensor.pure v b d t := commonVector_isometry M hM z hz n
  have hmap : S (C2CompletedHilbertTensor.pure v b d t) =
      C2CompletedHilbertTensor.pure (actualSampledFrame M hM pole c m z hz n a v) b d t := by
    exact C2CompletedHilbertTensor.completedMap_pure
      (sourceIsometry (sampledMass M hM pole c m z hz n a)
        (sampledMass M hM pole c m z hz n 0) hc hb)
      (LinearIsometry.id) (LinearIsometry.id) (LinearIsometry.id) v b d t
  have hsource : actualSampledFrame M hM pole c m z hz n a v =
      sourceKet (sampledMass M hM pole c m z hz n a) :=
    actualSampledFrame_sourceKet M hM pole c m z hz n a hc hbase
  change P.symm (S (fieldIsometry M hM n (finiteKet M hM z hz n))) = _
  exact (congrArg (fun x : K M hM => P.symm (S x)) hprep).trans
    ((congrArg (fun x : K M hM => P.symm x) hmap).trans
      ((congrArg (fun x : InternalHilbert => P.symm (C2CompletedHilbertTensor.pure x b d t)) hsource).trans
        (native_inverse_pure M hM pole p (sourceKet (sampledMass M hM pole c m z hz n a)) b d t)))

include hc hb in
/-- Every complex off-diagonal entry of the retained actual source factor
is literally the original fullState at the transported sampled mass. -/
theorem actual_source_fullState (i j : Internal) :
    (actualSampledFrame M hM pole c m z hz n a
      (sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n))) i *
    star ((actualSampledFrame M hM pole c m z hz n a
      (sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n))) j) =
      (D3CountingMatter.fullState (sampledMass M hM pole c m z hz n a).1
        (sampledMass M hM pole c m z hz n a).2).matrix i j := by
  exact actualSampledFrame_fullState M hM pole c m z hz n a hc
    (by simpa (config := {congrConsts := false}) only [sampledMass_zero] using hb) i j
end Finite
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualSampledSourceReadout
end




/- Frozen input: ActualFullSourceReadout.lean -/

/-! P6586 SOURCE ONLY. All original Source matrix entries, including complex
off-diagonals, return at the actual transported whole-cell mass. This is a
fixed finite source-matrix readout, not a new trace-class/partial-trace gate. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Topology Uniformity BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFullSourceReadout
open ActualOriginalSourceFrames
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintAdmission.SpectralStages
open ActualSmoothConstraintAdmission.SourceChart
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualFiniteProfileAdmission ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open C2D3CompletedFieldReturn ActualNativeVolumeFirstDerivative

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "mass∞" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter c M hM pole z hz hT hell
private abbrev fullCoefficientUniform : UniformSpace A₀ := by
  unfold Coefficients
  infer_instance
attribute [local instance] fullCoefficientUniform
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)

def sourceEntry (w : D3CountingMatter.Parameter) (i j : Internal) : ℂ :=
  sourceKet w i * star (sourceKet w j)

/-- Literal original fullState, all entries, not only diagonal probabilities. -/
theorem sourceEntry_actual (w : D3CountingMatter.Parameter) (i j : Internal) :
    sourceEntry w i j = (D3CountingMatter.fullState w.1 w.2).matrix i j :=
  (fullState_entry w i j).symm

/-- Actual finite-source values have the original independent r,n limit,
uniform over the SAME original coefficient brick and ALL original entries. -/
theorem actual_source_fullState_joint (e : ℝ) (he : 0 < e) :
    ∃ r0 n0 : ℕ, ∀ r ≥ r0, ∀ n ≥ n0, ∀ a : A₀, ∀ i j : Internal,
      ‖(D3CountingMatter.fullState
        (sampledMass M hM pole c (labels (shellIndices r)) z hz n
          (parameter c M hM pole z hz hT hell (shellIndices r) a)).1
        (sampledMass M hM pole c (labels (shellIndices r)) z hz n
          (parameter c M hM pole z hz hT hell (shellIndices r) a)).2).matrix i j-
        (D3CountingMatter.fullState (mass∞ a).1 (mass∞ a).2).matrix i j‖ < e := by
  obtain ⟨d,hd,hzbox,hmargin⟩ := ActualChosenSourceTail.compact_chosen_margin c M hM pole z hz hT hell
  let entries : D3CountingMatter.Parameter → (Internal × Internal → ℂ) :=
    fun w ij => sourceEntry w ij.1 ij.2
  have hentries : ContinuousOn entries (sourceBox d) := by
    intro w hw
    apply continuousWithinAt_pi.mpr
    intro ij
    have hk : ContinuousAt sourceKet w := sourceKet_continuousAt w (sourceBox_chart hd hw)
    have hi : ContinuousAt (fun q : D3CountingMatter.Parameter => sourceKet q ij.1) w :=
      (EuclideanSpace.proj (𝕜 := ℂ) ij.1).continuous.continuousAt.comp hk
    have hj : ContinuousAt (fun q : D3CountingMatter.Parameter => sourceKet q ij.2) w :=
      (EuclideanSpace.proj (𝕜 := ℂ) ij.2).continuous.continuousAt.comp hk
    exact (hi.mul hj.star).continuousWithinAt
  have huc := (isCompact_Icc : IsCompact (sourceBox d)).uniformContinuousOn_of_continuous hentries
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc e he
  let δ0 := min (d/2) (δ/4)
  have hδ0 : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hmc : Continuous (fun a : A₀ => mass∞ a) :=
    ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter_continuous c M hM pole z hz hT hell
  have hmu : UniformContinuous (fun a : A₀ => mass∞ a) :=
    CompactSpace.uniformContinuous_of_continuous hmc
  have hmass : TendstoUniformly (fun r (a : A₀) => mass∞ (restrictCoefficient c modes hη (shellIndices r) a)) mass∞ atTop :=
    UniformContinuous.comp_tendstoUniformly (g := fun a : A₀ => mass∞ a) hmu
      (ActualBareNativeReadout.shell_restriction_uniform c M hM pole z hz hT hell)
  obtain ⟨r0,hr0⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hmass δ0 hδ0)
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp (actual_mass_first_jets_uniform M hM pole c 0 le_rfl z hz δ0 hδ0)
  refine ⟨r0,n0,?_⟩
  intro r hr n hn a i j
  let I := shellIndices r
  let ar := restrictCoefficient c modes hη I a
  let q := sampledMass M hM pole c (labels I) z hz n (parameter c M hM pole z hz hT hell I a)
  let p : DirectionalParameter c (1/2) 0 :=
    ⟨Fintype.card I,labels I,parameter c M hM pole z hz hT hell I a,
      parameter_admissible c M hM pole z hz hT hell I a,0,by intro x hx; simp (config := {congrConsts := false})⟩
  have hfinite : mass M hM pole c (labels I) z hz (parameter c M hM pole z hz hT hell I a) = mass∞ ar := by
    rw [← sourceMass_finite c M hM pole _ z hz _ (parameter_admissible c M hM pole z hz hT hell I a),
      parameter_direction]
    rfl
  have hs : ‖q-mass∞ ar‖ < δ0 := by
    have h := (hn0 n hn p).1
    rw [hfinite] at h
    exact h
  have hr' : ‖mass∞ ar-mass∞ a‖ < δ0 := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm,norm_sub_rev] using hr0 r hr a
  have hδd : δ0 ≤ d := (min_le_left _ _).trans (by linarith)
  have hq : q ∈ sourceBox d := sourceBox_perturb hd.le (hmargin ar) (hs.le.trans hδd)
  have ha : mass∞ a ∈ sourceBox d :=
    sourceBox_perturb (z := mass∞ a) (w := mass∞ a) hd.le (hmargin a)
      (by simpa only [sub_self,norm_zero] using hd.le)
  have hdist : dist q (mass∞ a) < δ := by
    rw [dist_eq_norm]
    have hh : ‖q-mass∞ a‖ ≤ ‖q-mass∞ ar‖+‖mass∞ ar-mass∞ a‖ := by
      simpa (config := {congrConsts := false}) only [dist_eq_norm] using
        (dist_triangle q (mass∞ ar) (mass∞ a))
    have hδq : δ0 ≤ δ/4 := min_le_right _ _
    linarith
  have hh : dist (entries q) (entries (mass∞ a)) < e := hclose q hq (mass∞ a) ha hdist
  have hentry := (norm_le_pi_norm (entries q-entries (mass∞ a)) (i,j)).trans_lt
    (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hh)
  simpa (config := {congrConsts := false}) only [entries,Pi.sub_apply,sourceEntry_actual] using hentry
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFullSourceReadout

end

end

/-!
P6681 APPEND FRAGMENT, SOURCE ONLY / UNCOMPILED / UNCREDITED.

Append AFTER the complete current ActualFiniteConstraintReturn remainder,
after its namespaces and noncomputable sections have closed. No imports here.
Required pending parents (ROOT qualification owns these):
* ActualSampledSourceReadout.actual_Q_finiteKet;
* ActualSampledSourceReadout.actual_source_fullState, with the intended
  `include hc hb in` header from p6679 Checked002;
* ActualFullSourceReadout.actual_source_fullState_joint.
Accepted ActualFiniteConstraintCore and ActualOriginalSourceFrames supply
the actual physical maps and the earned all-I/a stage; no new chart premise.

This exports a retained SOURCE FACTOR, not a normalized whole-K partial trace.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualPhysicalSourceCoherenceReturn
open ActualFiniteConstraintCore
open ActualFiniteProfileAdmission ActualFinitePhysicalReturn ActualSampledConstraintReturn
open ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2D3CompletedFieldReturn

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "mass∞" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter c M hM pole z hz hT hell

private abbrev physicalNativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] physicalNativeGroup
private abbrev physicalNativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] physicalNativeInner
private abbrev physicalNativeComplex : NormedSpace ℂ (K M hM) :=
  (physicalNativeInner M hM).toNormedSpace
attribute [local instance] physicalNativeComplex
private abbrev physicalNativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] physicalNativeComplete

/-- Literal Qat/finiteKet, all THREE native inverses, and the full retained
source density. The only admission input is the existing physical stage,
which the next theorem EARNS before all original I/a. -/
theorem actual_Qat_finiteKet_source_at_stage (n : ℕ)
    (hn : ∀ (I : Finset ℕ) (a : A₀),
      parameter c M hM pole z hz hT hell I a ∈ sourceStage c (labels I) M hM pole z hz n)
    (I : Finset ℕ) (a : A₀) :
    let b := parameter c M hM pole z hz hT hell I a
    let p := ActualInfiniteNativeReturn.ofFinite c (labels I) b (hn I a).1.1
    let q := sampledMass M hM pole c (labels I) z hz n b
    let s := actualSampledFrame M hM pole c (labels I) z hz n b
      (sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n))
    (Qat c M hM pole z hz hT hell I n hn a (finiteKet M hM z hz n) =
      C2CompletedHilbertTensor.pure (sourceKet q)
        ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
          (embeddedMode M hM z hz n 0))
        ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
          (embeddedMode M hM z hz n 1))
        ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
          (embeddedMarker M hM z hz n))) ∧
      s = sourceKet q ∧
      ∀ i j : Internal, s i * star (s j) = (D3CountingMatter.fullState q.1 q.2).matrix i j := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa (config := {congrConsts := false}) only [Qat, Qvalue,
      LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry] using
      (ActualSampledSourceReadout.actual_Q_finiteKet M hM pole c (labels I) z hz n
        (parameter c M hM pole z hz hT hell I a)
        (hn I a).1.1 (hn I a).2.2.1 (hn I a).2.2.2)
  · exact actualSampledFrame_sourceKet M hM pole c (labels I) z hz n
      (parameter c M hM pole z hz hT hell I a) (hn I a).2.2.1
      (by
        have hb0 : D3CountingMatter.chart (sampledMass M hM pole c (labels I) z hz n 0) :=
          (hn I a).2.2.2
        simpa (config := {congrConsts := false}) only [sampledMass_zero] using hb0)
  · intro i j
    exact ActualSampledSourceReadout.actual_source_fullState M hM pole c (labels I) z hz n
      (parameter c M hM pole z hz hT hell I a)
      (hn I a).2.2.1 (hn I a).2.2.2 i j

/-- ONE earned n-tail before EVERY original finite I/a; on the SAME tail
the retained factor of that literal Qat/finiteKet converges on an independent
r,n rectangle, uniformly on the original brick and at EVERY complex entry.
The stage selector is fixed before r,I,a,i,j. No supplied admission premise,
new coefficient brick, support selection or trace/purity gate is introduced. -/
theorem actual_physical_source_coherence_joint (e : ℝ) (he : 0 < e) :
    ∃ r0 n0 : ℕ,
      ∃ hs : ∀ n ≥ n0, ∀ (I : Finset ℕ) (a : A₀),
        parameter c M hM pole z hz hT hell I a ∈ sourceStage c (labels I) M hM pole z hz n,
      (∀ n (hn : n ≥ n0) (I : Finset ℕ) (a : A₀),
        let b := parameter c M hM pole z hz hT hell I a
        let p := ActualInfiniteNativeReturn.ofFinite c (labels I) b (hs n hn I a).1.1
        let q := sampledMass M hM pole c (labels I) z hz n b
        let s := actualSampledFrame M hM pole c (labels I) z hz n b
          (sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n))
        (Qat c M hM pole z hz hT hell I n (hs n hn) a (finiteKet M hM z hz n) =
          C2CompletedHilbertTensor.pure (sourceKet q)
            ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
              (embeddedMode M hM z hz n 0))
            ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
              (embeddedMode M hM z hz n 1))
            ((NativePerturbationHilbertTransport.modeUnitary M hM pole p).symm
              (embeddedMarker M hM z hz n))) ∧
          s = sourceKet q ∧
          ∀ i j : Internal, s i * star (s j) = (D3CountingMatter.fullState q.1 q.2).matrix i j) ∧
      (∀ r ≥ r0, ∀ n ≥ n0, ∀ a : A₀, ∀ i j : Internal,
        let s := actualSampledFrame M hM pole c (labels (shellIndices r)) z hz n
          (parameter c M hM pole z hz hT hell (shellIndices r) a)
          (sourceKet (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n))
        ‖s i * star (s j) - (D3CountingMatter.fullState (mass∞ a).1 (mass∞ a).2).matrix i j‖ < e) := by
  obtain ⟨nStage, hStage⟩ := eventually_atTop.mp
    (all_finite_sourceStage_eventually c M hM pole z hz hT hell)
  obtain ⟨r0, nMass, hMass⟩ :=
    ActualFullSourceReadout.actual_source_fullState_joint c M hM pole z hz hT hell e he
  let n0 := max nStage nMass
  have hs : ∀ n ≥ n0, ∀ (I : Finset ℕ) (a : A₀),
      parameter c M hM pole z hz hT hell I a ∈ sourceStage c (labels I) M hM pole z hz n := by
    intro n hn
    exact hStage n ((le_max_left nStage nMass).trans hn)
  refine ⟨r0, n0, hs, ?_, ?_⟩
  · intro n hn I a
    exact actual_Qat_finiteKet_source_at_stage c M hM pole z hz hT hell n (hs n hn) I a
  · intro r hr n hn a i j
    have hIdentity :=
      (actual_Qat_finiteKet_source_at_stage c M hM pole z hz hT hell n
        (hs n hn) (shellIndices r) a).2.2 i j
    dsimp only at hIdentity ⊢
    rw [hIdentity]
    exact hMass r hr n ((le_max_right nStage nMass).trans hn) a i j

end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualPhysicalSourceCoherenceReturn
end

