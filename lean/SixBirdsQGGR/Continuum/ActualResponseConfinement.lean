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
import SixBirdsQGGR.Continuum.ActualResponseSDTC
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsQGGR.Continuum.ActualConstraintBrackets
open SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
open SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
noncomputable section

/- Frozen input: ActualFiniteHilbertComparison.lean -/

/-! P6580 source only, ROOT sole compiler. Actual finite product boxes,
physical W_I multiplication and covariant isometries on the SAME old
coefficient radii. Requires ROOT's public UnitLp familyUnitary API and
corrected inverse-source W; no new Lp factory or epsilon is constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualResponseConfinement.ActualFiniteHilbertComparison
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

abbrev Box (I : Finset ℕ) := (j : I) → ActualCoefficientBrick.Interval
  (ActualCoefficientBrick.actualRadius c modes epsilon j.val)

def measure (I : Finset ℕ) : Measure (Box c (epsilon := epsilon) I) :=
  ActualCoefficientBrick.finiteMeasure (ActualCoefficientBrick.actualRadius c modes epsilon) I

def restrict (I : Finset ℕ) (a : Coefficients c modes epsilon) : @Box T0 ell epsilon c I :=
  I.restrict (ActualCoefficientBrick.fromActualCoefficients c modes epsilon a)

include hepsilon in
theorem restrict_measurePreserving (I : Finset ℕ) :
    MeasurePreserving (restrict c (epsilon := epsilon) I)
      (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) (measure c I) :=
  (ActualCoefficientBrick.finite_restriction_measurePreserving _
    (ActualCoefficientBrick.actualRadius_positive c modes epsilon hepsilon) I).comp
      (MeasurePreserving.symm (ActualCoefficientBrick.actualCoefficientsEquiv c modes epsilon)
        (ActualCoefficientBrick.actualCoefficients_measurePreserving c modes epsilon))

def extend (I : Finset ℕ) (b : Box c (epsilon := epsilon) I) : Coefficients c modes epsilon :=
  ⟨fun j => if hj : j ∈ I then (b ⟨j,hj⟩).val else 0,fun j => by
    change |(if hj : j ∈ I then (b ⟨j,hj⟩).val else 0)| ≤ delta c modes epsilon j
    split_ifs with hj
    · exact abs_le.mpr (b ⟨j,hj⟩).property
    · exact (abs_zero.le).trans (delta_pointwise c modes hepsilon j).1.le⟩

theorem extend_restrict (I : Finset ℕ) (a : Coefficients c modes epsilon) :
    extend c hepsilon I (restrict c I a) = restrictCoefficient c modes hepsilon I a := by
  apply Subtype.ext
  funext j
  change (if hj : j ∈ I then a.val j else 0) = (if j ∈ I then a.val j else 0)
  split_ifs <;> rfl

theorem restrict_extend (I : Finset ℕ) (b : Box c (epsilon := epsilon) I) :
    restrict c I (extend c hepsilon I b) = b := by
  funext j
  apply Subtype.ext
  change (if hj : j.val ∈ I then (b ⟨j.val,hj⟩).val else 0) = (b j).val
  simp (config := {congrConsts := false}) only [dif_pos j.property]

theorem extend_continuous (I : Finset ℕ) : Continuous (extend c hepsilon I) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun b : Box c (epsilon := epsilon) I =>
    if hj : j ∈ I then (b ⟨j,hj⟩).val else 0)
  by_cases hj : j ∈ I
  · have he : (fun b : Box c (epsilon := epsilon) I =>
        if h : j ∈ I then (b ⟨j,h⟩).val else 0) = (fun b => (b ⟨j,hj⟩).val) := by
      funext b
      rw [dif_pos hj]
    rw [he]
    exact continuous_subtype_val.comp (continuous_apply (⟨j,hj⟩ : I))
  · have he : (fun b : Box c (epsilon := epsilon) I =>
        if h : j ∈ I then (b ⟨j,h⟩).val else 0) = (fun _ => (0:ℝ)) := by
      funext b
      rw [dif_neg hj]
    rw [he]
    exact continuous_const

section GenericValues
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
local instance exponent : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

def bareLift (I : Finset ℕ) : Lp V 2 (measure c (epsilon := epsilon) I) →ₗᵢ[ℂ]
    Lp V 2 (ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon) :=
  Lp.compMeasurePreservingₗᵢ ℂ (restrict c I) (restrict_measurePreserving c hepsilon I)

theorem bareLift_ae (I : Finset ℕ) (ψ : Lp V 2 (measure c (epsilon := epsilon) I)) :
    bareLift c hepsilon V I ψ =ᵐ[ActualCoefficientBrick.actualCoefficientMeasure c modes epsilon]
      ψ ∘ restrict c I :=
  Lp.coeFn_compMeasurePreserving ψ (restrict_measurePreserving c hepsilon I)
end GenericValues

private theorem actual_covariant_ae
    {A B V : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Fact (1 ≤ (2 : ENNReal))]
    (μ : Measure A) (ν : Measure B) (r : A → B) (hr : MeasurePreserving r μ ν)
    (U : A → V ≃ₗᵢ[ℂ] V) (W : B → V ≃ₗᵢ[ℂ] V)
    (hU : Continuous (fun p : A × V => U p.1 p.2))
    (hUi : Continuous (fun p : A × V => (U p.1).symm p.2))
    (hW : Continuous (fun p : B × V => W p.1 p.2))
    (hWi : Continuous (fun p : B × V => (W p.1).symm p.2))
    (hidA : StronglyMeasurable (id : A → A))
    (hidB : StronglyMeasurable (id : B → B)) (ψ : Lp V 2 ν) :
    (ActualNativeStrongFamily.UnitaryLp.familyUnitary μ U hU hUi hidA).symm
      ((Lp.compMeasurePreservingₗᵢ ℂ r hr)
        (ActualNativeStrongFamily.UnitaryLp.familyUnitary ν W hW hWi hidB ψ)) =ᵐ[μ]
      (fun a => (U a).symm (W (r a) (ψ (r a)))) := by
  have hf := ActualNativeStrongFamily.UnitaryLp.familyUnitary_ae ν W hW hWi hidB ψ
  have hl := Lp.coeFn_compMeasurePreserving
    (ActualNativeStrongFamily.UnitaryLp.familyUnitary ν W hW hWi hidB ψ) hr
  change (Lp.compMeasurePreservingₗᵢ ℂ r hr)
    (ActualNativeStrongFamily.UnitaryLp.familyUnitary ν W hW hWi hidB ψ) =ᵐ[μ]
      ((ActualNativeStrongFamily.UnitaryLp.familyUnitary ν W hW hWi hidB ψ) ∘ r) at hl
  have hi := ActualNativeStrongFamily.UnitaryLp.familyUnitary_symm_ae μ U hU hUi hidA
    ((Lp.compMeasurePreservingₗᵢ ℂ r hr)
      (ActualNativeStrongFamily.UnitaryLp.familyUnitary ν W hW hWi hidB ψ))
  filter_upwards [hi,hl,hr.quasiMeasurePreserving.ae hf] with a hia hla hfa
  rw [hia,hla]
  exact congrArg (fun v => (U a).symm v) hfa

section OriginalW
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)

local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "K₀" => C2D3CompletedFieldReturn.K M hM
local notation "W₀" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W c M hM pole z hz hT hell
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η

private abbrev nativeGroup : NormedAddCommGroup K₀ := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeSpace : NormedSpace ℂ K₀ := inferInstance
attribute [local instance] nativeSpace
local instance exponentOriginalW : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

local instance coefficientSecondCountable : SecondCountableTopology (Coefficients c modes η) :=
  ActualNativeStrongFamily.ActualCoupledTransport.Chosen.coefficientSecondCountable c M hM pole z hz hT hell

local instance coefficientPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace
    (Coefficients c modes η) :=
  ActualNativeStrongFamily.ActualCoupledTransport.Chosen.coefficientPseudoMetrizable c M hM pole z hz hT hell

private theorem actual_family_precomp_continuous
    {A B V W : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace V] [TopologicalSpace W]
    (f : A → B) (U : B → V → W) (hf : Continuous f)
    (hU : Continuous (fun p : B × V => U p.1 p.2)) :
    Continuous (fun p : A × V => U (f p.1) p.2) :=
  hU.comp ((hf.comp continuous_fst).prodMk continuous_snd)

def finiteW (I : Finset ℕ) (b : Box c (epsilon := η) I) : K₀ ≃ₗᵢ[ℂ] K₀ :=
  W₀ (extend c hη I b)

theorem finiteW_joint_continuous (I : Finset ℕ) :
    Continuous (fun p : Box c (epsilon := η) I × K₀ => finiteW c M hM pole z hz hT hell I p.1 p.2) :=
  actual_family_precomp_continuous (A := Box c (epsilon := η) I)
    (B := Coefficients c modes η) (V := K₀) (W := K₀)
    (extend c hη I) (fun a v => W₀ a v) (extend_continuous c hη I)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_joint_continuous c M hM pole z hz hT hell)

theorem finiteW_inverse_joint_continuous (I : Finset ℕ) :
    Continuous (fun p : Box c (epsilon := η) I × K₀ =>
      (finiteW c M hM pole z hz hT hell I p.1).symm p.2) :=
  actual_family_precomp_continuous (A := Box c (epsilon := η) I)
    (B := Coefficients c modes η) (V := K₀) (W := K₀)
    (extend c hη I) (fun a v => (W₀ a).symm v) (extend_continuous c hη I)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_joint_continuous c M hM pole z hz hT hell)

def finiteMultiplication (I : Finset ℕ) :
    Lp K₀ 2 (measure c (epsilon := η) I) ≃ₗᵢ[ℂ] Lp K₀ 2 (measure c (epsilon := η) I) :=
  ActualNativeStrongFamily.UnitaryLp.familyUnitary (measure c I)
    (finiteW c M hM pole z hz hT hell I)
    (finiteW_joint_continuous c M hM pole z hz hT hell I)
    (finiteW_inverse_joint_continuous c M hM pole z hz hT hell I) stronglyMeasurable_id

def fullMultiplication : Lp K₀ 2 μ₀ ≃ₗᵢ[ℂ] Lp K₀ 2 μ₀ :=
  ActualNativeStrongFamily.UnitaryLp.familyUnitary μ₀ W₀
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_joint_continuous c M hM pole z hz hT hell)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_joint_continuous c M hM pole z hz hT hell)
    stronglyMeasurable_id

/-- The actual covariant comparison W_inf^* J_I W_I. It is an isometry
on the PHYSICAL finite L2 carrier; no co-moving readout is substituted. -/
def covariantLift (I : Finset ℕ) :
    Lp K₀ 2 (measure c (epsilon := η) I) →ₗᵢ[ℂ] Lp K₀ 2 μ₀ :=
  (fullMultiplication c M hM pole z hz hT hell).symm.toLinearIsometry.comp
    ((bareLift c hη K₀ I).comp (finiteMultiplication c M hM pole z hz hT hell I).toLinearIsometry)

theorem covariantLift_norm (I : Finset ℕ) (ψ : Lp K₀ 2 (measure c (epsilon := η) I)) :
    ‖covariantLift c M hM pole z hz hT hell I ψ‖ = ‖ψ‖ :=
  (covariantLift c M hM pole z hz hT hell I).norm_map ψ

theorem covariantLift_actual (I : Finset ℕ) (ψ : Lp K₀ 2 (measure c (epsilon := η) I)) :
    covariantLift c M hM pole z hz hT hell I ψ =ᵐ[μ₀]
      (fun a => (W₀ a).symm
        (W₀ (restrictCoefficient c modes hη I a) (ψ (restrict c I a)))) := by
  have h := actual_covariant_ae (A := Coefficients c modes η)
    (B := Box c (epsilon := η) I) (V := K₀) μ₀ (measure c I) (restrict c I)
    (restrict_measurePreserving c hη I) W₀ (finiteW c M hM pole z hz hT hell I)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_joint_continuous c M hM pole z hz hT hell)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_joint_continuous c M hM pole z hz hT hell)
    (finiteW_joint_continuous c M hM pole z hz hT hell I)
    (finiteW_inverse_joint_continuous c M hM pole z hz hT hell I)
    stronglyMeasurable_id stronglyMeasurable_id ψ
  simpa (config := {congrConsts := false}) only [covariantLift,fullMultiplication,
    finiteMultiplication,bareLift,LinearIsometry.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry,finiteW,extend_restrict] using h

end OriginalW
end SixBirdsQGGR.Continuum.ActualResponseConfinement.ActualFiniteHilbertComparison
end


/- Frozen input: ActualWTwistedDomain.lean -/

/-! P6580 source only. The actual W^*D0 domain and W^*∇W operators.
No assertion that D0 equals every Bastiani-smooth K-valued profile, or that
arbitrary native readouts preserve it. ROOT sole compiler/integrator. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualResponseConfinement.ActualWTwistedDomain
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient
open ActualPeriodicBracketReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "K₀" => C2D3CompletedFieldReturn.K M hM
local notation "U₀" => ActualFiniteHilbertComparison.fullMultiplication c M hM pole z hz hT hell

private abbrev nativeGroup : NormedAddCommGroup K₀ := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeSpace : NormedSpace ℂ K₀ := inferInstance
attribute [local instance] nativeSpace
private abbrev nativeComplete : CompleteSpace K₀ := inferInstance
attribute [local instance] nativeComplete

abbrev D0 := actualDomain c hη K₀
local instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
abbrev Hilbert := ActualSmoothConstraintDomain.NullQuotient.H c (epsilon := η) hη K₀

def embedding : D0 c M hM pole z hz hT hell →ₗ[ℂ] Hilbert c M hM pole z hz hT hell :=
  (U₀).symm.toLinearEquiv.toLinearMap.comp (actualDomain c hη K₀).subtype

theorem embedding_injective : Function.Injective (embedding c M hM pole z hz hT hell) :=
  (U₀).symm.injective.comp Subtype.val_injective

def domain : Submodule ℂ (Hilbert c M hM pole z hz hT hell) :=
  LinearMap.range (embedding c M hM pole z hz hT hell)

def equivalence : D0 c M hM pole z hz hT hell ≃ₗ[ℂ] domain c M hM pole z hz hT hell :=
  LinearEquiv.ofInjective (embedding c M hM pole z hz hT hell)
    (embedding_injective c M hM pole z hz hT hell)

theorem embedding_actual (d : D0 c M hM pole z hz hT hell) :
    (equivalence c M hM pole z hz hT hell d).val = (U₀).symm d.val := rfl

theorem equivalence_norm (d : D0 c M hM pole z hz hT hell) :
    ‖equivalence c M hM pole z hz hT hell d‖ = ‖d‖ := (U₀).symm.norm_map d.val

theorem domain_dense : Dense (domain c M hM pole z hz hT hell : Set (Hilbert c M hM pole z hz hT hell)) := by
  have hd := ((U₀).symm.surjective.denseRange).dense_image (U₀).symm.continuous
    (actualDomain_dense c hη K₀)
  have heq : (domain c M hM pole z hz hT hell : Set (Hilbert c M hM pole z hz hT hell)) =
      (U₀).symm '' (actualDomain c hη K₀ : Set (Hilbert c M hM pole z hz hT hell)) := by
    ext ψ
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨d.val,d.property,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨⟨d,hd⟩,rfl⟩
  rw [heq]
  exact hd

def operator (A : D0 c M hM pole z hz hT hell →ₗ[ℂ] D0 c M hM pole z hz hT hell) :
    domain c M hM pole z hz hT hell →ₗ[ℂ] domain c M hM pole z hz hT hell :=
  (equivalence c M hM pole z hz hT hell).toLinearMap.comp
    (A.comp (equivalence c M hM pole z hz hT hell).symm.toLinearMap)

theorem operator_bracket (A B : D0 c M hM pole z hz hT hell →ₗ[ℂ] D0 c M hM pole z hz hT hell) :
    operator c M hM pole z hz hT hell (opBracket A B) =
      opBracket (operator c M hM pole z hz hT hell A) (operator c M hM pole z hz hT hell B) := by
  apply LinearMap.ext
  intro d
  simp (config := {congrConsts := false}) only [operator,opBracket,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,map_sub]

/-- FULL error-vector norm, before any Fourier/source estimate. Actual W
is pointwise unitary and the resulting L2 norm equality loses no native
factor, source coherence or Aux component. It is not a scalar readout. -/
theorem full_error_norm (A : D0 c M hM pole z hz hT hell →ₗ[ℂ] D0 c M hM pole z hz hT hell)
    (d : domain c M hM pole z hz hT hell) :
    ‖operator c M hM pole z hz hT hell A d‖ =
      ‖A ((equivalence c M hM pole z hz hT hell).symm d)‖ :=
  equivalence_norm c M hM pole z hz hT hell _

theorem coefficient_profile (s : Coeff c hη K₀) :
    embedding c M hM pole z hz hT hell
      (quotientToActualDomain c hη K₀ ((nullSubmodule c hη K₀).mkQ s)) =
      (U₀).symm (evaluation c hη K₀ s) := rfl

private theorem actual_three_transport {A B : Type*}
    (brA : A → A → A) (brB : B → B → B) (f : A → B)
    (hf : ∀ x y, f (brA x y) = brB (f x) (f y))
    {N L Y Z NN YN YZ : A}
    (h : brA N L = NN ∧ brA Y N = YN ∧ brA Y Z = YZ) :
    brB (f N) (f L) = f NN ∧ brB (f Y) (f N) = f YN ∧
      brB (f Y) (f Z) = f YZ :=
  ⟨(hf N L).symm.trans (congrArg f h.1),
   (hf Y N).symm.trans (congrArg f h.2.1),
   (hf Y Z).symm.trans (congrArg f h.2.2)⟩

/-- Actual W-twisted all-three algebra on the ONE constructed dense domain.
Only original primitive geometry/source chart and smooth supported
smearings occur; P6574 supplies the geometric/expression identities. -/
theorem all_three
    (N L : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let TN := operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
      (ActualPeriodicBracketReturn.H c K₀ M hM pole z hz hT hell N hN hNs))
    let TL := operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
      (ActualPeriodicBracketReturn.H c K₀ M hM pole z hz hT hell L hL hLs))
    let TY := operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
      (D c K₀ M hM pole z hz hT hell Y hY hYs))
    let TZ := operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
      (D c K₀ M hM pole z hz hT hell Z hZ hZs))
    opBracket TN TL = operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
        (D_beta c K₀ M hM pole z hz hT hell N L hN hL hNs hLs)) ∧
    opBracket TY TN = operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
        (ActualPeriodicBracketReturn.H c K₀ M hM pole z hz hT hell (actLapse N Y)
          (actLapse_smooth N Y hN hY) (actLapse_support N Y hYs))) ∧
    opBracket TY TZ = operator c M hM pole z hz hT hell (onDomain c K₀ M hM pole z hz hT hell
        (D c K₀ M hM pole z hz hT hell (sourceLie Y Z)
          (sourceLie_smooth Y Z hY hZ) (sourceLie_support Y Z hYs hZs))) := by
  exact actual_three_transport opBracket opBracket
    (operator c M hM pole z hz hT hell)
    (operator_bracket c M hM pole z hz hT hell)
    (original_native_domain_three_brackets c M hM pole z hz hT hell
      N L hN hL hNs hLs Y Z hY hZ hYs hZs)

theorem jacobi (A B C : domain c M hM pole z hz hT hell →ₗ[ℂ] domain c M hM pole z hz hT hell) :
    opBracket A (opBracket B C) + opBracket B (opBracket C A) + opBracket C (opBracket A B) = 0 :=
  ActualThreeBracketReturn.endomorphism_jacobi A B C
end SixBirdsQGGR.Continuum.ActualResponseConfinement.ActualWTwistedDomain
end



/-! SOURCE ONLY, UNCHECKED. P6591's actual response-object application.
The concrete SDTC import is qualified. This source retains the exact
two-file original W-domain closure; its actual application remains
unqualified, and the full finite C3 consumer remains a separate duty.
The output is equality of actual route responses, not input-state parity. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical ENNReal

namespace SixBirdsQGGR.Continuum.ActualResponseConfinement
open ActualResponseSDTC
open ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore

section ResponseObjects
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Both full response vectors, with the Hilbert direct-sum norm. -/
abbrev Response (V : Type*) := PiLp 2 (fun _ : Bool => V)

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

def swap : Response V ≃ₗᵢ[ℝ] Response V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ V flip

def pair (u v : V) : Response V :=
  WithLp.toLp 2 (fun b : Bool => if b then v else u)

theorem swap_involutive : Function.Involutive (swap (V := V)) := by
  intro x
  ext b
  cases b <;> rfl

theorem swap_pair (u v : V) : swap (pair u v) = pair v u := by
  ext b
  cases b <;> rfl

theorem swap_pair_iff (u v : V) : swap (pair u v) = pair u v ↔ u = v := by
  constructor
  · intro h
    have hvu := congrArg (fun x : Response V => x false) h
    exact hvu.symm
  · intro h
    subst v
    exact swap_pair u u

private instance responseMeasurable : MeasurableSpace (Response V) :=
  borel (Response V)
private instance responseBorel : BorelSpace (Response V) := ⟨rfl⟩

variable {Tag : Type*} [MeasurableSpace Tag] [MeasurableSingletonClass Tag]

/-- Provenance is retained; only the orientation of the actual values changes. -/
def J (x : Tag × Response V) : Tag × Response V := (x.1, swap x.2)

theorem J_involutive : Function.Involutive (J (Tag := Tag) (V := V)) := by
  intro x
  exact Prod.ext rfl (swap_involutive x.2)

theorem readout_equivariant (x : Tag × Response V) :
    (J x).2 = swap x.2 := rfl

theorem odd_readout_separating (x : Tag × Response V) :
    ConcreteCore.psiMinus swap Prod.snd x = 0 ↔ J x = x := by
  change (1 / 2 : ℝ) • (x.2 - swap x.2) = 0 ↔ J x = x
  rw [smul_eq_zero]
  constructor
  · intro h
    have hz := h.resolve_left (by norm_num)
    exact Prod.ext rfl (sub_eq_zero.mp hz).symm
  · intro h
    exact Or.inr (sub_eq_zero.mpr (congrArg Prod.snd h).symm)

/-- All operators and laws are constructed, not supplied proof-record fields.
The measure is at an arbitrary actual tagged response, not a measure giving
positive atomic mass to an uncountable family of inputs simultaneously. -/
def Records {ι : Type*} (b : HilbertBasis ι ℝ (Response V))
    (x : Tag × Response V) : Prop :=
  let μ := Measure.dirac x
  let A := ConcreteHilbert.ledger μ swap Prod.snd
  let B : ℕ → Response V →L[ℝ] Response V := fun _ => 0
  AEStronglyMeasurable (Prod.snd : Tag × Response V → Response V) μ ∧
    Integrable (fun y => ‖ConcreteCore.psiMinus swap Prod.snd y‖ ^ 2) μ ∧
    ConcreteHilbert.PositiveTraceClass b A ∧
    (∀ n, ConcreteHilbert.PositiveTraceClass b (B n)) ∧
    (∀ n, Loewner A (B n)) ∧
    Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0) ∧
    A = 0 ∧ (∀ᵐ y ∂μ, J y = y) ∧ μ {y | J y ≠ y} = 0 ∧ J x = x

/-- A private application law: the actual endpoint below obtains `hx` from
the independently checked geometric/domain bracket theorem. -/
private theorem records_of_fixed {ι : Type*}
    (b : HilbertBasis ι ℝ (Response V)) (x : Tag × Response V)
    (hx : J (Tag := Tag) (V := V) x = x) : Records (Tag := Tag) (V := V) b x := by
  let μ := Measure.dirac x
  have hm : AEStronglyMeasurable
      (Prod.snd : Tag × Response V → Response V) μ :=
    aestronglyMeasurable_dirac
  have hzread : ∀ᵐ y ∂μ, ConcreteCore.psiMinus (swap (V := V)) Prod.snd y = 0 := by
    rw [show μ = Measure.dirac x from rfl, ae_dirac_eq]
    exact (odd_readout_separating (Tag := Tag) (V := V) x).mpr hx
  have hL2 : Integrable
      (fun y : Tag × Response V => ‖ConcreteCore.psiMinus (swap (V := V)) Prod.snd y‖ ^ 2) μ := by
    apply (integrable_const (0 : ℝ)).congr
    filter_upwards [hzread] with y hy
    simp only [hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hzledger := ConcreteHilbert.ledger_zero_of_ae μ (swap (V := V)) Prod.snd hzread
  obtain ⟨hrecords, hlim⟩ :=
    ConcreteHilbert.zero_budget_records b μ (swap (V := V)) Prod.snd hzledger
  have hsep : ∀ᵐ y ∂μ, ConcreteCore.psiMinus (swap (V := V)) Prod.snd y = 0 ↔ J y = y :=
    Eventually.of_forall (fun y => odd_readout_separating (Tag := Tag) (V := V) y)
  have hmaster := ConcreteHilbert.ledger_master_fixed b μ (swap (V := V)) Prod.snd J
    hm hL2 hsep (fun _ => 0) (fun n => (hrecords n).1)
    (fun n => (hrecords n).2) hlim
  have hzeroTC : ConcreteHilbert.PositiveTraceClass b
      (0 : Response V →L[ℝ] Response V) := by
    refine ⟨ContinuousLinearMap.isPositive_zero, ?_⟩
    simp only [positiveTrace, ContinuousLinearMap.zero_apply, inner_zero_right,
      ENNReal.ofReal_zero, tsum_zero]
    exact ENNReal.zero_lt_top
  have hpoint : J (Tag := Tag) (V := V) x = x := by
    have hfix := hmaster.2.2.1
    rw [show μ = Measure.dirac x from rfl, ae_dirac_eq] at hfix
    exact hfix
  exact ⟨hm, hL2, ConcreteHilbert.ledger_traceClass b μ (swap (V := V)) Prod.snd hm hL2,
    fun _ => hzeroTC, fun n => (hrecords n).2, hlim, hmaster.1,
    hmaster.2.2.1, hmaster.2.2.2, hpoint⟩
end ResponseObjects

section ActualOriginalApplication
open ActualSmoothFiniteJetDomain SmoothTangent
open NativeCutoffFourierPerturbation
open ActualConstraintBrackets.ActualPeriodicBracketReturn

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
  (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
  (hz : D3CountingMatter.chart z) (hT : T0 ^ 2 < 1) (hell : 0 < ell)
local notation "H₀" => ActualWTwistedDomain.Hilbert c M hM pole z hz hT hell
local notation "D₀" => ActualWTwistedDomain.domain c M hM pole z hz hT hell
local notation "K₀" => C2D3CompletedFieldReturn.K M hM
local notation "onD" => ActualWTwistedDomain.operator c M hM pole z hz hT hell
local notation "on0" => onDomain c K₀ M hM pole z hz hT hell

private abbrev actualHilbertComplex : InnerProductSpace ℂ H₀ := inferInstance
attribute [local instance] actualHilbertComplex
private abbrev actualHilbertReal : InnerProductSpace ℝ H₀ :=
  InnerProductSpace.complexToReal
attribute [local instance] actualHilbertReal

/-- Complete supported smearing data, with no response or confinement premise. -/
structure Smearings where
  N : SmoothTangent.Source → ℝ
  L : SmoothTangent.Source → ℝ
  Y : SmoothTangent.Source → SmoothTangent.Source
  Z : SmoothTangent.Source → SmoothTangent.Source
  hN : ContDiff ℝ ∞ N
  hL : ContDiff ℝ ∞ L
  hY : ContDiff ℝ ∞ Y
  hZ : ContDiff ℝ ∞ Z
  hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube
  hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube
  hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube
  hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube

/-- The protocol, ORIGINAL full-domain input and geometric/sampler history
remain in the object. Geometry and the actual maps are the unchanged section
parameters, so every object uses the same declared physical application. -/
structure ActualTag where
  smearings : Smearings
  bracket : Fin 3
  state : D₀
  stages : List (Finset ℕ × ℕ)

private instance tagMeasurable : MeasurableSpace (ActualTag c M hM pole z hz hT hell) := ⊤
private instance tagSingletons :
    MeasurableSingletonClass (ActualTag c M hM pole z hz hT hell) := ⟨fun _ => trivial⟩

def routes (t : ActualTag c M hM pole z hz hT hell) : H₀ × H₀ :=
  let s := t.smearings
  let d := t.state
  let TN := onD (on0 (H c K₀ M hM pole z hz hT hell s.N s.hN s.hNs))
  let TL := onD (on0 (H c K₀ M hM pole z hz hT hell s.L s.hL s.hLs))
  let TY := onD (on0 (D c K₀ M hM pole z hz hT hell s.Y s.hY s.hYs))
  let TZ := onD (on0 (D c K₀ M hM pole z hz hT hell s.Z s.hZ s.hZs))
  if t.bracket = 0 then
    (((opBracket TN TL) d).val,
      (onD (on0 (D_beta c K₀ M hM pole z hz hT hell
        s.N s.L s.hN s.hL s.hNs s.hLs)) d).val)
  else if t.bracket = 1 then
    (((opBracket TY TN) d).val,
      (onD (on0 (H c K₀ M hM pole z hz hT hell
        (actLapse s.N s.Y) (actLapse_smooth s.N s.Y s.hN s.hY)
        (actLapse_support s.N s.Y s.hYs))) d).val)
  else
    (((opBracket TY TZ) d).val,
      (onD (on0 (D c K₀ M hM pole z hz hT hell
        (sourceLie s.Y s.Z) (sourceLie_smooth s.Y s.Z s.hY s.hZ)
        (sourceLie_support s.Y s.Z s.hYs s.hZs))) d).val)

/-- The independent geometric/domain law, returned through the ACTUAL W.
No equality, HDA, fixedness or domination field is an input. -/
theorem actual_routes_agree (t : ActualTag c M hM pole z hz hT hell) :
    (routes c M hM pole z hz hT hell t).1 =
      (routes c M hM pole z hz hT hell t).2 := by
  obtain ⟨s, k, d, _stages⟩ := t
  have h := ActualWTwistedDomain.all_three c M hM pole z hz hT hell
    s.N s.L s.hN s.hL s.hNs s.hLs s.Y s.Z s.hY s.hZ s.hYs s.hZs
  fin_cases k
  · exact congrArg (fun A => (A d).val) h.1
  · exact congrArg (fun A => (A d).val) h.2.1
  · exact congrArg (fun A => (A d).val) h.2.2

/-- The original input, protocol and smearings survive as the first component. -/
def actualObject (t : ActualTag c M hM pole z hz hT hell) :
    ActualTag c M hM pole z hz hT hell × Response H₀ :=
  (t, pair (routes c M hM pole z hz hT hell t).1
    (routes c M hM pole z hz hT hell t).2)

theorem actual_payload_retained (t : ActualTag c M hM pole z hz hT hell) :
    (actualObject c M hM pole z hz hT hell t).1 = t := rfl

/-- Full actual C3 response-object confinement. A Hilbert basis is constructed
by the standard complete-Hilbert existence theorem, not supplied as a new
physical hypothesis. Dirac atoms earn pointwise OBJECT fixedness only. -/
theorem original_response_confinement (t : ActualTag c M hM pole z hz hT hell) :
    ∃ (w : Set (Response H₀)) (b : HilbertBasis w ℝ (Response H₀)),
      Records b (actualObject c M hM pole z hz hT hell t) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (Response H₀)
  refine ⟨w, b, records_of_fixed b _ ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  · exact (swap_pair_iff _ _).mpr (actual_routes_agree c M hM pole z hz hT hell t)

end ActualOriginalApplication
end SixBirdsQGGR.Continuum.ActualResponseConfinement

end

end
