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

import SixBirdsQGGR.Continuum.ActualFinitePhysicalSourceReadout

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsQGGR.Continuum.ActualConstraintBrackets
open SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
open SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open SixBirdsQGGR.Continuum.ActualResponseConfinement
open SixBirdsQGGR.Continuum.ActualFiniteConstraintCore
noncomputable section


open Filter
open scoped Topology
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn
private theorem readout_continuous {V : Type*} [NormedAddCommGroup V]
    (f : V → ℂ) (B : ℝ)
    (h : ∀ ψ φ : V, ‖f ψ-f φ‖ ≤ B*(‖ψ‖+‖φ‖)*‖ψ-φ‖) : Continuous f := by
  apply continuous_iff_continuousAt.2
  intro φ
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm (fun ψ => h ψ φ)
  have hlim : Tendsto (fun ψ : V => B*(‖ψ‖+‖φ‖)*‖ψ-φ‖) (𝓝 φ)
      (𝓝 (B*(‖φ‖+‖φ‖)*‖φ-φ‖)) :=
    ((continuous_const.mul (continuous_norm.add continuous_const)).mul
      ((continuous_id.sub continuous_const).norm)).tendsto φ
  simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using hlim


/- P6722 SOURCE ONLY: generic implementation laws. Arithmetic, probability
normalization and isometry triangle proofs are written on an abstract carrier
before its actual native specialization. No compilation or credit is claimed. -/
section StructuralJointLaws
open MeasureTheory

private theorem probability_mass_nnreal
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    measureUnivNNReal μ = 1 := by
  apply ENNReal.coe_injective
  simpa (config := {congrConsts := false}) only [coe_measureUnivNNReal,ENNReal.coe_one] using
    (measure_univ : μ Set.univ = 1)

private theorem probability_norm_of_ae_error
    {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    [Fact (1 ≤ (2 : ENNReal))] (μ : Measure A) [IsProbabilityMeasure μ]
    (ψ φ : Lp V 2 μ) (F G : A → V) (C : ℝ) (hC : 0 ≤ C)
    (hψ : ψ =ᵐ[μ] F) (hφ : φ =ᵐ[μ] G)
    (hpoint : ∀ a, ‖F a-G a‖ ≤ C) : ‖ψ-φ‖ ≤ C := by
  have hbound : ∀ᵐ a ∂μ, ‖(ψ-φ) a‖ ≤ C := by
    filter_upwards [hψ,hφ,Lp.coeFn_sub ψ φ] with a ha hb hc
    rw [hc]
    change ‖ψ a-φ a‖ ≤ C
    rw [ha,hb]
    exact hpoint a
  simpa (config := {congrConsts := false}) only
    [probability_mass_nnreal,
      NNReal.coe_one,Real.one_rpow,one_mul] using
    (Lp.norm_le_of_ae_bound hC hbound)

private theorem probability_three_term_bound
    {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    [Fact (1 ≤ (2 : ENNReal))] (μ : Measure A) [IsProbabilityMeasure μ]
    (ψ φ : Lp V 2 μ) (F G : A → V) (B D : A → ℝ)
    (s P δ : ℝ) (hδ : 0 ≤ δ) (hs : s = 1)
    (hpoint : ∀ a, ‖F a-G a‖ ≤ B a*s+P+D a)
    (hψ : ψ =ᵐ[μ] F) (hφ : φ =ᵐ[μ] G)
    (hB : ∀ a, B a < δ) (hP : P < δ) (hD : ∀ a, D a < δ) :
    ‖ψ-φ‖ ≤ 3*δ := by
  apply probability_norm_of_ae_error μ ψ φ F G (3*δ)
    (mul_nonneg (by norm_num) hδ) hψ hφ
  intro a
  apply (hpoint a).trans
  calc
    B a*s+P+D a = B a+P+D a := by rw [hs,mul_one]
    _ ≤ δ+δ+δ := add_le_add (add_le_add (hB a).le hP.le) (hD a).le
    _ = 3*δ := by ring

private theorem probability_isometry_pair_bound
    {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    [Fact (1 ≤ (2 : ENNReal))] (μ : Measure A) [IsProbabilityMeasure μ]
    (ψ φ : Lp V 2 μ) (U F G : A → V → V)
    (hback : ∀ a x, G a (U a x) = x)
    (hG : ∀ a, Isometry (G a)) (hF : ∀ a, Isometry (F a))
    (u v : V) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ψ =ᵐ[μ] (fun a => G a (F a u)))
    (hφ : φ =ᵐ[μ] (fun _ => v))
    (hu : ‖u-v‖ < δ) (htail : ∀ a, ‖F a v-U a v‖ < δ) :
    ‖ψ-φ‖ ≤ 2*δ := by
  apply probability_norm_of_ae_error μ ψ φ
    (fun a => G a (F a u)) (fun _ => v) (2*δ)
    (mul_nonneg (by norm_num) hδ) hψ hφ
  intro a
  have heq : ‖G a (F a u)-v‖ = ‖F a u-U a v‖ := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm,hback] using (hG a).dist_eq (F a u) (U a v)
  have hfirst : ‖F a u-F a v‖ = ‖u-v‖ := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using (hF a).dist_eq u v
  calc
    _ = ‖F a u-U a v‖ := heq
    _ ≤ ‖F a u-F a v‖+‖F a v-U a v‖ := by
      simpa (config := {congrConsts := false}) only [dist_eq_norm] using dist_triangle (F a u) (F a v) (U a v)
    _ = ‖u-v‖+‖F a v-U a v‖ := by rw [hfirst]
    _ ≤ δ+δ := add_le_add hu.le (htail a).le
    _ = 2*δ := by ring

private theorem compact_joint_orbit_tail
    {A V : Type*} [UniformSpace A] [CompactSpace A] [NormedAddCommGroup V]
    (ρ : ℕ → A → A) (hρ : TendstoUniformly ρ id atTop)
    (W : A → V → V) (hW : Continuous (fun p : A × V => W p.1 p.2))
    (v : V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ∀ a : A, ‖W (ρ r a) v-W a v‖ < δ := by
  have hc : Continuous (fun a : A => W a v) :=
    hW.comp (continuous_id.prodMk continuous_const)
  have hu := (CompactSpace.uniformContinuous_of_continuous hc).comp_tendstoUniformly hρ
  have h := Metric.tendstoUniformly_iff.mp hu δ hδ
  filter_upwards [h] with r hr
  intro a
  rw [norm_sub_rev]
  simpa (config := {congrConsts := false}) only [Function.comp_apply,id_eq,dist_eq_norm] using hr a

private theorem probability_isometry_product_tendsto
    {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    [Fact (1 ≤ (2 : ENNReal))] (μ : Measure A) [IsProbabilityMeasure μ]
    (ψ : ℕ → ℕ → Lp V 2 μ) (φ : Lp V 2 μ)
    (U : A → V → V) (F : ℕ → A → V → V) (G : A → V → V)
    (hback : ∀ a x, G a (U a x) = x)
    (hG : ∀ a, Isometry (G a)) (hF : ∀ r a, Isometry (F r a))
    (u : ℕ → V) (v : V)
    (hψ : ∀ r n, ψ r n =ᵐ[μ] (fun a => G a (F r a (u n))))
    (hφ : φ =ᵐ[μ] (fun _ => v)) (hu : Tendsto u atTop (𝓝 v))
    (htail : ∀ δ, 0 < δ → ∀ᶠ r in atTop, ∀ a, ‖F r a v-U a v‖ < δ) :
    Tendsto (fun p : ℕ × ℕ => ψ p.1 p.2) atTop (𝓝 φ) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨r0,hr0⟩ := eventually_atTop.mp (htail (e/4) (by positivity))
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hu (e/4) (by positivity))
  apply eventually_atTop.mpr
  refine ⟨(r0,n0),?_⟩
  intro p hp
  have hv : ‖u p.2-v‖ < e/4 := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hn0 p.2 hp.2
  have hnorm : ‖ψ p.1 p.2-φ‖ ≤ 2*(e/4) :=
    probability_isometry_pair_bound μ (ψ p.1 p.2) φ U (F p.1) G
      hback hG (hF p.1) (u p.2) v (e/4) (by positivity)
      (hψ p.1 p.2) hφ hv (hr0 p.1 hp.1)
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)

end StructuralJointLaws

end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn

/- Frozen input: ActualFiniteActionComparison.lean -/

/-! P6580 direct continuum/finite-generator comparison, in the accepted
computed coefficient grammar. No ordinary sharp-native derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteActionComparison
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualRegulatorCylinder ActualFiniteResponseBrackets ActualFiniteSourceCore
open ActualFiniteProfileAdmission ActualPeriodicBracketReturn
open ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable {E V : Type*} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance actionRealSpace : NormedSpace ℝ V := NormedSpace.complexToReal

/-- Exact full vector first-generator comparison. The two independently
visible errors are the actual finite source connection and the nonlinear
finite-regulator coefficient discrepancy. Neither is erased by W. -/
theorem coefficient_generator_error
    (I : Finset ℕ) (X : Generator c hepsilon)
    (L : EuclideanSpace ℂ E →L[ℂ] V)
    (R : (I → ℝ) → (EuclideanSpace ℂ E →L[ℂ] EuclideanSpace ℂ E))
    (χ : (I → ℝ) → EuclideanSpace ℂ E)
    (Ω : Set (I → ℝ)) (hΩ : IsOpen Ω)
    (hR : ContDiffOn ℝ ∞ R Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (a : Coefficients c modes epsilon) :
    let b := finiteCoefficientMap I (S c modes hepsilon a)
    let d := finiteCoefficientMap I (X.field a)
    let dI := finiteVelocity c hepsilon I X b
    value c hepsilon V
      ((WeightedGenerator.single c hepsilon X).deriveCoefficients c hepsilon V
        (profileCoeff c hepsilon I L.toLinearMap (fun b => R b (χ b)) Ω hΩ
          (((ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ E) (EuclideanSpace ℂ E) ℝ ℝ).contDiff.comp_contDiffOn hR).clm_apply hχ) ha))
      (S c modes hepsilon a) -
    L (R b (fderiv ℝ χ b dI)) =
      L ((fderiv ℝ R b d) (χ b)+R b (fderiv ℝ χ b (d-dI))) := by
  let b := finiteCoefficientMap I (S c modes hepsilon a)
  have hdR := ((hR.contDiffAt (hΩ.mem_nhds (ha a))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hdχ := ((hχ.contDiffAt (hΩ.mem_nhds (ha a))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  let T := (ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ E) (EuclideanSpace ℂ E) ℝ ℝ)
  have hp := (T.hasFDerivAt.comp b hdR).clm_apply hdχ
  change HasFDerivAt (fun b => R b (χ b)) _ b at hp
  rw [profileCoeff_derived]
  have hfield : (WeightedGenerator.single c hepsilon X).field c hepsilon a = X.field a := by
    change (∑ _ : Fin 1, (1:ℝ) • X.field a) = X.field a
    simp (config := {congrConsts := false})
  rw [hfield,hp.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,Function.comp_def,b,T,ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.coe_restrict_scalarsL',map_sub,map_add]
  have hrestrict (A : EuclideanSpace ℂ E →L[ℂ] EuclideanSpace ℂ E)
      (v : EuclideanSpace ℂ E) : (A.restrictScalars ℝ) v = A v := rfl
  simp (config := {congrConsts := false}) only [hrestrict]
  abel

section Actual
open C2D3CompletedFieldReturn
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ (K M hM) :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete

def relativeMatrix (I : Finset ℕ) (n : ℕ) (b : I → ℝ) :=
  actualFiniteSourceRelative M hM pole c (labels I) z hz n (reindex I b)

theorem relativeMatrix_smooth (I : Finset ℕ) (n : ℕ) (Ω : Set (Fin (Fintype.card I) → ℝ)) :
    ContDiffOn ℝ ∞ (relativeMatrix c M hM pole z hz I n)
      (ActualFiniteSourceCore.profileStage c M hM pole z hz I n Ω) :=
  ((actualFiniteSourceRelative_smooth c (labels I) M hM pole z hz n).comp
    (reindex I).contDiff.contDiffOn (fun _ h => h.1))

/-- Actual original-brick consumer of the preceding full vector identity.
Only finite Source smooth χ and its original open neighborhood are supplied.
R is literally the proved actual relative source matrix, not a field of a
representation record. The two discrepancies are visible in the conclusion. -/
theorem actual_generator_comparison (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (X : Generator c hη)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (Ω : Set (Fin (Fintype.card I) → ℝ)) (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (haχ : ∀ a : A₀, parameter c M hM pole z hz hT hell I a ∈ Ω)
    (a : A₀) :
    let b := finiteCoefficientMap I (S c modes hη a)
    let χI := fun b : I → ℝ => χ (reindex I b)
    let R := relativeMatrix c M hM pole z hz I n
    let d := finiteCoefficientMap I (X.field a)
    let dI := finiteVelocity c hη I X b
    value c hη (K M hM)
      ((WeightedGenerator.single c hη X).deriveCoefficients c hη (K M hM)
        (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ))
      (S c modes hη a) -
      fieldIsometry M hM n (R b (fderiv ℝ χI b dI)) =
      fieldIsometry M hM n ((fderiv ℝ R b d) (χI b)+R b (fderiv ℝ χI b (d-dI))) := by
  have hχI : ContDiffOn ℝ ∞ (fun b : I → ℝ => χ (reindex I b))
      (ActualFiniteSourceCore.profileStage c M hM pole z hz I n Ω) :=
    hχ.comp (reindex I).contDiff.contDiffOn (fun _ h => h.2)
  have ha : ∀ a : A₀, finiteCoefficientMap I (S c modes hη a) ∈
      ActualFiniteSourceCore.profileStage c M hM pole z hz I n Ω := by
    intro a
    change reindex I (finiteCoefficientMap I (S c modes hη a)) ∈
      sourceStage c (labels I) M hM pole z hz n ∩ Ω
    rw [← parameter_coordinates c M hM pole z hz hT hell]
    exact ⟨hn I a,haχ a⟩
  exact coefficient_generator_error c hη I X (fieldIsometry M hM n).toContinuousLinearMap
    (relativeMatrix c M hM pole z hz I n) (fun b : I → ℝ => χ (reindex I b))
    (ActualFiniteSourceCore.profileStage c M hM pole z hz I n Ω) (ActualFiniteSourceCore.profileStage_open c M hM pole z hz I n Ω hΩ)
    (relativeMatrix_smooth c M hM pole z hz I n Ω) hχI ha a
end Actual
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteActionComparison
end




/- Frozen input: ActualFiniteSiteConstraints.lean -/

/-! P6580 literal site representation. The encoder is the ORIGINAL
placement matrix; no finite alphabet, positive-weight support or scaling
is changed. SOURCE ONLY, ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteSiteConstraints
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient
open ActualFiniteGraphConstraints C2D3CompletedFieldReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable (M : ℝ) (hM : 0 < M) (n : ℕ)

abbrev Site := EuclideanSpace ℂ
  (C2D3DistributedField.Config (E:=C2GlobalNativeSampling.Sample M hM n)
    (P:=C2D3CompletedFieldReturn.Physical))

def siteMap : EuclideanSpace ℂ (FiniteSource M hM n) →L[ℂ] Site M hM n :=
  (Matrix.toEuclideanLin (C2D3DistributedField.siteEncoder
    (E:=C2GlobalNativeSampling.Sample M hM n) (P:=C2D3CompletedFieldReturn.Physical))).toContinuousLinearMap

theorem siteMap_actual_finiteKet (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) :
    siteMap M hM n (finiteKet M hM z hz n) = WithLp.toLp 2 (siteKet M hM z hz n) := rfl

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Ordinary finite site derivatives preserve the literal original code
on each smooth graph profile. The same fixed matrix also intertwines every
finite word by iteration; no derivative of an encoder or native state is
silently included. -/
theorem site_constraint_naturality (I : Finset ℕ) (X : Generator c hepsilon)
    (χ : (I → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n)) (b : I → ℝ)
    (hχ : DifferentiableAt ℝ χ b) :
    T c hepsilon I X (fun a => siteMap M hM n (χ a)) b =
      siteMap M hM n (T c hepsilon I X χ b) := by
  have hd := ((siteMap M hM n).restrictScalars ℝ).hasFDerivAt.comp b hχ.hasFDerivAt
  delta T
  have hd' : HasFDerivAt (fun a => siteMap M hM n (χ a))
      (((siteMap M hM n).restrictScalars ℝ).comp (fderiv ℝ χ b)) b := by
    simpa (config := {congrConsts := false}) only [Function.comp_def] using hd
  rw [hd'.fderiv]
  rfl

/-- Original site matrix multiplication, not an invented decoder. -/
theorem site_internal_frame_naturality (A : Matrix C2D3CompletedFieldReturn.Internal
    C2D3CompletedFieldReturn.Internal ℂ) :
    let B : Matrix (FiniteSource M hM n) (FiniteSource M hM n) ℂ :=
      fun s t => A s.1 t.1 * if s.2=t.2 then 1 else 0
    ActualOriginalSourceFrames.siteLift (E:=C2GlobalNativeSampling.Sample M hM n) A *
      C2D3DistributedField.siteEncoder (E:=C2GlobalNativeSampling.Sample M hM n)
        (P:=C2D3CompletedFieldReturn.Physical) =
    C2D3DistributedField.siteEncoder (E:=C2GlobalNativeSampling.Sample M hM n)
      (P:=C2D3CompletedFieldReturn.Physical) * B :=
  ActualOriginalSourceFrames.siteLift_naturality A
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteSiteConstraints
end




/- Frozen input: ActualFiniteL2Constraints.lean -/

/-! P6584 SOURCE ONLY. Immediate original finite Source/site consumer.
All constraints are operators on literal finite Bochner L2 with ONE
computed invariant dense domain. No closure/Stone/old-core claim.
ROOT alone compiles/qualifies. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteL2Constraints
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open ActualRegulatorCylinder ActualFiniteResponseBrackets ActualFiniteGraphConstraints
open ActualFiniteHilbertComparison ActualPeriodicBracketReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open FiniteConstraintBox FiniteConstraintDomain

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def radius (I : Finset ℕ) (j : I) : ℝ :=
  ActualCoefficientBrick.actualRadius c modes epsilon j.val

include hepsilon in
theorem radius_pos (I : Finset ℕ) (j : I) : 0 < radius c (epsilon:=epsilon) I j :=
  ActualCoefficientBrick.actualRadius_positive c modes epsilon hepsilon j.val

/-- Literal original positive finite measure, with identical normalization. -/
theorem measure_actual (I : Finset ℕ) :
    FiniteConstraintBox.measure (radius c (epsilon:=epsilon) I) =
      ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I := rfl

theorem coordinates_extend (I : Finset ℕ) (b : FiniteConstraintBox.Box (radius c (epsilon:=epsilon) I)) :
    finiteCoefficientMap I (S c modes hepsilon (ActualFiniteHilbertComparison.extend c hepsilon I b)) =
      coordinates (radius c (epsilon := epsilon) I) b := by
  funext j
  rw [show (finiteCoefficientMap I (S c modes hepsilon (ActualFiniteHilbertComparison.extend c hepsilon I b))) j =
    coefficient (modes j.val) (S c modes hepsilon (ActualFiniteHilbertComparison.extend c hepsilon I b)) from rfl,
    coefficient_extract]
  change (if hj : j.val ∈ I then (b ⟨j.val,hj⟩).val else 0) = (b j).val
  rw [dif_pos j.property]

/-- Every populated actual finiteVelocity is smooth on an earned open
neighborhood of the WHOLE original finite box, before all profiles.
The neighborhood is not a new epsilon or a changed coefficient carrier. -/
theorem finiteVelocity_nearSmooth (I : Finset ℕ) (X : Generator c hepsilon) :
    NearSmooth (radius c (epsilon:=epsilon) I) (finiteVelocity c hepsilon I X) := by
  refine ⟨velocityDomain c hepsilon I X,velocityDomain_open c hepsilon I X,?_,
    finiteVelocity_smooth c hepsilon I X⟩
  intro b hb
  let q := ofAmbient (radius c (epsilon := epsilon) I) b hb
  let a := ActualFiniteHilbertComparison.extend c hepsilon I q
  have hc : finiteCoefficientMap I (S c modes hepsilon a) = b :=
    coordinates_extend c hepsilon I q
  change ∀ j : I, (coefficientExpression c hepsilon X j.val).val.Admit (synthesis I b)
  intro j
  rw [← hc,synthesis_coordinates,finiteProjection_S]
  exact (coefficientExpression c hepsilon X j.val).property _

def actualField (I : Finset ℕ) (X : Generator c hepsilon) :
    FiniteConstraintDomain.Field (radius c (epsilon:=epsilon) I) :=
  ⟨finiteVelocity c hepsilon I X,finiteVelocity_nearSmooth c hepsilon I X⟩

section Values
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal

abbrev SmoothProfile (I : Finset ℕ) := FiniteConstraintDomain.Profile (radius c (epsilon:=epsilon) I) ℂ V
abbrev Hilbert (I : Finset ℕ) := Lp V 2 (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I)
abbrev commonDomain (I : Finset ℕ) :=
  FiniteConstraintDomain.domain (radius c (epsilon:=epsilon) I) (radius_pos c hepsilon I) ℂ V

def evaluate (I : Finset ℕ) (χ : SmoothProfile c (epsilon := epsilon) V I) : commonDomain c hepsilon V I :=
  FiniteConstraintDomain.toDomain (radius c (epsilon := epsilon) I) (radius_pos c hepsilon I) ℂ V χ

/-- The ACTUAL unscaled finite constraint. Every original generator uses
the SAME commonDomain; it is not an operator on pointwise functions only. -/
def constraint (I : Finset ℕ) (X : Generator c hepsilon) :
    commonDomain c hepsilon V I →ₗ[ℂ] commonDomain c hepsilon V I :=
  FiniteConstraintDomain.operator (radius c (epsilon := epsilon) I) (radius_pos c hepsilon I) ℂ V (actualField c hepsilon I X)

theorem commonDomain_dense (I : Finset ℕ) :
    Dense ((commonDomain c hepsilon V I).carrier : Set (Hilbert c (epsilon := epsilon) V I)) :=
  FiniteConstraintDensity.domain_dense (radius c (epsilon := epsilon) I) (radius_pos c hepsilon I) ℂ V

theorem constraint_evaluation (I : Finset ℕ) (X : Generator c hepsilon)
    (χ : SmoothProfile c (epsilon := epsilon) V I) :
    constraint c hepsilon V I X (evaluate c hepsilon V I χ) =
      evaluate c hepsilon V I
        (FiniteConstraintDomain.derivativeProfile (radius c (epsilon := epsilon) I) ℂ V (actualField c hepsilon I X) χ) :=
  FiniteConstraintDomain.operator_evaluation _ _ _ _ _ _

theorem constraint_ae (I : Finset ℕ) (X : Generator c hepsilon)
    (χ : SmoothProfile c (epsilon := epsilon) V I) :
    (constraint c hepsilon V I X (evaluate c hepsilon V I χ)).val
      =ᵐ[ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I]
        (fun b => T c hepsilon I X χ.val (coordinates (radius c (epsilon := epsilon) I) b)) :=
  FiniteConstraintDomain.operator_ae _ _ _ _ _ _

theorem all_representatives (I : Finset ℕ) (X : Generator c hepsilon)
    (χ ψ : SmoothProfile c (epsilon := epsilon) V I)
    (h : (evaluate c hepsilon V I χ).val = (evaluate c hepsilon V I ψ).val) :
    constraint c hepsilon V I X (evaluate c hepsilon V I χ) =
      constraint c hepsilon V I X (evaluate c hepsilon V I ψ) := by
  exact congrArg (constraint c hepsilon V I X) (Subtype.ext h)

def profileWord (I : Finset ℕ) : List (Generator c hepsilon) → SmoothProfile c (epsilon := epsilon) V I → SmoothProfile c (epsilon := epsilon) V I :=
  List.rec (motive := fun _ => SmoothProfile c (epsilon := epsilon) V I → SmoothProfile c (epsilon := epsilon) V I)
    (fun χ => χ)
    (fun X _ previous χ => FiniteConstraintDomain.derivativeProfile (radius c (epsilon := epsilon) I) ℂ V
      (actualField c hepsilon I X) (previous χ))

def operatorWord (I : Finset ℕ) :
    List (Generator c hepsilon) → commonDomain c hepsilon V I →ₗ[ℂ] commonDomain c hepsilon V I :=
  List.rec (motive := fun _ => commonDomain c hepsilon V I →ₗ[ℂ] commonDomain c hepsilon V I)
    LinearMap.id (fun X _ previous => (constraint c hepsilon V I X).comp previous)

/-- One word law: every finite product is a genuinely defined operator
on the SAME dense invariant finite Source/site L2 domain. -/
theorem all_finite_words (I : Finset ℕ) (w : List (Generator c hepsilon))
    (χ : SmoothProfile c (epsilon := epsilon) V I) :
    operatorWord c hepsilon V I w (evaluate c hepsilon V I χ) =
      evaluate c hepsilon V I (profileWord c hepsilon V I w χ) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    change constraint c hepsilon V I X
      (operatorWord c hepsilon V I w (evaluate c hepsilon V I χ)) = _
    rw [ih,constraint_evaluation]
    rfl

theorem common_domain_jacobi (I : Finset ℕ) (X Y Z : Generator c hepsilon) :
    opBracket (constraint c hepsilon V I X)
        (opBracket (constraint c hepsilon V I Y) (constraint c hepsilon V I Z)) +
    opBracket (constraint c hepsilon V I Y)
        (opBracket (constraint c hepsilon V I Z) (constraint c hepsilon V I X)) +
    opBracket (constraint c hepsilon V I Z)
        (opBracket (constraint c hepsilon V I X) (constraint c hepsilon V I Y)) = 0 :=
  ActualConstraintBrackets.ActualThreeBracketReturn.endomorphism_jacobi _ _ _
end Values

section Source
open C2D3CompletedFieldReturn
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell) (n : ℕ)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "Vₙ" => EuclideanSpace ℂ (FiniteSource M hM n)

abbrev sourceDomain (I : Finset ℕ) := commonDomain c hη Vₙ I
abbrev sourceConstraint (I : Finset ℕ) (X : Generator c hη) := constraint c hη Vₙ I X

def H (I : Finset ℕ) (N : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (hN : ContDiff ℝ ∞ N)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :=
  sourceConstraint c M hM pole z hz hT hell n I (normalG c M hM pole z hz hT hell N hN hNs)

def D (I : Finset ℕ)
    (Y : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :=
  -sourceConstraint c M hM pole z hz hT hell n I (shiftG c M hM pole z hz hT hell Y hY hYs)

def D_beta (I : Finset ℕ)
    (N L : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :=
  -sourceConstraint c M hM pole z hz hT hell n I (betaG c M hM pole z hz hT hell N L hN hL hNs hLs)

/-- Literal full original Source: no support-label deletion or new fiber.
This domain is independent of lapse/shift/beta and dense in actual finite L2. -/
theorem actual_Source_domain_dense (I : Finset ℕ) :
    Dense ((sourceDomain c M hM pole z hz hT hell n I).carrier :
      Set (Hilbert c (epsilon:=η) Vₙ I)) :=
  commonDomain_dense c hη Vₙ I
end Source
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteL2Constraints
end




/- Frozen input: ActualFiniteL2ErrorReturn.lean -/

/-! P6584 SOURCE ONLY. Exact all-three full-vector error meanings for
genuine operators on the one finite L2 domain. No rate/limit proof is
duplicated from P6586. V may be the ENTIRE original K. ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteL2ErrorReturn
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open ActualRegulatorCylinder ActualFiniteResponseBrackets ActualFiniteGraphConstraints ActualPeriodicBracketReturn
open ActualFiniteL2Constraints FiniteConstraintBox FiniteConstraintDomain
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

/-- The SAME actual endomorphisms as the first-operator return, with
products interpreted on the SAME invariant domain. -/
theorem positive_error_ae (I : Finset ℕ) (X Y Z : Generator c hepsilon)
    (χ : SmoothProfile c (epsilon := epsilon) V I) :
    (((opBracket (constraint c hepsilon V I X) (constraint c hepsilon V I Y))+
      constraint c hepsilon V I Z) (evaluate c hepsilon V I χ)).val
      =ᵐ[ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I]
    (fun b =>
      T c hepsilon I X (T c hepsilon I Y χ.val) (coordinates (radius c (epsilon := epsilon) I) b)-
      T c hepsilon I Y (T c hepsilon I X χ.val) (coordinates (radius c (epsilon := epsilon) I) b)+
      T c hepsilon I Z χ.val (coordinates (radius c (epsilon := epsilon) I) b)) := by
  let r := radius c (epsilon:=epsilon) I
  let p := radius_pos c hepsilon I
  let DX := FiniteConstraintDomain.derivativeProfile r ℂ V (actualField c hepsilon I X)
  let DY := FiniteConstraintDomain.derivativeProfile r ℂ V (actualField c hepsilon I Y)
  let DZ := FiniteConstraintDomain.derivativeProfile r ℂ V (actualField c hepsilon I Z)
  have he :
      (((opBracket (constraint c hepsilon V I X) (constraint c hepsilon V I Y))+
        constraint c hepsilon V I Z) (evaluate c hepsilon V I χ)).val =
      FiniteConstraintDomain.evaluation r ℂ V p (DX (DY χ)-DY (DX χ)+DZ χ) := by
    simp (config := {congrConsts := false}) only [opBracket,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      constraint_evaluation]
    change FiniteConstraintDomain.evaluation r ℂ V p (DX (DY χ))-
      FiniteConstraintDomain.evaluation r ℂ V p (DY (DX χ))+
      FiniteConstraintDomain.evaluation r ℂ V p (DZ χ) = _
    rw [map_add,map_sub]
  rw [he]
  exact FiniteConstraintDomain.evaluation_ae r p ℂ V _

/-- Original mixed sign as an equality of actual common-domain operators,
so the second positive-pair error below has precisely the required minus. -/
theorem original_mixed_sign (I : Finset ℕ) (Y N YN : Generator c hepsilon) :
    opBracket (-constraint c hepsilon V I Y) (constraint c hepsilon V I N)-
      constraint c hepsilon V I YN =
    -(opBracket (constraint c hepsilon V I Y) (constraint c hepsilon V I N)+
      constraint c hepsilon V I YN) := by
  rw [opBracket_neg_left]
  simp (config := {congrConsts := false}) only [sub_eq_add_neg,neg_add]

section Actual
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

/-- All3 original finite-regulator FULL-V error vectors, now as actual
finite L2 operator outputs. Original D_Y=-T_shiftY makes the mixed error
the negative of the second positive-pair error below. The NN and YZ
expressions already equal [H,H]-D_beta and [D,D]-D_[Y,Z]. -/
theorem actual_three_error_ae (I : Finset ℕ) (χ : SmoothProfile c (epsilon:=η) V I)
    (N L : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualSmoothFiniteJetDomain.SmoothTangent.Source → ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let GN := normalG c M hM pole z hz hT hell N hN hNs
    let G_L := normalG c M hM pole z hz hT hell L hL hLs
    let GY := shiftG c M hM pole z hz hT hell Y hY hYs
    let GZ := shiftG c M hM pole z hz hT hell Z hZ hZs
    let GB := betaG c M hM pole z hz hT hell N L hN hL hNs hLs
    let GYN := normalG c M hM pole z hz hT hell (actLapse N Y)
      (actLapse_smooth N Y hN hY) (actLapse_support N Y hYs)
    let GYZ := shiftG c M hM pole z hz hT hell (sourceLie Y Z)
      (sourceLie_smooth Y Z hY hZ) (sourceLie_support Y Z hYs hZs)
    let a := fun b => ActualFiniteHilbertComparison.extend c hη I b
    let F := fun X Y b => fderiv ℝ χ.val (coordinates (radius c (epsilon := η) I) b)
      (epsilonCoordinates c hη I X Y (a b))
    ((((opBracket (constraint c hη V I GN) (constraint c hη V I G_L))+
        constraint c hη V I GB) (evaluate c hη V I χ)).val =ᵐ[ActualFiniteHilbertComparison.measure c I]
        F GN G_L) ∧
    ((((opBracket (constraint c hη V I GY) (constraint c hη V I GN))+
        constraint c hη V I GYN) (evaluate c hη V I χ)).val =ᵐ[ActualFiniteHilbertComparison.measure c I]
        F GY GN) ∧
    ((((opBracket (constraint c hη V I GY) (constraint c hη V I GZ))+
        constraint c hη V I GYZ) (evaluate c hη V I χ)).val =ᵐ[ActualFiniteHilbertComparison.measure c I]
        F GY GZ) := by
  have hpoint (b : ActualFiniteHilbertComparison.Box c (epsilon:=η) I) :=
    actual_three_graph_errors c M hM pole z hz hT hell I
      (ActualFiniteHilbertComparison.extend c hη I b) χ.val
      (by
        rw [coordinates_extend]
        exact χ.property.contDiffAt (coordinates_mem (radius c (epsilon := η) I) b))
      N L hN hL hNs hLs Y Z hY hZ hYs hZs
  simp (config := {congrConsts := false}) only [coordinates_extend] at hpoint
  refine ⟨?_,?_,?_⟩
  · filter_upwards [positive_error_ae c hη V I _ _ _ χ] with b hb
    exact hb.trans (hpoint b).1
  · filter_upwards [positive_error_ae c hη V I _ _ _ χ] with b hb
    have h := congrArg Neg.neg (hpoint b).2.1
    simp (config := {congrConsts := false}) only [neg_neg] at h
    apply hb.trans
    convert h using 1 <;> abel
  · filter_upwards [positive_error_ae c hη V I _ _ _ χ] with b hb
    exact hb.trans (hpoint b).2.2
end Actual
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteL2ErrorReturn
end




/- Frozen input: ActualFiniteProfileDomainReturn.lean -/

/-! P6584 SOURCE ONLY. Fixed original Expr/Finsupp profiles enter the
actual finite L2 domain. The ordinary finite derivative returns the
accepted nonnormed-F differential, without introducing fderiv on F.
ROOT alone compiles. Final rates/limits belong to P6586. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteProfileDomainReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open ActualRegulatorCylinder ActualFiniteL2Constraints FiniteConstraintBox FiniteConstraintDomain
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def eligibleProfile (I : Finset ℕ) (e : Eligible c hepsilon) :
    FiniteConstraintDomain.Profile (radius c (epsilon:=epsilon) I) ℝ ℝ :=
  ⟨fun b => e.val.eval (synthesis I b),by
    refine ⟨synthesis I ⁻¹' {u | e.val.Admit u},
      e.val.admission_open.preimage (synthesis I).continuous,?_,ActualRegulatorCylinder.Expr.finite_family_smooth e.val I⟩
    intro b hb
    let q := ofAmbient (radius c (epsilon := epsilon) I) b hb
    let a := ActualFiniteHilbertComparison.extend c hepsilon I q
    have hc : finiteCoefficientMap I (S c modes hepsilon a) = b := coordinates_extend c hepsilon I q
    change e.val.Admit (synthesis I b)
    rw [← hc,synthesis_coordinates,finiteProjection_S]
    exact e.property _⟩

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal

/-- The entire fixed original coefficient profile restricted to a finite
regulator, not a finite-dimensional replacement for its native K value. -/
def pullbackProfile (I : Finset ℕ) (σ : Coeff c hepsilon V) :
    SmoothProfile c (epsilon := epsilon) V I :=
  ⟨fun b => value c hepsilon V σ (synthesis I b),by
    unfold value Finsupp.sum
    exact NearSmooth.finset_sum σ.support
      (fun e b => Eligible.eval c hepsilon e (synthesis I b) • σ e)
      (fun e he => (eligibleProfile c hepsilon I e).property.clm
        (ContinuousLinearMap.toSpanSingleton ℝ (σ e)))⟩

theorem pullback_evaluation_ae (I : Finset ℕ) (σ : Coeff c hepsilon V) :
    (evaluate c hepsilon V I (pullbackProfile c hepsilon V I σ)).val
      =ᵐ[ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I]
    (fun b => value c hepsilon V σ (synthesis I (coordinates (radius c (epsilon := epsilon) I) b))) :=
  FiniteConstraintDomain.evaluation_ae _ _ _ _ _

theorem original_coordinates_mem (I : Finset ℕ) (a : Coefficients c modes epsilon) :
    finiteCoefficientMap I (S c modes hepsilon a) ∈ ambientBox (radius c (epsilon := epsilon) I) := by
  intro j _
  change coefficient (modes j.val) (S c modes hepsilon a) ∈ Icc (-radius c (epsilon := epsilon) I j) (radius c (epsilon := epsilon) I j)
  rw [coefficient_extract]
  exact abs_le.mp (a.property j.val)

/-- Exact derivative bridge consumed by P6586's fixed-vector norm estimate.
Only a real finite-coordinate line is differentiated; the actual old
differential is already constructed as a CLM on nonnormed full F. -/
theorem pullback_fderiv (I : Finset ℕ) (σ : Coeff c hepsilon V)
    (a : Coefficients c modes epsilon) (d : I → ℝ) :
    fderiv ℝ (pullbackProfile c hepsilon V I σ).val
      (finiteCoefficientMap I (S c modes hepsilon a)) d =
    differential c hepsilon V σ (restrictCoefficient c modes hepsilon I a) (synthesis I d) := by
  let b := finiteCoefficientMap I (S c modes hepsilon a)
  have hχ := ((pullbackProfile c hepsilon V I σ).property.contDiffAt
    (original_coordinates_mem c hepsilon I a)).differentiableAt (by simp (config := {congrConsts := false}))
  have hl : HasDerivAt (fun t : ℝ => b+t • d) d 0 := by
    simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add b
  have hfinite := hχ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp (config := {congrConsts := false}) only [b,zero_smul,add_zero])
  have hrep : synthesis I b = S c modes hepsilon (restrictCoefficient c modes hepsilon I a) := by
    rw [synthesis_coordinates,finiteProjection_S]
  have hfun : (fun t : ℝ => (pullbackProfile c hepsilon V I σ).val (b+t • d)) =
      (fun t : ℝ => value c hepsilon V σ
        (S c modes hepsilon (restrictCoefficient c modes hepsilon I a)+t • synthesis I d)) := by
    funext t
    change value c hepsilon V σ (synthesis I (b+t • d)) = _
    rw [map_add,map_smul,hrep]
  have hinfinite := value_line_rule c hepsilon V σ
    (restrictCoefficient c modes hepsilon I a) (synthesis I d)
  change HasDerivAt _ _ 0 at hinfinite
  change HasDerivAt (fun t : ℝ => (pullbackProfile c hepsilon V I σ).val (b+t • d)) _ 0 at hfinite
  rw [hfun] at hfinite
  exact hfinite.unique hinfinite
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteProfileDomainReturn
end




/- Frozen input: ActualFullVectorErrorBound.lean -/

/-! P6586 SOURCE ONLY. Actual finite L2 operator errors on the full native
value space. The constant is derived for EACH ORIGINAL fixed Expr/Finsupp
vector, and is uniform over the entire bounded smearing family. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFullVectorErrorBound
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate BoundedSmearingJets ActualBoundedFamilyReturn
open ActualRegulatorCylinder ActualFiniteGraphConstraints ActualFiniteProfileDomainReturn
open ActualFiniteL2Constraints FixedVectorDifferentialBound ActualPeriodicBracketReturn

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

/-- The exact response-coordinate defect paired with the ORIGINAL profile.
This is an ordinary finite derivative and has not introduced a derivative on F. -/
theorem fixed_vector_point_error_bound
    (M : ℝ) (hM : 0 < M) {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) {A : ℕ → ℝ}
    (hgeo : ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM
        (ActualSmoothConstraintDomain.ActualNativeFields.actualJet T0 ell (S c modes hepsilon a) x.val))
    (σ : Coeff c hepsilon V) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : Smearing S0 A, ∀ k l : Kind,
      ∀ a : Coefficients c modes epsilon, ∀ r : ℕ,
      ‖fderiv ℝ (pullbackProfile c hepsilon V (shellIndices r) σ).val
        (finiteCoefficientMap (shellIndices r) (S c modes hepsilon a))
        (epsilonCoordinates c hepsilon (shellIndices r)
          (generator c hepsilon M hM hS hgeo d k)
          (generator c hepsilon M hM hS hgeo e l) a)‖ ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨m,D,hD,hσ⟩ := fixed_vector_uniform_differential c hepsilon V σ
  obtain ⟨B,hB,hε⟩ := actual_bounded_smearing_family_defect c hepsilon M hM hS hgeo m q
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro d e k l a r
  rw [pullback_fderiv,epsilonCoordinates_field]
  have heq :
      coefficientResponse c hepsilon (shellIndices r) (generator c hepsilon M hM hS hgeo d k) a
        ((generator c hepsilon M hM hS hgeo e l).field (restrictCoefficient c modes hepsilon (shellIndices r) a)-
          finiteProjection (shellIndices r) ((generator c hepsilon M hM hS hgeo e l).field
            (restrictCoefficient c modes hepsilon (shellIndices r) a)))-
      coefficientResponse c hepsilon (shellIndices r) (generator c hepsilon M hM hS hgeo e l) a
        ((generator c hepsilon M hM hS hgeo d k).field (restrictCoefficient c modes hepsilon (shellIndices r) a)-
          finiteProjection (shellIndices r) ((generator c hepsilon M hM hS hgeo d k).field
            (restrictCoefficient c modes hepsilon (shellIndices r) a))) =
      epsilonField c hepsilon M hM hS hgeo d e k l a r := rfl
  rw [heq]
  exact (hσ _ _).trans ((mul_le_mul_of_nonneg_left (hε d e k l a r) hD).trans_eq (by ring))

include hepsilon in
/-- Probability normalization is the ORIGINAL finite marginal normalization.
No dimension/volume factor grows with the spectral regulator. -/
theorem finite_L2_norm_of_actual_ae (I : Finset ℕ)
    (E : Hilbert c (epsilon:=epsilon) V I) (f : ActualFiniteHilbertComparison.Box c (epsilon:=epsilon) I → V)
    (C : ℝ) (hC : 0 ≤ C) (hE : E =ᵐ[ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I] f)
    (hf : ∀ b, ‖f b‖ ≤ C) : ‖E‖ ≤ C := by
  letI : IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I) := by
    change IsProbabilityMeasure (FiniteConstraintBox.measure (radius c (epsilon:=epsilon) I))
    exact FiniteConstraintBox.measure_probability _ (radius_pos c hepsilon I)
  have h : ∀ᵐ b ∂ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I, ‖E b‖ ≤ C := by
    filter_upwards [hE] with b hb
    rw [hb]
    exact hf b
  simpa (config := {congrConsts := false}) only [probability_mass_nnreal,NNReal.coe_one,Real.one_rpow,one_mul] using
    (Lp.norm_le_of_ae_bound hC h)

/-- Actual operator expression, not an error field inserted as a premise. -/
def positiveError (I : Finset ℕ) (X Y Z : Generator c hepsilon) (σ : Coeff c hepsilon V) :
    Hilbert c (epsilon:=epsilon) V I :=
  (((opBracket (constraint c hepsilon V I X) (constraint c hepsilon V I Y))+
    constraint c hepsilon V I Z) (evaluate c hepsilon V I (pullbackProfile c hepsilon V I σ))).val

section Original
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "geo" => fun (a : Coefficients c modes η) (x : Cube) =>
  And.left (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a) x

/-- ONE C_sigma for all three original brackets, EVERY d,e in the bounded
family, and every original r. Entire native K is an allowed V. The mixed
original-sign error is the negative of the middle expression, with equal norm.
No hgeo premise survives: chosenBrick_mem supplies it on SAME Common.epsilon. -/
theorem original_three_full_norm_bound {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη V) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : Smearing S0 A, ∀ r : ℕ,
      let I := shellIndices r
      let GN := ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell d.lapse d.lapse_smooth (d.lapse_support.trans hS)
      let G_L := ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell e.lapse e.lapse_smooth (e.lapse_support.trans hS)
      let GY := ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell d.shift d.shift_smooth (d.shift_support.trans hS)
      let GZ := ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell e.shift e.shift_smooth (e.shift_support.trans hS)
      let GB := ActualPeriodicBracketReturn.betaG c M hM pole z hz hT hell d.lapse e.lapse
        d.lapse_smooth e.lapse_smooth (d.lapse_support.trans hS) (e.lapse_support.trans hS)
      let GYN := ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell
        (ActualPeriodicBracketReturn.actLapse d.lapse d.shift)
        (ActualPeriodicBracketReturn.actLapse_smooth _ _ d.lapse_smooth d.shift_smooth)
        (ActualPeriodicBracketReturn.actLapse_support _ _ (d.shift_support.trans hS))
      let GYZ := ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell
        (ActualPeriodicBracketReturn.sourceLie d.shift e.shift)
        (ActualPeriodicBracketReturn.sourceLie_smooth _ _ d.shift_smooth e.shift_smooth)
        (ActualPeriodicBracketReturn.sourceLie_support _ _ (d.shift_support.trans hS) (e.shift_support.trans hS))
      ‖positiveError c hη V I GN G_L GB σ‖ ≤ C/(1+(r:ℝ)^2)^q ∧
      ‖positiveError c hη V I GY GN GYN σ‖ ≤ C/(1+(r:ℝ)^2)^q ∧
      ‖positiveError c hη V I GY GZ GYZ σ‖ ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨C,hC,hpoint⟩ := fixed_vector_point_error_bound c hη V M hM hS geo σ q
  refine ⟨C,hC,?_⟩
  intro d e r
  dsimp only
  have hAE := ActualFiniteL2ErrorReturn.actual_three_error_ae c V M hM pole z hz hT hell
    (shellIndices r) (pullbackProfile c hη V (shellIndices r) σ)
    d.lapse e.lapse d.lapse_smooth e.lapse_smooth (d.lapse_support.trans hS) (e.lapse_support.trans hS)
    d.shift e.shift d.shift_smooth e.shift_smooth (d.shift_support.trans hS) (e.shift_support.trans hS)
  dsimp only at hAE
  have hp (b : ActualFiniteHilbertComparison.Box c (epsilon:=η) (shellIndices r))
      (u v : Smearing S0 A) (k l : Kind) :=
    hpoint u v k l (ActualFiniteHilbertComparison.extend c hη (shellIndices r) b) r
  simp (config := {congrConsts := false}) only [ActualFiniteL2Constraints.coordinates_extend] at hp
  refine ⟨?_,?_,?_⟩
  · apply finite_L2_norm_of_actual_ae c hη V _ _ _ _ (div_nonneg hC (by positivity)) hAE.1
    intro b
    have h := hp b d e .normal .normal
    exact h
  · apply finite_L2_norm_of_actual_ae c hη V _ _ _ _ (div_nonneg hC (by positivity)) hAE.2.1
    intro b
    have h := hp b d d .shift .normal
    exact h
  · apply finite_L2_norm_of_actual_ae c hη V _ _ _ _ (div_nonneg hC (by positivity)) hAE.2.2
    intro b
    have h := hp b d e .shift .shift
    exact h
end Original
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFullVectorErrorBound

end


/- Frozen input: ActualNativeDirectionBudget.lean -/

/-! P6586 SOURCE ONLY. The direction budget required by the accepted Source
C1 theorem is earned from the literal FOUR-dimensional native cutoff jet and
the actual THREE-dimensional derivative seminorm. No sampler/dimension factor.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualNativeDirectionBudget
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualNativeFirstJetDerivatives
open UniformNonlinearShellRate ActualWeightedCoefficient ActualShellReturn
open BoundedSmearingJets ActualBoundedFamilyReturn

theorem native_observation_bound {T0 ell : ℝ} (c : Cutoff T0 ell) (u : F) :
    ‖nativeFiniteJetObservation c 1 u‖ ≤ p 1 u := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (J 1 u))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (J 1 u))).mpr
  intro i
  exact (derivative_global_bound i.val u (spatial ell x.val)).trans
    (derivativeObservation_le_p u i.val 1 (by omega))

def nativeBudget {T0 ell : ℝ} (c : Cutoff T0 ell) : ℝ :=
  ‖Primitive.pointwiseApply (nativeTransformProfile c)‖

theorem native_profile_bound {T0 ell : ℝ} (c : Cutoff T0 ell) (u : F) :
    ‖nativeJacobianJetProfile c u‖ ≤ nativeBudget c*p 1 u := by
  change ‖Primitive.pointwiseApply (nativeTransformProfile c) (nativeFiniteJetObservation c 1 u)‖ ≤
    ‖Primitive.pointwiseApply (nativeTransformProfile c)‖ * p 1 u
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (native_observation_bound c u) (norm_nonneg _))

/-- Actual finite native jet at every native coordinate point, including
outside the cutoff support. Both cutoff VALUE and derivative are retained. -/
theorem finite_fourier_native_bound {T0 ell : ℝ} (c : Cutoff T0 ell)
    {J : Type*} [Fintype J] (m : J → Mode) (d : J → ℝ) (x : C2GlobalSphere.StereoCoordinates) :
    ‖fourierJet c m x d‖ ≤ nativeBudget c*p 1 (finiteDirection m d) := by
  by_cases hx : x ∈ tsupport c.chi
  · have h := ((nativeJacobianJetProfile c (finiteDirection m d)).norm_coe_le_norm ⟨x,hx⟩).trans
      (native_profile_bound c (finiteDirection m d))
    rw [fourierJet_actual]
    simpa (config := {congrConsts := false}) only [finite_nativeJacobianJetProfile] using h
  · rw [fourierJet_actual,displacement_zero_off_support c m d x hx,
      displacement_fderiv_zero_off_support c m d x hx]
    simpa (config := {congrConsts := false}) only [Prod.norm_def,norm_zero,max_self] using
      mul_nonneg (norm_nonneg (Primitive.pointwiseApply (nativeTransformProfile c))) (norm_nonneg (ActualSmoothFiniteJetDomain.SmoothTangent.J 1 (finiteDirection m d)))

theorem reindex_direction (I : Finset ℕ) (b : I → ℝ) :
    finiteDirection (ActualFiniteProfileAdmission.labels I) (ActualFiniteProfileAdmission.reindex I b) =
      ActualRegulatorCylinder.synthesis I b := by
  rw [ActualRegulatorCylinder.synthesis_apply]
  delta finiteDirection ActualFiniteProfileAdmission.labels ActualFiniteProfileAdmission.reindex
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply] using
    (Fintype.equivFin I).symm.sum_comp (fun j : I => b j • txMode (modes j.val))

/-- Native C1 direction budget H BEFORE all finite I, coefficients, cutoffs
and original bounded smearings. This is exactly the input to Source C1. -/
theorem actual_family_native_direction_budget
    {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (M : ℝ) (hM : 0 < M) {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source} (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    {A : ℕ → ℝ}
    (hgeo : ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM
        (ActualSmoothConstraintDomain.ActualNativeFields.actualJet T0 ell (S c modes hepsilon a) x.val)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ I : Finset ℕ, ∀ a : Coefficients c modes epsilon,
      ∀ x : C2GlobalSphere.StereoCoordinates,
      ‖fourierJet c (ActualFiniteProfileAdmission.labels I) x
        (ActualFiniteProfileAdmission.reindex I (finiteCoefficientMap I
          ((generator c hepsilon M hM hS hgeo d kind).field a)))‖ ≤ H := by
  have hbudget : 0 ≤ nativeBudget c := by
    simpa (config := {congrConsts := false}) only [nativeBudget] using norm_nonneg (Primitive.pointwiseApply (nativeTransformProfile c))
  obtain ⟨B,L,hB,hL,hbound⟩ := actual_family_field_response_bounds (A := A) c hepsilon M hM hS hgeo 5
  refine ⟨nativeBudget c*rateConstant 1 0*B,by
    exact mul_nonneg (mul_nonneg hbudget (rateConstant_nonneg _ _)) hB,?_⟩
  intro d kind I a x
  apply (finite_fourier_native_bound c _ _ x).trans
  rw [reindex_direction,ActualRegulatorCylinder.synthesis_coordinates]
  let v := (generator c hepsilon M hM hS hgeo d kind).field a
  have hf : p 5 v ≤ B := (hbound d kind a).1
  calc
    _ ≤ nativeBudget c * (rateConstant 1 0 * p 5 v) :=
      mul_le_mul_of_nonneg_left (finiteProjection_bound v I 1) hbudget
    _ ≤ nativeBudget c * (rateConstant 1 0 * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (rateConstant_nonneg 1 0)) hbudget
    _ = _ := by ring

end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualNativeDirectionBudget

end


/- Frozen input: ActualInputBaseChange.lean -/

/-! P6586 SOURCE ONLY. The nonlinear finite-BASE discrepancy uses the old
Gaussian INPUT tail. It is distinct from the nonlinear OUTPUT Fourier tail
used for the anomaly. No new epsilon, flow-invariant brick or norm on F. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualInputBaseChange
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate ActualWeightedCoefficient BoundedSmearingJets ActualBoundedFamilyReturn
open ActualMixedJetReturn

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Convex interpolation is in the ORIGINAL closed coefficient intervals,
including every zero frequency and points on every coefficient boundary. -/
def segment (a b : Coefficients c modes epsilon) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Coefficients c modes epsilon :=
  ⟨fun j => (1-t)*a.val j+t*b.val j,by
    intro j
    calc
      _ ≤ |(1-t)*a.val j|+|t*b.val j| := abs_add_le _ _
      _ = (1-t)*|a.val j|+t*|b.val j| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-t)*delta c modes epsilon j+t*delta c modes epsilon j := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (a.property j) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (b.property j) ht.1)
      _ = delta c modes epsilon j := by ring⟩

theorem S_segment (a b : Coefficients c modes epsilon) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    S c modes hepsilon (segment c a b t ht) =
      S c modes hepsilon a+t • (S c modes hepsilon b-S c modes hepsilon a) := by
  apply Subtype.ext
  funext x
  have ha := series_summable c modes hepsilon a x
  have hb := series_summable c modes hepsilon b x
  change (∑' j, ((1-t)*a.val j+t*b.val j) • txModeFunction (modes j) x) = _
  simp_rw (config := {congrConsts := false}) [add_smul,mul_smul]
  rw [(ha.const_smul (1-t)).tsum_add (hb.const_smul t),ha.tsum_const_smul (1-t),hb.tsum_const_smul t]
  simp (config := {congrConsts := false}) only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,S_apply]
  module

/-- Upgrade the accepted simultaneous input derivative tails to the ACTUAL
finite-jet seminorm. The finite sum is independent of coefficient and r. -/
def inputConstant (s q : ℕ) : ℝ := ∑ n ∈ Finset.range (s+1), 2*epsilon*shellConstant n q

theorem inputConstant_nonneg (he : 0 < epsilon) (s q : ℕ) : 0 ≤ inputConstant (epsilon:=epsilon) s q :=
  Finset.sum_nonneg (fun n hn => mul_nonneg (by positivity) (shellConstant_nonneg _ _))

theorem actual_input_tail (a : Coefficients c modes epsilon) (s q r : ℕ) :
    p s (S c modes hepsilon a-shellProjection r (S c modes hepsilon a)) ≤
      inputConstant (epsilon:=epsilon) s q/(1+(r:ℝ)^2)^q := by
  have hC := inputConstant_nonneg hepsilon s q
  apply (ContinuousMap.norm_le _ (div_nonneg hC (by positivity))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hC (by positivity))).mpr
  intro i
  change ‖derivativeOnCube i.val (S c modes hepsilon a-shellProjection r (S c modes hepsilon a)) x‖ ≤ _
  rw [show derivativeOnCube i.val (S c modes hepsilon a-shellProjection r (S c modes hepsilon a)) =
    derivativeOnCube i.val (S c modes hepsilon a)-derivativeOnCube i.val (shellProjection r (S c modes hepsilon a))
      from (derivativeCLM i.val).map_sub _ _]
  apply ((ContinuousMap.norm_coe_le_norm _ x).trans
    (original_shell_derivative_tail c hepsilon a i.val q r)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (fun n hn => mul_nonneg (by positivity) (shellConstant_nonneg n q))
    (Finset.mem_range.mpr i.isLt)

/-- The local density is differentiated only along a REAL segment in finite
jet space. P6574's actual mixed derivative identity and P6582's earned response
bound supply the derivative estimate, uniformly in the arbitrary smearings. -/
theorem actual_family_base_change
    (M : ℝ) (hM : 0 < M) {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) {A : ℕ → ℝ}
    (hgeo : ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM
        (ActualSmoothConstraintDomain.ActualNativeFields.actualJet T0 ell (S c modes hepsilon a) x.val))
    (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ a b : Coefficients c modes epsilon,
      p m ((generator c hepsilon M hM hS hgeo d kind).field b-
        (generator c hepsilon M hM hS hgeo d kind).field a) ≤
          L*p (1+m) (S c modes hepsilon b-S c modes hepsilon a) := by
  obtain ⟨B,L,hB,hL,hbounds⟩ := actual_family_field_response_bounds (A := A) c hepsilon M hM hS hgeo m
  refine ⟨L,hL,?_⟩
  intro d kind a b
  let G := generator c hepsilon M hM hS hgeo d kind
  let V := canonicalDensity (T0:=T0) (ell:=ell) M hM d kind
  let Ω := canonicalLocus (T0:=T0) (ell:=ell) M hM d kind
  have hΩ : IsOpen Ω := by cases kind <;> exact G.open_locus
  have hV : ContDiffOn ℝ ∞ V Ω := by cases kind <;> exact G.smooth_density
  have had : ∀ a : Coefficients c modes epsilon, ∀ x : ActualSmoothFiniteJetDomain.SmoothTangent.Source,
      (x,jetAt 1 (S c modes hepsilon a) x) ∈ Ω := by
    intro a x
    cases kind <;> exact G.admitted a x
  have hfield (a : Coefficients c modes epsilon) :
      (G.field a).val = localField 1 V (S c modes hepsilon a) := by
    cases kind <;> exact G.field_eq a
  let h := S c modes hepsilon b-S c modes hepsilon a
  change ‖J m (G.field b-G.field a)‖ ≤ L * ‖J (1+m) h‖
  apply (ContinuousMap.norm_le (J m (G.field b-G.field a))
    (mul_nonneg hL (norm_nonneg (J (1+m) h)))).mpr
  intro x
  let q : ℝ → Carrier (1+m) := fun t =>
    (x.val,jetAt (1+m) (S c modes hepsilon a) x.val)+t • (0,jetAt (1+m) h x.val)
  let f : ℝ → FiniteJet m := fun t => prolongedJet 1 m V (q t)
  let df : ℝ → FiniteJet m := fun t =>
    fderiv ℝ (prolongedJet 1 m V) (q t) (0,jetAt (1+m) h x.val)
  have hq (t : ℝ) : q t = (x.val,jetAt (1+m) (S c modes hepsilon a+t • h) x.val) := by
    change (x.val + t • (0 : ActualSmoothFiniteJetDomain.SmoothTangent.Source),
      J (1+m) (S c modes hepsilon a) x + t • J (1+m) h x) =
        (x.val,J (1+m) (S c modes hepsilon a+t • h) x)
    rw [map_add,map_smul]
    simp (config := {congrConsts := false}) only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_zero,add_zero]
  have hfd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (df t) (Icc (0:ℝ) 1) t := by
    have htmem : q t ∈ jetLocus 1 m Ω := by
      rw [hq,← S_segment c hepsilon a b t ht]
      exact (jetLocus_actual _ _ _ _ _).mpr (had _ x.val)
    have hp := (((prolongedJet_smooth 1 m V Ω hΩ hV).contDiffAt
      ((jetLocus_open 1 m Ω hΩ).mem_nhds htmem)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
    have hline : HasDerivAt q (0,jetAt (1+m) h x.val) t := by
      simpa (config := {congrConsts := false}) only [one_smul] using
        ((hasDerivAt_id t).smul_const
          ((0,jetAt (1+m) h x.val) : Carrier (1+m))).const_add
            (x.val,jetAt (1+m) (S c modes hepsilon a) x.val)
    exact (hp.comp_hasDerivAt t hline).hasDerivWithinAt
  have hdf (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖df t‖ ≤ L*p (1+m) h := by
    let a_t := segment c a b t ⟨ht.1,ht.2.le⟩
    have hrep : q t = (x.val,jetAt (1+m) (S c modes hepsilon a_t) x.val) := by
      rw [hq,S_segment]
    change ‖fderiv ℝ (prolongedJet 1 m V) (q t) _‖ ≤ _
    rw [hrep,prolonged_response_actual 1 m V Ω hΩ hV _ h (had a_t) x.val]
    have heq : (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val
        (responseField 1 V (S c modes hepsilon a_t) h) x.val) =
        J m (responseValue c hepsilon M hM hS hgeo d kind a_t h) x := rfl
    rw [heq]
    exact ((J m _).norm_coe_le_norm x).trans ((hbounds d kind a_t).2 h)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hfd hdf
  have h0 : f 0 = J m (G.field a) x := by
    rw [show f 0 = prolongedJet 1 m V (x.val,jetAt (1+m) (S c modes hepsilon a) x.val) by simp (config := {congrConsts := false}) [f,q]]
    rw [← prolongedJet_actual 1 m V Ω hΩ hV _ x.val (had a x.val)]
    funext i
    change iteratedFDeriv ℝ i.val (localField 1 V (S c modes hepsilon a)) x.val =
      iteratedFDeriv ℝ i.val (G.field a).val x.val
    rw [hfield a]
  have h1 : f 1 = J m (G.field b) x := by
    have hab : S c modes hepsilon a+(1:ℝ) • h = S c modes hepsilon b := by dsimp [h]; module
    rw [show f 1 = prolongedJet 1 m V (q 1) from rfl,hq,hab]
    rw [← prolongedJet_actual 1 m V Ω hΩ hV _ x.val (had b x.val)]
    funext i
    change iteratedFDeriv ℝ i.val (localField 1 V (S c modes hepsilon b)) x.val =
      iteratedFDeriv ℝ i.val (G.field b).val x.val
    rw [hfield b]
  rw [h1,h0] at hmvt
  simpa (config := {congrConsts := false}) only [map_sub,ContinuousMap.sub_apply] using hmvt

/-- The actual nonlinear coefficient-base term now has the ORIGINAL Gaussian
input rate; no output-tail law is substituted for this estimate. -/
theorem actual_family_coefficient_base_tail
    (M : ℝ) (hM : 0 < M) {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) {A : ℕ → ℝ}
    (hgeo : ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM
        (ActualSmoothConstraintDomain.ActualNativeFields.actualJet T0 ell (S c modes hepsilon a) x.val))
    (s q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ a : Coefficients c modes epsilon, ∀ r : ℕ,
      p s ((generator c hepsilon M hM hS hgeo d kind).field a-
        (generator c hepsilon M hM hS hgeo d kind).field
          (restrictCoefficient c modes hepsilon (shellIndices r) a)) ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨L,hL,hbase⟩ := actual_family_base_change c hepsilon M hM hS hgeo s
  refine ⟨L*inputConstant (epsilon:=epsilon) (1+s) q,
    mul_nonneg hL (inputConstant_nonneg hepsilon _ _),?_⟩
  intro d kind a r
  apply (hbase d kind _ a).trans
  rw [← finiteProjection_S]
  exact (mul_le_mul_of_nonneg_left (actual_input_tail c hepsilon a (1+s) q r) hL).trans_eq (by ring)
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualInputBaseChange

end


/- Frozen input: ActualJointActionResidual.lean -/

/-! P6586 SOURCE ONLY. BOTH exact action residuals are retained. The source
C1 tail is derived at the actual nonlinear direction; the coefficient-base
term uses the earned Gaussian-input estimate. Constants precede r,n,d,a. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualJointActionResidual
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate ActualWeightedCoefficient ActualShellReturn
open BoundedSmearingJets ActualBoundedFamilyReturn ActualInputBaseChange ActualNativeDirectionBudget
open ActualRegulatorCylinder ActualFiniteGraphConstraints ActualFiniteProfileDomainReturn
open ActualFiniteProfileAdmission ActualFiniteActionComparison C2D3CompletedFieldReturn
open ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualNativeVolumeFirstDerivative

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "geo" => fun (a : A₀) (x : Cube) =>
  And.left (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a) x
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance coefficientUniform : UniformSpace A₀ := by
  delta Coefficients
  infer_instance
local instance coefficientSecondCountable : SecondCountableTopology A₀ := by
  exact TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
private abbrev nativeGroupFirst : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroupFirst
private abbrev nativeInnerFirst : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInnerFirst
private abbrev nativeComplexFirst : NormedSpace ℂ (K M hM) :=
  (nativeInnerFirst M hM).toNormedSpace
attribute [local instance] nativeComplexFirst
private abbrev nativeCompleteFirst : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeCompleteFirst

/-- The accepted Source C1 law instantiated at d=c_I X(Sa), with a single
H for the WHOLE bounded smearing family and all finite original subsets. -/
theorem actual_direction_source_C1 {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ d : Smearing S0 A, ∀ kind : Kind, ∀ I : Finset ℕ, ∀ a : A₀,
      let b := finiteCoefficientMap I (S c modes hη a)
      let v := finiteCoefficientMap I ((generator c hη M hM hS geo d kind).field a)
      let R := relativeMatrix c M hM pole z hz I n
      ‖R b-ContinuousLinearMap.id ℂ _‖+‖fderiv ℝ R b v‖ < δ := by
  obtain ⟨H,hH,hbudget⟩ := actual_family_native_direction_budget c hη M hM hS geo
  filter_upwards [ActualChosenSourceTail.finite_source_uniform_C1 c M hM pole z hz hT hell H hH δ hδ,
    all_finite_sourceStage_eventually c M hM pole z hz hT hell] with n hn hstage
  intro d kind I a
  let v := finiteCoefficientMap I ((generator c hη M hM hS geo d kind).field a)
  let p : DirectionalParameter c (1/2) H :=
    ⟨Fintype.card I,labels I,parameter c M hM pole z hz hT hell I a,
      parameter_admissible c M hM pole z hz hT hell I a,reindex I v,
      fun x hx => hbudget d kind I a x⟩
  have hp := hn p ⟨restrictCoefficient c modes hη I a,
    parameter_direction c M hM pole z hz hT hell I a⟩
  have hs := hstage I a
  have hd := (((actualFiniteSourceRelative_smooth c (labels I) M hM pole z hz n).contDiffAt
    ((sourceStage_open c (labels I) M hM pole z hz n).mem_nhds hs)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  rw [parameter_coordinates c M hM pole z hz hT hell] at hd
  have hcomp := hd.comp (finiteCoefficientMap I (S c modes hη a)) (reindex I).hasFDerivAt
  rw [← parameter_coordinates c M hM pole z hz hT hell] at hcomp
  change HasFDerivAt (relativeMatrix c M hM pole z hz I n) _
    (finiteCoefficientMap I (S c modes hη a)) at hcomp
  have heq : fderiv ℝ (relativeMatrix c M hM pole z hz I n)
      (finiteCoefficientMap I (S c modes hη a)) v =
    fderiv ℝ (actualFiniteSourceRelative M hM pole c (labels I) z hz n)
      (parameter c M hM pole z hz hT hell I a) (reindex I v) := by
    rw [hcomp.fderiv]
    rfl
  dsimp only
  rw [heq]
  simpa (config := {congrConsts := false}) only [p,relativeMatrix,← parameter_coordinates c M hM pole z hz hT hell] using hp

/-- Original fixed scalar Expr/Finsupp profile multiplied by a finite Source
vector. In particular σ=1 gives a nonzero normalized example on the original
probability brick. No sharp native ket is differentiated. -/
def packetProfile (I : Finset ℕ) (n : ℕ) (σ : Coeff c hη ℂ)
    (w : EuclideanSpace ℂ (FiniteSource M hM n)) : (I → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n) :=
  fun b => (pullbackProfile c hη ℂ I σ).val b • w

/-- This is L[(DR)[c_I X(a)]χ+R Dχ[c_I X(a)-c_I X(a_I)]],
exactly the RHS of actual_generator_comparison. Both summands remain present. -/
def actionResidual (I : Finset ℕ) (n : ℕ) (σ : Coeff c hη ℂ)
    (X : Generator c hη) (a : A₀) : K M hM :=
  let b := finiteCoefficientMap I (S c modes hη a)
  let d := finiteCoefficientMap I (X.field a)
  let dI := finiteVelocity c hη I X b
  let R := relativeMatrix c M hM pole z hz I n
  let χ := packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n)
  fieldIsometry M hM n ((fderiv ℝ R b d) (χ b)+R b (fderiv ℝ χ b (d-dI)))

/-- The actual coefficient-base error inside Dχ is derived for each σ from
its grammar. No user supplied family derivative bound appears. -/
theorem packet_base_error_bound {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη ℂ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ a : A₀, ∀ r n : ℕ, C2D3DistributedField.goodStage M hM z hz n →
      let I := shellIndices r
      let b := finiteCoefficientMap I (S c modes hη a)
      let v := finiteCoefficientMap I ((generator c hη M hM hS geo d kind).field a)
      let vI := finiteVelocity c hη I (generator c hη M hM hS geo d kind) b
      ‖fderiv ℝ (packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n)) b (v-vI)‖ ≤
        C/(1+(r:ℝ)^2)^q := by
  obtain ⟨m,D,hD,hσ⟩ := FixedVectorDifferentialBound.fixed_vector_uniform_differential c hη ℂ σ
  obtain ⟨B,hB,hbase⟩ := actual_family_coefficient_base_tail c hη M hM hS geo (m+4) q
  refine ⟨D*rateConstant m 0*B,
    mul_nonneg (mul_nonneg hD (rateConstant_nonneg _ _)) hB,?_⟩
  intro d kind a r n hn
  dsimp only
  let I := shellIndices r
  let X := generator c hη M hM hS geo d kind
  let b := finiteCoefficientMap I (S c modes hη a)
  have hχ := ((pullbackProfile c hη ℂ I σ).property.contDiffAt
    (original_coordinates_mem c hη I a)).differentiableAt (by simp (config := {congrConsts := false}))
  have hd := (hχ.hasFDerivAt.smul_const (finiteKet M hM z hz n)).fderiv
  change ‖fderiv ℝ (fun b => (pullbackProfile c hη ℂ I σ).val b • finiteKet M hM z hz n) b _‖ ≤ _
  rw [hd,ContinuousLinearMap.smulRight_apply,norm_smul,finiteKet_unit M hM z hz n hn,mul_one]
  rw [pullback_fderiv,ActualFiniteResponseBrackets.finiteVelocity_actual,map_sub,synthesis_coordinates,synthesis_coordinates]
  have heq : finiteProjection I (X.field a)-finiteProjection I (X.field (restrictCoefficient c modes hη I a)) =
      finiteProjection I (X.field a-X.field (restrictCoefficient c modes hη I a)) := (map_sub _ _ _).symm
  rw [heq]
  exact (hσ _ _).trans ((mul_le_mul_of_nonneg_left
    ((finiteProjection_bound _ I m).trans (mul_le_mul_of_nonneg_left
      (hbase d kind a r) (rateConstant_nonneg _ _))) hD).trans_eq (by ring))

/-- Full native-vector action residual, uniform in a,r,n and the arbitrary
bounded smearing family. B is an actual compact scalar profile bound; C was
earned immediately above. The connection budget δ multiplies B. -/
theorem actual_joint_residual_bound {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη ℂ) (q : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ d : Smearing S0 A, ∀ kind : Kind, ∀ a : A₀, ∀ r : ℕ,
      ‖actionResidual c M hM pole z hz hT hell (shellIndices r) n σ
        (generator c hη M hM hS geo d kind) a‖ ≤
          δ*B+(1+δ)*C/(1+(r:ℝ)^2)^q := by
  obtain ⟨C,hC,hbase⟩ := packet_base_error_bound c M hM pole z hz hT hell hS A σ q
  let B := ‖continuousEvaluation c hη ℂ σ‖
  refine ⟨B,C,norm_nonneg _,hC,?_⟩
  intro δ hδ
  filter_upwards [actual_direction_source_C1 c M hM pole z hz hT hell hS A δ hδ,
    C2D3DistributedField.goodStage_eventually M hM z hz] with n hn hgood
  intro d kind a r
  let I := shellIndices r
  let X := generator c hη M hM hS geo d kind
  let b := finiteCoefficientMap I (S c modes hη a)
  let R := relativeMatrix c M hM pole z hz I n
  let v := finiteCoefficientMap I (X.field a)
  let vI := finiteVelocity c hη I X b
  let χ := packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n)
  have hR : ‖R b-ContinuousLinearMap.id ℂ _‖ ≤ δ := (le_add_of_nonneg_right (norm_nonneg _)).trans (hn d kind I a).le
  have hDR : ‖fderiv ℝ R b v‖ ≤ δ := (le_add_of_nonneg_left (norm_nonneg _)).trans (hn d kind I a).le
  have hRnorm : ‖R b‖ ≤ 1+δ := by
    have h' := norm_add_le (R b-ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    rw [sub_add_cancel] at h'
    exact h'.trans (by simpa (config := {congrConsts := false}) only [ContinuousLinearMap.norm_id,add_comm] using add_le_add_right hR 1)
  have hχ : ‖χ b‖ ≤ B := by
    change ‖value c hη ℂ σ (synthesis I b) • finiteKet M hM z hz n‖ ≤ _
    rw [synthesis_coordinates,finiteProjection_S,norm_smul,finiteKet_unit M hM z hz n hgood,mul_one]
    simpa (config := {congrConsts := false}) only [continuousEvaluation_apply,B] using
      (continuousEvaluation c hη ℂ σ).norm_coe_le_norm (restrictCoefficient c modes hη I a)
  change ‖fieldIsometry M hM n ((fderiv ℝ R b v) (χ b)+R b (fderiv ℝ χ b (v-vI)))‖ ≤ _
  rw [LinearIsometry.norm_map]
  calc
    _ ≤ ‖(fderiv ℝ R b v) (χ b)‖+‖R b (fderiv ℝ χ b (v-vI))‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ R b v‖*‖χ b‖+‖R b‖*‖fderiv ℝ χ b (v-vI)‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ δ*B+(1+δ)*(C/(1+(r:ℝ)^2)^q) :=
      add_le_add (mul_le_mul hDR hχ (norm_nonneg _) hδ.le)
        (mul_le_mul hRnorm (hbase d kind a r n hgood) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Elementary rate conversion with honest t=0/r=0 scope: vanishing uses q=1.
The estimates above hold also at q=0; q=0 alone is never used to infer a limit. -/
theorem shell_decay_eventually (C e : ℝ) (he : 0 < e) :
    ∀ᶠ r : ℕ in atTop, C/(1+(r:ℝ)^2) < e := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (|C|/e))
  filter_upwards [eventually_ge_atTop R] with r hr
  have hrr : (R:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 1 < (r:ℝ) := lt_of_lt_of_le ((le_max_left _ _).trans_lt hR) hrr
  have hc : |C|/e < (r:ℝ) := lt_of_lt_of_le ((le_max_right _ _).trans_lt hR) hrr
  have hce : |C| < (r:ℝ)*e := (div_lt_iff₀ he).mp hc
  apply (div_lt_iff₀ (by positivity : 0 < 1+(r:ℝ)^2)).mpr
  nlinarith [le_abs_self C,mul_pos he (sub_pos.mpr hr1)]

/-- Joint r,n→∞ means ONE rectangle tail, not a chosen diagonal. Norms may
then be integrated in either original probability model without any loss. -/
theorem actual_joint_residual_vanishes {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη ℂ) (e : ℝ) (he : 0 < e) :
    ∃ r0 n0 : ℕ, ∀ r ≥ r0, ∀ n ≥ n0, ∀ d : Smearing S0 A, ∀ kind : Kind, ∀ a : A₀,
      ‖actionResidual c M hM pole z hz hT hell (shellIndices r) n σ
        (generator c hη M hM hS geo d kind) a‖ < e := by
  obtain ⟨B,C,hB,hC,hbound⟩ := actual_joint_residual_bound c M hM pole z hz hT hell hS A σ 1
  let δ := e/(4*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp (hbound δ hδ)
  obtain ⟨r0,hr0⟩ := eventually_atTop.mp (shell_decay_eventually ((1+δ)*C) (e/2) (by positivity))
  refine ⟨r0,n0,?_⟩
  intro r hr n hn d kind a
  have hh := hn0 n hn d kind a r
  have ht := hr0 r hr
  have hδB : δ*B < e/2 := by dsimp [δ]; rw [div_mul_eq_mul_div]; apply (div_lt_iff₀ (by positivity)).mpr; nlinarith only [he,hB]
  simp (config := {congrConsts := false}) only [pow_one] at hh
  exact hh.trans_lt (by linarith only [hδB,ht])
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualJointActionResidual

namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualJointActionResidual
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualFiniteProfileAdmission ActualFiniteActionComparison ActualFiniteProfileDomainReturn
open ActualRegulatorCylinder ActualFiniteL2Constraints C2D3CompletedFieldReturn
open BoundedSmearingJets ActualBoundedFamilyReturn
variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η
local instance physicalCoefficientSecondCountable : SecondCountableTopology A₀ :=
  TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
local instance actualFiniteMarginalProbability (I : Finset ℕ) :
    IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=η) I) :=
  FiniteConstraintBox.measure_probability (ActualFiniteL2Constraints.radius c (epsilon:=η) I)
    (ActualFiniteL2Constraints.radius_pos c hη I)
local instance coefficientProbability : IsProbabilityMeasure μ₀ :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes η hη
local notation "geo" => fun (a : A₀) (x : Cube) =>
  And.left (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a) x
local instance coefficientCompactReturn : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ (K M hM) :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

/-- Integrability is earned from the actual finite smooth profile and the
actual eligible coefficient expressions. No continuity of a full-F derivative
map, or operator-norm continuity of W, is asserted. -/
theorem actionResidual_continuous (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (σ : Coeff c hη ℂ) (X : Generator c hη) :
    Continuous (actionResidual c M hM pole z hz hT hell I n σ X) := by
  let b : A₀ → (I → ℝ) := fun a => finiteCoefficientMap I (S c modes hη a)
  have hb : Continuous b := (finiteCoefficientMap I).continuous.comp (S_continuous c modes hη)
  have hv : Continuous (fun a : A₀ => finiteCoefficientMap I (X.field a)) := by
    apply continuous_pi
    intro j
    have he : (fun a : A₀ => finiteCoefficientMap I (X.field a) j) =
        (fun a => ActualSmoothConstraintDomain.Expressions.Eligible.eval c hη
          (coefficientExpression c hη X j.val) (S c modes hη a)) := by
      funext a
      exact (coefficientExpression_return c hη X j.val a).symm
    rw [he]
    exact ActualSmoothConstraintDomain.Expressions.Eligible.restriction_continuous c hη _
  apply continuous_iff_continuousAt.mpr
  intro a
  have hba := original_coordinates_mem c hη I a
  obtain ⟨Ω,hΩ,hbox,hχ⟩ := (pullbackProfile c hη ℂ I σ).property
  have hχb := hbox hba
  have hχD := ((hχ.contDiffAt (hΩ.mem_nhds hχb)).differentiableAt (by simp (config := {congrConsts := false})))
  have hχFD := (hχ.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).continuousAt (hΩ.mem_nhds hχb)
  have hχpacket := hχ.smul_const (finiteKet M hM z hz n)
  have hχpacketFD := (hχpacket.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).continuousAt (hΩ.mem_nhds hχb)
  have hstage : b a ∈ ActualFiniteSourceCore.profileStage c M hM pole z hz I n Set.univ := by
    change reindex I (finiteCoefficientMap I (S c modes hη a)) ∈
      sourceStage c (labels I) M hM pole z hz n ∩ Set.univ
    rw [← parameter_coordinates c M hM pole z hz hT hell]
    exact ⟨hn I a,Set.mem_univ _⟩
  have hΩR := ActualFiniteSourceCore.profileStage_open c M hM pole z hz I n Set.univ isOpen_univ
  have hR := relativeMatrix_smooth c M hM pole z hz I n Set.univ
  have hRb := hR.continuousOn.continuousAt (hΩR.mem_nhds hstage)
  have hRFD := (hR.continuousOn_fderiv_of_isOpen hΩR (by simp (config := {congrConsts := false}))).continuousAt (hΩR.mem_nhds hstage)
  obtain ⟨Ωv,hΩv,hvb,hvs⟩ := finiteVelocity_nearSmooth c hη I X
  let R := relativeMatrix c M hM pole z hz I n
  let ψ := packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n)
  have hvI : ContinuousAt (fun a' : A₀ => finiteVelocity c hη I X (b a')) a := by
    exact (hvs.continuousOn.continuousAt (hΩv.mem_nhds (hvb hba))).comp (f := b) hb.continuousAt
  have hRa : ContinuousAt (fun a' : A₀ => R (b a')) a := by
    exact hRb.comp hb.continuousAt
  have hDRa : ContinuousAt (fun a' : A₀ => fderiv ℝ R (b a')) a := by
    exact hRFD.comp hb.continuousAt
  have hψa : ContinuousAt (fun a' : A₀ => ψ (b a')) a := by
    exact (hχpacket.continuousOn.continuousAt (hΩ.mem_nhds hχb)).comp (f := b) hb.continuousAt
  have hDψa : ContinuousAt (fun a' : A₀ => fderiv ℝ ψ (b a')) a := by
    exact hχpacketFD.comp (f := b) hb.continuousAt
  let T := ContinuousLinearMap.restrictScalarsL ℂ
    (EuclideanSpace ℂ (FiniteSource M hM n)) (EuclideanSpace ℂ (FiniteSource M hM n)) ℝ ℝ
  have hfirst := (T.continuous.continuousAt.comp (hDRa.clm_apply hv.continuousAt)).clm_apply hψa
  have hsecond := (T.continuous.continuousAt.comp hRa).clm_apply
    (hDψa.clm_apply (hv.continuousAt.sub hvI))
  simpa (config := {congrConsts := false}) only [actionResidual,R,ψ,b,T,Function.comp_def,
    ContinuousLinearMap.coe_restrict_scalarsL',ContinuousLinearMap.coe_restrictScalars] using
    (fieldIsometry M hM n).continuous.continuousAt.comp (hfirst.add hsecond)

/-- The actual full residual as an L2 VECTOR on the original probability
brick. This is the exact comparison's RHS, not a scalar norm certificate. -/
def actionResidualLp (I : Finset ℕ) (n : ℕ) (σ : Coeff c hη ℂ) (X : Generator c hη) :
    Lp (K M hM) 2 μ₀ :=
  if hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n then
    ContinuousMap.toLp 2 μ₀ ℂ
      ⟨actionResidual c M hM pole z hz hT hell I n σ X,
        actionResidual_continuous c M hM pole z hz hT hell I n hn σ X⟩
  else 0

/-- Actual FULL NATIVE L2 residual vanishes on one rectangle, uniformly over
the arbitrary bounded smearing family. No supplied rate sequence occurs. -/
theorem actual_joint_L2_vanishes {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη ℂ) (e : ℝ) (he : 0 < e) :
    ∃ r0 n0 : ℕ, ∀ r ≥ r0, ∀ n ≥ n0, ∀ d : Smearing S0 A, ∀ kind : Kind,
      ‖actionResidualLp c M hM pole z hz hT hell (shellIndices r) n σ
        (generator c hη M hM hS geo d kind)‖ < e := by
  obtain ⟨r0,n0,hpoint⟩ := actual_joint_residual_vanishes c M hM pole z hz hT hell hS A σ (e/2) (by positivity)
  obtain ⟨n1,hn1⟩ := eventually_atTop.mp (all_finite_sourceStage_eventually c M hM pole z hz hT hell)
  refine ⟨r0,max n0 n1,?_⟩
  intro r hr n hn d kind
  have hs := hn1 n ((le_max_right _ _).trans hn)
  rw [actionResidualLp,dif_pos hs]
  have hAE := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ₀
    (⟨actionResidual c M hM pole z hz hT hell (shellIndices r) n σ
      (generator c hη M hM hS geo d kind),
      actionResidual_continuous c M hM pole z hz hT hell (shellIndices r) n hs σ _⟩ : C(A₀,K M hM))
  have hbound : ∀ᵐ a ∂μ₀,
      ‖(ContinuousMap.toLp 2 μ₀ ℂ
        (⟨actionResidual c M hM pole z hz hT hell (shellIndices r) n σ
          (generator c hη M hM hS geo d kind),
          actionResidual_continuous c M hM pole z hz hT hell (shellIndices r) n hs σ _⟩ : C(A₀,K M hM))) a‖ ≤ e/2 := by
    filter_upwards [hAE] with a ha
    rw [ha]
    exact (hpoint r hr n ((le_max_left _ _).trans hn) d kind a).le
  have hnorm := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ e/2) hbound
  have heq : ‖ContinuousMap.toLp 2 μ₀ ℂ
      (⟨actionResidual c M hM pole z hz hT hell (shellIndices r) n σ
        (generator c hη M hM hS geo d kind),
        actionResidual_continuous c M hM pole z hz hT hell (shellIndices r) n hs σ _⟩ : C(A₀,K M hM))‖ ≤ e/2 := by
    simpa (config := {congrConsts := false}) only [probability_mass_nnreal,NNReal.coe_one,Real.one_rpow,one_mul] using hnorm
  exact heq.trans_lt (by linarith only [he])

/-- Actual accepted W multiplication leaves the full residual norm unchanged. -/
theorem physical_actionResidual_norm (I : Finset ℕ) (n : ℕ) (σ : Coeff c hη ℂ) (X : Generator c hη) :
    ‖(ActualFiniteHilbertComparison.fullMultiplication c M hM pole z hz hT hell).symm
      (actionResidualLp c M hM pole z hz hT hell I n σ X)‖ =
      ‖actionResidualLp c M hM pole z hz hT hell I n σ X‖ :=
  LinearIsometryEquiv.norm_map _ _
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualJointActionResidual

end


/- Frozen input: ActualFixedDomainLimit.lean -/

/-! P6586 SOURCE ONLY. Full-vector physical norm and fixed ORIGINAL domain
vector return. Finite native value space is NEVER imposed. W is the accepted
actual multiplication unitary, used through its existing norm equality. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Uniformity BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFixedDomainLimit
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualFiniteL2Constraints ActualFiniteProfileDomainReturn ActualFullVectorErrorBound
open ActualFiniteHilbertComparison C2D3CompletedFieldReturn


section GenericFiniteLift
variable {Tg lg eg : ℝ} (cg : Cutoff Tg lg) (hg : 0<eg)
local notation "Ag" => Coefficients cg modes eg
local notation "μg" => ActualCoefficientBrick.actualCoefficientMeasure cg modes eg
local instance genericCoefficientCompact : CompactSpace Ag :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact cg modes)
local instance genericCoefficientSecondCountable : SecondCountableTopology Ag :=
  TopologicalSpace.secondCountableTopology_induced Ag (ℕ → ℝ) Subtype.val
local instance genericExponent : Fact (1≤(2:ENNReal)) := ⟨by norm_num⟩

private def coefficientRestrictionMap (I : Finset ℕ) : C(Ag,Ag) :=
  ⟨restrictCoefficient cg modes hg I,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases hj : j∈I
    · simpa (config := {congrConsts := false}) only [restrictCoefficient,if_pos hj] using (continuous_apply j).comp continuous_subtype_val
    · simpa (config := {congrConsts := false}) only [restrictCoefficient,if_neg hj] using
        (continuous_const : Continuous (fun _ : Ag => (0:ℝ)))⟩

variable (Vg : Type*) [NormedAddCommGroup Vg] [NormedSpace ℂ Vg] [CompleteSpace Vg]
local instance genericRealSpace : NormedSpace ℝ Vg := NormedSpace.complexToReal

/-- One independently proved finite-lift identity for every native value
space. Its physical specialization below supplies the original target. -/
private theorem finite_profile_lift_generic [IsProbabilityMeasure μg]
    (I : Finset ℕ) (σ : Coeff cg hg Vg) :
    bareLift cg hg Vg I (evaluate cg hg Vg I (pullbackProfile cg hg Vg I σ)).val =
      ContinuousMap.toLp 2 μg ℂ ((continuousEvaluation cg hg Vg σ).comp
        (coefficientRestrictionMap cg hg I)) := by
  apply Lp.ext
  filter_upwards [bareLift_ae cg hg Vg I
    (evaluate cg hg Vg I (pullbackProfile cg hg Vg I σ)).val,
    (restrict_measurePreserving cg hg I).quasiMeasurePreserving.ae
      (pullback_evaluation_ae cg hg Vg I σ),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μg
      ((continuousEvaluation cg hg Vg σ).comp (coefficientRestrictionMap cg hg I))]
      with a h1 h2 h3
  have hc : finiteCoefficientMap I (S cg modes hg a) =
      FiniteConstraintBox.coordinates (ActualFiniteL2Constraints.radius cg (epsilon:=eg) I)
        (restrict cg I a) := by
    rw [← ActualFiniteL2Constraints.coordinates_extend cg hg I (restrict cg I a),extend_restrict]
    funext j
    change coefficient (modes j.val) (S cg modes hg a) =
      coefficient (modes j.val) (S cg modes hg (restrictCoefficient cg modes hg I a))
    rw [coefficient_extract,coefficient_extract,restrictCoefficient_apply,if_pos j.property]
  have hbase : ActualRegulatorCylinder.synthesis I
      (FiniteConstraintBox.coordinates (ActualFiniteL2Constraints.radius cg (epsilon:=eg) I)
        (restrict cg I a)) = S cg modes hg (restrictCoefficient cg modes hg I a) := by
    rw [← hc,ActualRegulatorCylinder.synthesis_coordinates,finiteProjection_S]
  have hvalue : value cg hg Vg σ (ActualRegulatorCylinder.synthesis I
      (FiniteConstraintBox.coordinates (ActualFiniteL2Constraints.radius cg (epsilon:=eg) I)
        (restrict cg I a))) =
      (continuousEvaluation cg hg Vg σ) (coefficientRestrictionMap cg hg I a) := by
    rw [continuousEvaluation_apply]
    exact congrArg (value cg hg Vg σ) hbase
  exact h1.trans (h2.trans (hvalue.trans h3.symm))

end GenericFiniteLift

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "K₀" => K M hM
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η
local instance physicalCoefficientSecondCountable : SecondCountableTopology A₀ :=
  TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
local instance actualFiniteMarginalProbability (I : Finset ℕ) :
    IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=η) I) :=
  FiniteConstraintBox.measure_probability (ActualFiniteL2Constraints.radius c (epsilon:=η) I)
    (ActualFiniteL2Constraints.radius_pos c hη I)
local instance coefficientProbability : IsProbabilityMeasure μ₀ :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes η hη
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance coefficientUniform : UniformSpace A₀ := by
  delta Coefficients
  infer_instance
local instance coefficientSecondCountable : SecondCountableTopology A₀ := by
  exact TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
private abbrev nativeGroup : NormedAddCommGroup K₀ := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ K₀ := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ K₀ :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace K₀ := inferInstance
attribute [local instance] nativeComplete
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

/-- SAME W_I as P6580, followed by SAME covariant comparison. -/
def physicalError (I : Finset ℕ) (X Y Z : Generator c hη) (σ : Coeff c hη K₀) : Lp K₀ 2 μ₀ :=
  covariantLift c M hM pole z hz hT hell I
    ((finiteMultiplication c M hM pole z hz hT hell I).symm
      (positiveError c hη K₀ I X Y Z σ))

theorem physicalError_norm (I : Finset ℕ) (X Y Z : Generator c hη) (σ : Coeff c hη K₀) :
    ‖physicalError c M hM pole z hz hT hell I X Y Z σ‖ =
      ‖positiveError c hη K₀ I X Y Z σ‖ := by
  rw [physicalError,covariantLift_norm,LinearIsometryEquiv.norm_map]

/-- This is the actual original W*D0 vector represented by σ. -/
def physicalLimit (σ : Coeff c hη K₀) : Lp K₀ 2 μ₀ :=
  (fullMultiplication c M hM pole z hz hT hell).symm (evaluation c hη K₀ σ)

/-- Actual finite common-domain vector (before W_I*) at full value space K. -/
def finitePhysicalState (I : Finset ℕ) (σ : Coeff c hη K₀) : Lp K₀ 2 (measure c (epsilon:=η) I) :=
  (finiteMultiplication c M hM pole z hz hT hell I).symm
    (evaluate c hη K₀ I (pullbackProfile c hη K₀ I σ)).val

private def coefficientRestriction (I : Finset ℕ) : C(A₀,A₀) :=
  coefficientRestrictionMap c hη I

def restrictionMap (r : ℕ) : C(A₀,A₀) :=
  coefficientRestriction c M hM pole z hz hT hell (shellIndices r)

/-- Exact source-side interpretation of the actual finite common-domain
vector; finiteRestriction stays on the SAME original brick. -/
theorem finite_profile_lift (I : Finset ℕ) (σ : Coeff c hη K₀) :
    bareLift c hη K₀ I (evaluate c hη K₀ I (pullbackProfile c hη K₀ I σ)).val =
      ContinuousMap.toLp 2 μ₀ ℂ
        ((continuousEvaluation c hη K₀ σ).comp
          (coefficientRestriction c M hM pole z hz hT hell I)) := by
  exact finite_profile_lift_generic c hη K₀ I σ


/-- Uniform restriction convergence is consumed for the actual continuous
fixed σ, with no higher universal order than σ's original finite grammar. -/
theorem original_fixed_vector_limit (σ : Coeff c hη K₀) :
    Tendsto (fun r : ℕ => covariantLift c M hM pole z hz hT hell (shellIndices r)
      (finitePhysicalState c M hM pole z hz hT hell (shellIndices r) σ))
      atTop (𝓝 (physicalLimit c M hM pole z hz hT hell σ)) := by
  have hu : TendstoUniformly
      (fun r (a : A₀) => continuousEvaluation c hη K₀ σ (restrictionMap c M hM pole z hz hT hell r a))
      (continuousEvaluation c hη K₀ σ) atTop :=
    (CompactSpace.uniformContinuous_of_continuous (continuousEvaluation c hη K₀ σ).continuous).comp_tendstoUniformly
      (ActualBareNativeReadout.shell_restriction_uniform c M hM pole z hz hT hell)
  have hC : Tendsto (fun r : ℕ => (continuousEvaluation c hη K₀ σ).comp
      (restrictionMap c M hM pole z hz hT hell r)) atTop (𝓝 (continuousEvaluation c hη K₀ σ)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr hu
  have hLp := ((ContinuousMap.toLp 2 μ₀ ℂ).continuous.tendsto _).comp hC
  have hW := ((fullMultiplication c M hM pole z hz hT hell).symm.continuous.tendsto _).comp hLp
  have heq (r : ℕ) :
      covariantLift c M hM pole z hz hT hell (shellIndices r)
        (finitePhysicalState c M hM pole z hz hT hell (shellIndices r) σ) =
      (fullMultiplication c M hM pole z hz hT hell).symm
        (ContinuousMap.toLp 2 μ₀ ℂ ((continuousEvaluation c hη K₀ σ).comp
          (restrictionMap c M hM pole z hz hT hell r))) := by
    dsimp only [covariantLift,finitePhysicalState,LinearIsometry.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry]
    apply congrArg (fun ψ : Lp K₀ 2 μ₀ =>
      (fullMultiplication c M hM pole z hz hT hell).symm ψ)
    have hcancel := congrArg
      (fun ψ : Lp K₀ 2 (measure c (epsilon:=η) (shellIndices r)) =>
        bareLift c hη K₀ (shellIndices r) ψ)
      ((finiteMultiplication c M hM pole z hz hT hell (shellIndices r)).apply_symm_apply
        (evaluate c hη K₀ (shellIndices r) (pullbackProfile c hη K₀ (shellIndices r) σ)).val)
    exact hcancel.trans (finite_profile_lift c M hM pole z hz hT hell (shellIndices r) σ)
  exact hW.congr' (Eventually.of_forall (fun r => (heq r).symm))

/-- All THREE actual physical operator-error vectors. The middle component
has the ORIGINAL mixed sign; it is not silently changed to the positive pair. -/
def originalThreeErrors {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη K₀) (d e : BoundedSmearingJets.Smearing S0 A) (r : ℕ) :
    Fin 3 → Lp K₀ 2 μ₀ :=
  let I := shellIndices r
  let GN := ActualConstraintBrackets.ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell d.lapse d.lapse_smooth (d.lapse_support.trans hS)
  let G_L := ActualConstraintBrackets.ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell e.lapse e.lapse_smooth (e.lapse_support.trans hS)
  let GY := ActualConstraintBrackets.ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell d.shift d.shift_smooth (d.shift_support.trans hS)
  let GZ := ActualConstraintBrackets.ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell e.shift e.shift_smooth (e.shift_support.trans hS)
  let GB := ActualConstraintBrackets.ActualPeriodicBracketReturn.betaG c M hM pole z hz hT hell d.lapse e.lapse d.lapse_smooth e.lapse_smooth (d.lapse_support.trans hS) (e.lapse_support.trans hS)
  let GYN := ActualConstraintBrackets.ActualPeriodicBracketReturn.normalG c M hM pole z hz hT hell
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.actLapse d.lapse d.shift)
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.actLapse_smooth _ _ d.lapse_smooth d.shift_smooth)
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.actLapse_support _ _ (d.shift_support.trans hS))
  let GYZ := ActualConstraintBrackets.ActualPeriodicBracketReturn.shiftG c M hM pole z hz hT hell
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.sourceLie d.shift e.shift)
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.sourceLie_smooth _ _ d.shift_smooth e.shift_smooth)
    (ActualConstraintBrackets.ActualPeriodicBracketReturn.sourceLie_support _ _ (d.shift_support.trans hS) (e.shift_support.trans hS))
  ![physicalError c M hM pole z hz hT hell I GN G_L GB σ,
    -physicalError c M hM pole z hz hT hell I GY GN GYN σ,
    physicalError c M hM pole z hz hT hell I GY GZ GYZ σ]

/-- Direct ACTUAL all3 full-native norm rate. This consumes the derived family
bound, discharges Common admission, and loses NOTHING in W or the L2 lift. -/
theorem original_three_physical_rate {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη K₀) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : BoundedSmearingJets.Smearing S0 A,
      ∀ r : ℕ, ∀ j : Fin 3,
      ‖originalThreeErrors c M hM pole z hz hT hell hS A σ d e r j‖ ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨C,hC,h⟩ := original_three_full_norm_bound c K₀ M hM pole z hz hT hell hS A σ q
  refine ⟨C,hC,?_⟩
  intro d e r j
  have hh := h d e r
  fin_cases j
  · simpa (config := {congrConsts := false}) [originalThreeErrors,physicalError_norm] using hh.1
  · simpa (config := {congrConsts := false}) [originalThreeErrors,physicalError_norm] using hh.2.1
  · simpa (config := {congrConsts := false}) [originalThreeErrors,physicalError_norm] using hh.2.2

/-- ONE tail before every bounded smearing, every component and every later
r. This also holds on every independent r,n rectangle since the actual
fixed-σ finite K-valued error has no sampler dependence. -/
theorem original_three_physical_vanishes {S0 : Set ActualSmoothFiniteJetDomain.SmoothTangent.Source}
    (hS : S0 ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) (A : ℕ → ℝ)
    (σ : Coeff c hη K₀) (e0 : ℝ) (he0 : 0 < e0) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∀ d e : BoundedSmearingJets.Smearing S0 A, ∀ j : Fin 3,
      ‖originalThreeErrors c M hM pole z hz hT hell hS A σ d e r j‖ < e0 := by
  obtain ⟨C,hC,h⟩ := original_three_physical_rate c M hM pole z hz hT hell hS A σ 1
  obtain ⟨r0,hr0⟩ := eventually_atTop.mp (ActualJointActionResidual.shell_decay_eventually C e0 he0)
  refine ⟨r0,?_⟩
  intro r hr d e j
  have hp := h d e r j
  rw [pow_one] at hp
  exact hp.trans_lt (hr0 r hr)

/-- Bare original readouts are I tensor O. This return does not replace O by
W*OW, nor infer an operator-norm statement from strong convergence. -/
theorem original_fixed_vector_bare_readout (σ : Coeff c hη K₀) (O : K₀ →L[ℂ] K₀) :
    Tendsto (fun r => ActualBareNativeReadout.bareExpectation c M hM pole z hz hT hell O
      (covariantLift c M hM pole z hz hT hell (shellIndices r)
        (finitePhysicalState c M hM pole z hz hT hell (shellIndices r) σ)))
      atTop (𝓝 (ActualBareNativeReadout.bareExpectation c M hM pole z hz hT hell O
        (physicalLimit c M hM pole z hz hT hell σ))) := by
  have h := original_fixed_vector_limit c M hM pole z hz hT hell σ
  have hc := readout_continuous
    (ActualBareNativeReadout.bareExpectation c M hM pole z hz hT hell O) ‖O‖
    (fun ψ φ => ActualBareNativeReadout.bareExpectation_error c M hM pole z hz hT hell O ψ φ)
  exact (hc.tendsto _).comp h
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFixedDomainLimit

end


/- Frozen input: ActualBareJointReadout.lean -/

/-! P6586 SOURCE ONLY. TWO DISTINCT bare-native preparation returns:
(1) sampled Q times the actual finite Source ket converges to W(a)^*v;
(2) covariantly compared original physical product preparations converge to v.
Readouts remain I tensor O in both returns. Early sampler stages are zero
only for totalization; all claims use the earned common chart/good-stage tail. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Uniformity BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualBareJointReadout
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualFiniteProfileAdmission ActualFinitePhysicalReturn ActualFiniteHilbertComparison
open ActualBareNativeReadout ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open C2D3CompletedFieldReturn ActualNativeVolumeFirstDerivative

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "K₀" => K M hM
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η
local instance physicalCoefficientSecondCountable : SecondCountableTopology A₀ :=
  TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
local instance actualFiniteMarginalProbability (I : Finset ℕ) :
    IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=η) I) :=
  FiniteConstraintBox.measure_probability (ActualFiniteL2Constraints.radius c (epsilon:=η) I)
    (ActualFiniteL2Constraints.radius_pos c hη I)
local instance coefficientProbability : IsProbabilityMeasure μ₀ :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes η hη
local notation "W₀" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W c M hM pole z hz hT hell
local notation "v∞" => limitVector M hM z hz
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)
local instance coefficientUniform : UniformSpace A₀ := by
  delta Coefficients
  infer_instance
local instance coefficientSecondCountable : SecondCountableTopology A₀ := by
  exact TopologicalSpace.secondCountableTopology_induced A₀ (ℕ → ℝ) Subtype.val
private abbrev nativeGroup : NormedAddCommGroup K₀ := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ K₀ := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ K₀ :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace K₀ := inferInstance
attribute [local instance] nativeComplete
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

def Stage (n : ℕ) : Prop := ∀ (I : Finset ℕ) (a : A₀),
  parameter c M hM pole z hz hT hell I a ∈ sourceStage c (labels I) M hM pole z hz n

/-- Literal existing finitePhysicalLp with χ=1 times the ACTUAL unit finiteKet.
This is already a nonzero common-domain example; no sharp ket derivative is used. -/
def sampledState (r n : ℕ) : Lp K₀ 2 μ₀ :=
  if hn : Stage c M hM pole z hz hT hell n then
    bareLift c hη K₀ (shellIndices r)
      (finitePhysicalLp c M hM pole z hz hT hell (shellIndices r) n hn
        (fun _ => finiteKet M hM z hz n) Set.univ isOpen_univ
        contDiff_const.contDiffOn (fun _ => Set.mem_univ _))
  else 0

def sampledLimit : Lp K₀ 2 μ₀ :=
  ContinuousMap.toLp 2 μ₀ ℂ
    ⟨fun a => (W₀ a).symm v∞,
      ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_orbit_continuous
        c M hM pole z hz hT hell v∞⟩

private theorem parameter_restrict (I : Finset ℕ) (a : A₀) :
    parameter c M hM pole z hz hT hell I (restrictCoefficient c modes hη I a) =
      parameter c M hM pole z hz hT hell I a := by
  funext j
  change (if ((Fintype.equivFin I).symm j).val ∈ I then a.val ((Fintype.equivFin I).symm j).val else 0) = _
  rw [if_pos ((Fintype.equivFin I).symm j).property]
  rfl

private theorem Qat_restrict (I : Finset ℕ) (n : ℕ)
    (hn : Stage c M hM pole z hz hT hell n) (a : A₀)
    (w : EuclideanSpace ℂ (FiniteSource M hM n)) :
    Qat c M hM pole z hz hT hell I n hn (restrictCoefficient c modes hη I a) w =
      Qat c M hM pole z hz hT hell I n hn a w := by
  let B := {b : Fin (Fintype.card I) → ℝ // b ∈ sourceStage c (labels I) M hM pole z hz n}
  let f : B → K₀ := fun b => ActualSampledConstraintReturn.Qvalue M hM pole c (labels I) z hz n b.val
    b.property.1.1 b.property.2.2.1 b.property.2.2.2 w
  have hb : (⟨parameter c M hM pole z hz hT hell I (restrictCoefficient c modes hη I a),
      hn I (restrictCoefficient c modes hη I a)⟩ : B) =
      ⟨parameter c M hM pole z hz hT hell I a,hn I a⟩ :=
    Subtype.ext (parameter_restrict c M hM pole z hz hT hell I a)
  have hf := congrArg f hb
  simpa (config := {congrConsts := false}) only [f,Qat,ActualSampledConstraintReturn.Qvalue,LinearIsometry.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry] using hf

/-- Bare lifting is distinguished from the covariant comparison. This is
precisely the actual sampled physical native preparation, AE on the original
coefficient probability space. -/
theorem sampledState_ae (r n : ℕ) (hn : Stage c M hM pole z hz hT hell n) :
    sampledState c M hM pole z hz hT hell r n =ᵐ[μ₀]
      fun a => Qat c M hM pole z hz hT hell (shellIndices r) n hn a (finiteKet M hM z hz n) := by
  trace "P6684_SAMPLED_AE_ENTER"
  rw [sampledState,dif_pos hn]
  trace "P6684_SAMPLED_AE_AFTER_EXPOSE"
  filter_upwards [bareLift_ae c hη K₀ (shellIndices r) _,
    (restrict_measurePreserving c hη (shellIndices r)).quasiMeasurePreserving.ae
      (finitePhysicalLp_actual c M hM pole z hz hT hell (shellIndices r) n hn
        (fun _ => finiteKet M hM z hz n) Set.univ isOpen_univ
        contDiff_const.contDiffOn (fun _ => Set.mem_univ _))] with a h1 h2
  trace "P6684_SAMPLED_AE_BEFORE_RETURN"
  have hbase := extend_restrict c hη (shellIndices r) a
  have hQ := congrArg (fun a' : A₀ =>
    Qat c M hM pole z hz hT hell (shellIndices r) n hn a' (finiteKet M hM z hz n)) hbase
  exact (h1.trans h2).trans (hQ.trans
    (Qat_restrict c M hM pole z hz hT hell (shellIndices r) n hn a (finiteKet M hM z hz n)))

/-- Actual source value tail, not an assumed sampler error sequence. -/
theorem actual_source_value_tail (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ I : Finset ℕ, ∀ a : A₀,
      ‖actualFiniteSourceRelative M hM pole c (labels I) z hz n
        (parameter c M hM pole z hz hT hell I a)-ContinuousLinearMap.id ℂ _‖ < δ := by
  filter_upwards [ActualChosenSourceTail.finite_source_uniform_C1 c M hM pole z hz hT hell 0 le_rfl δ hδ] with n hn
  intro I a
  let p : DirectionalParameter c (1/2) 0 :=
    ⟨Fintype.card I,labels I,parameter c M hM pole z hz hT hell I a,
      parameter_admissible c M hM pole z hz hT hell I a,0,by intro x hx; simp (config := {congrConsts := false})⟩
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt
    (hn p ⟨restrictCoefficient c modes hη I a,parameter_direction c M hM pole z hz hT hell I a⟩)

/-- Full L2 sampled-source/native convergence on an INDEPENDENT rectangle
r≥r0,n≥n0. The original native preparation and the adjoint W shell tail both
remain in the proof, along with the actual recovered-source matrix error. -/
theorem sampled_full_norm_joint (e : ℝ) (he : 0 < e) :
    ∃ r0 n0 : ℕ, ∀ r ≥ r0, ∀ n ≥ n0,
      ‖sampledState c M hM pole z hz hT hell r n-sampledLimit c M hM pole z hz hT hell‖ < e := by
  let δ := e/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hprep := Metric.tendsto_nhds.mp (commonVector_tendsto M hM z hz) δ hδ
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp
    ((all_finite_sourceStage_eventually c M hM pole z hz hT hell).and
      ((actual_source_value_tail c M hM pole z hz hT hell δ hδ).and
        ((C2D3DistributedField.goodStage_eventually M hM z hz).and hprep)))
  obtain ⟨r0,hr0⟩ := eventually_atTop.mp (adjoint_shell_tail c M hM pole z hz hT hell v∞ δ hδ)
  refine ⟨r0,n0,?_⟩
  intro r hr n hn
  obtain ⟨hstage,hR,hgood,hv⟩ := hn0 n hn
  have hAE := sampledState_ae c M hM pole z hz hT hell r n hstage
  have hlim := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ₀
    (⟨fun a => (W₀ a).symm v∞,
      ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_inverse_orbit_continuous
        c M hM pole z hz hT hell v∞⟩ : C(A₀,K₀))
  have hvn : ‖fieldIsometry M hM n (finiteKet M hM z hz n)-v∞‖ < δ := by
    rw [commonVector_isometry M hM z hz n]
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hv
  have hnorm : ‖sampledState c M hM pole z hz hT hell r n-
      sampledLimit c M hM pole z hz hT hell‖ ≤ 3*δ :=
    probability_three_term_bound μ₀
      (sampledState c M hM pole z hz hT hell r n)
      (sampledLimit c M hM pole z hz hT hell)
      (fun a => Qat c M hM pole z hz hT hell (shellIndices r) n hstage a
        (finiteKet M hM z hz n))
      (fun a => (W₀ a).symm v∞)
      (fun a => ‖actualFiniteSourceRelative M hM pole c (labels (shellIndices r)) z hz n
        (parameter c M hM pole z hz hT hell (shellIndices r) a)-
          ContinuousLinearMap.id ℂ _‖)
      (fun a => ‖(W₀ (restrictCoefficient c modes hη (shellIndices r) a)).symm v∞-
        (W₀ a).symm v∞‖)
      ‖finiteKet M hM z hz n‖
      ‖fieldIsometry M hM n (finiteKet M hM z hz n)-v∞‖ δ hδ.le
      (finiteKet_unit M hM z hz n hgood)
      (fun a => bare_native_pointwise_error c M hM pole z hz hT hell
        (shellIndices r) n hstage a (finiteKet M hM z hz n) v∞)
      hAE hlim (hR (shellIndices r)) hvn (hr0 r hr)
  exact hnorm.trans_lt (by dsimp [δ]; linarith)

/-- Strong full-vector return, with product atTop (all rectangle tails). -/
theorem sampled_joint_tendsto :
    Tendsto (fun p : ℕ × ℕ => sampledState c M hM pole z hz hT hell p.1 p.2)
      atTop (𝓝 (sampledLimit c M hM pole z hz hT hell)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨r0,n0,h⟩ := sampled_full_norm_joint c M hM pole z hz hT hell e he
  exact eventually_atTop.mpr ⟨(r0,n0),fun p hp => by
    rw [dist_eq_norm]
    exact h p.1 hp.1 p.2 hp.2⟩

/-- The SECOND return starts from the original PHYSICAL product vector v_n.
Its covariant comparison contains W(a)^* W(a_I), not the sampled Q state. -/
def physicalProduct (r n : ℕ) : Lp K₀ 2 μ₀ :=
  covariantLift c M hM pole z hz hT hell (shellIndices r)
    (ContinuousMap.toLp 2 (measure c (epsilon:=η) (shellIndices r)) ℂ
      (ContinuousMap.const _ (commonVector M hM z hz n)))

def productLimit : Lp K₀ 2 μ₀ :=
  ContinuousMap.toLp 2 μ₀ ℂ (ContinuousMap.const A₀ v∞)

theorem forward_shell_tail (v : K₀) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ∀ a : A₀,
      ‖W₀ (restrictCoefficient c modes hη (shellIndices r) a) v-W₀ a v‖ < δ := by
  exact compact_joint_orbit_tail
    (fun r a => restrictCoefficient c modes hη (shellIndices r) a)
    (shell_restriction_uniform c M hM pole z hz hT hell)
    (fun a x => W₀ a x)
    (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W_joint_continuous
      c M hM pole z hz hT hell) v δ hδ

set_option diagnostics true in
private theorem physicalProduct_ae (r n : ℕ) : physicalProduct c M hM pole z hz hT hell r n =ᵐ[μ₀]
      (fun a => (W₀ a).symm
        (W₀ (restrictCoefficient c modes hη (shellIndices r) a)
          (commonVector M hM z hz n))) := by
  trace "P6684_PHYSICAL_AE_BEGIN"
  have hAE := covariantLift_actual c M hM pole z hz hT hell (shellIndices r)
    (ContinuousMap.toLp 2 (measure c (epsilon:=η) (shellIndices r)) ℂ
      (ContinuousMap.const _ (commonVector M hM z hz n)))
  have hfinite := (restrict_measurePreserving c hη (shellIndices r)).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (measure c (epsilon:=η) (shellIndices r))
      (ContinuousMap.const _ (commonVector M hM z hz n)))
  filter_upwards [hAE,hfinite] with a ha hb
  exact ha.trans (congrArg (fun x : K₀ => (W₀ a).symm
    (W₀ (restrictCoefficient c modes hη (shellIndices r) a) x)) hb)

set_option diagnostics true in
/-- The actual original physical product preparation returns to its own bare
native limit. This uses forward strong W continuity at fixed v∞, never a
whole-unit-ball assertion or an operator-norm continuity statement. -/
theorem physicalProduct_joint_tendsto :
    Tendsto (fun p : ℕ × ℕ => physicalProduct c M hM pole z hz hT hell p.1 p.2)
      atTop (𝓝 (productLimit c M hM pole z hz hT hell)) := by
  trace "P6684_PHYSICAL_JOINT_APPLY"
  have hlim := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ₀ (ContinuousMap.const A₀ v∞)
  exact probability_isometry_product_tendsto μ₀
    (fun r n => physicalProduct c M hM pole z hz hT hell r n)
    (productLimit c M hM pole z hz hT hell)
    (fun a x => W₀ a x)
    (fun r a x => W₀ (restrictCoefficient c modes hη (shellIndices r) a) x)
    (fun a x => (W₀ a).symm x)
    (fun a x => (W₀ a).symm_apply_apply x)
    (fun a => (W₀ a).symm.isometry)
    (fun r a => (W₀ (restrictCoefficient c modes hη (shellIndices r) a)).isometry)
    (commonVector M hM z hz) v∞
    (physicalProduct_ae c M hM pole z hz hT hell) hlim
    (commonVector_tendsto M hM z hz)
    (forward_shell_tail c M hM pole z hz hT hell v∞)

/-- Both readout limits use the SAME bare I tensor O. Their limits are
different preparations, as required by the original source/native returns. -/
theorem both_bare_readouts (O : K₀ →L[ℂ] K₀) :
    Tendsto (fun p : ℕ × ℕ => bareExpectation c M hM pole z hz hT hell O
      (sampledState c M hM pole z hz hT hell p.1 p.2)) atTop
      (𝓝 (bareExpectation c M hM pole z hz hT hell O (sampledLimit c M hM pole z hz hT hell))) ∧
    Tendsto (fun p : ℕ × ℕ => bareExpectation c M hM pole z hz hT hell O
      (physicalProduct c M hM pole z hz hT hell p.1 p.2)) atTop
      (𝓝 (bareExpectation c M hM pole z hz hT hell O (productLimit c M hM pole z hz hT hell))) := by
  have h1 := sampled_joint_tendsto c M hM pole z hz hT hell
  have h2 := physicalProduct_joint_tendsto c M hM pole z hz hT hell
  have hc := readout_continuous
    (ActualBareNativeReadout.bareExpectation c M hM pole z hz hT hell O) ‖O‖
    (fun ψ φ => ActualBareNativeReadout.bareExpectation_error c M hM pole z hz hT hell O ψ φ)
  exact ⟨(hc.tendsto _).comp h1,(hc.tendsto _).comp h2⟩
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualBareJointReadout

end


/- Frozen input: ActualActionIdentity.lean -/

/-! P6586 SOURCE ONLY. Concrete final identification of the vanishing L2
residual with the actual computed-domain first-generator comparison. All
finite profile smoothness/admission is populated from the fixed original σ.
No desired estimate or response realizer is an input. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualActionIdentity
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.NullQuotient
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualRegulatorCylinder ActualFiniteProfileAdmission ActualFiniteProfileDomainReturn
open ActualFiniteActionComparison ActualJointActionResidual ActualFiniteSourceCore C2D3CompletedFieldReturn

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η

/-- Mere coordinate inverse, with no Fourier-prefix/shell identification. -/
def unindex (I : Finset ℕ) : (Fin (Fintype.card I) → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj ((Fintype.equivFin I) j))

private theorem unindex_reindex (I : Finset ℕ) (b : I → ℝ) : unindex I (reindex I b) = b := by
  funext j
  delta unindex reindex
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,Equiv.symm_apply_apply]

private theorem unindex_parameter (I : Finset ℕ) (a : A₀) :
    unindex I (parameter c M hM pole z hz hT hell I a) = finiteCoefficientMap I (S c modes hη a) := by
  rw [parameter_coordinates,unindex_reindex]

private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInner
private abbrev nativeComplex : NormedSpace ℂ (K M hM) :=
  (nativeInner M hM).toNormedSpace
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete

/-- Final actual identity consumed by the norm theorem. The existential
neighborhood is EARNED (not an unpaid gate), contains the WHOLE original box,
and changes neither Common.epsilon nor the coefficient-domain quantifier. -/
theorem original_packet_action_identity (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (σ : Coeff c hη ℂ) (X : Generator c hη) :
    let χ := fun p : Fin (Fintype.card I) → ℝ =>
      packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n) (unindex I p)
    ∃ Ω : Set (Fin (Fintype.card I) → ℝ), ∃ hΩ : IsOpen Ω,
      ∃ hχ : ContDiffOn ℝ ∞ χ Ω,
      ∃ haχ : ∀ a : A₀, parameter c M hM pole z hz hT hell I a ∈ Ω,
      ∀ a : A₀,
      let b := finiteCoefficientMap I (S c modes hη a)
      let R := relativeMatrix c M hM pole z hz I n
      let ψ := packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n)
      value c hη (K M hM)
        ((WeightedGenerator.single c hη X).deriveCoefficients c hη (K M hM)
          (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ))
        (S c modes hη a)-
      fieldIsometry M hM n (R b (fderiv ℝ ψ b (finiteVelocity c hη I X b))) =
        actionResidual c M hM pole z hz hT hell I n σ X a := by
  trace "P6684_ACTION_ENTER"
  dsimp only
  obtain ⟨U,hU,hbox,hφ⟩ := (pullbackProfile c hη ℂ I σ).property
  let Ω := unindex I ⁻¹' U
  have hΩ : IsOpen Ω := hU.preimage (unindex I).continuous
  have hχ : ContDiffOn ℝ ∞
      (fun p => packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n) (unindex I p)) Ω :=
    (hφ.smul_const (finiteKet M hM z hz n)).comp (unindex I).contDiff.contDiffOn (fun p hp => hp)
  have haχ (a : A₀) : parameter c M hM pole z hz hT hell I a ∈ Ω := by
    change unindex I (parameter c M hM pole z hz hT hell I a) ∈ U
    rw [unindex_parameter]
    exact hbox (original_coordinates_mem c hη I a)
  refine ⟨Ω,hΩ,hχ,haχ,?_⟩
  intro a
  trace "P6684_ACTION_BEFORE_COMPARISON"
  have h := actual_generator_comparison c M hM pole z hz hT hell I n hn X
    (fun p => packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n) (unindex I p))
    Ω hΩ hχ haχ a
  have heq : (fun b : I → ℝ => packetProfile c M hM pole z hz hT hell I n σ
      (finiteKet M hM z hz n) (unindex I (reindex I b))) =
      packetProfile c M hM pole z hz hT hell I n σ (finiteKet M hM z hz n) := by
    funext b
    rw [unindex_reindex]
  trace "P6684_ACTION_BEFORE_RETURN"
  dsimp only at h
  simp (config := {congrConsts := false}) only [unindex_reindex] at h
  exact h
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualActionIdentity

end


/- Frozen input: ActualFiniteAnomalyControl.lean -/

/-! P6588 SOURCE ONLY / UNCOMPILED. ROOT is sole compiler and integrator.
ONE actual sampler-only anomaly control: geometric shell0 is fixed.
All source fields, Fourier weights, constraints and Source test vectors are
actual original constructions. No anomaly/nonzero-moment premise is supplied.
P6581's six namespaces are retained under ActualConstraintBrackets.
The P6580/P6584 imports are source candidates pending ROOT integration. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteAnomalyControl
open ActualConstraintBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.ZeroCollar
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintAdmission.SpectralStages
open ActualSmoothConstraintAdmission.ReferenceGeometry
open ActualRegulatorCylinder ActualFiniteResponseBrackets ActualFiniteGraphConstraints
open ActualPeriodicBracketReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source

def e0 : Src := Pi.single 0 1

theorem openCube_subset_closedCube : openCube ⊆ closedCube := by
  intro x hx
  have hn : ‖x‖ < Real.pi := by
    simpa (config := {congrConsts := false}) only [openCube,Metric.mem_ball,dist_zero_right] using hx
  have hi (i : Fin 3) : |x i| ≤ Real.pi := by
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i)).trans hn.le
  exact ⟨fun i => (abs_le.mp (hi i)).1,fun i => (abs_le.mp (hi i)).2⟩

/-- Primitive smooth bump existence, earned in the original source space.
No Fourier moment or anomaly value occurs in its specification. -/
theorem bump_exists : ∃ f : Src → ℝ,
    tsupport f ⊆ openCube ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ f 0 = 1 := by
  have hn : Metric.ball (0 : Src) (Real.pi/2) ∈ 𝓝 (0 : Src) :=
    Metric.ball_mem_nhds _ (by positivity)
  obtain ⟨f,hs,hc,hf,_,h0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hn
  refine ⟨f,?_,hc,hf,h0⟩
  exact hs.trans (Metric.ball_subset_ball (by linarith [Real.pi_pos]))

def f : Src → ℝ := Classical.choose bump_exists

theorem f_support : tsupport f ⊆ openCube := (Classical.choose_spec bump_exists).1

theorem f_compact : HasCompactSupport f := (Classical.choose_spec bump_exists).2.1

theorem f_smooth : ContDiff ℝ ∞ f := (Classical.choose_spec bump_exists).2.2.1

@[simp] theorem f_zero : f 0 = 1 := (Classical.choose_spec bump_exists).2.2.2

def Y (x : Src) : Src := f x • e0
def Z (x : Src) : Src := (x 0*f x) • e0

theorem Y_smooth : ContDiff ℝ ∞ Y := f_smooth.smul contDiff_const

theorem Z_smooth : ContDiff ℝ ∞ Z :=
  ((contDiff_apply ℝ ℝ (0:Fin 3)).mul f_smooth).smul contDiff_const

theorem Y_support : tsupport Y ⊆ openCube :=
  (tsupport_smul_subset_left _ _).trans f_support

theorem Z_support : tsupport Z ⊆ openCube :=
  (tsupport_smul_subset_left _ _).trans (tsupport_mul_subset_right.trans f_support)

/-- Product rule earns the actual supported source bracket pointwise.
This removes the need for any integration-by-parts or second-derivative sign.
It uses P6581's actual sourceLie convention DZ[Y]-DY[Z]. -/
theorem sourceLie_value (x : Src) : sourceLie Y Z x = (f x)^2 • e0 := by
  have hf := (f_smooth.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt
  have hp := (ContinuousLinearMap.proj (0:Fin 3) : Src →L[ℝ] ℝ).hasFDerivAt (x:=x)
  have hy := hf.smul_const e0
  have hz0 := (hp.mul hf).smul_const e0
  have hz : HasFDerivAt (fun y : Src => (y 0*f y) • e0)
      (((ContinuousLinearMap.proj (0:Fin 3) : Src →L[ℝ] ℝ) x • fderiv ℝ f x +
        f x • (ContinuousLinearMap.proj (0:Fin 3) : Src →L[ℝ] ℝ)).smulRight e0) x := by
    simpa (config := {congrConsts := false}) only [Pi.mul_apply,ContinuousLinearMap.proj_apply] using hz0
  change fderiv ℝ (fun y : Src => (y 0*f y) • e0) x (f x • e0)-
    fderiv ℝ (fun y : Src => f y • e0) x ((x 0*f x) • e0) = _
  rw [hz.fderiv,hy.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,map_smul,
    Pi.smul_apply,e0,Pi.single_eq_same,smul_eq_mul]
  simp (config := {congrConsts := false}) only [smul_smul]
  rw [← sub_smul]
  congr 1
  ring

def moment : ℝ := ∫ x : Src, (f x)^2 ∂sourceMeasure

/-- The original unnormalized cube moment is derived strictly positive.
The sourceMeasure is not replaced by a probability or rational surrogate. -/
theorem moment_pos : 0 < moment := by
  have hc : Continuous (fun x : Src => (f x)^2) := f_smooth.continuous.pow 2
  have hk : HasCompactSupport (fun x : Src => (f x)^2) := by
    simpa (config := {congrConsts := false}) only [pow_two,Pi.mul_apply] using
      (f_compact.mul_right : HasCompactSupport (f*f))
  have hp : 0 < ∫ x : Src, (f x)^2 :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
      (fun x => sq_nonneg (f x)) (x:=0) (by simp (config := {congrConsts := false}))
  have he : (∫ x : Src, (f x)^2 ∂sourceMeasure) = ∫ x : Src, (f x)^2 := by
    rw [sourceMeasure_eq_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx0 : f x = 0 := by
      by_contra hn
      exact hx (openCube_subset_closedCube (f_support (subset_closure hn)))
    simp (config := {congrConsts := false}) only [hx0,zero_pow (by decide : (2:ℕ) ≠ 0)]
  unfold moment
  rw [he]
  exact hp

/-- Literal old constant X component; X is TX component1, not time. -/
def xMode : Mode := ⟨0,.cosine,1⟩

def jX : ℕ := realBasisEnumeration.symm ⟨xMode,Or.inl ⟨rfl,rfl⟩⟩

@[simp] theorem modes_jX : modes jX = xMode := by
  exact congrArg Subtype.val (realBasisEnumeration.apply_symm_apply _)

def I0 : Finset ℕ := shellIndices 0

theorem frequency_zero {j : ℕ} (hj : j ∈ I0) : (modes j).frequency = 0 := by
  have hn : frequencySize (modes j) = 0 := le_antisymm
    (by simpa (config := {congrConsts := false}) only [I0,Nat.cast_zero] using (mem_shellIndices j 0).mp hj)
    (norm_nonneg _)
  have he : (WithLp.toLp 2 (fun i : Fin 3 => ((modes j).frequency i : ℝ)) :
      EuclideanSpace ℝ (Fin 3)) = 0 := norm_eq_zero.mp hn
  funext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) he
  change ((modes j).frequency i : ℝ) = 0 at hi
  exact_mod_cast hi

theorem jX_mem : jX ∈ I0 := by
  rw [I0,mem_shellIndices,modes_jX]
  have hz : (WithLp.toLp 2 (fun i : Fin 3 => (xMode.frequency i : ℝ)) :
      EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    simp (config := {congrConsts := false}) [xMode]
  delta frequencySize
  rw [hz,norm_zero,Nat.cast_zero]

def kX : I0 := ⟨jX,jX_mem⟩

def C : ℝ := (Real.sqrt ((2*Real.pi)^3))⁻¹

theorem C_pos : 0 < C := by unfold C; positivity

@[simp] theorem scalarMode_xMode (x : Src) : scalarMode xMode x = C := by
  delta scalarMode xMode normalization phase C
  simp (config := {congrConsts := false})

/-- Every literal shell0 synthesis is spatially constant. -/
theorem synthesis_zeroShell_value (b : I0 → ℝ) (x y : Src) :
    (synthesis I0 b).val x = (synthesis I0 b).val y := by
  simp (config := {congrConsts := false}) only [synthesis_apply,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    txMode,txModeFunction]
  apply Finset.sum_congr rfl
  intro j _
  have hk := frequency_zero j.property
  have hs : scalarMode (modes j.val) x = scalarMode (modes j.val) y := by
    delta scalarMode phase
    cases hw : (modes j.val).wave <;>
      simp (config := {congrConsts := false}) only [scalarMode,hk,hw,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero]
  rw [hs]

theorem synthesis_zeroShell_fderiv (b : I0 → ℝ) (x : Src) :
    fderiv ℝ (synthesis I0 b).val x = 0 := by
  have he : (synthesis I0 b).val = fun _ => (synthesis I0 b).val (0:Src) :=
    funext (fun y => synthesis_zeroShell_value b y 0)
  rw [he]
  exact (hasFDerivAt_const ((synthesis I0 b).val (0 : Src)) x).fderiv

/-- Actual embedding frame on shell0. Native value translations remain,
but no spatial derivative depends on b. -/
theorem zeroShell_frame (T0 ell : ℝ) (b : I0 → ℝ) (x : Src) :
    (actualJet T0 ell (synthesis I0 b) x).2 = referenceDerivative ell := by
  have he : embedding T0 ell (synthesis I0 b) =
      fun y => reference T0 ell y+txToNative ((synthesis I0 b).val (0:Src)) := by
    funext y
    delta embedding
    rw [synthesis_zeroShell_value b y 0]
  change fderiv ℝ (embedding T0 ell (synthesis I0 b)) x = _
  rw [he]
  have hd := ((reference_smooth T0 ell).differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt.add_const
    (txToNative ((synthesis I0 b).val (0:Src)))
  exact hd.fderiv.trans (reference_fderiv T0 ell x)

/-- Exact seam-safe original cube value, not only open-cube equality. -/
theorem shift_zeroShell_value (T0 ell : ℝ) (b : I0 → ℝ)
    (A : Src → Src) (hA : ContDiff ℝ ∞ A) (hs : tsupport A ⊆ openCube)
    (x : Src) (hx : x ∈ closedCube) :
    (shiftField T0 ell A hA hs (synthesis I0 b)).val x =
      ![0,ell*A x 0,ell*A x 1,ell*A x 2] := by
  have hv := congrArg Prod.fst (periodize_jet_closedCube
    (rawShift T0 ell A (synthesis I0 b)) (rawShift_smooth T0 ell A hA _)
    ((rawShift_support T0 ell A _).trans hs) x hx)
  change periodize (rawShift T0 ell A (synthesis I0 b)) x = _
  dsimp only at hv
  rw [hv,rawShift,zeroShell_frame]
  change nativeToTX (txToNative (![0,ell*A x 0,ell*A x 1,ell*A x 2])) = _
  exact nativeToTX_txToNative _

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def shift (A : Src → Src) (hA : ContDiff ℝ ∞ A) (hs : tsupport A ⊆ openCube) :
    Generator c hepsilon := shiftGenerator c hepsilon A hA hs

/-- Literal coefficientExpression integral returns the actual shiftField
at arbitrary finite b. No coefficient brick premise or guessed field is used. -/
theorem finiteVelocity_shift (I : Finset ℕ) (A : Src → Src)
    (hA : ContDiff ℝ ∞ A) (hs : tsupport A ⊆ openCube) (b : I → ℝ) (j : I) :
    finiteVelocity c hepsilon I (shift c hepsilon A hA hs) b j =
      coefficient (modes j.val) (shiftField T0 ell A hA hs (synthesis I b)) := by
  unfold finiteVelocity
  change Eligible.eval c hepsilon (coefficientExpression c hepsilon
    (shift c hepsilon A hA hs) j.val) (synthesis I b) = _
  rw [coefficientExpression_density]
  change (∫ x : Cube, scalarMode (modes j.val) x.val *
    ActualSmoothConstraintDomain.JointPeriodization.density (shiftDensity T0 ell A)
      (x.val,jetAt 1 (synthesis I b) x.val) (modes j.val).component ∂cubeMeasure) = _
  simp_rw (config := {congrConsts := false}) [← shift_density_actual T0 ell A hA hs (synthesis I b)]
  exact coefficient_cube j.val _

/-- The actual finite shift velocity is globally constant on shell0. -/
theorem zeroShell_velocity_constant (A : Src → Src) (hA : ContDiff ℝ ∞ A)
    (hs : tsupport A ⊆ openCube) (b d : I0 → ℝ) :
    finiteVelocity c hepsilon I0 (shift c hepsilon A hA hs) b =
      finiteVelocity c hepsilon I0 (shift c hepsilon A hA hs) d := by
  funext j
  rw [finiteVelocity_shift,finiteVelocity_shift]
  simp (config := {congrConsts := false}) only [coefficient,sourceMeasure_eq_restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem closedCube_compact.measurableSet] with x hx
  rw [shift_zeroShell_value T0 ell b A hA hs x hx,
    shift_zeroShell_value T0 ell d A hA hs x hx]

/-- Positive scalar anomaly coefficient, retaining the exact original
normalization and original unnormalized sourceMeasure. -/
def amplitude (ell : ℝ) : ℝ := ell*C*moment

theorem amplitude_pos (hell : 0 < ell) : 0 < amplitude ell :=
  mul_pos (mul_pos hell C_pos) moment_pos

/-- Earn the actual retained target coefficient from the actual source bracket.
This is the central scalar nonzero return, with no anomaly/moment premise. -/
theorem target_coordinate (b : I0 → ℝ) :
    finiteVelocity c hepsilon I0
      (shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
        (sourceLie_support Y Z Y_support Z_support)) b kX = amplitude ell := by
  rw [finiteVelocity_shift,coefficient]
  have he : (fun x : Src =>
      (shiftField T0 ell (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
        (sourceLie_support Y Z Y_support Z_support) (synthesis I0 b)).val x
        (modes kX.val).component * scalarMode (modes kX.val) x) =ᵐ[sourceMeasure]
      (fun x : Src => ell*C*(f x)^2) := by
    rw [sourceMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem closedCube_compact.measurableSet] with x hx
    rw [shift_zeroShell_value T0 ell b (sourceLie Y Z)
      (sourceLie_smooth Y Z Y_smooth Z_smooth) (sourceLie_support Y Z Y_support Z_support) x hx]
    simp (config := {congrConsts := false}) only [kX,modes_jX,scalarMode_xMode,sourceLie_value]
    simp (config := {congrConsts := false}) only [xMode,Pi.smul_apply,e0,Pi.single_eq_same,smul_eq_mul,
      Matrix.cons_val_one,Matrix.cons_val_zero,mul_one]
    ring
  rw [integral_congr_ae he,integral_const_mul]
  rfl

section TestVector
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def profile (w : V) (b : I0 → ℝ) : V := b kX • w

theorem profile_smooth (w : V) : ContDiff ℝ ∞ (profile w) :=
  (contDiff_apply ℝ ℝ kX).smul contDiff_const

theorem profile_derivative (w : V) (b d : I0 → ℝ) :
    fderiv ℝ (profile w) b d = d kX • w := by
  rw [show fderiv ℝ (profile w) b =
      (ContinuousLinearMap.proj kX : (I0 → ℝ) →L[ℝ] ℝ).smulRight w from
    ((ContinuousLinearMap.proj kX : (I0 → ℝ) →L[ℝ] ℝ).hasFDerivAt.smul_const w).fderiv]
  rfl

theorem T_profile (A : Src → Src) (hA : ContDiff ℝ ∞ A)
    (hs : tsupport A ⊆ openCube) (w : V) (b : I0 → ℝ) :
    T c hepsilon I0 (shift c hepsilon A hA hs) (profile w) b =
      (finiteVelocity c hepsilon I0 (shift c hepsilon A hA hs) 0 kX) • w := by
  delta T
  rw [profile_derivative,zeroShell_velocity_constant c hepsilon A hA hs b 0]

/-- Actual finite graph commutator error on one concrete globally smooth
finite Source profile. V may be the literal Source, no scalar surrogate. -/
theorem actual_graph_error (w : V) (b : I0 → ℝ) :
    let GY := shift c hepsilon Y Y_smooth Y_support
    let GZ := shift c hepsilon Z Z_smooth Z_support
    let GB := shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
      (sourceLie_support Y Z Y_support Z_support)
    T c hepsilon I0 GY (T c hepsilon I0 GZ (profile w)) b-
      T c hepsilon I0 GZ (T c hepsilon I0 GY (profile w)) b+
      T c hepsilon I0 GB (profile w) b = amplitude ell • w := by
  dsimp only
  have hY : T c hepsilon I0 (shift c hepsilon Y Y_smooth Y_support) (profile w) =
      fun _ => finiteVelocity c hepsilon I0 (shift c hepsilon Y Y_smooth Y_support) 0 kX • w :=
    funext (T_profile c hepsilon Y Y_smooth Y_support w)
  have hZ : T c hepsilon I0 (shift c hepsilon Z Z_smooth Z_support) (profile w) =
      fun _ => finiteVelocity c hepsilon I0 (shift c hepsilon Z Z_smooth Z_support) 0 kX • w :=
    funext (T_profile c hepsilon Z Z_smooth Z_support w)
  rw [hY,hZ]
  delta T
  have hY0 : fderiv ℝ (fun _ : I0 → ℝ =>
      finiteVelocity c hepsilon I0 (shift c hepsilon Y Y_smooth Y_support) 0 kX • w) b = 0 :=
    (hasFDerivAt_const _ b).fderiv
  have hZ0 : fderiv ℝ (fun _ : I0 → ℝ =>
      finiteVelocity c hepsilon I0 (shift c hepsilon Z Z_smooth Z_support) 0 kX • w) b = 0 :=
    (hasFDerivAt_const _ b).fderiv
  rw [hY0,hZ0]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.zero_apply,sub_self,zero_add]
  rw [profile_derivative,target_coordinate]

theorem actual_graph_error_norm (hell : 0 < ell) (w : V) (hw : ‖w‖=1) (b : I0 → ℝ) :
    let GY := shift c hepsilon Y Y_smooth Y_support
    let GZ := shift c hepsilon Z Z_smooth Z_support
    let GB := shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
      (sourceLie_support Y Z Y_support Z_support)
    ‖T c hepsilon I0 GY (T c hepsilon I0 GZ (profile w)) b-
      T c hepsilon I0 GZ (T c hepsilon I0 GY (profile w)) b+
      T c hepsilon I0 GB (profile w) b‖ = amplitude ell := by
  dsimp only
  rw [actual_graph_error,norm_smul,hw,mul_one,Real.norm_eq_abs,
    abs_of_pos (amplitude_pos hell)]
end TestVector

/-- Immediate ORIGINAL finite Source test vector. Positivity uses the
accepted actual finiteKet normalization, preserving every finite label. -/
theorem actual_finiteSource_error_norm (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) (b : I0 → ℝ) :
    let w := C2D3CompletedFieldReturn.finiteKet M hM z hz n
    let GY := shift c hepsilon Y Y_smooth Y_support
    let GZ := shift c hepsilon Z Z_smooth Z_support
    let GB := shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
      (sourceLie_support Y Z Y_support Z_support)
    ‖T c hepsilon I0 GY (T c hepsilon I0 GZ (profile w)) b-
      T c hepsilon I0 GZ (T c hepsilon I0 GY (profile w)) b+
      T c hepsilon I0 GB (profile w) b‖ = amplitude ell := by
  exact actual_graph_error_norm c hepsilon hell _
    (C2D3CompletedFieldReturn.finiteKet_unit M hM z hz n hg) b

section ActualL2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩
local instance actualMeasure_probability :
    IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
  FiniteConstraintBox.measure_probability
    (ActualFiniteL2Constraints.radius c (epsilon:=epsilon) I0)
    (ActualFiniteL2Constraints.radius_pos c hepsilon I0)
local instance actualMeasure_finite :
    IsFiniteMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) := by
  letI : IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
    FiniteConstraintBox.measure_probability
      (ActualFiniteL2Constraints.radius c (epsilon:=epsilon) I0)
      (ActualFiniteL2Constraints.radius_pos c hepsilon I0)
  infer_instance

/-- The actual finite-box/common-domain profile; globally smooth, so
its neighborhood is univ and the original box is unchanged. -/
def smoothProfile (w : V) : ActualFiniteL2Constraints.SmoothProfile c (epsilon:=epsilon) V I0 :=
  ⟨profile w,⟨univ,isOpen_univ,subset_univ _,(profile_smooth w).contDiffOn⟩⟩

/-- Actual product of genuine common-domain operators, retaining every
Source component. Original D=-T makes this [D_Y,D_Z]-D_[Y,Z]. -/
def errorLp (w : V) : Lp V 2 (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
  (((opBracket
    (ActualFiniteL2Constraints.constraint c hepsilon V I0 (shift c hepsilon Y Y_smooth Y_support))
    (ActualFiniteL2Constraints.constraint c hepsilon V I0 (shift c hepsilon Z Z_smooth Z_support)))+
    ActualFiniteL2Constraints.constraint c hepsilon V I0
      (shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
        (sourceLie_support Y Z Y_support Z_support)))
    (ActualFiniteL2Constraints.evaluate c hepsilon V I0 (smoothProfile c w))).val

/-- No pointwise/a.e. ambiguity: the actual finite L2 bracket error is
the constant positive-amplitude vector in the original finite probability. -/
theorem actual_L2_error (w : V) :
  letI : IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
    FiniteConstraintBox.measure_probability
      (ActualFiniteL2Constraints.radius c (epsilon:=epsilon) I0)
      (ActualFiniteL2Constraints.radius_pos c hepsilon I0);
    errorLp c hepsilon w =
      Lp.const 2 (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) (amplitude ell • w) := by
  letI : IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
    FiniteConstraintBox.measure_probability
      (ActualFiniteL2Constraints.radius c (epsilon:=epsilon) I0)
      (ActualFiniteL2Constraints.radius_pos c hepsilon I0)
  apply Lp.ext
  have he := ActualFiniteL2ErrorReturn.positive_error_ae c hepsilon V I0
    (shift c hepsilon Y Y_smooth Y_support) (shift c hepsilon Z Z_smooth Z_support)
    (shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
      (sourceLie_support Y Z Y_support Z_support)) (smoothProfile c w)
  filter_upwards [he,Lp.coeFn_const (p := (2:ENNReal))
    (μ := ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) (c := amplitude ell • w)] with b hb hc
  rw [hc]
  exact hb.trans (actual_graph_error c hepsilon w _)

theorem actual_L2_error_norm (hell : 0 < ell) (w : V) (hw : ‖w‖=1) :
    ‖errorLp c hepsilon w‖ = amplitude ell := by
  letI : IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) :=
    FiniteConstraintBox.measure_probability
      (ActualFiniteL2Constraints.radius c (epsilon:=epsilon) I0)
      (ActualFiniteL2Constraints.radius_pos c hepsilon I0)
  rw [actual_L2_error,Lp.norm_const' (p := (2:ENNReal))
    (μ := ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I0) (c := amplitude ell • w)
    (by norm_num : (2:ENNReal) ≠ 0) (by norm_num : (2:ENNReal) ≠ ⊤)]
  simp (config := {congrConsts := false}) only [measureReal_univ_eq_one,Real.one_rpow,mul_one,norm_smul,hw,
    Real.norm_eq_abs,abs_of_pos (amplitude_pos hell)]
end ActualL2

/-- Entire original Source finiteKet family in actual common-domain L2.
The lower bound is independent of n; only the original C2D3DistributedField.goodStage is used. -/
theorem actual_finiteSource_L2_error_norm (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) :
    ‖errorLp c hepsilon (C2D3CompletedFieldReturn.finiteKet M hM z hz n)‖ = amplitude ell := by
  exact actual_L2_error_norm c hepsilon hell _
    (C2D3CompletedFieldReturn.finiteKet_unit M hM z hz n hg)

/-- Nonzero in the original quotient Hilbert carrier, not merely at
one coefficient point or in one scalar readout. -/
theorem actual_finiteSource_L2_error_ne_zero (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) :
    errorLp c hepsilon (C2D3CompletedFieldReturn.finiteKet M hM z hz n) ≠ 0 := by
  intro hzero
  have hn := actual_finiteSource_L2_error_norm c hepsilon hell M hM z hz n hg
  rw [hzero,norm_zero] at hn
  exact (ne_of_gt (amplitude_pos hell)) hn.symm

/-- The actual C2D3DistributedField.goodStage sampler tail cannot make the frozen-shell
anomaly vanish. This leaves cofinal geometric-shell refinement untouched. -/
theorem sampler_only_not_vanish (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ¬ Tendsto (fun n : ℕ =>
      ‖errorLp c hepsilon (C2D3CompletedFieldReturn.finiteKet M hM z hz n)‖) atTop (𝓝 0) := by
  intro hlim
  have he : (fun n : ℕ =>
      ‖errorLp c hepsilon (C2D3CompletedFieldReturn.finiteKet M hM z hz n)‖)
      =ᶠ[atTop] (fun _ => amplitude ell) := by
    filter_upwards [C2D3DistributedField.goodStage_eventually M hM z hz] with n hn
    exact actual_finiteSource_L2_error_norm c hepsilon hell M hM z hz n hn
  have hconst : Tendsto (fun _ : ℕ => amplitude ell) atTop (𝓝 0) := hlim.congr' he
  have heq : amplitude ell = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact (ne_of_gt (amplitude_pos hell)) heq

/-- Immediate original native isometry return, no component readout and
no sampler-cardinality loss. P6580 Qat_full_error_norm additionally returns
the same equality through the sampled physical source/native map. -/
theorem actual_native_error_norm (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) :
    ‖C2D3CompletedFieldReturn.fieldIsometry M hM n
      (amplitude ell • C2D3CompletedFieldReturn.finiteKet M hM z hz n)‖ = amplitude ell := by
  rw [LinearIsometry.norm_map,norm_smul,
    C2D3CompletedFieldReturn.finiteKet_unit M hM z hz n hg,mul_one,
    Real.norm_eq_abs,abs_of_pos (amplitude_pos hell)]

/- Every statement in this file is SOURCE ONLY and uncompiled. In particular
P6580/P6584 dependencies are pending ROOT qualification; no Lean receipt is
claimed. The actual physical Q and covariant-L2 isometry compositions are
spelled out in DERIVATION §4. No original promotion and no foreclosure of
joint cofinal(r,n) refinement follows. -/
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteAnomalyControl
end



/- Frozen input: ActualFiniteSiteL2Domain.lean -/

/-! P6584 SOURCE ONLY. Literal site-encoder naturality now on ACTUAL
finite Source/site L2 domains. The full site domain is dense; the encoded
Source subspace is preserved without claiming it fills the whole site
Hilbert space. ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteSiteL2Domain
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.NullQuotient
open ActualFiniteL2Constraints FiniteConstraintBox FiniteConstraintDomain
open ActualFiniteSiteConstraints C2D3CompletedFieldReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (M : ℝ) (hM : 0 < M) (n : ℕ)
local notation "Srcₙ" => EuclideanSpace ℂ (FiniteSource M hM n)
local notation "Siteₙ" => ActualFiniteSiteConstraints.Site M hM n
private abbrev sourceGroup : NormedAddCommGroup Srcₙ := inferInstance
attribute [local instance] sourceGroup
private abbrev sourceComplex : NormedSpace ℂ Srcₙ := inferInstance
attribute [local instance] sourceComplex
private abbrev sourceComplete : CompleteSpace Srcₙ := inferInstance
attribute [local instance] sourceComplete
private abbrev siteGroup : NormedAddCommGroup Siteₙ := inferInstance
attribute [local instance] siteGroup
private abbrev siteComplex : NormedSpace ℂ Siteₙ := inferInstance
attribute [local instance] siteComplex
private abbrev siteComplete : CompleteSpace Siteₙ := inferInstance
attribute [local instance] siteComplete
local instance exponent : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩

def siteProfile (I : Finset ℕ) (χ : SmoothProfile c (epsilon := epsilon) Srcₙ I) : SmoothProfile c (epsilon := epsilon) Siteₙ I :=
  ⟨fun b => siteMap M hM n (χ.val b),
    χ.property.clm ((siteMap M hM n).restrictScalars ℝ)⟩

theorem site_evaluation (I : Finset ℕ) (χ : SmoothProfile c (epsilon := epsilon) Srcₙ I) :
    (evaluate c hepsilon Siteₙ I (siteProfile c M hM n I χ)).val =
      (siteMap M hM n).compLp (evaluate c hepsilon Srcₙ I χ).val := by
  apply Lp.ext
  filter_upwards [FiniteConstraintDomain.evaluation_ae (radius c (epsilon := epsilon) I) (radius_pos c hepsilon I) ℂ Siteₙ
      (siteProfile c M hM n I χ),
    (siteMap M hM n).coeFn_compLp (evaluate c hepsilon Srcₙ I χ).val,
    FiniteConstraintDomain.evaluation_ae (radius c (epsilon := epsilon) I) (radius_pos c hepsilon I) ℂ Srcₙ χ] with b h1 h2 h3
  have h1' : (evaluate c hepsilon Siteₙ I (siteProfile c M hM n I χ)).val b =
      (siteProfile c M hM n I χ).val (coordinates (radius c (epsilon := epsilon) I) b) := h1
  have h3' : (evaluate c hepsilon Srcₙ I χ).val b =
      χ.val (coordinates (radius c (epsilon := epsilon) I) b) := h3
  rw [h1',h2,h3']
  rfl

def siteDomainMap (I : Finset ℕ) :
    commonDomain c hepsilon Srcₙ I →ₗ[ℂ] commonDomain c hepsilon Siteₙ I :=
  (((siteMap M hM n).compLpL 2 (ActualFiniteHilbertComparison.measure c (epsilon:=epsilon) I)).toLinearMap.comp
    (commonDomain c hepsilon Srcₙ I).subtype).codRestrict (commonDomain c hepsilon Siteₙ I) (by
      intro d
      obtain ⟨χ,hχ⟩ := d.property
      change (siteMap M hM n).compLp d.val ∈ _
      refine ⟨siteProfile c M hM n I χ,?_⟩
      exact (site_evaluation c hepsilon M hM n I χ).trans
        (congrArg (fun u : Hilbert c (epsilon := epsilon) Srcₙ I => (siteMap M hM n).compLp u) hχ))

theorem siteDomainMap_evaluation (I : Finset ℕ) (χ : SmoothProfile c (epsilon := epsilon) Srcₙ I) :
    siteDomainMap c hepsilon M hM n I (evaluate c hepsilon Srcₙ I χ) =
      evaluate c hepsilon Siteₙ I (siteProfile c M hM n I χ) := by
  apply Subtype.ext
  exact (site_evaluation c hepsilon M hM n I χ).symm

/-- Genuine operator intertwining, retaining literal placement and every
old Sample/zero-weight label. No pointwise function is substituted for an
L2 class and no native sharp vector is differentiated. -/
theorem site_constraint_naturality (I : Finset ℕ) (X : Generator c hepsilon) :
    (siteDomainMap c hepsilon M hM n I).comp (constraint c hepsilon Srcₙ I X) =
      (constraint c hepsilon Siteₙ I X).comp (siteDomainMap c hepsilon M hM n I) := by
  apply LinearMap.ext
  intro d
  obtain ⟨χ,hχ⟩ := d.property
  have hd : d = evaluate c hepsilon Srcₙ I χ := Subtype.ext hχ.symm
  subst d
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,siteDomainMap_evaluation]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(siteMap M hM n).coeFn_compLp
      (constraint c hepsilon Srcₙ I X (evaluate c hepsilon Srcₙ I χ)).val,
    constraint_ae c hepsilon Srcₙ I X χ,
    constraint_ae c hepsilon Siteₙ I X (siteProfile c M hM n I χ)] with b h1 h2 h3
  change (siteMap M hM n).compLp
      (constraint c hepsilon Srcₙ I X (evaluate c hepsilon Srcₙ I χ)).val b = _
  rw [h1,h2,h3]
  exact (ActualFiniteSiteConstraints.site_constraint_naturality M hM n c hepsilon I X χ.val _
    ((χ.property.contDiffAt (coordinates_mem (radius c (epsilon := epsilon) I) b)).differentiableAt (by simp (config := {congrConsts := false})))).symm

theorem actual_site_domain_dense (I : Finset ℕ) :
    Dense ((commonDomain c hepsilon Siteₙ I).carrier : Set (Hilbert c (epsilon := epsilon) Siteₙ I)) :=
  commonDomain_dense c hepsilon Siteₙ I

/-- The encoded actual finiteKet profile belongs to the site common domain. -/
theorem actual_siteKet_domain (I : Finset ℕ) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) :
    (evaluate c hepsilon Siteₙ I
      (siteProfile c M hM n I
        ⟨fun _ => finiteKet M hM z hz n,NearSmooth.const _⟩)).val ∈
      commonDomain c hepsilon Siteₙ I := (evaluate c hepsilon Siteₙ I _).property
end SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn.ActualFiniteSiteL2Domain
end




end
