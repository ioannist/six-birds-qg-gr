import SixBirdsQGGR.Continuum.ActualNativeFirstJetDerivatives
import SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fin.VecNotation



/-!
P6554, original V2.C3.BRACKETS: actual periodic smooth tangent and finite jets.
SOURCE ONLY: no Lean/lake/compiler was invoked by this lane.

This file constructs the FULL smooth periodic submodule, an all-derivative
initial topology, and genuine CLM finite-jet maps. It also constructs every
actual source Fourier direction in this submodule and proves the exact native
finite-alphabet compatibility. No norm is installed on the tangent.

The ALL-ORDER Fourier approximation and brick homeomorphism are proved in
DERIVATIONativeCutoffFourierPerturbation.md; their Lean mechanization is NOT claimed in this file. In
particular there is no assumed Dense field, axiom, sorry, Ck surrogate, or
claim that these source-only declarations discharge C3.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

abbrev Source := NativeCutoffFourierPerturbation.Source
abbrev TX := NativeCutoffFourierPerturbation.TXCoordinates
abbrev Cube := NativeCutoffFourierPerturbation.closedCube

instance cubeCompactSpace : CompactSpace Cube :=
  isCompact_iff_compactSpace.mp NativeCutoffFourierPerturbation.closedCube_compact

/-- Period is 2*pi in EACH source coordinate, not period one. -/
def latticeShift (z : Fin 3 → ℤ) : Source := fun i => (z i : ℝ) * (2 * Real.pi)

def IsPeriodic (f : Source → TX) : Prop :=
  ∀ (z : Fin 3 → ℤ) (x : Source), f (x + latticeShift z) = f x

/-- Every smooth periodic field, with no restriction on coefficient decay. -/
def smoothPeriodic : Submodule ℝ (Source → TX) where
  carrier := {f | ContDiff ℝ ∞ f ∧ IsPeriodic f}
  zero_mem' := ⟨contDiff_const, by intro z x; rfl⟩
  add_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    refine ⟨hf.add hg, ?_⟩
    intro z x
    change f (x + latticeShift z) + g (x + latticeShift z) = f x + g x
    rw [pf z x, pg z x]
  smul_mem' := by
    rintro a f ⟨hf, pf⟩
    refine ⟨contDiff_const.smul hf, ?_⟩
    intro z x
    change a • f (x + latticeShift z) = a • f x
    rw [pf z x]

abbrev F := smoothPeriodic
abbrev Tensor (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => Source) TX
abbrev JetTower := ∀ n : ℕ, C(Cube, Tensor n)

theorem smooth (u : F) : ContDiff ℝ ∞ u.val := u.property.1
theorem periodic (u : F) : IsPeriodic u.val := u.property.2

/-- Actual n-th derivative, uniformly observed on the ENTIRE closed cube. -/
def derivativeOnCube (n : ℕ) (u : F) : C(Cube, Tensor n) :=
  ⟨fun x => iteratedFDeriv ℝ n u.val x.val,
    ((smooth u).continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val⟩

def derivativeLinear (n : ℕ) : F →ₗ[ℝ] C(Cube, Tensor n) where
  toFun := derivativeOnCube n
  map_add' u v := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_add_apply
      (((smooth u).of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      (((smooth v).of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  map_smul' a u := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_const_smul_apply
      (((smooth u).of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)

def allDerivativesLinear : F →ₗ[ℝ] JetTower := LinearMap.pi derivativeLinear

/-- Initial topology of ALL actual compact derivative observations.
Its finite basic neighborhoods are precisely finite-order C^s neighborhoods.
This definition does not mention Fourier modes or force their density. -/
instance smoothTopology : TopologicalSpace F :=
  TopologicalSpace.induced allDerivativesLinear inferInstance

instance smoothContinuousAdd : ContinuousAdd F :=
  continuousAdd_induced allDerivativesLinear

instance smoothContinuousSMul : ContinuousSMul ℝ F :=
  continuousSMul_induced allDerivativesLinear

instance smoothContinuousNeg : ContinuousNeg F := ⟨by
  have h : Continuous (fun x : F => (-1 : ℝ) • x) :=
    (continuous_const : Continuous (fun _ : F => (-1 : ℝ))).smul continuous_id
  exact h.congr (fun x => neg_one_smul ℝ x)⟩

instance smoothTopologicalAddGroup : IsTopologicalAddGroup F where
  toContinuousAdd := smoothContinuousAdd
  toContinuousNeg := smoothContinuousNeg

theorem allDerivatives_continuous : Continuous allDerivativesLinear :=
  continuous_induced_dom

/-- One CLM construction valid for EVERY derivative order on the NONNORMED F. -/
def derivativeCLM (n : ℕ) : F →L[ℝ] C(Cube, Tensor n) :=
  ⟨derivativeLinear n, (continuous_apply n).comp allDerivatives_continuous⟩

abbrev FiniteJet (m : ℕ) := ∀ i : Fin (m + 1), Tensor i.val

/-- Assemble finitely many continuous derivative maps pointwise. -/
def assembleLinear (m : ℕ) :
    (∀ i : Fin (m + 1), C(Cube, Tensor i.val)) →ₗ[ℝ] C(Cube, FiniteJet m) where
  toFun a := ContinuousMap.pi a
  map_add' a b := by ext x i; rfl
  map_smul' c a := by ext x i; rfl

def assembleCLM (m : ℕ) :
    (∀ i : Fin (m + 1), C(Cube, Tensor i.val)) →L[ℝ] C(Cube, FiniteJet m) := by
  have hbound : ∀ a : (∀ i : Fin (m+1), C(Cube, Tensor i.val)),
      ‖assembleLinear m a‖ ≤ (1 : ℝ) * ‖a‖ := by
    intro a
    rw [one_mul]
    apply (ContinuousMap.norm_le (assembleLinear m a) (norm_nonneg a)).mpr
    intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro i
    exact ((a i).norm_coe_le_norm x).trans (norm_le_pi_norm a i)
  exact LinearMap.mkContinuous
    (E := ∀ i : Fin (m+1), C(Cube, Tensor i.val))
    (F := C(Cube, FiniteJet m)) (assembleLinear m) 1 hbound

/-- Genuine finite-jet CLM, with EVERY derivative through order m retained. -/
def J (m : ℕ) : F →L[ℝ] C(Cube, FiniteJet m) :=
  (assembleCLM m).comp (ContinuousLinearMap.pi fun i : Fin (m + 1) => derivativeCLM i.val)

@[simp] theorem J_apply (m : ℕ) (u : F) (x : Cube) (i : Fin (m + 1)) :
    J m u x i = iteratedFDeriv ℝ i.val u.val x.val := rfl

theorem J_continuous (m : ℕ) : Continuous (J m) := (J m).continuous

/-- Exact 2*pi lattice phase shift. -/
theorem phase_lattice (k z : Fin 3 → ℤ) (x : Source) :
    NativeCutoffFourierPerturbation.phase k (x + latticeShift z) =
      NativeCutoffFourierPerturbation.phase k x + ((∑ i, k i * z i : ℤ) : ℝ) * (2 * Real.pi) := by
  change (∑ i, (k i : ℝ) * (x i + (z i : ℝ) * (2 * Real.pi))) =
    (∑ i, (k i : ℝ) * x i) + ((∑ i, k i * z i : ℤ) : ℝ) * (2 * Real.pi)
  simp (config := {congrConsts := false}) only [mul_add, Finset.sum_add_distrib,
    Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem scalarMode_periodic (m : NativeCutoffFourierPerturbation.Mode) (z : Fin 3 → ℤ) (x : Source) :
    NativeCutoffFourierPerturbation.scalarMode m (x + latticeShift z) = NativeCutoffFourierPerturbation.scalarMode m x := by
  cases hw : m.wave <;>
    simp (config := {congrConsts := false}) only [NativeCutoffFourierPerturbation.scalarMode, hw, phase_lattice, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

def txModeFunction (m : NativeCutoffFourierPerturbation.Mode) (x : Source) : TX :=
  NativeCutoffFourierPerturbation.scalarMode m x • (Pi.single m.component (1 : ℝ) : TX)

theorem txMode_smooth (m : NativeCutoffFourierPerturbation.Mode) : ContDiff ℝ ∞ (txModeFunction m) :=
  (NativeCutoffFourierPerturbation.scalarMode_smooth m).smul contDiff_const

/-- Every actual source mode is an element of the retained FULL tangent.
Redundant labels are allowed here, just as in the checked constructor. -/
def txMode (m : NativeCutoffFourierPerturbation.Mode) : F :=
  ⟨txModeFunction m, txMode_smooth m, by
    intro z x
    unfold txModeFunction
    rw [scalarMode_periodic]⟩

/-- Nonredundant half lattice: first nonzero coordinate is positive. -/
def PositiveHalf (k : Fin 3 → ℤ) : Prop :=
  0 < k 0 ∨ (k 0 = 0 ∧ 0 < k 1) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ 0 < k 2)

/-- Constants only use cosine; nonzero frequencies use the positive half.
DERIVATIONativeCutoffFourierPerturbation.md gives a concrete complete shell enumeration of this subtype. -/
def CanonicalMode (m : NativeCutoffFourierPerturbation.Mode) : Prop :=
  (m.frequency = 0 ∧ m.wave = .cosine) ∨ PositiveHalf m.frequency

abbrev RealBasisLabel := {m : NativeCutoffFourierPerturbation.Mode // CanonicalMode m}

def finiteDirection {I : Type*} [Fintype I] (m : I → NativeCutoffFourierPerturbation.Mode) (a : I → ℝ) : F :=
  ∑ i, a i • txMode (m i)

@[simp] theorem finiteDirection_apply {I : Type*} [Fintype I]
    (m : I → NativeCutoffFourierPerturbation.Mode) (a : I → ℝ) (x : Source) :
    (finiteDirection m a).val x = NativeCutoffFourierPerturbation.oldFourierDisplacement m a x := by
  simp (config := {congrConsts := false}) only [finiteDirection, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, txMode, txModeFunction, NativeCutoffFourierPerturbation.oldFourierDisplacement, smul_smul]

/-- Actual native extension, with its FOUR-dimensional cutoff and fixed B. -/
def extendNative {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (u : F)
    (z : C2GlobalSphere.StereoCoordinates) : C2GlobalSphere.StereoCoordinates :=
  c.chi z • NativeCutoffFourierPerturbation.txToNative (u.val (NativeCutoffFourierPerturbation.spatial ell z))

theorem extendNative_smooth {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (u : F) :
    ContDiff ℝ ∞ (extendNative c u) :=
  c.smooth.smul (NativeCutoffFourierPerturbation.txToNative.contDiff.comp
    ((smooth u).comp (NativeCutoffFourierPerturbation.spatial_smooth ell)))

theorem extendNative_tsupport {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (u : F) :
    tsupport (extendNative c u) ⊆ tsupport c.chi :=
  tsupport_smul_subset_left _ _

theorem extendNative_compact {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (u : F) :
    HasCompactSupport (extendNative c u) :=
  c.compact.of_isClosed_subset isClosed_closure (extendNative_tsupport c u)

theorem finiteDirection_native {I : Type*} [Fintype I] {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (m : I → NativeCutoffFourierPerturbation.Mode) (a : I → ℝ)
    (z : C2GlobalSphere.StereoCoordinates) :
    extendNative c (finiteDirection m a) z = NativeCutoffFourierPerturbation.displacement c m a z := by
  simp (config := {congrConsts := false}) only [extendNative, finiteDirection_apply, NativeCutoffFourierPerturbation.oldFourierDisplacement,
    NativeCutoffFourierPerturbation.displacement, NativeCutoffFourierPerturbation.modeVector, NativeCutoffFourierPerturbation.nativeBasis, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ring

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end


/-!
P6553 / V2.C3.BRACKETS. SOURCE ONLY; no compiler in this lane.
F below has NO NormedAddCommGroup/NormedSpace assumption. A genuine CLM J
maps F to continuous finite-jet profiles. The integral differential is built
as a bounded pointwise integral functional, NOT as a Bochner integral of
evaluation_b in the normed dual of C(B,Z). Such evaluations need not be
operator-norm measurable. Only finite-dimensional parameter families use
the operator-valued parametric-integral API. ROOT owns qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Classical BigOperators

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Primitive

variable {B Y Z V P : Type*}
variable [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
variable [MeasurableSpace B] [BorelSpace B]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

section WeightedIntegral
variable (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)

include hw in
theorem weighted_profile_integrable (f : C(B,V)) :
    Integrable (fun b => w b • f b) μ := by
  exact hw.smul_bdd ‖f‖ f.continuous.aestronglyMeasurable
    (ae_of_all _ (fun b => f.norm_coe_le_norm b))

include hw in
theorem weighted_integral_bound (f : C(B,V)) :
    ‖∫ b, w b • f b ∂μ‖ ≤ (∫ b, ‖w b‖ ∂μ) * ‖f‖ := by
  calc
    _ ≤ ∫ b, ‖w b • f b‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, ‖w b‖ * ‖f‖ ∂μ := by
      apply integral_mono_ae (weighted_profile_integrable μ w hw f).norm
        (hw.norm.mul_const ‖f‖)
      exact ae_of_all _ (fun b => by
        change ‖w b • f b‖ ≤ ‖w b‖ * ‖f‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm b) (norm_nonneg _))
    _ = _ := integral_mul_const _ _

def weightedIntegralLinear : C(B,V) →ₗ[ℝ] V where
  toFun f := ∫ b, w b • f b ∂μ
  map_add' f h := by
    simp (config := {congrConsts := false}) only [ContinuousMap.add_apply, smul_add]
    exact integral_add (weighted_profile_integrable μ w hw f)
      (weighted_profile_integrable μ w hw h)
  map_smul' a f := by
    change (∫ b, w b • (a • f b) ∂μ) = a • ∫ b, w b • f b ∂μ
    have heq : (fun b => w b • (a • f b)) = (fun b => a • (w b • f b)) := by
      funext b
      exact smul_comm _ _ _
    rw [heq]
    exact integral_smul a _

/-- Integrate V-valued PROFILES; no integral of dual evaluation functionals. -/
def weightedIntegralCLM : C(B,V) →L[ℝ] V :=
  (weightedIntegralLinear μ w hw).mkContinuous (∫ b, ‖w b‖ ∂μ)
    (weighted_integral_bound μ w hw)

theorem weightedIntegralCLM_apply (f : C(B,V)) :
    weightedIntegralCLM μ w hw f = ∫ b, w b • f b ∂μ := rfl

end WeightedIntegral

/-- Pointwise contraction by one continuous finite-jet coefficient field. -/
def pointwiseApply (A : C(B,Z →L[ℝ] V)) : C(B,Z) →L[ℝ] C(B,V) := by
  let L : C(B,Z) →ₗ[ℝ] C(B,V) :=
    { toFun := fun f => ⟨fun b => A b (f b), A.continuous.clm_apply f.continuous⟩
      map_add' := by intro f h; apply ContinuousMap.ext; intro b; exact map_add (A b) _ _
      map_smul' := by intro a f; apply ContinuousMap.ext; intro b; exact map_smul (A b) a _ }
  have hbound : ∀ f : C(B,Z), ‖L f‖ ≤ ‖A‖ * ‖f‖ := by
    intro f
    apply (ContinuousMap.norm_le (L f) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mpr
    intro b
    exact ((A b).le_opNorm (f b)).trans
      (mul_le_mul (A.norm_coe_le_norm b) (f.norm_coe_le_norm b)
        (norm_nonneg _) (norm_nonneg _))
  exact L.mkContinuous ‖A‖ hbound

/-- The genuine normed-profile differential, constructed from an independently
known continuous coefficient field and the L1 weight. -/
def profileDifferential (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (A : C(B,Z →L[ℝ] V)) : C(B,Z) →L[ℝ] V :=
  (weightedIntegralCLM μ w hw).comp (pointwiseApply A)

theorem profileDifferential_apply (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (A : C(B,Z →L[ℝ] V)) (f : C(B,Z)) :
    profileDifferential μ w hw A f = ∫ b, w b • A b (f b) ∂μ := rfl

def zInsertion : Z →L[ℝ] (Y × Z) :=
  (0 : Z →L[ℝ] Y).prod (ContinuousLinearMap.id ℝ Z)

def graph (base : C(B,Y)) (q : C(B,Z)) : B → Y × Z :=
  fun b => (base b,q b)

theorem graph_continuous (base : C(B,Y)) (q : C(B,Z)) :
    Continuous (graph base q) := base.continuous.prodMk q.continuous

/-- The required compact tube is DERIVED from the open density locus. -/
theorem compact_profile_tube (base : C(B,Y)) (q0 : C(B,Z))
    (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hadmit : ∀ b, graph base q0 b ∈ Ω) :
    ∃ δ > 0, ∃ T : Set (Y × Z), IsCompact T ∧ T ⊆ Ω ∧
      (∀ b, graph base q0 b ∈ T) ∧
      ∀ q : C(B,Z), ‖q-q0‖ < δ → ∀ b, graph base q b ∈ T := by
  let S := Set.range (graph base q0)
  have hS : IsCompact S := isCompact_range (graph_continuous base q0)
  have hSO : S ⊆ Ω := by rintro _ ⟨b,rfl⟩; exact hadmit b
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_cthickening_subset_open hΩ hSO
  refine ⟨δ,hδ,Metric.cthickening δ S,hS.cthickening,hδO,?_,?_⟩
  · intro b
    exact Metric.self_subset_cthickening S ⟨b,rfl⟩
  · intro q hq b
    apply Metric.mem_cthickening_of_dist_le (graph base q b) (graph base q0 b) δ S
      ⟨b,rfl⟩
    have hp : dist (q b) (q0 b) ≤ ‖q-q0‖ := by
      simpa (config := {congrConsts := false}) only [dist_eq_norm, ContinuousMap.sub_apply] using
        (q-q0).norm_coe_le_norm b
    change max (dist (base b) (base b)) (dist (q b) (q0 b)) ≤ δ
    rw [dist_self, max_eq_right (dist_nonneg : 0 ≤ dist (q b) (q0 b))]
    exact hp.trans hq.le

def densityDerivativeProfile (base : C(B,Y)) (q0 : C(B,Z))
    (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (hadmit : ∀ b, graph base q0 b ∈ Ω) :
    C(B,Z →L[ℝ] V) where
  toFun b := (fderiv ℝ g (graph base q0 b)).comp (zInsertion (Y:=Y) (Z:=Z))
  continuous_toFun := by
    have hd := hg.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))
    have hc : Continuous (fun b => fderiv ℝ g (graph base q0 b)) := by
      apply continuous_iff_continuousAt.mpr
      intro b
      exact (hd.continuousAt (hΩ.mem_nhds (hadmit b))).comp
        (graph_continuous base q0).continuousAt
    exact hc.clm_comp continuous_const

section FiniteFamily
variable (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
variable (base : C(B,Y)) (q0 : C(B,Z)) (L : P →L[ℝ] C(B,Z))
variable (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
variable (hg : ContDiffOn ℝ ∞ g Ω) (hadmit : ∀ b, graph base q0 b ∈ Ω)

def familyInsertion (base : C(B,Y)) (L : P →L[ℝ] C(B,Z)) (b : B) :
    P →L[ℝ] (Y × Z) :=
  (0 : P →L[ℝ] Y).prod ((ContinuousMap.evalCLM ℝ b).comp L)

theorem familyInsertion_continuous :
    Continuous (familyInsertion base L) := by
  apply continuous_clm_apply.mpr
  intro p
  exact continuous_const.prodMk (L p).continuous

theorem familyInsertion_norm (b : B) : ‖familyInsertion base L b‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro p
  change ‖((0 : Y),(L p) b)‖ ≤ ‖L‖ * ‖p‖
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ((L p).norm_coe_le_norm b).trans (L.le_opNorm p)

def familyFunction (p : P) : V :=
  ∫ b, w b • g (graph base (q0+L p) b) ∂μ

def familyIntegrandDerivative (p : P) (b : B) : P →L[ℝ] V :=
  w b • (fderiv ℝ g (graph base (q0+L p) b)).comp (familyInsertion base L b)

include hw hΩ hg hadmit in
/-- ONE finite-dimensional-family law. No derivative/integral identity is an
input. All derivative bounds and the common admissible neighborhood are
earned from compactness and smoothness on the OPEN locus. -/
theorem family_hasFDerivAt :
    HasFDerivAt (familyFunction μ w base q0 L g)
      (∫ b, familyIntegrandDerivative w base q0 L g 0 b ∂μ) 0 := by
  obtain ⟨δ,hδ,T,hT,hTO,hq0,hqt⟩ := compact_profile_tube base q0 Ω hΩ hadmit
  have hd : ContinuousOn (fderiv ℝ g) T :=
    (hg.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).mono hTO
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn hd
  let C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hbound : ∀ z ∈ T, ‖fderiv ℝ g z‖ ≤ C0 :=
    fun z hz => (hC z hz).trans (le_max_left _ _)
  let s : Set P := {p | ‖L p‖ < δ}
  have hs : s ∈ 𝓝 (0 : P) := by
    apply (isOpen_lt L.continuous.norm continuous_const).mem_nhds
    change ‖L (0 : P)‖ < δ
    simpa (config := {congrConsts := false}) only [map_zero, norm_zero] using hδ
  have hmem : ∀ p ∈ s, ∀ b, graph base (q0+L p) b ∈ T := by
    intro p hp
    apply hqt (q0+L p)
    simpa (config := {congrConsts := false}) only [add_sub_cancel_left] using hp
  have hcontinuous (p : P) (hp : p ∈ s) :
      Continuous (fun b => g (graph base (q0+L p) b)) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact ((hg.contDiffAt (hΩ.mem_nhds (hTO (hmem p hp b)))).continuousAt).comp
      (graph_continuous base (q0+L p)).continuousAt
  have hderivcontinuous (p : P) (hp : p ∈ s) :
      Continuous (fun b => (fderiv ℝ g (graph base (q0+L p) b)).comp
        (familyInsertion base L b)) := by
    have hc : Continuous (fun b => fderiv ℝ g (graph base (q0+L p) b)) := by
      apply continuous_iff_continuousAt.mpr
      intro b
      exact ((hg.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).continuousAt
        (hΩ.mem_nhds (hTO (hmem p hp b)))).comp
          (graph_continuous base (q0+L p)).continuousAt
    exact hc.clm_comp (familyInsertion_continuous base L)
  have h0 : (0 : P) ∈ s := mem_of_mem_nhds hs
  have hbaseint : Integrable (fun b => w b • g (graph base (q0+L 0) b)) μ := by
    let f : C(B,V) := ⟨_,hcontinuous 0 h0⟩
    exact weighted_profile_integrable μ w hw f
  have hdmeas : AEStronglyMeasurable (familyIntegrandDerivative w base q0 L g 0) μ :=
    hw.aestronglyMeasurable.smul (hderivcontinuous 0 h0).aestronglyMeasurable
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (F' := familyIntegrandDerivative w base q0 L g)
    (bound := fun b => ‖w b‖ * (C0 * ‖L‖))
  · filter_upwards [hs] with p hp
    exact hw.aestronglyMeasurable.smul (hcontinuous p hp).aestronglyMeasurable
  · exact hbaseint
  · exact hdmeas
  · exact ae_of_all _ (fun b p hp => by
      rw [familyIntegrandDerivative, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ g (graph base (q0+L p) b)).opNorm_comp_le _).trans
          (mul_le_mul (hbound _ (hmem p hp b)) (familyInsertion_norm base L b)
            (norm_nonneg _) hC0)) (norm_nonneg _))
  · exact hw.norm.mul_const _
  · exact ae_of_all _ (fun b p hp => by
      have hin : HasFDerivAt (fun t : P => graph base (q0+L t) b)
          (familyInsertion base L b) p := by
        exact (hasFDerivAt_const (base b) p).prodMk
          ((((ContinuousMap.evalCLM ℝ b).comp L).hasFDerivAt).const_add (q0 b))
      have hout : HasFDerivAt g (fderiv ℝ g (graph base (q0+L p) b))
          (graph base (q0+L p) b) :=
        ((hg.contDiffAt (hΩ.mem_nhds (hTO (hmem p hp b)))).differentiableAt
          (by simp (config := {congrConsts := false}))).hasFDerivAt
      exact (hout.comp p hin).const_smul (w b))

include hΩ hg in
/-- One smooth-density derivative rule for every finite order. This keeps
the OPEN locus: totalized derivatives away from it are never assumed smooth. -/
theorem iterated_density_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n g) Ω := by
  intro p hp
  exact (((hg.contDiffAt (hΩ.mem_nhds hp)).iteratedFDeriv_right
    (show (∞ : WithTop ℕ∞) + n ≤ ∞ from WithTop.coe_le_coe.mpr le_top))).contDiffWithinAt

include hw hΩ hg hadmit in
/-- The SAME integral rule applies simultaneously to every iterated finite
jet density, with its multilinear finite-dimensional value carrier. -/
theorem all_orders_family_rule (n : ℕ) :
    HasFDerivAt (familyFunction μ w base q0 L (iteratedFDeriv ℝ n g))
      (∫ b, familyIntegrandDerivative w base q0 L (iteratedFDeriv ℝ n g) 0 b ∂μ) 0 := by
  let e : ContinuousMultilinearMap ℝ (fun _ : Fin n => Y × Z) V →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin n => Y × Z) V :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  letI : FiniteDimensional ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => Y × Z) V) :=
    FiniteDimensional.of_injective e ContinuousMultilinearMap.toMultilinearMap_injective
  exact family_hasFDerivAt μ w hw base q0 L (iteratedFDeriv ℝ n g) Ω hΩ
    (iterated_density_smooth g Ω hΩ hg n) hadmit

end FiniteFamily

section NonnormedTangent
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
variable (base : C(B,Y)) (b0 : C(B,Z)) (J : F →L[ℝ] C(B,Z))
variable (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
variable (hg : ContDiffOn ℝ ∞ g Ω)

def primitive (u : F) : V :=
  ∫ b, w b • g (graph base (b0+J u) b) ∂μ

def primitiveDifferential (u : F) (hadmit : ∀ b, graph base (b0+J u) b ∈ Ω) : F →L[ℝ] V :=
  (profileDifferential μ w hw
    (densityDerivativeProfile base (b0+J u) g Ω hΩ hg hadmit)).comp J

theorem primitiveDifferential_apply (u : F)
    (hadmit : ∀ b, graph base (b0+J u) b ∈ Ω) (h : F) :
    primitiveDifferential μ w hw base b0 J g Ω hΩ hg u hadmit h =
      ∫ b, w b • (fderiv ℝ g (graph base (b0+J u) b)) (0,(J h) b) ∂μ := rfl

/-- Actual line derivative along EVERY smooth tangent direction. F carries
only its real module and actual topology; it is never normed by this law. -/
theorem primitive_hasLineDerivAt (u h : F)
    (hadmit : ∀ b, graph base (b0+J u) b ∈ Ω) :
    HasLineDerivAt ℝ (primitive μ w base b0 J g)
      (primitiveDifferential μ w hw base b0 J g Ω hΩ hg u hadmit h) u h := by
  let L : ℝ →L[ℝ] C(B,Z) := (ContinuousLinearMap.id ℝ ℝ).smulRight (J h)
  have hf := family_hasFDerivAt μ w hw base (b0+J u) L g Ω hΩ hg hadmit
  have hd := hf.hasDerivAt
  have hint : Integrable (familyIntegrandDerivative w base (b0+J u) L g 0) μ := by
    have hc : Continuous (fun b =>
        (fderiv ℝ g (graph base (b0+J u) b)).comp (familyInsertion base L b)) := by
      have hc0 : Continuous (fun b => fderiv ℝ g (graph base (b0+J u) b)) := by
        apply continuous_iff_continuousAt.mpr
        intro b
        exact ((hg.continuousOn_fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).continuousAt
          (hΩ.mem_nhds (hadmit b))).comp
            (graph_continuous base (b0+J u)).continuousAt
      exact hc0.clm_comp (familyInsertion_continuous base L)
    let A : C(B,ℝ →L[ℝ] V) := ⟨_,hc⟩
    have hz : (b0+J u)+L 0 = b0+J u := by rw [map_zero, add_zero]
    have heq : familyIntegrandDerivative w base (b0+J u) L g 0 =
        (fun b => w b • A b) := by
      funext b
      change w b • (fderiv ℝ g (graph base ((b0+J u)+L 0) b)).comp (familyInsertion base L b) = _
      rw [hz]
      rfl
    rw [heq]
    exact weighted_profile_integrable μ w hw A
  have hval : (∫ b, familyIntegrandDerivative w base (b0+J u) L g 0 b ∂μ) 1 =
      primitiveDifferential μ w hw base b0 J g Ω hΩ hg u hadmit h := by
    rw [ContinuousLinearMap.integral_apply hint, primitiveDifferential_apply]
    congr 1
    funext b
    simp (config := {congrConsts := false}) only [familyIntegrandDerivative, familyInsertion, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousMap.evalCLM_apply,
      map_zero, add_zero, L, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul]
  rw [hval] at hd
  have heq : familyFunction μ w base (b0+J u) L g =
      (fun t : ℝ => primitive μ w base b0 J g (u+t•h)) := by
    funext t
    have hprofile : (b0+J u)+L t = b0+J (u+t•h) := by
      ext b
      simp (config := {congrConsts := false}) only [map_add, map_smul, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, L, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, add_assoc]
    change (∫ b, w b • g (graph base ((b0+J u)+L t) b) ∂μ) =
      ∫ b, w b • g (graph base (b0+J (u+t•h)) b) ∂μ
    rw [hprofile]
  rw [heq] at hd
  exact hd

end NonnormedTangent

section ConstantNativeValues
variable {F K ι : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype ι]
variable (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
variable (base : C(B,Y)) (b0 : C(B,Z)) (J : F →L[ℝ] C(B,Z))
variable (g : ι → Y × Z → ℝ) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
variable (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Ω) (v : ι → K)

/-- Every finite constant-value native combination has the genuine full-K
line derivative. K is arbitrary, so the actual old completed Hilbert K can
be substituted without a finite-K surrogate or separability assumption. -/
theorem finite_constant_values_hasLineDerivAt (u h : F)
    (hadmit : ∀ b, graph base (b0+J u) b ∈ Ω) :
    HasLineDerivAt ℝ
      (fun x => ∑ i, primitive μ w base b0 J (g i) x • v i)
      (∑ i, primitiveDifferential μ w hw base b0 J (g i) Ω hΩ (hg i) u hadmit h • v i) u h := by
  change HasDerivAt
    (fun t : ℝ => ∑ i, primitive μ w base b0 J (g i) (u+t•h) • v i) _ 0
  apply HasDerivAt.fun_sum
  intro i hi
  have hd : HasDerivAt (fun t : ℝ => primitive μ w base b0 J (g i) (u+t•h))
      (primitiveDifferential μ w hw base b0 J (g i) Ω hΩ (hg i) u hadmit h) 0 :=
    primitive_hasLineDerivAt μ w hw base b0 J (g i) Ω hΩ (hg i) u h hadmit
  exact hd.smul_const (v i)

end ConstantNativeValues

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Primitive

end

/-! Actual jet observation on the full four-dimensional native cutoff support.
The spatial image need not lie in the fundamental cube. Periodicity supplies
the genuine bound in the already declared all-derivative topology on F. -/
noncomputable section
open Set Function Filter
open scoped Topology
namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

def latticeIndex (x : Source) : Fin 3 → ℤ :=
  fun i => Int.floor ((x i + Real.pi) / (2 * Real.pi))

def cubeRepresentative (x : Source) : Source := x - latticeShift (latticeIndex x)

theorem cubeRepresentative_mem (x : Source) : cubeRepresentative x ∈ Cube := by
  have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro i
    have hlo := (le_div_iff₀ hpos).mp (Int.floor_le ((x i + Real.pi) / (2 * Real.pi)))
    change -Real.pi ≤ x i - (Int.floor ((x i + Real.pi) / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    linarith only [hlo]
  · intro i
    have hhi := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((x i + Real.pi) / (2 * Real.pi)))
    change x i - (Int.floor ((x i + Real.pi) / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ≤ Real.pi
    nlinarith only [hhi]

theorem derivative_periodic (n : ℕ) (u : F) (z : Fin 3 → ℤ) (x : Source) :
    iteratedFDeriv ℝ n u.val (x + latticeShift z) = iteratedFDeriv ℝ n u.val x := by
  have hf : (fun y => u.val (y + latticeShift z)) = u.val :=
    funext (periodic u z)
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := u.val) n (latticeShift z) x
  rw [hf] at h
  exact h.symm

/-- The actual n-th derivative at EVERY source point is bounded by its cube
observation. No continuity of the discontinuous representative selector is used. -/
theorem derivative_global_bound (n : ℕ) (u : F) (x : Source) :
    ‖iteratedFDeriv ℝ n u.val x‖ ≤ ‖derivativeOnCube n u‖ := by
  let y : Cube := ⟨cubeRepresentative x, cubeRepresentative_mem x⟩
  have hx : (y : Source) + latticeShift (latticeIndex x) = x :=
    sub_add_cancel x (latticeShift (latticeIndex x))
  calc
    ‖iteratedFDeriv ℝ n u.val x‖ =
        ‖iteratedFDeriv ℝ n u.val ((y : Source) + latticeShift (latticeIndex x))‖ := by rw [hx]
    _ = ‖iteratedFDeriv ℝ n u.val (y : Source)‖ :=
      congrArg norm (derivative_periodic n u (latticeIndex x) y)
    _ ≤ ‖derivativeOnCube n u‖ := (derivativeOnCube n u).norm_coe_le_norm y

section CompactObservation
variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

def derivativeAlongLinear (r : C(B,Source)) (n : ℕ) : F →ₗ[ℝ] C(B,Tensor n) where
  toFun u := ⟨fun b => iteratedFDeriv ℝ n u.val (r b),
    ((smooth u).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp r.continuous⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro b
    exact iteratedFDeriv_add_apply
      (((smooth u).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      (((smooth v).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  map_smul' a u := by
    apply ContinuousMap.ext
    intro b
    exact iteratedFDeriv_const_smul_apply
      (((smooth u).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem derivativeAlong_norm_le (r : C(B,Source)) (n : ℕ) (u : F) :
    ‖derivativeAlongLinear r n u‖ ≤ ‖derivativeCLM n u‖ := by
  apply (ContinuousMap.norm_le (derivativeAlongLinear r n u) (norm_nonneg (derivativeCLM n u))).mpr
  intro b
  exact derivative_global_bound n u (r b)

/-- A genuine all-orders CLM on the NONNORMED smooth tangent, for any compact
continuous spatial observation. The range of r need not be contained in Cube. -/
def derivativeAlongCLM (r : C(B,Source)) (n : ℕ) : F →L[ℝ] C(B,Tensor n) :=
  ⟨derivativeAlongLinear r n, by
    apply continuous_iff_continuousAt.mpr
    intro u
    change Tendsto (derivativeAlongLinear r n) (𝓝 u) (𝓝 (derivativeAlongLinear r n u))
    apply (Metric.tendsto_nhds (α := C(B,Tensor n)) (β := F)
      (u := fun v : F => derivativeAlongLinear r n v)
      (f := 𝓝 u) (a := derivativeAlongLinear r n u)).mpr
    intro ε hε
    have hnear := (Metric.tendsto_nhds (α := C(Cube,Tensor n)) (β := F)
      (u := fun v : F => derivativeCLM n v) (f := 𝓝 u) (a := derivativeCLM n u)).mp
        ((derivativeCLM n).continuous.tendsto u) ε hε
    filter_upwards [hnear] with v hv
    calc
      dist (derivativeAlongLinear r n v) (derivativeAlongLinear r n u) =
          ‖derivativeAlongLinear r n (v-u)‖ := by
        rw [map_sub]
        exact dist_eq_norm (derivativeAlongLinear r n v) (derivativeAlongLinear r n u)
      _ ≤ ‖derivativeCLM n (v-u)‖ := derivativeAlong_norm_le r n (v-u)
      _ = dist (derivativeCLM n v) (derivativeCLM n u) := by
        rw [map_sub]
        exact (dist_eq_norm (derivativeCLM n v) (derivativeCLM n u)).symm
      _ < ε := hv⟩

@[simp] theorem derivativeAlongCLM_apply (r : C(B,Source)) (n : ℕ) (u : F) (b : B) :
    derivativeAlongCLM r n u b = iteratedFDeriv ℝ n u.val (r b) := rfl

end CompactObservation

abbrev NativeCompactSupport {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) := ↥(tsupport c.chi)

instance nativeSupportCompactSpace {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) : CompactSpace (NativeCompactSupport c) :=
  isCompact_iff_compactSpace.mp c.compact

def nativeSpatialProfile {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) :
    C(NativeCompactSupport c,Source) :=
  ⟨fun z => NativeCutoffFourierPerturbation.spatial ell z.val,
    (NativeCutoffFourierPerturbation.spatial_smooth ell).continuous.comp continuous_subtype_val⟩

/-- Actual source derivatives observed on the ENTIRE original native support,
including the time and all native spatial coordinates of its cutoff. -/
def nativeJetObservation {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (n : ℕ) : F →L[ℝ] C(NativeCompactSupport c,Tensor n) :=
  derivativeAlongCLM (nativeSpatialProfile c) n

@[simp] theorem nativeJetObservation_apply {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (n : ℕ) (u : F)
    (z : NativeCompactSupport c) :
    nativeJetObservation c n u z =
      iteratedFDeriv ℝ n u.val (NativeCutoffFourierPerturbation.spatial ell z.val) := rfl

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end

/-! Literal native Jacobian integral on the full smooth tangent.
Only the finite observed jet is normed; F is still the original nonnormed
space. The cutoff derivative is retained in every native direction. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain
open SmoothTangent

instance tensorFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Tensor n) := by
  let e : Tensor n →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Source) TX :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective e ContinuousMultilinearMap.toMultilinearMap_injective

section AssembleProfiles
variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

def assembleProfilesLinear (m : ℕ) :
    (∀ i : Fin (m+1), C(B,Tensor i.val)) →ₗ[ℝ] C(B,FiniteJet m) where
  toFun a := ContinuousMap.pi a
  map_add' a b := by ext x i; rfl
  map_smul' c a := by ext x i; rfl

def assembleProfilesCLM (m : ℕ) :
    (∀ i : Fin (m+1), C(B,Tensor i.val)) →L[ℝ] C(B,FiniteJet m) := by
  have hb : ∀ a : (∀ i : Fin (m+1), C(B,Tensor i.val)),
      ‖assembleProfilesLinear m a‖ ≤ (1 : ℝ) * ‖a‖ := by
    intro a
    rw [one_mul]
    apply (ContinuousMap.norm_le (assembleProfilesLinear m a) (norm_nonneg a)).mpr
    intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro i
    exact ((a i).norm_coe_le_norm x).trans (norm_le_pi_norm a i)
  exact LinearMap.mkContinuous
    (E := ∀ i : Fin (m+1), C(B,Tensor i.val)) (F := C(B,FiniteJet m))
    (assembleProfilesLinear m) 1 hb

end AssembleProfiles

def nativeFiniteJetObservation {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (m : ℕ) :
    F →L[ℝ] C(NativeCompactSupport c,FiniteJet m) :=
  (assembleProfilesCLM m).comp
    (ContinuousLinearMap.pi fun i : Fin (m+1) => nativeJetObservation c i.val)

@[simp] theorem nativeFiniteJetObservation_apply {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (m : ℕ) (u : F)
    (z : NativeCompactSupport c) (i : Fin (m+1)) :
    nativeFiniteJetObservation c m u z i =
      iteratedFDeriv ℝ i.val u.val (NativeCutoffFourierPerturbation.spatial ell z.val) := rfl

abbrev NativeE := C2GlobalSphere.StereoCoordinates
abbrev NativeVariation := ActualNativeFirstJetDerivatives.Variation

def extractValue : FiniteJet 1 →L[ℝ] TX :=
  (continuousMultilinearCurryFin0 ℝ Source TX).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (0 : Fin 2))

def extractDerivative : FiniteJet 1 →L[ℝ] (Source →L[ℝ] TX) :=
  (continuousMultilinearCurryFin1 ℝ Source TX).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (1 : Fin 2))

def nativeJetTransformLinear {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (z : NativeE) :
    FiniteJet 1 →ₗ[ℝ] NativeVariation where
  toFun a :=
    (c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue a),
      c.chi z • NativeCutoffFourierPerturbation.txToNative.comp
        ((extractDerivative a).comp (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z)) +
      (fderiv ℝ c.chi z).smulRight (NativeCutoffFourierPerturbation.txToNative (extractValue a)))
  map_add' a b := by
    apply Prod.ext
    · change c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue (a+b)) =
        c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue a) +
        c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue b)
      simp (config := {congrConsts := false}) only [map_add, smul_add]
    · apply ContinuousLinearMap.ext
      intro h
      change c.chi z • NativeCutoffFourierPerturbation.txToNative
          ((extractDerivative (a+b)) ((fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z) h)) +
          (fderiv ℝ c.chi z) h • NativeCutoffFourierPerturbation.txToNative (extractValue (a+b)) =
        (c.chi z • NativeCutoffFourierPerturbation.txToNative
          ((extractDerivative a) ((fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z) h)) +
          (fderiv ℝ c.chi z) h • NativeCutoffFourierPerturbation.txToNative (extractValue a)) +
        (c.chi z • NativeCutoffFourierPerturbation.txToNative
          ((extractDerivative b) ((fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z) h)) +
          (fderiv ℝ c.chi z) h • NativeCutoffFourierPerturbation.txToNative (extractValue b))
      simp (config := {congrConsts := false}) only [map_add, ContinuousLinearMap.add_apply, smul_add]
      abel
  map_smul' r a := by
    apply Prod.ext
    · change c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue (r•a)) =
        r • (c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue a))
      simp (config := {congrConsts := false}) only [map_smul, RingHom.id_apply]
      exact smul_comm _ _ _
    · apply ContinuousLinearMap.ext
      intro h
      change c.chi z • NativeCutoffFourierPerturbation.txToNative
          ((extractDerivative (r•a)) ((fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z) h)) +
          (fderiv ℝ c.chi z) h • NativeCutoffFourierPerturbation.txToNative (extractValue (r•a)) =
        r • (c.chi z • NativeCutoffFourierPerturbation.txToNative
          ((extractDerivative a) ((fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z) h)) +
          (fderiv ℝ c.chi z) h • NativeCutoffFourierPerturbation.txToNative (extractValue a))
      simp (config := {congrConsts := false}) only [map_smul, ContinuousLinearMap.smul_apply,
        RingHom.id_apply, smul_add]
      rw [smul_comm (c.chi z) r, smul_comm ((fderiv ℝ c.chi z) h) r]

def nativeJetTransform {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (z : NativeE) :
    FiniteJet 1 →L[ℝ] NativeVariation :=
  (nativeJetTransformLinear c z).toContinuousLinearMap

theorem nativeJetTransform_continuous {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) :
    Continuous (nativeJetTransform c) := by
  have hchi : Continuous c.chi := c.smooth.continuous
  have hc : Continuous (fderiv ℝ c.chi) :=
    (show ContDiff ℝ ∞ (fderiv ℝ c.chi) from
      c.smooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)).continuous
  have hr : Continuous (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell)) :=
    (show ContDiff ℝ ∞ (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell)) from
      (NativeCutoffFourierPerturbation.spatial_smooth ell).fderiv_right
        (WithTop.coe_le_coe.mpr le_top)).continuous
  apply continuous_clm_apply.mpr
  intro a
  change Continuous (fun z : NativeE =>
    (c.chi z • NativeCutoffFourierPerturbation.txToNative (extractValue a),
      c.chi z • NativeCutoffFourierPerturbation.txToNative.comp
        ((extractDerivative a).comp (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z)) +
      (fderiv ℝ c.chi z).smulRight (NativeCutoffFourierPerturbation.txToNative (extractValue a))))
  fun_prop

def nativeTransformProfile {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) :
    C(NativeCompactSupport c,FiniteJet 1 →L[ℝ] NativeVariation) :=
  ⟨fun z => nativeJetTransform c z.val,
    (nativeJetTransform_continuous c).comp continuous_subtype_val⟩

/-- The actual displacement AND its full four-dimensional native derivative. -/
def nativeJacobianJetProfile {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) :
    F →L[ℝ] C(NativeCompactSupport c,NativeVariation) :=
  (Primitive.pointwiseApply (nativeTransformProfile c)).comp (nativeFiniteJetObservation c 1)

theorem nativeJacobianJetProfile_apply {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (u : F) (z : NativeCompactSupport c) :
    nativeJacobianJetProfile c u z =
      (extendNative c u z.val, fderiv ℝ (extendNative c u) z.val) := by
  let r := NativeCutoffFourierPerturbation.spatial ell z.val
  have h0 : continuousMultilinearCurryFin0 ℝ Source TX
      (iteratedFDeriv ℝ 0 u.val r) = u.val r := by
    simp (config := {congrConsts := false}) only [continuousMultilinearCurryFin0_apply,
      iteratedFDeriv_zero_apply]
  have h1 : continuousMultilinearCurryFin1 ℝ Source TX
      (iteratedFDeriv ℝ 1 u.val r) = fderiv ℝ u.val r := by
    apply ContinuousLinearMap.ext
    intro h
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hu : HasFDerivAt u.val (fderiv ℝ u.val r) r := ((smooth u).differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  have hr : HasFDerivAt (NativeCutoffFourierPerturbation.spatial ell)
      (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z.val) z.val :=
    ((NativeCutoffFourierPerturbation.spatial_smooth ell).differentiable
    (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  have hχ : HasFDerivAt c.chi (fderiv ℝ c.chi z.val) z.val := (c.smooth.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  have hB := NativeCutoffFourierPerturbation.txToNative.hasFDerivAt.comp z.val (hu.comp z.val hr)
  have h := hχ.smul hB
  apply Prod.ext
  · change c.chi z.val • NativeCutoffFourierPerturbation.txToNative
      (continuousMultilinearCurryFin0 ℝ Source TX (iteratedFDeriv ℝ 0 u.val r)) = _
    rw [h0]
    rfl
  · change c.chi z.val • NativeCutoffFourierPerturbation.txToNative.comp
        ((continuousMultilinearCurryFin1 ℝ Source TX (iteratedFDeriv ℝ 1 u.val r)).comp
          (fderiv ℝ (NativeCutoffFourierPerturbation.spatial ell) z.val)) +
        (fderiv ℝ c.chi z.val).smulRight
          (NativeCutoffFourierPerturbation.txToNative
            (continuousMultilinearCurryFin0 ℝ Source TX (iteratedFDeriv ℝ 0 u.val r))) = _
    rw [h0,h1]
    exact h.fderiv.symm

/-- Every original finite real source alphabet returns to the SAME native
displacement and its actual derivative, without assuming a first-jet match. -/
theorem finite_nativeJacobianJetProfile {I : Type*} [Fintype I] {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (m : I → NativeCutoffFourierPerturbation.Mode) (a : I → ℝ)
    (z : NativeCompactSupport c) :
    nativeJacobianJetProfile c (finiteDirection m a) z =
      (NativeCutoffFourierPerturbation.displacement c m a z.val,
        fderiv ℝ (NativeCutoffFourierPerturbation.displacement c m a) z.val) := by
  rw [nativeJacobianJetProfile_apply]
  have hf : extendNative c (finiteDirection m a) = NativeCutoffFourierPerturbation.displacement c m a :=
    funext (finiteDirection_native c m a)
  rw [hf]

def actualJacobianJet (q : NativeE × NativeVariation) : ActualNativeFirstJetDerivatives.Jet :=
  (q.1,(q.1+q.2.1,ContinuousLinearMap.id ℝ NativeE+q.2.2))

def actualJacobianLocus : Set (NativeE × NativeVariation) :=
  actualJacobianJet ⁻¹' ActualNativeFirstJetDerivatives.jetDomain

theorem actualJacobianLocus_open : IsOpen actualJacobianLocus :=
  ActualNativeFirstJetDerivatives.jetDomain_open.preimage (by unfold actualJacobianJet; fun_prop)

def actualJacobianDensity (M : ℝ) (hM : 0 < M) : NativeE × NativeVariation → ℝ :=
  ActualNativeFirstJetDerivatives.jetJacobian M hM ∘ actualJacobianJet

theorem actualJacobianDensity_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (actualJacobianDensity M hM) actualJacobianLocus := by
  exact (ActualNativeFirstJetDerivatives.actual_jetJacobian_smooth M hM).comp
    (by unfold actualJacobianJet; fun_prop) (fun _ h => h)

def nativeBaseProfile {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) :
    C(NativeCompactSupport c,NativeE) := ⟨Subtype.val,continuous_subtype_val⟩

/-- The concrete primitive whose differential is used by original transported
region/cell volumes. Rough fixed region indicators remain in w. -/
def actualNativeJacobianPrimitive {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (μ : Measure (NativeCompactSupport c)) (w : NativeCompactSupport c → ℝ) : F → ℝ :=
  Primitive.primitive μ w (nativeBaseProfile c) 0 (nativeJacobianJetProfile c)
    (actualJacobianDensity M hM)

/-- Actual full-smooth line derivative, from the independently proved native
density smoothness. Admission is the explicit original nonsingular native
jet locus; no derivative/integral or bracket output is supplied. -/
theorem actualNativeJacobianPrimitive_hasLineDerivAt {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (μ : Measure (NativeCompactSupport c)) (w : NativeCompactSupport c → ℝ)
    (hw : Integrable w μ) (u h : F)
    (hadmit : ∀ z, Primitive.graph (nativeBaseProfile c) (0+nativeJacobianJetProfile c u) z ∈ actualJacobianLocus) :
    HasLineDerivAt ℝ (actualNativeJacobianPrimitive c M hM μ w)
      (Primitive.primitiveDifferential μ w hw (nativeBaseProfile c) 0 (nativeJacobianJetProfile c)
        (actualJacobianDensity M hM) actualJacobianLocus actualJacobianLocus_open
        (actualJacobianDensity_smooth M hM) u hadmit h) u h :=
  Primitive.primitive_hasLineDerivAt μ w hw (nativeBaseProfile c) 0 (nativeJacobianJetProfile c)
    (actualJacobianDensity M hM) actualJacobianLocus actualJacobianLocus_open
    (actualJacobianDensity_smooth M hM) u h hadmit

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain
end


/-!
P6556: constructed positive trigonometric kernels on the ACTUAL source period.
SOURCE ONLY. ROOT owns compilation. This file does not declare the density
theorem. It supplies independent analytic inputs without a density, coefficient
decay, or approximation hypothesis. See INVENTORY.md for the precise boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556
private theorem actualPhaseFormula (k : Fin 3 → ℤ) (x : NativeCutoffFourierPerturbation.Source) :
    NativeCutoffFourierPerturbation.phase k x = ∑ i, (k i : ℝ) * x i := rfl


def peak (t : ℝ) : ℝ := (1 + Real.cos t) / 2

theorem peak_continuous : Continuous peak := by unfold peak; fun_prop

theorem peak_nonneg (t : ℝ) : 0 ≤ peak t := by
  unfold peak
  linarith [Real.neg_one_le_cos t]

theorem peak_le_one (t : ℝ) : peak t ≤ 1 := by
  unfold peak
  linarith [Real.cos_le_one t]

@[simp] theorem peak_zero : peak 0 = 1 := by simp (config := {congrConsts := false}) [peak]

@[simp] theorem peak_neg (t : ℝ) : peak (-t) = peak t := by simp (config := {congrConsts := false}) [peak]

theorem peak_antitone : AntitoneOn peak (Icc 0 Real.pi) := by
  intro s hs t ht hst
  unfold peak
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi hs.1 ht.2 hst]

theorem peak_strictAnti : StrictAntiOn peak (Icc 0 Real.pi) := by
  intro s hs t ht hst
  unfold peak
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hs.1 ht.2 hst]

theorem peak_pos_of_abs_lt_pi {t : ℝ} (ht : |t| < Real.pi) : 0 < peak t := by
  have hc : Real.cos Real.pi < Real.cos |t| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) le_rfl ht
  rw [Real.cos_pi, Real.cos_abs] at hc
  unfold peak
  linarith

def kernelMass (N : ℕ) : ℝ := ∫ t in -Real.pi..Real.pi, peak t ^ N

theorem kernelMass_pos (N : ℕ) : 0 < kernelMass N := by
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    ((peak_continuous.pow N).continuousOn)
  · intro t ht
    exact pow_nonneg (peak_nonneg t) N
  · exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by simp (config := {congrConsts := false})⟩

def kernel (N : ℕ) (t : ℝ) : ℝ := peak t ^ N / kernelMass N

theorem kernel_continuous (N : ℕ) : Continuous (kernel N) :=
  (peak_continuous.pow N).div_const _

theorem kernel_nonneg (N : ℕ) (t : ℝ) : 0 ≤ kernel N t :=
  div_nonneg (pow_nonneg (peak_nonneg t) N) (kernelMass_pos N).le

@[simp] theorem kernel_neg (N : ℕ) (t : ℝ) : kernel N (-t) = kernel N t := by
  simp (config := {congrConsts := false}) [kernel]

theorem kernel_integral (N : ℕ) : (∫ t in -Real.pi..Real.pi, kernel N t) = 1 := by
  change (∫ t in -Real.pi..Real.pi, peak t ^ N / kernelMass N) = 1
  rw [intervalIntegral.integral_div]
  exact div_self (ne_of_gt (kernelMass_pos N))

theorem kernel_periodic (N : ℕ) : Function.Periodic (kernel N) (2 * Real.pi) := by
  intro t
  simp (config := {congrConsts := false}) [kernel, peak, Real.cos_add_two_pi]

/-- The denominator lower bound is earned on the inner interval. -/
theorem kernelMass_lower (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    δ * peak (δ / 2) ^ N ≤ kernelMass N := by
  have hhalf : 0 ≤ δ / 2 := by positivity
  have hhalfπ : δ / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner :
      (∫ t in -(δ / 2)..δ / 2, peak (δ / 2) ^ N) ≤
        ∫ t in -(δ / 2)..δ / 2, peak t ^ N := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const) ((peak_continuous.pow N).intervalIntegrable (μ := volume) _ _)
    intro t ht
    have habs : |t| ≤ δ / 2 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hp : peak (δ / 2) ≤ peak t := by
      have hh := peak_antitone ⟨abs_nonneg t, habs.trans hhalfπ⟩
        ⟨hhalf, hhalfπ⟩ habs
      simpa (config := {congrConsts := false}) [peak, Real.cos_abs] using hh
    exact pow_le_pow_left₀ (peak_nonneg _) hp N
  have hsub :
      (∫ t in -(δ / 2)..δ / 2, peak t ^ N) ≤ kernelMass N := by
    apply intervalIntegral.integral_mono_interval (by linarith)
      (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => pow_nonneg (peak_nonneg t) N)
      ((peak_continuous.pow N).intervalIntegrable (μ := volume) _ _)
  have hc : (∫ t in -(δ / 2)..δ / 2, peak (δ / 2) ^ N) =
      δ * peak (δ / 2) ^ N := by
    rw [intervalIntegral.integral_const]
    simp (config := {congrConsts := false}) only [smul_eq_mul]
    ring
  exact hc ▸ hinner.trans hsub

def concentrationRatio (δ : ℝ) : ℝ := peak δ / peak (δ / 2)

theorem concentrationRatio_nonneg {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    0 ≤ concentrationRatio δ := by
  exact div_nonneg (peak_nonneg _) (peak_nonneg _)

theorem concentrationRatio_lt_one {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    concentrationRatio δ < 1 := by
  have ha : 0 < peak (δ / 2) :=
    peak_pos_of_abs_lt_pi (by rw [abs_of_pos (by positivity)]; linarith)
  apply (div_lt_one ha).2
  exact peak_strictAnti ⟨by positivity, by linarith⟩ ⟨hδ.le, hδπ.le⟩ (by linarith)

/-- Pointwise geometric decay off the inner interval; no Fourier decay premise. -/
theorem kernel_tail_pointwise (N : ℕ) {δ t : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (ht : δ ≤ t) (htπ : t ≤ Real.pi) :
    kernel N t ≤ concentrationRatio δ ^ N / δ := by
  have ha : 0 < peak (δ / 2) :=
    peak_pos_of_abs_lt_pi (by rw [abs_of_pos (by positivity)]; linarith)
  have hp : peak t ^ N ≤ peak δ ^ N :=
    pow_le_pow_left₀ (peak_nonneg t)
      (peak_antitone ⟨hδ.le, hδπ.le⟩ ⟨hδ.le.trans ht, htπ⟩ ht) N
  have hl := kernelMass_lower N hδ hδπ
  calc
    kernel N t = peak t ^ N / kernelMass N := rfl
    _ ≤ peak δ ^ N / (δ * peak (δ / 2) ^ N) :=
      div_le_div₀ (pow_nonneg (peak_nonneg _) N) hp (by positivity) hl
    _ = concentrationRatio δ ^ N / δ := by
      rw [concentrationRatio, div_pow]
      field_simp

def tailMass (N : ℕ) (δ : ℝ) : ℝ := ∫ t in δ..Real.pi, kernel N t

theorem tailMass_nonneg (N : ℕ) {δ : ℝ} (hδπ : δ ≤ Real.pi) :
    0 ≤ tailMass N δ :=
  intervalIntegral.integral_nonneg_of_forall hδπ (kernel_nonneg N)

theorem tailMass_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    tailMass N δ ≤ ((Real.pi - δ) / δ) * concentrationRatio δ ^ N := by
  have h := intervalIntegral.integral_mono_on hδπ.le
    ((kernel_continuous N).intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
    (fun t ht => kernel_tail_pointwise N hδ hδπ ht.1 ht.2)
  calc
    tailMass N δ ≤ (∫ t in δ..Real.pi, concentrationRatio δ ^ N / δ) := h
    _ = ((Real.pi - δ) / δ) * concentrationRatio δ ^ N := by
      rw [intervalIntegral.integral_const]
      simp (config := {congrConsts := false}) only [smul_eq_mul]
      ring

/-- Actual concentration of the constructed kernels, quantified once in N. -/
theorem tailMass_tendsto {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    Tendsto (fun N => tailMass N δ) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => tailMass_nonneg N hδπ.le)
    (fun N => tailMass_le N hδ hδπ)
  simpa (config := {congrConsts := false}) using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (concentrationRatio_nonneg hδ hδπ) (concentrationRatio_lt_one hδ hδπ)).const_mul
      ((Real.pi - δ) / δ)

/-- The left and right tails are EXACTLY equal, including endpoints. -/
theorem left_tail_eq (N : ℕ) (δ : ℝ) :
    (∫ t in -Real.pi..-δ, kernel N t) = tailMass N δ := by
  calc
    (∫ t in -Real.pi..-δ, kernel N t) =
        ∫ t in -Real.pi..-δ, kernel N (-t) := by simp (config := {congrConsts := false})
    _ = ∫ t in δ..Real.pi, kernel N t := by
      rw [intervalIntegral.integral_comp_neg]
      simp (config := {congrConsts := false})
    _ = tailMass N δ := rfl

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556
end


/-!
P6556. Actual compact-integral commutation with EVERY iterated derivative.
SOURCE ONLY: ROOT is the sole compiler. No derivative commutation premise is
assumed. This is independent of any Fourier density or coefficient decay law.
The source domain is literally Fin 3 -> R; the value space can be the actual
four-component TX space or any of its finite derivative tensor spaces.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

abbrev Spatial := Fin 3 → ℝ
abbrev DerivativeTensor (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) W

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def compactAverage (k : ℝ → ℝ) (v : Spatial) (f : Spatial → W) (x : Spatial) : W :=
  ∫ t in -Real.pi..Real.pi, k t • f (x - t • v)

def compactAverageJet (k : ℝ → ℝ) (v : Spatial) (f : Spatial → W) (n : ℕ)
    (x : Spatial) : DerivativeTensor W n :=
  ∫ t in -Real.pi..Real.pi, k t • iteratedFDeriv ℝ n f (x - t • v)

/-- A compact interval and one compact parameter ball construct the dominator.
There is no assumed bounded derivative field or summability hypothesis. -/
theorem compactAverage_hasFDeriv {k : ℝ → ℝ} (hk : Continuous k)
    {f : Spatial → W} (hfd : Differentiable ℝ f)
    (hfc : Continuous (fderiv ℝ f)) (v : Spatial) (x : Spatial) :
    HasFDerivAt (compactAverage k v f)
      (∫ t in -Real.pi..Real.pi, k t • fderiv ℝ f (x - t • v)) x := by
  have hc : Continuous (fun p : Spatial × ℝ => fderiv ℝ f (p.1 - p.2 • v)) :=
    hfc.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let bound : ℝ → ℝ := fun t => ‖k t‖ * B
  have hmeas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun t => k t • f (y - t • v))
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    exact Filter.Eventually.of_forall fun y =>
      (hk.smul (hfd.continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))).aestronglyMeasurable
  have hint : IntervalIntegrable (fun t => k t • f (x - t • v)) volume
      (-Real.pi) Real.pi :=
    (hk.smul (hfd.continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const)))).intervalIntegrable (μ := volume) _ _
  have hmeas' : AEStronglyMeasurable
      (fun t => k t • fderiv ℝ f (x - t • v))
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    (hk.smul (hfc.comp
      (continuous_const.sub (continuous_id.smul continuous_const)))).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ y ∈ Metric.ball x 1, ‖k t • fderiv ℝ f (y - t • v)‖ ≤ bound t := by
    filter_upwards with t ht y hy
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hB (y, t) ⟨Metric.ball_subset_closedBall hy, Ioc_subset_Icc_self ht⟩)
      (norm_nonneg _)
  have hbound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi :=
    (hk.norm.mul continuous_const).intervalIntegrable (μ := volume) _ _
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun y => k t • f (y - t • v))
        (k t • fderiv ℝ f (y - t • v)) y := by
    filter_upwards with t ht y hy
    have h := ((hfd (y - t • v)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (t • v))).const_smul (k t)
    simpa (config := {congrConsts := false}) using h
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x zero_lt_one) hmeas hint hmeas' hbound hbound_int hdiff

/-- The derivative of the n-th actual integral is derived, for arbitrary n. -/
theorem compactAverageJet_hasFDeriv {k : ℝ → ℝ} (hk : Continuous k)
    {f : Spatial → W} (hf : ContDiff ℝ ∞ f) (v : Spatial) (n : ℕ) (x : Spatial) :
    HasFDerivAt (compactAverageJet k v f n)
      (∫ t in -Real.pi..Real.pi,
        k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x - t • v)) x := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (by exact WithTop.coe_lt_coe.mpr (by simp (config := {congrConsts := false})))
  have hc : Continuous (fderiv ℝ (iteratedFDeriv ℝ n f)) := by
    rw [fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => Spatial) W).continuous.comp
        (hf.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))
  exact compactAverage_hasFDeriv hk hd hc v x

/-- ONE commutation theorem quantified over EVERY derivative order. The
function differentiated is the actual compact integral, not a formal tower. -/
theorem iteratedFDeriv_compactAverage {k : ℝ → ℝ} (hk : Continuous k)
    {f : Spatial → W} (hf : ContDiff ℝ ∞ f) (v : Spatial) (n : ℕ) :
    iteratedFDeriv ℝ n (compactAverage k v f) = compactAverageJet k v f n := by
  induction n with
  | zero =>
    funext x
    let e := continuousMultilinearCurryFin0 ℝ Spatial W
    have hi : IntervalIntegrable (fun t => k t • f (x - t • v)) volume
        (-Real.pi) Real.pi :=
      (hk.smul (hf.continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))).intervalIntegrable (μ := volume) _ _
    change e.symm (∫ t in -Real.pi..Real.pi, k t • f (x - t • v)) =
      ∫ t in -Real.pi..Real.pi, k t • e.symm (f (x - t • v))
    have hm := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm hi
    calc
      e.symm (∫ t in -Real.pi..Real.pi, k t • f (x-t•v)) =
          ∫ t in -Real.pi..Real.pi, e.symm (k t • f (x-t•v)) := hm.symm
      _ = ∫ t in -Real.pi..Real.pi, k t • e.symm (f (x-t•v)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact map_smul e.symm (k t) (f (x-t•v))
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp (config := {congrConsts := false}) only [Function.comp_apply]
    rw [ih, (compactAverageJet_hasFDeriv hk hf v n x).fderiv]
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => Spatial) W
    have hc : Continuous (fderiv ℝ (iteratedFDeriv ℝ n f)) := by
      rw [fderiv_iteratedFDeriv]
      exact e.continuous.comp (hf.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))
    letI : ENormedAddMonoid (Spatial →L[ℝ] DerivativeTensor W n) :=
      NormedAddGroup.toENormedAddMonoid (F := Spatial →L[ℝ] DerivativeTensor W n)
    have hi : IntervalIntegrable
        (fun t => k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x - t • v)) volume
        (-Real.pi) Real.pi :=
      (hk.smul (hc.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))).intervalIntegrable
          (E := Spatial →L[ℝ] DerivativeTensor W n) (μ := volume) _ _
    let L : (Spatial →L[ℝ] DerivativeTensor W n) →L[ℝ] DerivativeTensor W (n+1) :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hm := L.intervalIntegral_comp_comm (𝕜 := ℝ)
      (E := Spatial →L[ℝ] DerivativeTensor W n) (F := DerivativeTensor W (n+1))
      (μ := volume) (f := fun t => k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x-t•v)) hi
    change e.symm (∫ t in -Real.pi..Real.pi, k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x-t•v)) =
      ∫ t in -Real.pi..Real.pi, k t • iteratedFDeriv ℝ (n+1) f (x-t•v)
    calc
      e.symm (∫ t in -Real.pi..Real.pi, k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x-t•v)) =
          ∫ t in -Real.pi..Real.pi, L (k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x-t•v)) := hm.symm
      _ = ∫ t in -Real.pi..Real.pi, k t • iteratedFDeriv ℝ (n+1) f (x-t•v) := by
        apply intervalIntegral.integral_congr
        intro t ht
        change e.symm (k t • fderiv ℝ (iteratedFDeriv ℝ n f) (x-t•v)) = _
        rw [map_smul]
        congr 1

/-- Smoothness of the actual average is constructed from the same all-order law.
No completion carrier or smoothness field for the integral is assumed. -/
theorem compactAverage_smooth {k : ℝ → ℝ} (hk : Continuous k)
    {f : Spatial → W} (hf : ContDiff ℝ ∞ f) (v : Spatial) :
    ContDiff ℝ ∞ (compactAverage k v f) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro n hn
  rw [iteratedFDeriv_compactAverage hk hf v n]
  intro x
  exact (compactAverageJet_hasFDeriv hk hf v n x).differentiableAt

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556
end


/-!
P6556 SOURCE FRAGMENT: concatenate after PositiveKernel.lean (or give that file
an owning import). The kernel law is CONSTRUCTED there. No approximation
identity or density premise occurs in these declarations.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def kernelAverage (N : ℕ) (g : ℝ → W) : W :=
  ∫ t in -Real.pi..Real.pi, kernel N t • g t

/-- Uniform near/far estimate for the CONSTRUCTED kernel. Its hypotheses are
ordinary local continuity and boundedness estimates, not Fourier approximation. -/
theorem kernelAverage_error_le {g : ℝ → W} (hg : Continuous g)
    {δ ε M : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hnear : ∀ t ∈ Icc (-δ) δ, ‖g t - g 0‖ ≤ ε)
    (hglobal : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖g t - g 0‖ ≤ M) (N : ℕ) :
    ‖kernelAverage N g - g 0‖ ≤ ε + 2 * M * tailMass N δ := by
  let e : ℝ → W := fun t => kernel N t • (g t - g 0)
  have he : Continuous e := (kernel_continuous N).smul (hg.sub continuous_const)
  have havg : kernelAverage N g - g 0 = ∫ t in -Real.pi..Real.pi, e t := by
    dsimp [kernelAverage, e]
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub
      (((kernel_continuous N).smul hg).intervalIntegrable (μ := volume) _ _)
      (((kernel_continuous N).smul continuous_const).intervalIntegrable (μ := volume) _ _)]
    rw [intervalIntegral.integral_smul_const, kernel_integral, one_smul]
  have hleft : ‖∫ t in -Real.pi..-δ, e t‖ ≤ M * tailMass N δ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := e) (μ := volume) (by linarith : -Real.pi ≤ -δ)
      (g := fun t => kernel N t * M)
      (Filter.Eventually.of_forall fun t ht => by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg N t)]
        exact mul_le_mul_of_nonneg_left
          (hglobal t ⟨ht.1.le, by linarith [ht.2]⟩) (kernel_nonneg N t))
      (((kernel_continuous N).mul continuous_const).intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_mul_const, left_tail_eq] at hb
    exact hb.trans_eq (mul_comm _ _)
  have hright : ‖∫ t in δ..Real.pi, e t‖ ≤ M * tailMass N δ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := e) (μ := volume) hδπ.le
      (g := fun t => kernel N t * M)
      (Filter.Eventually.of_forall fun t ht => by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg N t)]
        exact mul_le_mul_of_nonneg_left
          (hglobal t ⟨by linarith [ht.1], ht.2⟩) (kernel_nonneg N t))
      (((kernel_continuous N).mul continuous_const).intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_mul_const] at hb
    exact hb.trans_eq (mul_comm _ _)
  have hmid : ‖∫ t in -δ..δ, e t‖ ≤ ε := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := e) (μ := volume) (by linarith : -δ ≤ δ)
      (g := fun t => kernel N t * ε)
      (Filter.Eventually.of_forall fun t ht => by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg N t)]
        exact mul_le_mul_of_nonneg_left
          (hnear t ⟨ht.1.le, ht.2⟩) (kernel_nonneg N t))
      (((kernel_continuous N).mul continuous_const).intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_mul_const] at hb
    have hm : (∫ t in -δ..δ, kernel N t) ≤ 1 := by
      rw [← kernel_integral N]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        hδπ.le (Filter.Eventually.of_forall (kernel_nonneg N))
        ((kernel_continuous N).intervalIntegrable (μ := volume) _ _)
    exact hb.trans (by nlinarith)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable (μ := volume) (-Real.pi) (-δ)) (he.intervalIntegrable (μ := volume) (-δ) δ)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable (μ := volume) (-Real.pi) δ) (he.intervalIntegrable (μ := volume) δ Real.pi)
  rw [havg, ← hs2, ← hs1]
  calc
    ‖((∫ t in -Real.pi..-δ, e t) + ∫ t in -δ..δ, e t) +
        ∫ t in δ..Real.pi, e t‖ ≤
        (‖∫ t in -Real.pi..-δ, e t‖ + ‖∫ t in -δ..δ, e t‖) +
          ‖∫ t in δ..Real.pi, e t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε + 2 * M * tailMass N δ := by linarith

/-- The actual positive trigonometric averages converge in EVERY Banach value
space. Applying this to C(Cube, Tensor n) gives uniform derivative convergence;
applying it merely to scalar values is not the smooth-density theorem. -/
theorem kernelAverage_tendsto {g : ℝ → W} (hg : Continuous g) :
    Tendsto (fun N => kernelAverage N g) atTop (𝓝 (g 0)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr, hrg⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (by positivity)
  let δ := min (r / 2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδπ : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK : IsCompact (Icc (-Real.pi) Real.pi) := isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hg.sub continuous_const).continuousOn
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have ht : Tendsto (fun N => 2 * M * tailMass N δ) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) using (tailMass_tendsto hδ hδπ).const_mul (2 * M)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (by positivity : 0 < ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  have hb := kernelAverage_error_le hg hδ hδπ (by positivity : 0 ≤ ε / 2) hM
    (fun t ht => by
      have ht0 : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr ht).trans_lt hδr
      simpa (config := {congrConsts := false}) only [dist_eq_norm] using (hrg ht0).le)
    (fun t ht => (hB t ht).trans (le_max_left _ _)) n
  rw [dist_eq_norm]
  exact hb.trans_lt (by linarith [hN n hn])

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556
end


/-!
P6556 SOURCE FRAGMENT. ROOT concatenates it after the unchanged mathematical
carrier from P6554/P6555 and PositiveKernel, CompactAverageDerivatives,
KernelAverage. The carrier is NOT reconstructed here. These declarations
produce actual smooth periodic averages and their ALL-ORDERS convergence.
This is not yet the finite real Fourier span/density export; that boundary is
explicit in INVENTORY.md and SELF_REVIEW.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

open SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

/-- An ACTUAL smooth periodic function, not an element of a formal completion. -/
def actualAverage (N : ℕ) (v : Source) (u : F) : F :=
  ⟨compactAverage (kernel N) v u.val,
    compactAverage_smooth (kernel_continuous N) (smooth u) v, by
      intro z x
      apply intervalIntegral.integral_congr
      intro t ht
      have he : (x + latticeShift z) - t • v = (x - t • v) + latticeShift z := by abel
      change kernel N t • u.val ((x+latticeShift z)-t•v) = kernel N t • u.val (x-t•v)
      rw [he, periodic u z (x - t • v)]⟩

theorem actualAverage_derivative (u : F) (v : Source) (N n : ℕ) (x : Source) :
    iteratedFDeriv ℝ n (actualAverage N v u).val x =
      ∫ t in -Real.pi..Real.pi, kernel N t • iteratedFDeriv ℝ n u.val (x - t • v) := by
  exact congrFun (iteratedFDeriv_compactAverage (kernel_continuous N) (smooth u) v n) x

/-- Compact derivative observations, translated by an actual spatial vector. -/
def translatedDerivative (n : ℕ) (u : F) (v : Source) (t : ℝ) : C(Cube, Tensor n) :=
  ⟨fun x => iteratedFDeriv ℝ n u.val (x.val - t • v),
    ((smooth u).continuous_iteratedFDeriv
      (by exact WithTop.coe_le_coe.mpr le_top)).comp
      (continuous_subtype_val.sub continuous_const)⟩

theorem translatedDerivative_continuous (n : ℕ) (u : F) (v : Source) :
    Continuous (translatedDerivative n u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry (translatedDerivative n u v)
  exact ((smooth u).continuous_iteratedFDeriv
    (by exact WithTop.coe_le_coe.mpr le_top)).comp
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_fst.smul continuous_const))

@[simp] theorem translatedDerivative_zero (n : ℕ) (u : F) (v : Source) :
    translatedDerivative n u v 0 = derivativeOnCube n u := by
  ext x
  simp (config := {congrConsts := false}) only [translatedDerivative, derivativeOnCube, ContinuousMap.coe_mk, zero_smul, sub_zero]

theorem derivativeOnCube_actualAverage (n N : ℕ) (u : F) (v : Source) :
    derivativeOnCube n (actualAverage N v u) =
      kernelAverage N (translatedDerivative n u v) := by
  letI : ENormedAddMonoid C(Cube,Tensor n) :=
    NormedAddGroup.toENormedAddMonoid (F := C(Cube,Tensor n))
  apply ContinuousMap.ext
  intro x
  have hi : IntervalIntegrable
      (fun t => kernel N t • translatedDerivative n u v t) volume (-Real.pi) Real.pi :=
    ((kernel_continuous N).smul (translatedDerivative_continuous n u v)).intervalIntegrable
      (E := C(Cube,Tensor n)) (μ := volume) _ _
  change iteratedFDeriv ℝ n (actualAverage N v u).val x.val =
    ContinuousMap.evalCLM ℝ x
      (∫ t in -Real.pi..Real.pi, kernel N t • translatedDerivative n u v t)
  have hm := (ContinuousMap.evalCLM ℝ x : C(Cube,Tensor n) →L[ℝ] Tensor n).intervalIntegral_comp_comm
    (𝕜 := ℝ) (E := C(Cube,Tensor n)) (F := Tensor n) (μ := volume)
    (f := fun t => kernel N t • translatedDerivative n u v t) hi
  rw [← hm]
  exact actualAverage_derivative u v N n x.val

/-- ONE theorem quantified over EVERY derivative order on the actual carrier.
This proves full smooth convergence of the averaging operators. It does not
assert that an average in only one coordinate has finite Fourier support in
the other two coordinates. -/
theorem actualAverage_derivatives_tendsto (u : F) (v : Source) :
    ∀ n : ℕ, Tendsto (fun N => derivativeOnCube n (actualAverage N v u))
      atTop (𝓝 (derivativeOnCube n u)) := by
  intro n
  simpa (config := {congrConsts := false}) only [derivativeOnCube_actualAverage, translatedDerivative_zero] using
    kernelAverage_tendsto (W := C(Cube,Tensor n)) (g := translatedDerivative n u v)
      (translatedDerivative_continuous n u v)

/-- Full convergence in the unchanged initial topology of ALL actual compact
derivatives. No norm on F or fixed Ck carrier has been installed. -/
theorem actualAverage_tendsto (u : F) (v : Source) :
    Tendsto (fun N => actualAverage N v u) atTop (𝓝 u) := by
  have h : Topology.IsInducing (allDerivativesLinear : F → JetTower) := ⟨rfl⟩
  apply h.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr (actualAverage_derivatives_tendsto u v)

/-- The intended same-N, all-three-spatial-coordinate approximant. -/
def actualFourierApproximation (N : ℕ) (u : F) : F :=
  actualAverage N (Pi.single 0 1)
    (actualAverage N (Pi.single 1 1) (actualAverage N (Pi.single 2 1) u))

/-- Every derivative of the ACTUAL three-coordinate approximant is the product
kernel applied to the corresponding ACTUAL derivative. This has no derivative
order cutoff, coefficient decay premise, or assumed smoothness of an integral. -/
theorem actualFourierApproximation_derivative (u : F) (N n : ℕ) (x : Source) :
    iteratedFDeriv ℝ n (actualFourierApproximation N u).val x =
      ∫ t₀ in -Real.pi..Real.pi, kernel N t₀ •
        (∫ t₁ in -Real.pi..Real.pi, kernel N t₁ •
          (∫ t₂ in -Real.pi..Real.pi, kernel N t₂ •
            iteratedFDeriv ℝ n u.val
              (x - t₀ • (Pi.single 0 1 : Source) - t₁ • (Pi.single 1 1 : Source) -
                t₂ • (Pi.single 2 1 : Source)))) := by
  unfold actualFourierApproximation
  rw [actualAverage_derivative]
  simp_rw [actualAverage_derivative]

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end


/-!
P6556 SOURCE FRAGMENT: after the actual carrier and ActualAverage.lean.
This file exposes the exact FINITE remaining Fourier adapter. The final theorem
is explicitly CONDITIONAL on that adapter and is NOT the completed density
theorem. The analytic kernel and all-order convergence are constructed in the
other fragments, rather than supplied through fields or hypotheses here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

/-- The actual real source directions, with ALL integer triples and ALL four TX
components. No coefficient regularity condition enters the ambient F. -/
def FourierDirections : Submodule ℝ F :=
  Submodule.span ℝ (Set.range txMode)

/-- Independent smoothing parameters eliminate the need to prove uniform
operator bounds, a diagonal theorem, or a same-N product-kernel limit. -/
def tripleAverage (N₀ N₁ N₂ : ℕ) (u : F) : F :=
  actualAverage N₀ (Pi.single 0 1)
    (actualAverage N₁ (Pi.single 1 1) (actualAverage N₂ (Pi.single 2 1) u))

theorem source_normalization_pos (k : Fin 3 → ℤ) :
    0 < NativeCutoffFourierPerturbation.normalization k := by
  unfold NativeCutoffFourierPerturbation.normalization
  split_ifs <;> positivity

theorem raw_cosine_as_source_mode (k : Fin 3 → ℤ) (A : Fin 4) (x : Source) :
    Real.cos (NativeCutoffFourierPerturbation.phase k x) • (Pi.single A 1 : TX) =
      (NativeCutoffFourierPerturbation.normalization k)⁻¹ •
        (txMode ⟨k, .cosine, A⟩).val x := by
  simp (config := {congrConsts := false}) only [txMode, txModeFunction, NativeCutoffFourierPerturbation.scalarMode,
    smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (source_normalization_pos k)), one_mul]

theorem raw_sine_as_source_mode (k : Fin 3 → ℤ) (A : Fin 4) (x : Source) :
    Real.sin (NativeCutoffFourierPerturbation.phase k x) • (Pi.single A 1 : TX) =
      (NativeCutoffFourierPerturbation.normalization k)⁻¹ •
        (txMode ⟨k, .sine, A⟩).val x := by
  simp (config := {congrConsts := false}) only [txMode, txModeFunction, NativeCutoffFourierPerturbation.scalarMode,
    smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (source_normalization_pos k)), one_mul]

/-- CONDITIONAL COMPOSITION ONLY. Its single unpaid hypothesis is identified
verbatim in INVENTORY.md. It is not a density field or a proof of that input.
The conclusion uses the FULL actual topology controlling every derivative.
-/
theorem FourierDirections_dense_of_tripleAverage
    (hfinite : ∀ (u : F) (N₀ N₁ N₂ : ℕ), tripleAverage N₀ N₁ N₂ u ∈ FourierDirections) :
    Dense (FourierDirections : Set F) := by
  intro u
  have h₁ : ∀ N₁ N₂ : ℕ,
      actualAverage N₁ (Pi.single 1 1) (actualAverage N₂ (Pi.single 2 1) u) ∈
        closure (FourierDirections : Set F) := by
    intro N₁ N₂
    apply isClosed_closure.mem_of_tendsto
      (actualAverage_tendsto
        (actualAverage N₁ (Pi.single 1 1) (actualAverage N₂ (Pi.single 2 1) u))
        (Pi.single 0 1))
    exact Filter.Eventually.of_forall fun N₀ => subset_closure (hfinite u N₀ N₁ N₂)
  have h₂ : ∀ N₂ : ℕ, actualAverage N₂ (Pi.single 2 1) u ∈
      closure (FourierDirections : Set F) := by
    intro N₂
    apply isClosed_closure.mem_of_tendsto
      (actualAverage_tendsto (actualAverage N₂ (Pi.single 2 1) u) (Pi.single 1 1))
    exact Filter.Eventually.of_forall fun N₁ => h₁ N₁ N₂
  apply isClosed_closure.mem_of_tendsto (actualAverage_tendsto u (Pi.single 2 1))
  exact Filter.Eventually.of_forall h₂

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end


/-!
P6556 SOURCE FRAGMENT: after the unchanged actual carrier, PositiveKernel and
ActualAverage. This proves the actual periodic change-of-period identity used
to expose finite Fourier support. It does not assume that identity or density.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

open SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

theorem subtract_axis_eq_update (x : Source) (i : Fin 3) (t : ℝ) :
    x - t • (Pi.single i 1 : Source) = Function.update x i (x i - t) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp (config := {congrConsts := false})
  · simp (config := {congrConsts := false}) [Pi.single_eq_of_ne hji, Function.update_of_ne hji]

/-- Actual coordinate sections of every u:F have the source's 2pi period. -/
theorem actual_coordinate_periodic (u : F) (x : Source) (i : Fin 3) :
    Function.Periodic (fun s => u.val (Function.update x i s)) (2 * Real.pi) := by
  intro s
  have he : Function.update x i (s + 2 * Real.pi) =
      Function.update x i s + latticeShift (Pi.single i 1 : Fin 3 → ℤ) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp (config := {congrConsts := false}) [latticeShift]
    · simp (config := {congrConsts := false}) [latticeShift, Pi.single_eq_of_ne hji, Function.update_of_ne hji]
  change u.val (Function.update x i (s+2*Real.pi)) = u.val (Function.update x i s)
  rw [he]
  exact periodic u (Pi.single i 1) (Function.update x i s)

theorem shifted_kernel_periodic (N : ℕ) (a : ℝ) :
    Function.Periodic (fun s => kernel N (a - s)) (2 * Real.pi) := by
  intro s
  have h := kernel_periodic N (a - s - 2 * Real.pi)
  have h₁ : (a - s - 2 * Real.pi) + 2 * Real.pi = a - s := by ring
  have h₂ : a - (s + 2 * Real.pi) = a - s - 2 * Real.pi := by ring
  change kernel N (a-(s+2*Real.pi)) = kernel N (a-s)
  rw [h₂]
  rw [h₁] at h
  exact h.symm

/-- ACTUAL periodic convolution identity on the complete source coordinate
period. This is stronger than a formal change of integration variables: it
earns the return from the shifted period to [-pi,pi]. -/
theorem actualAverage_coordinate_integral (u : F) (N : ℕ) (i : Fin 3) (x : Source) :
    (actualAverage N (Pi.single i 1) u).val x =
      ∫ y in -Real.pi..Real.pi,
        kernel N (x i - y) • u.val (Function.update x i y) := by
  let g : ℝ → TX := fun y =>
    kernel N (x i - y) • u.val (Function.update x i y)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro y
    dsimp [g]
    exact congrArg₂ (fun a b => a • b)
      (shifted_kernel_periodic N (x i) y) (actual_coordinate_periodic u x i y)
  have hid :
      (∫ t in -Real.pi..Real.pi, kernel N t • u.val (x - t • (Pi.single i 1 : Source))) =
        ∫ t in -Real.pi..Real.pi, g (x i - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [g]
    rw [subtract_axis_eq_update]
    congr 2
    ring
  change (∫ t in -Real.pi..Real.pi,
    kernel N t • u.val (x - t • (Pi.single i 1 : Source))) = _
  rw [hid, intervalIntegral.integral_comp_sub_left]
  have hp := hper.intervalIntegral_add_eq (x i - Real.pi) (-Real.pi)
  have h₁ : (x i - Real.pi) + 2 * Real.pi = x i - -Real.pi := by ring
  have h₂ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h₁, h₂] at hp
  exact hp

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end


/-!
P6556 SOURCE FRAGMENT: after PositiveKernel. This is ONE finite Laurent
polynomial, instantiated with the actual positive kernels. It is not an
infinite Fourier library, a density premise, or a summability hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

abbrev Frequency := Fin 3 → ℤ
abbrev SpatialPoint := NativeCutoffFourierPerturbation.Source

def sourceCharacter (k : Frequency) (x : SpatialPoint) : ℂ :=
  Complex.exp ((NativeCutoffFourierPerturbation.phase k x : ℂ) * Complex.I)

theorem source_phase_add (k l : Frequency) (x : SpatialPoint) :
    NativeCutoffFourierPerturbation.phase (k + l) x =
      NativeCutoffFourierPerturbation.phase k x + NativeCutoffFourierPerturbation.phase l x := by
  simp (config := {congrConsts := false}) only [actualPhaseFormula, Pi.add_apply, Int.cast_add,
    add_mul, Finset.sum_add_distrib]

theorem source_phase_neg (k : Frequency) (x : SpatialPoint) :
    NativeCutoffFourierPerturbation.phase (-k) x =
      -NativeCutoffFourierPerturbation.phase k x := by
  simp (config := {congrConsts := false}) only [actualPhaseFormula, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib]

theorem source_phase_single (i : Fin 3) (x : SpatialPoint) :
    NativeCutoffFourierPerturbation.phase (Pi.single i 1) x = x i := by
  classical
  simp (config := {congrConsts := false}) [actualPhaseFormula, Pi.single_apply]

def sourceCharacterHom (x : SpatialPoint) : Multiplicative Frequency →* ℂ where
  toFun k := sourceCharacter k.toAdd x
  map_one' := by simp (config := {congrConsts := false}) [sourceCharacter, actualPhaseFormula]
  map_mul' k l := by
    change sourceCharacter (k.toAdd + l.toAdd) x = _
    rw [sourceCharacter, source_phase_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rfl

def evaluateKernel (x : SpatialPoint) : AddMonoidAlgebra ℂ Frequency →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ Frequency (sourceCharacterHom x)

/-- q(x_i) has exactly the three actual integer frequencies 0,+e_i,-e_i. -/
def kernelBase (i : Fin 3) : AddMonoidAlgebra ℂ Frequency :=
  AddMonoidAlgebra.single 0 (1 / 2) +
    AddMonoidAlgebra.single (Pi.single i 1) (1 / 4) +
      AddMonoidAlgebra.single (-(Pi.single i 1 : Frequency)) (1 / 4)

theorem evaluateKernel_base (i : Fin 3) (x : SpatialPoint) :
    evaluateKernel x (kernelBase i) = (peak (x i) : ℂ) := by
  have hs (k : Frequency) (a : ℂ) :
      evaluateKernel x (AddMonoidAlgebra.single k a) = a * sourceCharacter k x := by
    change AddMonoidAlgebra.lift ℂ ℂ Frequency (sourceCharacterHom x)
      (AddMonoidAlgebra.single k a) = _
    rw [AddMonoidAlgebra.lift_single]
    rfl
  have hzero : sourceCharacter (0 : Frequency) x = 1 := by
    unfold sourceCharacter
    rw [actualPhaseFormula]
    simp (config := {congrConsts := false}) only [Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hplus : sourceCharacter (Pi.single i 1) x = Complex.exp ((x i : ℂ)*Complex.I) := by
    unfold sourceCharacter
    rw [source_phase_single]
  have hminus : sourceCharacter (-(Pi.single i 1 : Frequency)) x =
      Complex.exp ((-(x i) : ℝ)*Complex.I) := by
    unfold sourceCharacter
    rw [source_phase_neg, source_phase_single]
  rw [kernelBase, map_add, map_add, hs, hs, hs, hzero, hplus, hminus]
  simp (config := {congrConsts := false}) only [Complex.ofReal_neg, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold peak
  push_cast
  ring

/-- A single FINITE polynomial for independent cutoffs in all three coordinates.
Its finite support is constructed by ordinary finite-support ring operations. -/
def finiteKernelPolynomial (N : Fin 3 → ℕ) : AddMonoidAlgebra ℂ Frequency :=
  ∏ i : Fin 3, ((kernelMass (N i) : ℂ)⁻¹) • kernelBase i ^ N i

theorem evaluateKernel_product (N : Fin 3 → ℕ) (x : SpatialPoint) :
    evaluateKernel x (finiteKernelPolynomial N) =
      ((∏ i : Fin 3, kernel (N i) (x i) : ℝ) : ℂ) := by
  simp (config := {congrConsts := false}) only [finiteKernelPolynomial, map_prod, map_smul, map_pow, evaluateKernel_base,
    smul_eq_mul, kernel, div_eq_mul_inv, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  apply Finset.prod_congr rfl
  intro i hi
  ring

/-- CONSTRUCTED finite Fourier expansion of the ACTUAL product kernel. -/
theorem finiteKernel_expansion (N : Fin 3 → ℕ) (x : SpatialPoint) :
    ((∏ i : Fin 3, kernel (N i) (x i) : ℝ) : ℂ) =
      ∑ k ∈ (finiteKernelPolynomial N).support,
        finiteKernelPolynomial N k * sourceCharacter k x := by
  rw [← evaluateKernel_product]
  simpa (config := {congrConsts := false}) only [evaluateKernel, Finsupp.sum, sourceCharacterHom, Algebra.algebraMap_self, RingHom.id_apply] using
    AddMonoidAlgebra.lift_apply' (sourceCharacterHom x) (finiteKernelPolynomial N)

theorem sourceCharacter_sub (k : Frequency) (x y : SpatialPoint) :
    sourceCharacter k (x - y) = sourceCharacter k x * sourceCharacter (-k) y := by
  have hp : NativeCutoffFourierPerturbation.phase k (x - y) =
      NativeCutoffFourierPerturbation.phase k x - NativeCutoffFourierPerturbation.phase k y := by
    simp (config := {congrConsts := false}) only [actualPhaseFormula, Pi.sub_apply,
      mul_sub, Finset.sum_sub_distrib]
  unfold sourceCharacter
  rw [hp, source_phase_neg, Complex.ofReal_sub, Complex.ofReal_neg,
    sub_mul, neg_mul, sub_eq_add_neg, Complex.exp_add]

/-- Finite x/y separation, the exact input for the remaining integral-to-real-
source-span adapter. All mixed frequencies remain actual integer triples. -/
theorem shifted_finiteKernel_expansion (N : Fin 3 → ℕ) (x y : SpatialPoint) :
    ((∏ i : Fin 3, kernel (N i) (x i - y i) : ℝ) : ℂ) =
      ∑ k ∈ (finiteKernelPolynomial N).support,
        finiteKernelPolynomial N k * sourceCharacter k x * sourceCharacter (-k) y := by
  have h := finiteKernel_expansion N (x - y)
  simpa (config := {congrConsts := false}) only [Pi.sub_apply, sourceCharacter_sub, mul_assoc] using h

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556
end


/-!
P6556 SOURCE FRAGMENT: after the actual carrier, kernel/average sources,
FourierClosureReturn, PeriodicConvolutionReturn and FiniteKernelExpansion.
This is the concrete finite-range adapter; it does NOT assume hfinite.
SOURCE ONLY: the proposed proof is uncompiled and must not be credited before
ROOT qualification. The box is only an integration parameterization, not a new
tangent, completion, Fourier carrier or topology.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent

open SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.Density6556

abbrev BoxParameter := ℝ × (ℝ × ℝ)

def boxPoint (p : BoxParameter) : Source := ![p.1, p.2.1, p.2.2]

theorem boxPoint_continuous : Continuous boxPoint := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp (config := {congrConsts := false}) [boxPoint] <;> fun_prop

def intervalMeasure : Measure ℝ := volume.restrict (Icc (-Real.pi) Real.pi)

instance intervalMeasure_isFinite : IsFiniteMeasure intervalMeasure := by
  unfold intervalMeasure
  infer_instance

def boxMeasure : Measure BoxParameter :=
  intervalMeasure.prod (intervalMeasure.prod intervalMeasure)

def boxIntegral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Source → W) : W := ∫ p, f (boxPoint p) ∂boxMeasure

theorem box_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Source → W} (hf : Continuous f) : Integrable (fun p => f (boxPoint p)) boxMeasure := by
  let K : Set BoxParameter := Icc (-Real.pi) Real.pi ×ˢ (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn (fun q => f (boxPoint q)) K (volume : Measure BoxParameter) :=
    (hf.comp boxPoint_continuous).continuousOn.integrableOn_compact hK
  change Integrable (fun q => f (boxPoint q)) ((volume : Measure BoxParameter).restrict K) at hi
  simpa (config := {congrConsts := false}) only [boxMeasure, intervalMeasure, Measure.prod_restrict, K] using hi

theorem boxIntegral_eq_iterated {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {f : Source → W} (hf : Continuous f) :
    boxIntegral f = ∫ y₀ in -Real.pi..Real.pi,
      ∫ y₁ in -Real.pi..Real.pi, ∫ y₂ in -Real.pi..Real.pi, f ![y₀, y₁, y₂] := by
  have hi := box_integrable hf
  unfold boxIntegral boxMeasure
  rw [integral_prod _ hi]
  have hinner : ∀ y₀ : ℝ,
      Integrable (fun p : ℝ × ℝ => f ![y₀, p.1, p.2])
        (intervalMeasure.prod intervalMeasure) := by
    intro y₀
    have hc : Continuous (fun p : ℝ × ℝ => f ![y₀, p.1, p.2]) := by
      apply hf.comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp (config := {congrConsts := false}) <;> fun_prop
    let K : Set (ℝ × ℝ) := Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have h : IntegrableOn (fun q : ℝ × ℝ => f ![y₀,q.1,q.2]) K volume :=
      hc.continuousOn.integrableOn_compact hK
    change Integrable (fun q : ℝ × ℝ => f ![y₀,q.1,q.2]) (volume.restrict K) at h
    simpa (config := {congrConsts := false}) only [intervalMeasure, Measure.prod_restrict, K] using h
  simp_rw [boxPoint, integral_prod _ (hinner _)]
  change (∫ y₀ in Icc (-Real.pi) Real.pi,
    ∫ y₁ in Icc (-Real.pi) Real.pi, ∫ y₂ in Icc (-Real.pi) Real.pi, f ![y₀,y₁,y₂]) = _
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with y₀
  rw [intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with y₁
  rw [intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]

theorem boxIntegral_finset_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {I : Type*} (s : Finset I) (f : I → Source → W)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    boxIntegral (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, boxIntegral (f i) := by
  exact integral_finset_sum s (fun i hi => box_integrable (hf i hi))

theorem boxIntegral_const_mul (c : ℂ) (f : Source → ℂ) :
    boxIntegral (fun y => c * f y) = c * boxIntegral f := by
  exact integral_const_mul c _

theorem sourceCharacter_continuous (k : Frequency) : Continuous (sourceCharacter k) := by
  change Continuous (fun x : Source => Complex.exp ((((∑ i, (k i : ℝ)*x i) : ℝ) : ℂ)*Complex.I))
  fun_prop

theorem tripleAverage_as_boxIntegral (u : F) (N₀ N₁ N₂ : ℕ) (x : Source) :
    (tripleAverage N₀ N₁ N₂ u).val x =
      boxIntegral (fun y =>
        (kernel N₀ (x 0 - y 0) * kernel N₁ (x 1 - y 1) * kernel N₂ (x 2 - y 2)) •
          u.val y) := by
  have hc : Continuous (fun y : Source =>
      (kernel N₀ (x 0 - y 0) * kernel N₁ (x 1 - y 1) * kernel N₂ (x 2 - y 2)) • u.val y) := by
    have h₀ : Continuous (fun y : Source => kernel N₀ (x 0 - y 0)) :=
      (kernel_continuous N₀).comp (continuous_const.sub (continuous_apply 0))
    have h₁ : Continuous (fun y : Source => kernel N₁ (x 1 - y 1)) :=
      (kernel_continuous N₁).comp (continuous_const.sub (continuous_apply 1))
    have h₂ : Continuous (fun y : Source => kernel N₂ (x 2 - y 2)) :=
      (kernel_continuous N₂).comp (continuous_const.sub (continuous_apply 2))
    exact ((h₀.mul h₁).mul h₂).smul (smooth u).continuous
  rw [boxIntegral_eq_iterated hc]
  unfold tripleAverage
  rw [actualAverage_coordinate_integral]
  apply intervalIntegral.integral_congr
  intro y₀ hy₀
  dsimp only
  rw [actualAverage_coordinate_integral]
  simp (config := {congrConsts := false}) only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro y₁ hy₁
  dsimp only
  rw [actualAverage_coordinate_integral]
  simp (config := {congrConsts := false}) only [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro y₂ hy₂
  dsimp only
  have hv : Function.update (Function.update (Function.update x 0 y₀) 1 y₁) 2 y₂ =
      (![y₀,y₁,y₂] : Source) := by
    funext i
    fin_cases i <;> simp (config := {congrConsts := false})
  rw [hv]
  simp (config := {congrConsts := false}) only [smul_smul]
  change (kernel N₀ (x 0-y₀) * (kernel N₁ (x 1-y₁) * kernel N₂ (x 2-y₂))) • u.val ![y₀,y₁,y₂] =
    ((kernel N₀ (x 0-y₀) * kernel N₁ (x 1-y₁)) * kernel N₂ (x 2-y₂)) • u.val ![y₀,y₁,y₂]
  rw [mul_assoc]

def convolutionCoefficient (u : F) (N : Fin 3 → ℕ) (k : Frequency) (A : Fin 4) : ℂ :=
  finiteKernelPolynomial N k *
    boxIntegral (fun y => sourceCharacter (-k) y * (u.val y A : ℂ))

/-- The actual finite normalized source sum supplied by the convolution. -/
def finiteConvolutionDirection (u : F) (N : Fin 3 → ℕ) : F :=
  ∑ k ∈ (finiteKernelPolynomial N).support,
    ((∑ A : Fin 4, ((convolutionCoefficient u N k A).re /
      NativeCutoffFourierPerturbation.normalization k) • txMode ⟨k, .cosine, A⟩) +
    (∑ A : Fin 4, (-(convolutionCoefficient u N k A).im /
      NativeCutoffFourierPerturbation.normalization k) • txMode ⟨k, .sine, A⟩))

theorem finiteConvolutionDirection_mem (u : F) (N : Fin 3 → ℕ) :
    finiteConvolutionDirection u N ∈ FourierDirections := by
  unfold finiteConvolutionDirection
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro A hA
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, .cosine, A⟩, rfl⟩)
  · apply Submodule.sum_mem
    intro A hA
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, .sine, A⟩, rfl⟩)

theorem tripleAverage_component_complex (u : F) (N₀ N₁ N₂ : ℕ) (x : Source) (A : Fin 4) :
    (((tripleAverage N₀ N₁ N₂ u).val x A : ℝ) : ℂ) =
      ∑ k ∈ (finiteKernelPolynomial ![N₀, N₁, N₂]).support,
        convolutionCoefficient u ![N₀, N₁, N₂] k A * sourceCharacter k x := by
  let N : Fin 3 → ℕ := ![N₀, N₁, N₂]
  let L : TX →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj A)
  have hc : Continuous (fun y : Source =>
      (∏ i : Fin 3, kernel (N i) (x i - y i)) • u.val y) := by
    apply Continuous.smul
    · apply continuous_finset_prod
      intro i hi
      exact (kernel_continuous (N i)).comp (continuous_const.sub (continuous_apply i))
    · exact (smooth u).continuous
  have hcomponent : (((tripleAverage N₀ N₁ N₂ u).val x A : ℝ) : ℂ) =
      boxIntegral (fun y =>
        ((∏ i : Fin 3, kernel (N i) (x i - y i) : ℝ) : ℂ) * (u.val y A : ℂ)) := by
    rw [tripleAverage_as_boxIntegral]
    have h := L.integral_comp_comm (box_integrable hc)
    simpa (config := {congrConsts := false}) [L, N, boxIntegral, Fin.prod_univ_succ, smul_eq_mul, map_smul,
      Complex.real_smul, mul_assoc] using h.symm
  rw [hcomponent]
  simp_rw [shifted_finiteKernel_expansion, Finset.sum_mul]
  rw [boxIntegral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [show (fun y : Source =>
        (finiteKernelPolynomial N k * sourceCharacter k x * sourceCharacter (-k) y) *
          (u.val y A : ℂ)) =
      (fun y => (finiteKernelPolynomial N k * sourceCharacter k x) *
        (sourceCharacter (-k) y * (u.val y A : ℂ))) by funext y; ring]
    rw [boxIntegral_const_mul]
    unfold convolutionCoefficient
    ring
  · intro k hk
    exact ((continuous_const.mul continuous_const).mul (sourceCharacter_continuous (-k))).mul
      (Complex.continuous_ofReal.comp ((continuous_apply A).comp (smooth u).continuous))

theorem finiteConvolutionDirection_apply (u : F) (N : Fin 3 → ℕ) (x : Source) (A : Fin 4) :
    (finiteConvolutionDirection u N).val x A =
      ∑ k ∈ (finiteKernelPolynomial N).support,
        ((convolutionCoefficient u N k A).re * Real.cos (NativeCutoffFourierPerturbation.phase k x) -
          (convolutionCoefficient u N k A).im * Real.sin (NativeCutoffFourierPerturbation.phase k x)) := by
  simp (config := {congrConsts := false}) only [finiteConvolutionDirection, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    txMode, txModeFunction, NativeCutoffFourierPerturbation.scalarMode]
  simp (config := {congrConsts := false}) only [Pi.single_apply]
  simp (config := {congrConsts := false}) only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  apply Finset.sum_congr rfl
  intro k hk
  field_simp [ne_of_gt (source_normalization_pos k)]
  simp (config := {congrConsts := false}) only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The decisive finite-range identity. Every input is constructed above. -/
theorem tripleAverage_eq_finiteConvolutionDirection (u : F) (N₀ N₁ N₂ : ℕ) :
    tripleAverage N₀ N₁ N₂ u = finiteConvolutionDirection u ![N₀, N₁, N₂] := by
  apply Subtype.ext
  funext x
  funext A
  have h := congrArg Complex.re (tripleAverage_component_complex u N₀ N₁ N₂ x A)
  rw [finiteConvolutionDirection_apply]
  simpa (config := {congrConsts := false}) only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, sourceCharacter,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero, mul_one] using h

theorem tripleAverage_mem_FourierDirections (u : F) (N₀ N₁ N₂ : ℕ) :
    tripleAverage N₀ N₁ N₂ u ∈ FourierDirections := by
  rw [tripleAverage_eq_finiteConvolutionDirection]
  exact finiteConvolutionDirection_mem u ![N₀, N₁, N₂]

/-- UNCONDITIONAL PROPOSED DENSITY THEOREM. The actual carrier is full smooth
periodic R^3 -> R^4 with topology of every actual compact derivative. The
approximation theorem is quantified over every derivative order; this theorem
returns its finite native real Fourier range to topological density.
UNCOMPILED: no acceptance or C3 credit is claimed before ROOT qualification. -/
theorem actual_finite_real_source_Fourier_dense : Dense (FourierDirections : Set F) :=
  FourierDirections_dense_of_tripleAverage tripleAverage_mem_FourierDirections

end SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent
end
