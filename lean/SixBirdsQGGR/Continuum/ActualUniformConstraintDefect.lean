import SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Module.ZLattice.Summable
import SixBirdsQGGR.Continuum.ActualConstraintBrackets

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsQGGR.Continuum.ActualConstraintBrackets

noncomputable section
namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
private abbrev Source := SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source
open ActualSmoothFiniteJetDomain SmoothTangent
private abbrev actualTensorSpace (n : ℕ) : NormedSpace ℝ (Tensor n) :=
  ContinuousMultilinearMap.normedSpace
attribute [local instance] actualTensorSpace
private abbrev actualJetSpace (n : ℕ) : NormedSpace ℝ (FiniteJet n) := Pi.normedSpace
attribute [local instance] actualJetSpace
private abbrev actualContinuousTensorSpace (n : ℕ) : NormedSpace ℝ C(Cube,Tensor n) :=
  ContinuousMap.normedSpace
private abbrev actualContinuousJetSpace (n : ℕ) : NormedSpace ℝ C(Cube,FiniteJet n) :=
  ContinuousMap.normedSpace
end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
attribute [local instance] SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.actualTensorSpace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.actualJetSpace
attribute [local instance] SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.actualContinuousTensorSpace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.actualContinuousJetSpace

/- Frozen input: UniformJetSeminormBounds.lean -/

/-!
P6578 source candidate, NOT COMPILED. ROOT owns qualification/integration.
This file proves compact finite-jet constants from independent density data.
The final finite-sum lemma deliberately exposes the independent coefficient
estimate: it is NOT a claimed formal proof of DERIVATION.md (1.3)/(3.4).
No axiom, target-valued record, norm on F, or global native-K premise.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

private theorem actual_norm_sum_le {ι E : Type*} [NormedAddCommGroup E]
    (I : Finset ι) (v : ι → E) : ‖∑ j ∈ I, v j‖ ≤ ∑ j ∈ I, ‖v j‖ :=
  norm_sum_le _ _

private theorem actual_norm_smul_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (v : E) (B : ℝ) (hb : ‖v‖ ≤ B) : ‖a • v‖ ≤ |a| * B := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)

/-- This is a seminorm observation, not a norm/typeclass on the full F. -/
def p (s : ℕ) (u : F) : ℝ := ‖J s u‖
attribute [reducible] p

private theorem actual_p_nonneg (s : ℕ) (u : F) : 0 ≤ p s u := norm_nonneg (J s u)

theorem jetAt_norm_le (s : ℕ) (u : F) (x : Cube) :
    ‖jetAt s u x.val‖ ≤ p s u :=
  (J s u).norm_coe_le_norm x

/-- Jointness follows from the ACCEPTED finite-jet observation CLM and
continuous evaluation on the actual compact cube. -/
def jetGraph (m : ℕ) (ux : F × Cube) : Carrier m :=
  (ux.2.val, J m ux.1 ux.2)

theorem jetGraph_continuous (m : ℕ) : Continuous (jetGraph m) := by
  exact (continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_eval.comp
      (((J m).continuous.comp continuous_fst).prodMk continuous_snd))

@[simp] theorem jetGraph_actual (m : ℕ) (u : F) (x : Cube) :
    jetGraph m (u,x) = (x.val,jetAt m u x.val) := rfl

def jetImage (K : Set F) (m : ℕ) : Set (Carrier m) :=
  jetGraph m '' (K ×ˢ (Set.univ : Set Cube))

theorem jetImage_compact (K : Set F) (hK : IsCompact K) (m : ℕ) :
    IsCompact (jetImage K m) :=
  (hK.prod isCompact_univ).image (jetGraph_continuous m)

theorem actual_mem_jetImage (K : Set F) (m : ℕ) (u : F)
    (hu : u ∈ K) (x : Cube) :
    (x.val,jetAt m u x.val) ∈ jetImage K m :=
  ⟨(u,x),⟨hu,Set.mem_univ x⟩,rfl⟩

theorem jetImage_subset_locus (K : Set F) (ell m : ℕ)
    (Ω : Set (Carrier ell))
    (hadmit : ∀ u ∈ K, ∀ x : Cube, (x.val,jetAt ell u x.val) ∈ Ω) :
    jetImage K (ell+m) ⊆ jetLocus ell m Ω := by
  rintro q ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
  exact (jetLocus_actual ell m Ω u x.val).mpr (hadmit u hu x)

/-- No high-seminorm bound is an input. Compactness of actual jets and
independently constructed smooth prolongation supply the bound. -/
theorem uniform_prolongedJet_bound (K : Set F) (hK : IsCompact K)
    (ell m : ℕ) (V : Carrier ell → TX) (Ω : Set (Carrier ell))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hadmit : ∀ u ∈ K, ∀ x : Cube, (x.val,jetAt ell u x.val) ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ x : Cube,
      ‖prolongedJet ell m V (x.val,jetAt (ell+m) u x.val)‖ ≤ C := by
  have hc : ContinuousOn (prolongedJet ell m V) (jetImage K (ell+m)) :=
    (prolongedJet_smooth ell m V Ω hΩ hV).continuousOn.mono
      (jetImage_subset_locus K ell m Ω hadmit)
  obtain ⟨C,hC⟩ := (jetImage_compact K hK (ell+m)).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro u hu x
  exact (hC _ (actual_mem_jetImage K (ell+m) u hu x)).trans (le_max_left _ _)

/-- Operator norm only BETWEEN FINITE JET SPACES. The jet-slot inclusion has
norm at most1; no norm or derivative operator norm on F is introduced. -/
def jetResponseOperator (ell m : ℕ) (V : Carrier ell → TX)
    (q : Carrier (ell+m)) : FiniteJet (ell+m) →L[ℝ] FiniteJet m :=
  (fderiv ℝ (prolongedJet ell m V) q).comp
    (ContinuousLinearMap.inr ℝ Source (FiniteJet (ell+m)))

theorem jetResponseOperator_smooth (ell m : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (jetResponseOperator ell m V) (jetLocus ell m Ω) := by
  exact ((prolongedJet_smooth ell m V Ω hΩ hV).fderiv_of_isOpen
    (jetLocus_open ell m Ω hΩ) (by simp (config := {congrConsts := false}))).clm_comp contDiffOn_const

theorem uniform_response_operator_bound (K : Set F) (hK : IsCompact K)
    (ell m : ℕ) (V : Carrier ell → TX) (Ω : Set (Carrier ell))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hadmit : ∀ u ∈ K, ∀ x : Cube, (x.val,jetAt ell u x.val) ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ x : Cube,
      ‖jetResponseOperator ell m V (x.val,jetAt (ell+m) u x.val)‖ ≤ C := by
  have hc : ContinuousOn (jetResponseOperator ell m V)
      (jetImage K (ell+m)) :=
    (jetResponseOperator_smooth ell m V Ω hΩ hV).continuousOn.mono
      (jetImage_subset_locus K ell m Ω hadmit)
  obtain ⟨C,hC⟩ := (jetImage_compact K hK (ell+m)).exists_bound_of_continuousOn
    (f := jetResponseOperator ell m V) hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro u hu x
  exact (hC _ (actual_mem_jetImage K (ell+m) u hu x)).trans (le_max_left _ _)

/-- Actual original-brick applicability: Generator contains independent local
density/smoothness/admission, not a desired response bound. The accepted
normal/shift constructors and P6570 beta constructor populate these DATA. -/
theorem actual_generator_uniform_response_operator_bound
    {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (X : ActualSmoothConstraintDomain.NullQuotient.Generator c hepsilon) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ‖jetResponseOperator X.order m X.density
        (x.val,jetAt (X.order+m) (S c modes hepsilon a) x.val)‖ ≤ C := by
  have hadmit : ∀ u ∈ BrickImage c modes hepsilon, ∀ x : Cube,
      (x.val,jetAt X.order u x.val) ∈ X.locus := by
    rintro u ⟨a,rfl⟩ x
    exact X.admitted a x.val
  obtain ⟨C,hC,hbound⟩ := uniform_response_operator_bound
    (BrickImage c modes hepsilon) (actualBrickImage_isCompact c modes hepsilon)
    X.order m X.density X.locus X.open_locus X.smooth_density hadmit
  exact ⟨C,hC,fun a x => hbound _ ⟨a,rfl⟩ x⟩

/-- Actual nonlinear-output constants, earned uniformly on the same original
brick by the compact prolonged-jet image, rather than assumed as estimates. -/
theorem actual_generator_uniform_field_bound
    {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (X : ActualSmoothConstraintDomain.NullQuotient.Generator c hepsilon) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Coefficients c modes epsilon,
      p m (X.field a) ≤ C := by
  have hadmit : ∀ u ∈ BrickImage c modes hepsilon, ∀ x : Cube,
      (x.val,jetAt X.order u x.val) ∈ X.locus := by
    rintro u ⟨a,rfl⟩ x
    exact X.admitted a x.val
  obtain ⟨C,hC,hbound⟩ := uniform_prolongedJet_bound
    (BrickImage c modes hepsilon) (actualBrickImage_isCompact c modes hepsilon)
    X.order m X.density X.locus X.open_locus X.smooth_density hadmit
  refine ⟨C,hC,?_⟩
  intro a
  apply (ContinuousMap.norm_le (J m (X.field a)) hC).mpr
  intro x
  change ‖(fun i : Fin (m+1) =>
    iteratedFDeriv ℝ i.val (X.field a).val x.val)‖ ≤ C
  rw [X.field_eq a,
    prolongedJet_actual X.order m X.density X.locus X.open_locus X.smooth_density
      (S c modes hepsilon a) x.val (X.admitted a x.val)]
  exact hbound _ ⟨a,rfl⟩ x

/-- The constants above apply to every literal finite restriction, without
changing epsilon or adding a regulator parameter to the compact set. -/
theorem actual_generator_projected_base_response_operator_bound
    {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (X : ActualSmoothConstraintDomain.NullQuotient.Generator c hepsilon) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Coefficients c modes epsilon,
      ∀ I : Finset ℕ, ∀ x : Cube,
      ‖jetResponseOperator X.order m X.density
        (x.val,jetAt (X.order+m) (finiteProjection I (S c modes hepsilon a)) x.val)‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := actual_generator_uniform_response_operator_bound c hepsilon X m
  refine ⟨C,hC,?_⟩
  intro a I x
  rw [finiteProjection_S c hepsilon]
  exact hbound (restrictCoefficient c modes hepsilon I a) x

/-- Genuine finite projection acts diagonally under every accepted derivative
observation. This lemma is independent of shell ordering. -/
theorem derivative_finiteProjection (I : Finset ℕ) (u : F) (n : ℕ) :
    derivativeOnCube n (finiteProjection I u) =
      ∑ j ∈ I, coefficient (modes j) u • derivativeOnCube n (txMode (modes j)) := by
  rw [finiteProjection_apply]
  change derivativeLinear n (∑ j ∈ I, coefficient (modes j) u • txMode (modes j)) = _
  simp (config := {congrConsts := false}) only [map_sum,map_smul]
  rfl

theorem derivative_mode_norm_bound (j n : ℕ) :
    ‖derivativeOnCube n (txMode (modes j))‖ ≤
      amplitudeBound * (3*frequencySize (modes j))^n := by
  have hA := amplitudeBound_nonneg
  have hK : 0 ≤ frequencySize (modes j) := norm_nonneg _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact actual_mode_derivative_bound (modes j) n x.val

/-- Finite summation half of the universal law. hcoeff is the INDEPENDENT
IBP coefficient estimate, NOT the requested projection/tail conclusion.
DERIVATION.md §§1–3 proves its required actual instance at written scope;
the direct product-measure IBP mechanization is explicitly still unpaid. -/
theorem finiteProjection_bound_of_weighted_coefficients
    (I : Finset ℕ) (u : F) (n : ℕ) (H : ℝ) (w : ℕ → ℝ)
    (hcoeff : ∀ j ∈ I,
      |coefficient (modes j) u| *
        (amplitudeBound * (3*frequencySize (modes j))^n) ≤ H * w j) :
    ‖derivativeOnCube n (finiteProjection I u)‖ ≤ H * ∑ j ∈ I, w j := by
  rw [derivative_finiteProjection]
  calc
    _ ≤ ∑ j ∈ I,
        ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ :=
      SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_norm_sum_le I
        (fun j : ℕ => coefficient (modes j) u • derivativeOnCube n (txMode (modes j)))
    _ ≤ ∑ j ∈ I, H*w j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (actual_norm_smul_bound (coefficient (modes j) u)
        (derivativeOnCube n (txMode (modes j)))
        (amplitudeBound*(3*frequencySize (modes j))^n) (derivative_mode_norm_bound j n)).trans (hcoeff j hj)
    _ = H * ∑ j ∈ I, w j := by rw [Finset.mul_sum]

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate

end

/- Frozen input: ActualPeriodicCoefficientIBP.lean -/

/-!
P6578 SOURCE CANDIDATE, uncompiled. ROOT alone compiles/integrates.
This attacks the analytic leaf directly on Brick.sourceMeasure and the
literal scalarMode/component coefficient integrands. No supplied Fourier
decay estimate or projection/tail hypothesis occurs.

The direct product-measure IBP law below is the decisive first application;
the all-direction iteration, explicit elliptic operator and lattice/density
return in DERIVATION.md still need mechanization. No full formal rate claim.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualPeriodicCoefficientIBP
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation

abbrev RemainingSource := Fin 2 → ℝ
def remainingMeasure : Measure RemainingSource :=
  Measure.pi (fun _ : Fin 2 => intervalMeasure)

instance remainingMeasure_finite : IsFiniteMeasure remainingMeasure := by
  unfold remainingMeasure
  infer_instance

def «partial» (i : Fin 3) (f : Source → ℝ) (x : Source) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partial_smooth (i : Fin 3) (f : Source → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ («partial» i f) :=
  (hf.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).clm_apply contDiff_const

/-- The literal sourceMeasure, sliced in ANY one of the THREE source
coordinates. The other two coordinates remain in their original interval
product measure. Compact continuity earns integrability before Fubini. -/
theorem sourceIntegral_coordinate (i : Fin 3) (f : Source → ℝ)
    (hf : Continuous f) :
    (∫ x, f x ∂sourceMeasure) =
      ∫ y : RemainingSource,
        ∫ t, f (i.insertNth t y) ∂intervalMeasure ∂remainingMeasure := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hmp : MeasurePreserving e
      (intervalMeasure.prod remainingMeasure) sourceMeasure := by
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin 3 => intervalMeasure) i).symm
  have hi : Integrable (f ∘ e) (intervalMeasure.prod remainingMeasure) :=
    hmp.integrable_comp_of_integrable (source_integrable hf)
  calc
    _ = ∫ p, f (e p) ∂(intervalMeasure.prod remainingMeasure) :=
      (hmp.integral_comp' f).symm
    _ = ∫ y : RemainingSource, ∫ t, (f ∘ e) (t,y) ∂intervalMeasure ∂remainingMeasure :=
      integral_prod_symm (f ∘ e) hi
    _ = _ := by
      simp (config := {congrConsts := false}) only [Function.comp_def,e,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk]

theorem insertLine_continuous (i : Fin 3) (y : RemainingSource) :
    Continuous (fun t : ℝ => (i.insertNth t y : Source)) := by
  have h := (contDiff_update (𝕜 := ℝ) (∞)
    ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) 0 y) i).continuous
  change Continuous (fun t : ℝ => update ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) 0 y) i t) at h
  have he : (fun t : ℝ => update ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) 0 y) i t) =
      (fun t : ℝ => (i.insertNth t y : Source)) := by
    funext t
    exact Fin.update_insertNth (α := fun _ : Fin 3 => ℝ) i 0 t y
  rwa [he] at h

theorem insertLine_hasDerivAt (i : Fin 3) (y : RemainingSource)
    (f : Source → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun r => f (i.insertNth r y))
      («partial» i f (i.insertNth t y)) t := by
  have hd := ((hf.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_update ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) 0 y) i t)
  simpa (config := {congrConsts := false}) only [Function.comp_def,Fin.update_insertNth,«partial»] using hd

/-- A periodic scalar function has equal face values for every fixed choice
of the other two coordinates. No compact support assumption is substituted. -/
theorem insertLine_endpoints (i : Fin 3) (y : RemainingSource)
    (f : Source → ℝ)
    (hf : ∀ z x, f (x+latticeShift z) = f x) :
    f (i.insertNth Real.pi y) = f (i.insertNth (-Real.pi) y) := by
  have he : (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) Real.pi y =
      (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) (-Real.pi) y + latticeShift (Pi.single i (1:ℤ)) := by
    rw [← Fin.update_insertNth (α := fun _ : Fin 3 => ℝ) i 0 Real.pi y,
      ← Fin.update_insertNth (α := fun _ : Fin 3 => ℝ) i 0 (-Real.pi) y]
    ext j
    by_cases hj : j = i
    · subst j
      simp (config := {congrConsts := false}) only [Function.update_self,Pi.add_apply,latticeShift,Pi.single_eq_same,
        Int.cast_one,one_mul]
      ring
    · simp (config := {congrConsts := false}) only [Function.update_of_ne hj,Pi.add_apply,latticeShift,
        Pi.single_eq_of_ne hj,Int.cast_zero,zero_mul,add_zero]
  rw [he]
  exact hf _ _

theorem intervalMeasure_ibp (f df g dg : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hg : ∀ t, HasDerivAt g (dg t) t)
    (hdf : Continuous df) (hdg : Continuous dg)
    (hfe : f Real.pi = f (-Real.pi))
    (hge : g Real.pi = g (-Real.pi)) :
    (∫ t, f t * dg t ∂intervalMeasure) =
      -(∫ t, df t * g t ∂intervalMeasure) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -Real.pi) (b := Real.pi)
    (fun t _ => hf t) (fun t _ => hg t)
    (hdf.intervalIntegrable _ _) (hdg.intervalIntegrable _ _)
  rw [hfe,hge,sub_self,zero_sub] at h
  simpa (config := {congrConsts := false}) only [intervalMeasure,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hπ] using h

/-- ACTUAL periodic product-measure integration by parts, for every source
coordinate. Smoothness/periodicity are independent regularity properties;
no coefficient-decay or shell-rate premise is used. -/
theorem sourceIntegral_partial_ibp (i : Fin 3) (f g : Source → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ z x, f (x+latticeShift z) = f x)
    (pg : ∀ z x, g (x+latticeShift z) = g x) :
    (∫ x, f x * «partial» i g x ∂sourceMeasure) =
      -(∫ x, «partial» i f x * g x ∂sourceMeasure) := by
  change (∫ x, (f*«partial» i g) x ∂sourceMeasure) =
    -(∫ x, («partial» i f*g) x ∂sourceMeasure)
  rw [sourceIntegral_coordinate i _
      (hf.continuous.mul (partial_smooth i g hg).continuous),
    sourceIntegral_coordinate i _
      ((partial_smooth i f hf).continuous.mul hg.continuous),← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  exact intervalMeasure_ibp
    (fun t => f ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) t y))
    (fun t => «partial» i f ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) t y))
    (fun t => g ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) t y))
    (fun t => «partial» i g ((Fin.insertNth (α := fun _ : Fin 3 => ℝ) i) t y))
    (insertLine_hasDerivAt i y f hf) (insertLine_hasDerivAt i y g hg)
    ((partial_smooth i f hf).continuous.comp (insertLine_continuous i y))
    ((partial_smooth i g hg).continuous.comp (insertLine_continuous i y))
    (insertLine_endpoints i y f pf) (insertLine_endpoints i y g pg)

/-- First decisive coefficient application: the literal raw component/mode
pairing, exactly as in Brick.coefficient, receives the derived periodic IBP
law on Brick.sourceMeasure. No normalized Haar or abstract circle adapter. -/
theorem actual_coefficient_partial_ibp (u : F) (m : Mode) (i : Fin 3) :
    (∫ x, «partial» i (fun y => u.val y m.component) x * scalarMode m x
      ∂sourceMeasure) =
      -(∫ x, u.val x m.component * «partial» i (scalarMode m) x ∂sourceMeasure) := by
  have hf : ContDiff ℝ ∞ (fun y => u.val y m.component) :=
    contDiff_pi.mp (smooth u) m.component
  have pf : ∀ z x, u.val (x+latticeShift z) m.component = u.val x m.component := by
    intro z x
    exact congrFun (periodic u z x) m.component
  have h := sourceIntegral_partial_ibp i
    (fun y => u.val y m.component) (scalarMode m) hf (scalarMode_smooth m)
    pf (scalarMode_periodic m)
  linarith

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualPeriodicCoefficientIBP

end

/- Frozen input: ActualMomentRecurrence.lean -/

/-! P6579 SOURCE ONLY. ROOT compiles. One actual periodic-IBP recurrence
for all source derivative orders, followed by the explicit elliptic multiplier.
No coefficient/tail bound is an input, and F remains nonnormed. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualMomentRecurrence
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualPeriodicCoefficientIBP

abbrev Freq := Fin 3 → ℤ

def scalarSpace : Submodule ℝ (Source → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ z x, f (x+latticeShift z) = f x}
  zero_mem' := ⟨contDiff_const,by intro z x; rfl⟩
  add_mem' := by
    rintro f g ⟨hf,pf⟩ ⟨hg,pg⟩
    exact ⟨hf.add hg,fun z x => by change f _+g _=f _+g _; rw [pf,pg]⟩
  smul_mem' := by
    rintro a f ⟨hf,pf⟩
    exact ⟨contDiff_const.mul hf,fun z x => by change a*f _=a*f _; rw [pf]⟩

abbrev SF := scalarSpace
theorem sf_smooth (f : SF) : ContDiff ℝ ∞ f.val := f.property.1
theorem sf_periodic (f : SF) : ∀ z x, f.val (x+latticeShift z) = f.val x :=
  f.property.2

def component (u : F) (A : Fin 4) : SF :=
  ⟨fun x => u.val x A,contDiff_pi.mp (smooth u) A,
    fun z x => congrFun (periodic u z x) A⟩

def D (v : Source) (f : SF) : SF :=
  ⟨fun x => fderiv ℝ f.val x v,
    ((sf_smooth f).fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).clm_apply contDiff_const,by
      intro z x
      have he : (fun y => f.val (y+latticeShift z)) = f.val :=
        funext (sf_periodic f z)
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f.val)
        (x := x) (latticeShift z)
      rw [he] at h
      exact congrArg (fun L : Source →L[ℝ] ℝ => L v) h.symm⟩

def Dpow (v : Source) (b : ℕ) (f : SF) : SF := (D v)^[b] f

theorem Dpow_zero (v : Source) (f : SF) : Dpow v 0 f = f := rfl
theorem Dpow_succ (v : Source) (b : ℕ) (f : SF) :
    Dpow v (b+1) f = D v (Dpow v b f) := by
  exact Function.iterate_succ_apply' (D v) b f

def axis (i : Fin 3) : Source := Pi.single i 1

theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by
  simp (config := {congrConsts := false}) [axis,Pi.norm_single]

theorem D_decomposition (v : Source) (f : SF) :
    D v f = ∑ i : Fin 3, v i • D (axis i) f := by
  apply Subtype.ext
  funext x
  change fderiv ℝ f.val x v = ∑ i : Fin 3, v i * fderiv ℝ f.val x (axis i)
  have hv : v = ∑ i : Fin 3, v i • axis i := by
    ext j
    simp (config := {congrConsts := false}) [axis,Pi.single_apply]
  conv_lhs => rw [hv,map_sum]
  simp (config := {congrConsts := false}) only [map_smul,smul_eq_mul]

def cosPair (k : Freq) (f : SF) : ℝ :=
  ∫ x, f.val x * Real.cos (phase k x) ∂sourceMeasure
def sinPair (k : Freq) (f : SF) : ℝ :=
  ∫ x, f.val x * Real.sin (phase k x) ∂sourceMeasure
def moment (k : Freq) (f : SF) : ℂ := ⟨cosPair k f,sinPair k f⟩

theorem rawCos_smooth (k : Freq) :
    ContDiff ℝ ∞ (fun x : Source => Real.cos (phase k x)) :=
  Real.contDiff_cos.comp (phaseCLM k).contDiff
theorem rawSin_smooth (k : Freq) :
    ContDiff ℝ ∞ (fun x : Source => Real.sin (phase k x)) :=
  Real.contDiff_sin.comp (phaseCLM k).contDiff

theorem rawCos_periodic (k : Freq) (z : Freq) (x : Source) :
    Real.cos (phase k (x+latticeShift z)) = Real.cos (phase k x) := by
  rw [phase_lattice,Real.cos_add_int_mul_two_pi]
theorem rawSin_periodic (k : Freq) (z : Freq) (x : Source) :
    Real.sin (phase k (x+latticeShift z)) = Real.sin (phase k x) := by
  rw [phase_lattice,Real.sin_add_int_mul_two_pi]

theorem cosPair_integrable (k : Freq) (f : SF) :
    Integrable (fun x => f.val x * Real.cos (phase k x)) sourceMeasure :=
  source_integrable ((sf_smooth f).continuous.mul (rawCos_smooth k).continuous)
theorem sinPair_integrable (k : Freq) (f : SF) :
    Integrable (fun x => f.val x * Real.sin (phase k x)) sourceMeasure :=
  source_integrable ((sf_smooth f).continuous.mul (rawSin_smooth k).continuous)

theorem moment_add (k : Freq) (f g : SF) :
    moment k (f+g) = moment k f+moment k g := by
  apply Complex.ext
  · change (∫ x, (f.val x+g.val x)*Real.cos (phase k x) ∂sourceMeasure) = _
    simp_rw [add_mul]
    exact integral_add (cosPair_integrable k f) (cosPair_integrable k g)
  · change (∫ x, (f.val x+g.val x)*Real.sin (phase k x) ∂sourceMeasure) = _
    simp_rw [add_mul]
    exact integral_add (sinPair_integrable k f) (sinPair_integrable k g)

theorem moment_smul (k : Freq) (a : ℝ) (f : SF) :
    moment k (a • f) = (a : ℂ)*moment k f := by
  apply Complex.ext <;>
    simp (config := {congrConsts := false}) only [moment,cosPair,sinPair,Submodule.coe_smul,Pi.smul_apply,
      smul_eq_mul,mul_assoc,integral_const_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]

def momentLinear (k : Freq) : SF →ₗ[ℝ] ℂ where
  toFun := moment k
  map_add' := moment_add k
  map_smul' a f := by simpa (config := {congrConsts := false}) only [Complex.real_smul] using moment_smul k a f

private theorem actual_phase_formula (k : Freq) (x : Source) :
    phase k x = ∑ i : Fin 3, (k i : ℝ)*x i := rfl

theorem partial_rawCos (i : Fin 3) (k : Freq) (x : Source) :
    «partial» i (fun y => Real.cos (phase k y)) x =
      -Real.sin (phase k x)*(k i : ℝ) := by
  have hd := (Real.hasDerivAt_cos (phase k x)).comp_hasFDerivAt x
    (phaseCLM k).hasFDerivAt
  simp (config := {congrConsts := false}) only [Function.comp_def] at hd
  rw [«partial»,hd.fderiv]
  simp (config := {congrConsts := false}) [axis,phaseCLM_apply,actual_phase_formula,Pi.single_apply]

theorem partial_rawSin (i : Fin 3) (k : Freq) (x : Source) :
    «partial» i (fun y => Real.sin (phase k y)) x =
      Real.cos (phase k x)*(k i : ℝ) := by
  have hd := (Real.hasDerivAt_sin (phase k x)).comp_hasFDerivAt x
    (phaseCLM k).hasFDerivAt
  simp (config := {congrConsts := false}) only [Function.comp_def] at hd
  rw [«partial»,hd.fderiv]
  simp (config := {congrConsts := false}) [axis,phaseCLM_apply,actual_phase_formula,Pi.single_apply]

/-- Direct instantiation of P6578's actual product-measure IBP. -/
theorem coordinate_moment (i : Fin 3) (k : Freq) (f : SF) :
    moment k (D (axis i) f) =
      (-(k i : ℂ)*Complex.I)*moment k f := by
  have hc := sourceIntegral_partial_ibp i f.val
    (fun y => Real.cos (phase k y)) (sf_smooth f) (rawCos_smooth k)
    (sf_periodic f) (rawCos_periodic k)
  have hs := sourceIntegral_partial_ibp i f.val
    (fun y => Real.sin (phase k y)) (sf_smooth f) (rawSin_smooth k)
    (sf_periodic f) (rawSin_periodic k)
  simp_rw [partial_rawCos] at hc
  simp_rw [partial_rawSin] at hs
  have hcos : cosPair k (D (axis i) f) = (k i : ℝ)*sinPair k f := by
    have he : (fun x => f.val x*(-Real.sin (phase k x)*(k i : ℝ))) =
        (fun x => -(k i : ℝ)*(f.val x*Real.sin (phase k x))) := by funext x; ring
    rw [he,integral_const_mul] at hc
    change -(k i : ℝ)*sinPair k f = -cosPair k (D (axis i) f) at hc
    linarith
  have hsin : sinPair k (D (axis i) f) = -(k i : ℝ)*cosPair k f := by
    have he : (fun x => f.val x*(Real.cos (phase k x)*(k i : ℝ))) =
        (fun x => (k i : ℝ)*(f.val x*Real.cos (phase k x))) := by funext x; ring
    rw [he,integral_const_mul] at hs
    change (k i : ℝ)*cosPair k f = -sinPair k (D (axis i) f) at hs
    linarith
  apply Complex.ext <;>
    simp (config := {congrConsts := false}) only [moment,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_sub,add_zero,
      zero_add,mul_one] <;> simp (config := {congrConsts := false}) only [hcos,hsin] <;> ring

theorem directional_moment (v : Source) (k : Freq) (f : SF) :
    moment k (D v f) = (-(phase k v : ℂ)*Complex.I)*moment k f := by
  rw [D_decomposition]
  change momentLinear k (∑ i : Fin 3, v i • D (axis i) f) = _
  rw [map_sum]
  simp_rw [map_smul]
  change (∑ i : Fin 3, (v i : ℂ)*moment k (D (axis i) f)) = _
  simp_rw [coordinate_moment]
  simp (config := {congrConsts := false}) only [actual_phase_formula,Fin.sum_univ_succ,Fin.sum_univ_zero]
  push_cast
  ring

/-- ONE induction for all orders; actual source derivatives stay in SF. -/
theorem all_order_moment (v : Source) (k : Freq) (b : ℕ) (f : SF) :
    moment k (Dpow v b f) = (-(phase k v : ℂ)*Complex.I)^b * moment k f := by
  induction b with
  | zero => simp (config := {congrConsts := false}) [Dpow]
  | succ b ih => rw [Dpow_succ,directional_moment,ih,pow_succ]; ring

/-- Explicit 1−Δ on the actual three-dimensional source. -/
def elliptic (f : SF) : SF := f-∑ i : Fin 3, D (axis i) (D (axis i) f)
def radius (k : Freq) : ℝ :=
  ‖(WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖

theorem radius_sq (k : Freq) : radius k^2 = ∑ i : Fin 3, (k i : ℝ)^2 := by
  simpa (config := {congrConsts := false}) only [radius,Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp] using
    EuclideanSpace.norm_sq_eq
      (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))

theorem phase_axis (k : Freq) (i : Fin 3) : phase k (axis i) = (k i : ℝ) := by
  simp (config := {congrConsts := false}) [actual_phase_formula,axis,Pi.single_apply]

theorem elliptic_moment (k : Freq) (f : SF) :
    moment k (elliptic f) = (1+radius k^2 : ℝ) • moment k f := by
  change momentLinear k (f-∑ i : Fin 3, D (axis i) (D (axis i) f)) = _
  rw [map_sub,map_sum]
  change moment k f - ∑ i : Fin 3, moment k (D (axis i) (D (axis i) f)) = _
  simp_rw [directional_moment,phase_axis]
  rw [radius_sq]
  simp (config := {congrConsts := false}) only [Fin.sum_univ_succ,Fin.sum_univ_zero,Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem weighted_all_order_moment (v : Source) (k : Freq) (b : ℕ) (f : SF) :
    moment k (Dpow v b (elliptic (elliptic f))) =
      (-(phase k v : ℂ)*Complex.I)^b *
        ((1+radius k^2 : ℝ)^2 : ℂ) * moment k f := by
  rw [all_order_moment,elliptic_moment,elliptic_moment]
  simp (config := {congrConsts := false}) only [Complex.real_smul,Complex.ofReal_pow]
  ring

theorem norm_D_derivative (v : Source) (f : SF) (n : ℕ) (x : Source) :
    ‖iteratedFDeriv ℝ n (D v f).val x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n+1) f.val x‖ := by
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ f.val) x :=
    ((sf_smooth f).fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).contDiffAt
  have h := norm_iteratedFDeriv_clm_apply_const (N := ∞) (n := n) (c := v) hc
    (by exact WithTop.coe_le_coe.mpr le_top)
  simpa (config := {congrConsts := false}) only [D,norm_iteratedFDeriv_fderiv] using h

theorem norm_Dpow_derivative (v : Source) (f : SF) (b n : ℕ) (x : Source) :
    ‖iteratedFDeriv ℝ n (Dpow v b f).val x‖ ≤
      ‖v‖^b * ‖iteratedFDeriv ℝ (n+b) f.val x‖ := by
  induction b generalizing n with
  | zero => simp (config := {congrConsts := false}) [Dpow]
  | succ b ih =>
      rw [Dpow_succ]
      calc
        _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n+1) (Dpow v b f).val x‖ :=
          norm_D_derivative v _ n x
        _ ≤ ‖v‖*(‖v‖^b * ‖iteratedFDeriv ℝ (n+1+b) f.val x‖) :=
          mul_le_mul_of_nonneg_left (ih (n+1)) (norm_nonneg _)
        _ = _ := by
          have hi : n+1+b = n+(b+1) := by omega
          rw [hi,pow_succ]
          ring

/-- Scalar derivative evaluation is linear on independently smooth functions.
This is used only to expand the explicit elliptic operator, not to add a
topology or norm on SF/F. -/
def derivativeLinearAt (n : ℕ) (x : Source) :
    SF →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Source) ℝ where
  toFun f := iteratedFDeriv ℝ n f.val x
  map_add' f g := iteratedFDeriv_add_apply
    (((sf_smooth f).of_le (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (((sf_smooth g).of_le (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  map_smul' a f := iteratedFDeriv_const_smul_apply
    (((sf_smooth f).of_le (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem norm_elliptic_derivative (f : SF) (n : ℕ) (x : Source)
    (M : ℝ) (hM : 0 ≤ M)
    (h0 : ‖iteratedFDeriv ℝ n f.val x‖ ≤ M)
    (h2 : ‖iteratedFDeriv ℝ (n+2) f.val x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (elliptic f).val x‖ ≤ 4*M := by
  change ‖derivativeLinearAt n x (f-∑ i : Fin 3, D (axis i) (D (axis i) f))‖ ≤ _
  rw [map_sub,map_sum]
  calc
    _ ≤ ‖derivativeLinearAt n x f‖+
        ‖∑ i : Fin 3, derivativeLinearAt n x (D (axis i) (D (axis i) f))‖ :=
      norm_sub_le _ _
    _ ≤ M+∑ _i : Fin 3, M := by
      apply add_le_add h0
      apply (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have h : ‖iteratedFDeriv ℝ n (D (axis i) (D (axis i) f)).val x‖ ≤
          ‖iteratedFDeriv ℝ (n+2) f.val x‖ := by
        simpa (config := {congrConsts := false}) [Dpow,Function.iterate_succ_apply,norm_axis,Nat.add_assoc] using
          norm_Dpow_derivative (axis i) f 2 n x
      exact h.trans h2
    _ = 4*M := by simp (config := {congrConsts := false}); ring

theorem norm_elliptic_twice_derivative (f : SF) (n : ℕ) (x : Source)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ j : ℕ, j ≤ n+4 → ‖iteratedFDeriv ℝ j f.val x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (elliptic (elliptic f)).val x‖ ≤ 16*M := by
  have h0 := norm_elliptic_derivative f n x M hM (hb n (by omega)) (hb (n+2) (by omega))
  have h2 := norm_elliptic_derivative f (n+2) x M hM
    (hb (n+2) (by omega)) (by simpa (config := {congrConsts := false}) [Nat.add_assoc] using hb (n+4) (by omega))
  have h := norm_elliptic_derivative (elliptic f) n x (4*M) (by positivity) h0 h2
  nlinarith

/-- A deliberately loose norm bound for the paired real integrals. It costs
factor2 but avoids changing the literal coefficient measure/normalization. -/
theorem moment_bound (k : Freq) (f : SF) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, |f.val x| ≤ M) : ‖moment k f‖ ≤ 2*sourceVolume*M := by
  have hcos : ∀ x : Source, ‖f.val x*Real.cos (phase k x)‖ ≤ M := by
    intro x
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (hf x) (Real.abs_cos_le_one _) (abs_nonneg _) hM).trans_eq (mul_one M)
  have hsin : ∀ x : Source, ‖f.val x*Real.sin (phase k x)‖ ≤ M := by
    intro x
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (hf x) (Real.abs_sin_le_one _) (abs_nonneg _) hM).trans_eq (mul_one M)
  have hc : |cosPair k f| ≤ sourceVolume*M := by
    have h := norm_integral_le_of_norm_le_const
      (f := fun x : Source => f.val x*Real.cos (phase k x)) (μ := sourceMeasure) (C := M)
      (ae_of_all _ hcos)
    simpa (config := {congrConsts := false}) only
      [cosPair,sourceMeasure_real_univ,Real.norm_eq_abs,mul_comm] using h
  have hs : |sinPair k f| ≤ sourceVolume*M := by
    have h := norm_integral_le_of_norm_le_const
      (f := fun x : Source => f.val x*Real.sin (phase k x)) (μ := sourceMeasure) (C := M)
      (ae_of_all _ hsin)
    simpa (config := {congrConsts := false}) only
      [sinPair,sourceMeasure_real_univ,Real.norm_eq_abs,mul_comm] using h
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |cosPair k f|+|sinPair k f| ≤ _
    nlinarith)

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualMomentRecurrence

end

/- Frozen input: ActualWeightedCoefficient.lean -/

/-! P6579 SOURCE ONLY. The coefficient-decay estimate is DERIVED from the
actual all-order IBP/elliptic recurrence; it is not a record field/premise. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualWeightedCoefficient
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate ActualMomentRecurrence

theorem derivativeObservation_le_p (u : F) (n N : ℕ) (hn : n ≤ N) :
    ‖derivativeOnCube n u‖ ≤ p N u := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (J N u))).mpr
  intro x
  exact (norm_le_pi_norm (J N u x) (⟨n,by omega⟩ : Fin (N+1))).trans
    ((J N u).norm_coe_le_norm x)

theorem p_mono (u : F) {n N : ℕ} (hn : n ≤ N) : p n u ≤ p N u := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (J N u))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (J N u))).mpr
  intro i
  exact ((derivativeOnCube i.val u).norm_coe_le_norm x).trans
    (derivativeObservation_le_p u i.val N (by omega))

theorem component_derivative_bound (u : F) (A : Fin 4) (n N : ℕ)
    (hn : n ≤ N) (x : Source) :
    ‖iteratedFDeriv ℝ n (component u A).val x‖ ≤ p N u := by
  let L : TX →L[ℝ] ℝ := ContinuousLinearMap.proj A
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simpa (config := {congrConsts := false}) only [one_mul] using norm_le_pi_norm y A
  have hd := L.norm_iteratedFDeriv_comp_left (N := ∞) (n := n) (x := x)
    (smooth u).contDiffAt (by exact WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedFDeriv ℝ n (L ∘ u.val) x‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n u.val x‖ := hd
    _ ≤ 1 * p N u := mul_le_mul hL
      ((derivative_global_bound n u x).trans (derivativeObservation_le_p u n N hn))
      (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem radius_nonneg (k : Freq) : 0 ≤ radius k := norm_nonneg _

theorem coordinate_le_radius (k : Freq) (i : Fin 3) :
    |(k i : ℝ)| ≤ radius k := by
  simpa (config := {congrConsts := false}) only [radius,Real.norm_eq_abs,WithLp.ofLp_toLp] using
    PiLp.norm_apply_le
      (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3)) i

theorem radius_one_le (k : Freq) (hk : k ≠ 0) : 1 ≤ radius k := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hk
    funext i
    exact h i
  have hi' : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have hcases : k i ≤ -1 ∨ 1 ≤ k i := by omega
    rcases hcases with h | h
    · have hr : (1 : ℝ) ≤ -(k i : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -k i by omega)
      exact hr.trans (neg_le_abs _)
    · have hr : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast h
      exact hr.trans (le_abs_self _)
  exact hi'.trans (coordinate_le_radius k i)

def unitFrequency (k : Freq) : Source := fun i => (k i : ℝ)/radius k

theorem unitFrequency_norm_le (k : Freq) (hk : k ≠ 0) :
    ‖unitFrequency k‖ ≤ 1 := by
  have hr : 0 < radius k := lt_of_lt_of_le zero_lt_one (radius_one_le k hk)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,unitFrequency,abs_div,abs_of_pos hr]
  exact (div_le_one hr).mpr (coordinate_le_radius k i)

theorem phase_unitFrequency (k : Freq) (hk : k ≠ 0) :
    phase k (unitFrequency k) = radius k := by
  have hr : radius k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (radius_one_le k hk))
  change (∑ i : Fin 3, (k i : ℝ)*((k i : ℝ)/radius k)) = radius k
  simp_rw [← mul_div_assoc,← sq]
  rw [← Finset.sum_div,← radius_sq]
  field_simp <;> ring

theorem coefficient_le_moment (u : F) (m : Mode) :
    |coefficient m u| ≤ amplitudeBound * ‖moment m.frequency (component u m.component)‖ := by
  have heq : coefficient m u = normalization m.frequency *
      (match m.wave with
       | .cosine => cosPair m.frequency (component u m.component)
       | .sine => sinPair m.frequency (component u m.component)) := by
    cases hw : m.wave <;>
      simp (config := {congrConsts := false}) only [coefficient,scalarMode,hw,cosPair,sinPair,component]
    all_goals
      simp_rw [mul_left_comm (u.val _ m.component) (normalization m.frequency)]
      rw [integral_const_mul]
  rw [heq,abs_mul]
  apply mul_le_mul (normalization_abs_le _)
  · cases hw : m.wave
    · exact Complex.abs_re_le_norm (moment m.frequency (component u m.component))
    · exact Complex.abs_im_le_norm (moment m.frequency (component u m.component))
  · exact abs_nonneg _
  · exact amplitudeBound_nonneg

theorem actual_weighted_coefficient_nonzero (u : F) (m : Mode) (b : ℕ)
    (hk : m.frequency ≠ 0) :
    |coefficient m u| * frequencySize m^b * (1+frequencySize m^2)^2 ≤
      32*amplitudeBound*sourceVolume*p (b+4) u := by
  let v := unitFrequency m.frequency
  let f := component u m.component
  let g := Dpow v b (elliptic (elliptic f))
  have hv : ‖v‖ ≤ 1 := unitFrequency_norm_le _ hk
  have hp : 0 ≤ p (b+4) u := SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (b+4) u
  have hg : ∀ x, |g.val x| ≤ 16*p (b+4) u := by
    intro x
    have hD := norm_Dpow_derivative v (elliptic (elliptic f)) b 0 x
    have hE := norm_elliptic_twice_derivative f b x (p (b+4) u) hp
      (fun j hj => component_derivative_bound u m.component j (b+4) hj x)
    have hpow : ‖v‖^b ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
    calc
      _ = ‖iteratedFDeriv ℝ 0 g.val x‖ := by simp (config := {congrConsts := false}) only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      _ ≤ ‖v‖^b * ‖iteratedFDeriv ℝ b (elliptic (elliptic f)).val x‖ := by
        rw [Nat.zero_add] at hD
        exact hD
      _ ≤ 1*(16*p (b+4) u) := mul_le_mul hpow hE (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm := moment_bound m.frequency g (16*p (b+4) u) (by positivity) hg
  have hm' : ‖moment m.frequency g‖ ≤ 32*sourceVolume*p (b+4) u := by nlinarith [sourceVolume_pos]
  have he : ‖moment m.frequency g‖ =
      frequencySize m^b * (1+frequencySize m^2)^2 * ‖moment m.frequency f‖ := by
    rw [show g = Dpow v b (elliptic (elliptic f)) from rfl,
      weighted_all_order_moment,show phase m.frequency v = radius m.frequency from phase_unitFrequency _ hk]
    have hr := radius_nonneg m.frequency
    simp (config := {congrConsts := false}) only [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr,Complex.norm_I,mul_one,abs_of_nonneg (show 0 ≤ 1+radius m.frequency^2 by positivity)]
    rfl
  calc
    _ ≤ (amplitudeBound*‖moment m.frequency f‖)*frequencySize m^b*(1+frequencySize m^2)^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coefficient_le_moment u m) (pow_nonneg (by delta frequencySize; positivity) _))
        (sq_nonneg _)
    _ = amplitudeBound*‖moment m.frequency g‖ := by rw [he]; ring
    _ ≤ amplitudeBound*(32*sourceVolume*p (b+4) u) :=
      mul_le_mul_of_nonneg_left hm' amplitudeBound_nonneg
    _ = _ := by ring

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualWeightedCoefficient

end

/- Frozen input: ActualLatticeWeight.lean -/

/-! P6579 SOURCE ONLY. Actual three-coordinate lattice summability via the
inspected Mathlib lattice p-series theorem, instantiated to the standard
integer lattice in Source. The source max norm is only a MAJORANT bridge;
the final weight retains the original Euclidean frequencySize. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory Submodule
open scoped Topology BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualLatticeWeight
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualMomentRecurrence ActualWeightedCoefficient

def integerLattice : Submodule ℤ Source :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

instance integerLattice_discrete : DiscreteTopology integerLattice := by
  unfold integerLattice
  infer_instance

instance integerLattice_full : IsZLattice ℝ integerLattice := by
  unfold integerLattice
  infer_instance

def latticeBasisPoint (i : Fin 3) : integerLattice :=
  ⟨(Pi.basisFun ℝ (Fin 3)) i,Submodule.subset_span ⟨i,rfl⟩⟩

def integerPoint (k : Freq) : integerLattice :=
  ∑ i : Fin 3, k i • latticeBasisPoint i

@[simp] theorem integerPoint_apply (k : Freq) (i : Fin 3) :
    (integerPoint k).val i = (k i : ℝ) := by
  simp (config := {congrConsts := false}) [integerPoint,latticeBasisPoint,Pi.basisFun_apply,Pi.single_apply]

theorem integerPoint_injective : Function.Injective integerPoint := by
  intro k l h
  funext i
  have hi := congrArg (fun x : integerLattice => x.val i) h
  simpa (config := {congrConsts := false}) only [integerPoint_apply,Int.cast_inj] using hi

theorem integerLattice_rank : Module.finrank ℤ integerLattice = 3 := by
  rw [ZLattice.rank (K := ℝ)]
  simp (config := {congrConsts := false}) [Module.finrank_pi]

def latticeWeight (x : integerLattice) : ℝ := 1/(1+‖x‖^2)^2

theorem latticeWeight_summable : Summable latticeWeight := by
  have h4 : Summable (fun x : integerLattice => ‖x‖⁻¹^4) :=
    ZLattice.summable_norm_pow_inv integerLattice 4 (by rw [integerLattice_rank]; norm_num)
  have h0 : Summable (fun x : integerLattice => if x=0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 (1:ℝ)).summable
  apply (h0.add h4).of_nonneg_of_le
  · intro x
    unfold latticeWeight
    positivity
  · intro x
    by_cases hx : x=0
    · simp (config := {congrConsts := false}) [hx,latticeWeight]
    · rw [if_neg hx,zero_add]
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hd : (‖x‖^2)^2 ≤ (1+‖x‖^2)^2 := by nlinarith [sq_nonneg ‖x‖]
      have h := one_div_le_one_div_of_le (by positivity : 0 < (‖x‖^2)^2) hd
      simpa (config := {congrConsts := false}) only [latticeWeight,← pow_mul,one_div,inv_pow] using h

abbrev Code := integerLattice × (Bool × Fin 4)
def codedWeight (x : Code) : ℝ := latticeWeight x.1

theorem codedWeight_summable : Summable codedWeight := by
  apply (summable_prod_of_nonneg (fun x : Code => by unfold codedWeight latticeWeight; positivity)).mpr
  constructor
  · intro x
    exact .of_finite
  · have h := latticeWeight_summable.mul_left (8:ℝ)
    simpa (config := {congrConsts := false}) only [codedWeight,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      show (2:ℝ)*4=8 from by norm_num] using h

def modePoint (j : ℕ) : Code :=
  (integerPoint (modes j).frequency,(modeCode (modes j)).2)

theorem modePoint_injective : Function.Injective modePoint := by
  intro i j h
  have hk : (modes i).frequency = (modes j).frequency :=
    integerPoint_injective (congrArg Prod.fst h)
  have hrest := congrArg Prod.snd h
  apply modes_injective
  apply modeCode_injective
  exact Prod.ext hk hrest

def weight (j : ℕ) : ℝ := 1/(1+frequencySize (modes j)^2)^2

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity

theorem sourceNorm_le_frequency (k : Freq) : ‖integerPoint k‖ ≤ radius k := by
  change ‖(integerPoint k).val‖ ≤ radius k
  apply (pi_norm_le_iff_of_nonneg (radius_nonneg k)).mpr
  intro i
  simpa (config := {congrConsts := false}) only [integerPoint_apply,Real.norm_eq_abs] using coordinate_le_radius k i

theorem weight_le_codedWeight (j : ℕ) : weight j ≤ codedWeight (modePoint j) := by
  have h := sourceNorm_le_frequency (modes j).frequency
  have hn := norm_nonneg (integerPoint (modes j).frequency)
  have hK := radius_nonneg (modes j).frequency
  have hd : (1+‖integerPoint (modes j).frequency‖^2)^2 ≤
      (1+radius (modes j).frequency^2)^2 := by
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hn h 2) 1) 2
  exact one_div_le_one_div_of_le (by positivity) hd

/-- No enumeration-prefix identification: an injection of the actual mode
codes transports a genuine summability law to the unchanged enumeration. -/
theorem weight_summable : Summable weight :=
  (codedWeight_summable.comp_injective modePoint_injective).of_nonneg_of_le
    weight_nonneg weight_le_codedWeight

def weightMass : ℝ := ∑' j : ℕ, weight j
theorem weightMass_nonneg : 0 ≤ weightMass := tsum_nonneg weight_nonneg

theorem finite_weight_sum_le (I : Finset ℕ) : ∑ j ∈ I, weight j ≤ weightMass :=
  weight_summable.sum_le_tsum I (fun j hj => weight_nonneg j)

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualLatticeWeight

end

/- Frozen input: ActualShellReturn.lean -/

/-! P6579 SOURCE ONLY. One universal rate law on the ACTUAL carrier,
coefficient integrals, finiteProjection and Euclidean shellIndices. The
coefficient estimate and lattice summability are proved imports from this
packet, not assumed fields. ROOT alone compiles/qualifies. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualShellReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualMomentRecurrence ActualWeightedCoefficient ActualLatticeWeight
open UniformNonlinearShellRate

def termConstant (s q : ℕ) : ℝ :=
  32*amplitudeBound^2*sourceVolume*(3:ℝ)^s*(2:ℝ)^q
def rateConstant (s q : ℕ) : ℝ := termConstant s q*weightMass

theorem termConstant_nonneg (s q : ℕ) : 0 ≤ termConstant s q := by
  unfold termConstant
  have hA := amplitudeBound_nonneg
  have hV := sourceVolume_pos
  positivity
theorem rateConstant_nonneg (s q : ℕ) : 0 ≤ rateConstant s q :=
  mul_nonneg (termConstant_nonneg s q) weightMass_nonneg

theorem termConstant_mono {n s : ℕ} (hns : n ≤ s) (q : ℕ) :
    termConstant n q ≤ termConstant s q := by
  have hV := sourceVolume_pos.le
  unfold termConstant
  gcongr <;> norm_num

/-- The weighted coefficient estimate, converted without a singular
zero-frequency division. The zero branch includes ALL constant components. -/
theorem weighted_term_polynomial (u : F) (j n q : ℕ) :
    |coefficient (modes j) u| *
      (amplitudeBound*(3*frequencySize (modes j))^n) *
      (1+frequencySize (modes j)^2)^(q+2) ≤
      termConstant n q*p (n+2*q+4) u := by
  let K := frequencySize (modes j)
  generalize hMdef : p (n+2*q+4) u = M
  have hK : 0 ≤ K := norm_nonneg _
  have hM : 0 ≤ M := by
    rw [← hMdef]
    exact SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (n+2*q+4) u
  have hA := amplitudeBound_nonneg
  have hV := sourceVolume_pos.le
  by_cases hk : (modes j).frequency = 0
  · have hzero : K=0 := by
      dsimp only [K]
      delta frequencySize
      have hf : (fun i : Fin 3 => ((modes j).frequency i : ℝ)) = 0 := by
        funext i
        rw [hk]
        change ((0 : ℤ) : ℝ) = 0
        exact Int.cast_zero
      rw [hf]
      change ‖(0 : EuclideanSpace ℝ (Fin 3))‖ = 0
      exact norm_zero
    cases n with
    | zero =>
        have hmem : p (2*q+4) u = M := by simpa (config := {congrConsts := false}) only [Nat.zero_add] using hMdef
        have hc0 := (coefficient_bound (modes j) u).trans
          (mul_le_mul_of_nonneg_left (derivativeObservation_le_p u 0 (2*q+4) (by omega))
            (mul_nonneg hA hV))
        rw [hmem] at hc0
        have hc : |coefficient (modes j) u| ≤ amplitudeBound*sourceVolume*M := hc0
        have hpow : (1:ℝ) ≤ 2^q := by
          simpa (config := {congrConsts := false}) only [one_pow] using
            pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 2 by norm_num) q
        have hfac : (1:ℝ) ≤ 32*2^q := by nlinarith
        change |coefficient (modes j) u| *(amplitudeBound*(3*K)^0)*(1+K^2)^(q+2) ≤ _
        rw [hzero]
        simp (config := {congrConsts := false}) only [mul_zero,pow_zero,zero_pow (by omega : (2:ℕ)≠0),zero_add,
          zero_mul,one_pow,mul_one]
        rw [add_zero,one_pow,mul_one]
        calc
          _ ≤ amplitudeBound*(amplitudeBound*sourceVolume*M) := by
            simpa (config := {congrConsts := false}) only [mul_comm] using mul_le_mul_of_nonneg_left hc hA
          _ = amplitudeBound^2*sourceVolume*M := by ring
          _ ≤ (32*2^q)*(amplitudeBound^2*sourceVolume*M) := by
            simpa (config := {congrConsts := false}) only [one_mul] using mul_le_mul_of_nonneg_right hfac
              (by positivity : 0 ≤ amplitudeBound^2*sourceVolume*M)
          _ = _ := by simp (config := {congrConsts := false}) only [termConstant,pow_zero,Nat.zero_add]; ring
    | succ n =>
        change |coefficient (modes j) u| *(amplitudeBound*(3*K)^(n+1))*(1+K^2)^(q+2) ≤ _
        rw [hzero]
        simp (config := {congrConsts := false}) only [mul_zero,zero_pow (by omega : n+1≠0),mul_zero]
        rw [zero_mul]
        exact mul_nonneg (termConstant_nonneg _ _) hM
  · have h1 : 1 ≤ K := radius_one_le (modes j).frequency hk
    have hp : (1+K^2)^q ≤ 2^q*K^(2*q) := by
      calc
        _ ≤ (2*K^2)^q := pow_le_pow_left₀ (by positivity) (by nlinarith) q
        _ = _ := by rw [mul_pow,← pow_mul]
    have hc := actual_weighted_coefficient_nonzero u (modes j) (n+2*q) hk
    rw [hMdef] at hc
    change |coefficient (modes j) u| *K^(n+2*q)*(1+K^2)^2 ≤
      32*amplitudeBound*sourceVolume*M at hc
    calc
      _ = amplitudeBound*3^n*
          (|coefficient (modes j) u| *K^n*(1+K^2)^2)*(1+K^2)^q := by
        change _ = amplitudeBound*3^n*(_*K^n*(1+K^2)^2)*(1+K^2)^q
        rw [mul_pow,pow_add]
        ring
      _ ≤ amplitudeBound*3^n*
          (|coefficient (modes j) u| *K^n*(1+K^2)^2)*(2^q*K^(2*q)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = amplitudeBound*3^n*2^q*
          (|coefficient (modes j) u| *K^(n+2*q)*(1+K^2)^2) := by rw [pow_add]; ring
      _ ≤ amplitudeBound*3^n*2^q*(32*amplitudeBound*sourceVolume*M) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = termConstant n q*M := by unfold termConstant; ring

theorem coefficient_term_bound (u : F) (j n q : ℕ) :
    ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ ≤
      (termConstant n q*p (n+2*q+4) u /
        (1+frequencySize (modes j)^2)^q) * weight j := by
  have hd := derivative_mode_norm_bound j n
  have hp := weighted_term_polynomial u j n q
  have hden : 0 < (1+frequencySize (modes j)^2)^(q+2) := by positivity
  have hn : ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ ≤
      |coefficient (modes j) u| *(amplitudeBound*(3*frequencySize (modes j))^n) := by
    exact SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_norm_smul_bound
      (coefficient (modes j) u) (derivativeOnCube n (txMode (modes j)))
      (amplitudeBound*(3*frequencySize (modes j))^n) hd
  have h := ((le_div_iff₀ hden).mpr
    ((mul_le_mul_of_nonneg_right hn hden.le).trans hp))
  convert h using 1
  unfold weight
  rw [pow_add]
  field_simp <;> ring

theorem omitted_coefficient_term_bound (u : F) (j n q r : ℕ)
    (hj : j ∉ shellIndices r) :
    ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ ≤
      (termConstant n q*p (n+2*q+4) u /(1+(r:ℝ)^2)^q)*weight j := by
  have hK : (r:ℝ) < frequencySize (modes j) := by
    exact lt_of_not_ge (fun h => hj ((mem_shellIndices j r).mpr h))
  have hden : (1+(r:ℝ)^2)^q ≤ (1+frequencySize (modes j)^2)^q :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) q
  exact (coefficient_term_bound u j n q).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (mul_nonneg (termConstant_nonneg n q) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (n+2*q+4) u))
        (by positivity) hden) (weight_nonneg j))

theorem finiteProjection_derivative_bound (u : F) (I : Finset ℕ) (n : ℕ) :
    ‖derivativeOnCube n (finiteProjection I u)‖ ≤ rateConstant n 0*p (n+4) u := by
  rw [derivative_finiteProjection]
  calc
    _ ≤ ∑ j ∈ I, ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ :=
      SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_norm_sum_le I
        (fun j : ℕ => coefficient (modes j) u • derivativeOnCube n (txMode (modes j)))
    _ ≤ ∑ j ∈ I, (termConstant n 0*p (n+4) u)*weight j := by
      apply Finset.sum_le_sum
      intro j hj
      simpa (config := {congrConsts := false}) only [Nat.mul_zero,Nat.add_zero,pow_zero,div_one] using coefficient_term_bound u j n 0
    _ = (termConstant n 0*p (n+4) u)*∑ j ∈ I, weight j := by rw [Finset.mul_sum]
    _ ≤ (termConstant n 0*p (n+4) u)*weightMass :=
      mul_le_mul_of_nonneg_left (finite_weight_sum_le I)
        (mul_nonneg (termConstant_nonneg _ _) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (n+4) u))
    _ = _ := by unfold rateConstant; ring

theorem finiteProjection_bound (u : F) (I : Finset ℕ) (s : ℕ) :
    p s (finiteProjection I u) ≤ rateConstant s 0*p (s+4) u := by
  have hpos : 0 ≤ rateConstant s 0*p (s+4) u :=
    mul_nonneg (rateConstant_nonneg _ _) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (s+4) u)
  apply (ContinuousMap.norm_le _ hpos).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro i
  calc
    _ ≤ ‖derivativeOnCube i.val (finiteProjection I u)‖ :=
      (derivativeOnCube i.val (finiteProjection I u)).norm_coe_le_norm x
    _ ≤ rateConstant i.val 0*p (i.val+4) u := finiteProjection_derivative_bound u I i.val
    _ ≤ rateConstant s 0*p (s+4) u := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (termConstant_mono (by omega) 0) weightMass_nonneg
      · exact p_mono u (by omega)
      · exact SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (i.val+4) u
      · exact rateConstant_nonneg _ _

theorem finiteProjection_mode (I : Finset ℕ) (j : ℕ) (hj : j ∈ I) :
    finiteProjection I (txMode (modes j)) = txMode (modes j) := by
  rw [finiteProjection_apply]
  simp_rw [enumeration_orthogonality]
  simp (config := {congrConsts := false}) [ite_smul,hj]

theorem finiteProjection_finiteVector (I J : Finset ℕ) (hIJ : I ⊆ J) (b : ℕ → ℝ) :
    finiteProjection J (finiteVector modes I b) = finiteVector modes I b := by
  unfold finiteVector
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,finiteProjection_mode J j (hIJ hj)]

theorem canonical_dense : Dense (canonicalDirections : Set F) := by
  rw [canonicalDirections_eq_all]
  exact actual_finite_real_source_Fourier_dense

private theorem actual_dense_projection_tendsto
    {E V W : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (J : E →+ V) (K : E →+ W) (hK : Continuous K) (P : ℕ → E →+ E)
    (D : Set E) (hD : Dense D)
    (hfix : ∀ g ∈ D, ∃ R0 : ℕ, ∀ R ≥ R0, P R g = g)
    (C : ℝ) (hC : 0 ≤ C) (hlow : ∀ v, ‖J v‖ ≤ ‖K v‖)
    (hbound : ∀ R v, ‖J (P R v)‖ ≤ C*‖K v‖) (u : E) :
    Tendsto (fun R : ℕ => J (P R u)) atTop (𝓝 (J u)) := by
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ := η/(1+C)
  have hδ : 0 < δ := div_pos hη (by linarith)
  let U : Set E := {g | ‖K (u-g)‖ < δ}
  have hU : IsOpen U := isOpen_lt
    ((continuous_norm (E := W)).comp (hK.comp (continuous_const.sub continuous_id))) continuous_const
  have hu : u ∈ U := by
    change ‖K (u-u)‖ < δ
    rw [sub_self,map_zero,norm_zero]
    exact hδ
  obtain ⟨g,hg,hclose⟩ := hD.exists_mem_open hU ⟨u,hu⟩
  obtain ⟨R0,hR0⟩ := hfix g hg
  refine ⟨R0,?_⟩
  intro R hR
  have hp : P R (u-g) = P R u-g := by rw [map_sub,hR0 R hR]
  have he : J u-J (P R u) = J (u-g)-J (P R (u-g)) := by
    rw [hp,map_sub,map_sub]
    abel
  have hb : ‖J u-J (P R u)‖ ≤ (1+C)*‖K (u-g)‖ := by
    rw [he]
    calc
      _ ≤ ‖J (u-g)‖+‖J (P R (u-g))‖ := norm_sub_le _ _
      _ ≤ ‖K (u-g)‖+C*‖K (u-g)‖ := add_le_add (hlow _) (hbound R _)
      _ = _ := by ring
  have hc : ‖K (u-g)‖ < η/(1+C) := hclose
  have hc' := (lt_div_iff₀ (by linarith : 0 < 1+C)).mp hc
  rw [dist_eq_norm,norm_sub_rev]
  exact hb.trans_lt (by simpa (config := {congrConsts := false}) only [mul_comm] using hc')

/-- The actual shell projections converge by the independently earned finite-P
bound and accepted Fourier density. No Fourier reconstruction/projection
identification, coefficient-decay premise, or completeness of F is assumed. -/
theorem shellProjection_J_tendsto (u : F) (s : ℕ) :
    Tendsto (fun R : ℕ => J s (shellProjection R u)) atTop (𝓝 (J s u)) := by
  exact actual_dense_projection_tendsto (E := F)
    (V := C(Cube,FiniteJet s)) (W := C(Cube,FiniteJet (s+4)))
    (J s).toLinearMap.toAddMonoidHom (J (s+4)).toLinearMap.toAddMonoidHom
    (J (s+4)).continuous (fun R => (shellProjection R).toLinearMap.toAddMonoidHom)
    canonicalDirections canonical_dense (fun g hg => by
      obtain ⟨I,b,rfl⟩ := canonicalDirection_finite g hg
      obtain ⟨R0,hR0⟩ := shellIndices_cofinal I
      exact ⟨R0,fun R hR => finiteProjection_finiteVector I (shellIndices R)
        (hR0.trans (shellIndices_mono hR)) b⟩)
    (rateConstant s 0) (rateConstant_nonneg s 0)
    (fun v => p_mono v (show s ≤ s+4 by omega))
    (fun R v => finiteProjection_bound v (shellIndices R) s) u

theorem finite_omitted_derivative_bound (u : F) (I : Finset ℕ) (n q r : ℕ)
    (hI : ∀ j ∈ I, j ∉ shellIndices r) :
    ‖derivativeOnCube n (finiteProjection I u)‖ ≤
      rateConstant n q*p (n+2*q+4) u/(1+(r:ℝ)^2)^q := by
  rw [derivative_finiteProjection]
  calc
    _ ≤ ∑ j ∈ I, ‖coefficient (modes j) u • derivativeOnCube n (txMode (modes j))‖ := SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_norm_sum_le I
        (fun j : ℕ => coefficient (modes j) u • derivativeOnCube n (txMode (modes j)))
    _ ≤ ∑ j ∈ I, (termConstant n q*p (n+2*q+4) u/(1+(r:ℝ)^2)^q)*weight j := by
      apply Finset.sum_le_sum
      intro j hj
      exact omitted_coefficient_term_bound u j n q r (hI j hj)
    _ = (termConstant n q*p (n+2*q+4) u/(1+(r:ℝ)^2)^q)*∑ j ∈ I, weight j := by rw [Finset.mul_sum]
    _ ≤ (termConstant n q*p (n+2*q+4) u/(1+(r:ℝ)^2)^q)*weightMass :=
      mul_le_mul_of_nonneg_left (finite_weight_sum_le I)
        (div_nonneg (mul_nonneg (termConstant_nonneg _ _) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (n+2*q+4) u)) (by positivity))
    _ = _ := by unfold rateConstant; ring

theorem finite_omitted_bound (u : F) (I : Finset ℕ) (s q r : ℕ)
    (hI : ∀ j ∈ I, j ∉ shellIndices r) :
    p s (finiteProjection I u) ≤ rateConstant s q*p (s+2*q+4) u/(1+(r:ℝ)^2)^q := by
  have hpos : 0 ≤ rateConstant s q*p (s+2*q+4) u/(1+(r:ℝ)^2)^q := by
    exact div_nonneg (mul_nonneg (rateConstant_nonneg _ _) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (s+2*q+4) u)) (by positivity)
  apply (ContinuousMap.norm_le _ hpos).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro i
  apply ((derivativeOnCube i.val (finiteProjection I u)).norm_coe_le_norm x).trans
  apply (finite_omitted_derivative_bound u I i.val q r hI).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right (termConstant_mono (by omega) q) weightMass_nonneg
  · exact p_mono u (by omega)
  · exact SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (i.val+2*q+4) u
  · exact rateConstant_nonneg _ _

/-- ONE universal actual original-frequency-shell rate. q=0, r=0, all
constant-mode enumeration indices and the full smooth F are retained. -/
theorem actual_original_shell_bound (u : F) (s q r : ℕ) :
    p s (u-shellProjection r u) ≤
      rateConstant s q*p (s+2*q+4) u/(1+(r:ℝ)^2)^q := by
  have hlim : Tendsto (fun R : ℕ => p s (shellProjection R u-shellProjection r u)) atTop
      (𝓝 (p s (u-shellProjection r u))) := by
    simpa (config := {congrConsts := false}) only [p,map_sub] using
      (((continuous_norm (E := C(Cube,FiniteJet s))).tendsto _).comp
        ((shellProjection_J_tendsto u s).sub_const (J s (shellProjection r u))))
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop r] with R hR
  have he : shellProjection R u-shellProjection r u =
      finiteProjection (shellIndices R \ shellIndices r) u := by
    delta shellProjection
    simp (config := {congrConsts := false}) only [finiteProjection_apply]
    exact (Finset.sum_sdiff_eq_sub (shellIndices_mono hR)).symm
  rw [he]
  exact finite_omitted_bound u _ s q r (fun j hj => (Finset.mem_sdiff.mp hj).2)

/-- Arbitrary nonnegative REAL decay, still on the original NATURAL derivative
seminorms. This does not assert a fractional-order spectral-norm adapter. -/
theorem actual_original_shell_real_decay (s : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : F, ∀ r : ℕ,
      p s (u-shellProjection r u) ≤
        C*p N u*Real.rpow (1+(r:ℝ)^2) (-t/2) := by
  obtain ⟨q,hq⟩ := exists_nat_ge (t/2)
  refine ⟨s+2*q+4,rateConstant s q,rateConstant_nonneg s q,?_⟩
  intro u r
  have hb : 1 ≤ 1+(r:ℝ)^2 := by nlinarith [sq_nonneg (r:ℝ)]
  have hpow : ((1+(r:ℝ)^2)^q)⁻¹ ≤
      Real.rpow (1+(r:ℝ)^2) (-t/2) := by
    calc
      _ = Real.rpow (1+(r:ℝ)^2) (-(q:ℝ)) := by
        simpa (config := {congrConsts := false}) only [Real.rpow_natCast] using
          (Real.rpow_neg (by positivity : 0 ≤ 1+(r:ℝ)^2) (q:ℝ)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  apply (actual_original_shell_bound u s q r).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (rateConstant_nonneg _ _) (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.UniformNonlinearShellRate.actual_p_nonneg (s+2*q+4) u))

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualShellReturn

end

/- Frozen input: FiniteProfileSmoothness.lean -/

/-! P6580 source only; ROOT alone compiles. The ONE actual finite-cylinder
integral adapter. All parameter/profile value spaces here are normed and
finite-dimensional; full smooth F is never normed. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.FiniteProfileSmoothness
open ActualSmoothFiniteJetDomain

variable {B P Z : Type*}
  [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

section Definitions
variable {Y V : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def domain (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (Ω : Set (Y × Z)) : Set P := {a | ∀ b, (base b,(q+L a) b) ∈ Ω}

theorem domain_open (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (Ω : Set (Y × Z)) (hΩ : IsOpen Ω) : IsOpen (domain base q L Ω) := by
  exact ActualSmoothConstraintAdmission.CompactAdmission.compact_forall_open
    (fun p : P × B => (base p.2,(q+L p.1) p.2))
    ((base.continuous.comp continuous_snd).prodMk
      (continuous_eval.comp ((continuous_const.add (L.continuous.comp continuous_fst)).prodMk continuous_snd)))
    Ω hΩ

def value (μ : Measure B) (w : B → ℝ) (base : C(B,Y)) (q : C(B,Z))
    (L : P →L[ℝ] C(B,Z)) (g : Y × Z → V) (a : P) : V :=
  ∫ b, w b • g (base b,(q+L a) b) ∂μ

def derivative (μ : Measure B) (w : B → ℝ) (base : C(B,Y)) (q : C(B,Z))
    (L : P →L[ℝ] C(B,Z)) (g : Y × Z → V) (a : P) : P →L[ℝ] V :=
  ∫ b, w b • (fderiv ℝ g (base b,(q+L a) b)).comp (Primitive.familyInsertion base L b) ∂μ

/-- The accepted affine-profile integral law is returned at an arbitrary
parameter point, not just at the displayed origin of family_hasFDerivAt. -/
theorem hasFDerivAt (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (a : P) (ha : a ∈ domain base q L Ω) :
    HasFDerivAt (value μ w base q L g) (derivative μ w base q L g a) a := by
  have h0 := Primitive.family_hasFDerivAt μ w hw base (q+L a) L g Ω hΩ hg ha
  have hzero : HasFDerivAt (Primitive.familyFunction μ w base (q+L a) L g)
      (derivative μ w base q L g a) (a-a) := by
    simpa (config := {congrConsts := false}) only [derivative,Primitive.familyIntegrandDerivative,map_zero,add_zero,sub_self] using h0
  have ht := HasFDerivAt.comp (f := fun b : P => b-a)
    (g := Primitive.familyFunction μ w base (q+L a) L g) a hzero
    ((hasFDerivAt_id a).sub_const a)
  have heq : (fun b => Primitive.familyFunction μ w base (q+L a) L g (b-a)) =
      value μ w base q L g := by
    funext b
    unfold Primitive.familyFunction value
    congr 1
    funext x
    congr 2
    apply Prod.ext
    · rfl
    · change (q+L a+L (b-a)) x = (q+L b) x
      simp (config := {congrConsts := false}) only [map_sub,ContinuousMap.add_apply,ContinuousMap.sub_apply]
      abel
  simp (config := {congrConsts := false}) only [Function.comp_def] at ht
  simpa (config := {congrConsts := false}) only [heq,ContinuousLinearMap.comp_id] using ht

def derivativeBase (base : C(B,Y)) (L : P →L[ℝ] C(B,Z)) :
    C(B,Y × (P →L[ℝ] (Y × Z))) :=
  base.prodMk ⟨Primitive.familyInsertion base L,Primitive.familyInsertion_continuous base L⟩

def derivativeDensity (g : Y × Z → V) :
    (Y × (P →L[ℝ] (Y × Z))) × Z → (P →L[ℝ] V) :=
  fun z => (fderiv ℝ g (z.1.1,z.2)).comp z.1.2

def derivativeLocus (Ω : Set (Y × Z)) : Set ((Y × (P →L[ℝ] (Y × Z))) × Z) :=
  {z | (z.1.1,z.2) ∈ Ω}

theorem derivativeLocus_open (Ω : Set (Y × Z)) (hΩ : IsOpen Ω) :
    IsOpen (derivativeLocus (P := P) Ω) :=
  hΩ.preimage (continuous_fst.fst.prodMk continuous_snd)

theorem derivativeDensity_smooth (g : Y × Z → V) (Ω : Set (Y × Z))
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (derivativeDensity (P := P) g) (derivativeLocus Ω) :=
  ((hg.fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).comp
    (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn (fun _ h => h)).clm_comp
      contDiff_fst.snd.contDiffOn

theorem derivative_value (μ : Measure B) (w : B → ℝ)
    (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z)) (g : Y × Z → V) :
    derivative μ w base q L g =
      value μ w (derivativeBase base L) q L (derivativeDensity g) := rfl

theorem derivative_domain (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (Ω : Set (Y × Z)) :
    domain (derivativeBase base L) q L (derivativeLocus Ω) = domain base q L Ω := rfl
end Definitions

universe uB u
private theorem smooth_nat_closed (n : ℕ)
    {B : Type uB} [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {Y V : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ n (value μ w base q L g) (domain base q L Ω) := by
  induction n generalizing Y V with
  | zero =>
      apply contDiffOn_zero.mpr
      exact fun a ha => (hasFDerivAt μ w hw base q L g Ω hΩ hg a ha).continuousAt.continuousWithinAt
  | succ n ih =>
      have hD := domain_open base q L Ω hΩ
      rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞)+1 from by simp (config := {congrConsts := false})]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hD).mpr
      refine ⟨fun a ha => (hasFDerivAt μ w hw base q L g Ω hΩ hg a ha).differentiableAt.differentiableWithinAt,
        (by simp (config := {congrConsts := false})),?_⟩
      have hs := ih (derivativeBase base L) (derivativeDensity g)
        (derivativeLocus Ω) (derivativeLocus_open Ω hΩ) (derivativeDensity_smooth g Ω hΩ hg)
      rw [derivative_domain] at hs
      apply hs.congr
      intro a ha
      exact (hasFDerivAt μ w hw base q L g Ω hΩ hg a ha).fderiv

/-- One induction gives every finite parameter order. Its successor target
is the SAME profile-integral class, with a finite-dimensional derivative
value carrier and an enlarged finite base containing the actual insertion.
No all-orders smoothness or cylinder-admission premise is supplied. -/
theorem smooth_nat (n : ℕ)
    {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ n (value μ w base q L g) (domain base q L Ω) := by
  let P0 := P × (Z × Y × V)
  let Z0 := Z × (P × Y × V)
  let Y0 := Y × (P × Z × V)
  let V0 := V × (P × Z × Y)
  let ip : P →L[ℝ] P0 := ContinuousLinearMap.inl ℝ P (Z × Y × V)
  let iz : Z →L[ℝ] Z0 := ContinuousLinearMap.inl ℝ Z (P × Y × V)
  let q0 : C(B,Z0) := (ContinuousLinearMap.compLeftContinuous ℝ B iz) q
  let L0 : P0 →L[ℝ] C(B,Z0) :=
    ((ContinuousLinearMap.compLeftContinuous ℝ B iz).comp L).comp (ContinuousLinearMap.fst ℝ P (Z × Y × V))
  let base0 : C(B,Y0) := ⟨fun b => (base b,0),base.continuous.prodMk continuous_const⟩
  let T : (Y0 × Z0) →L[ℝ] (Y × Z) :=
    ((ContinuousLinearMap.fst ℝ Y (P × Z × V)).comp
      (ContinuousLinearMap.fst ℝ Y0 Z0)).prod
    ((ContinuousLinearMap.fst ℝ Z (P × Y × V)).comp
      (ContinuousLinearMap.snd ℝ Y0 Z0))
  let g0 : Y0 × Z0 → V0 := fun x => (g (T x),0)
  let Ω0 : Set (Y0 × Z0) := T ⁻¹' Ω
  have hΩ0 : IsOpen Ω0 := hΩ.preimage T.continuous
  have hg0 : ContDiffOn ℝ ∞ g0 Ω0 :=
    (hg.comp T.contDiff.contDiffOn (fun x hx => hx)).prodMk contDiffOn_const
  have hs := smooth_nat_closed n μ w hw base0 q0 L0 g0 Ω0 hΩ0 hg0
  have hmap : MapsTo ip (domain base q L Ω) (domain base0 q0 L0 Ω0) := by
    intro a ha
    exact ha
  have hback := hs.comp ip.contDiff.contDiffOn hmap
  let up : V →ₗᵢ[ℝ] V0 :=
    { toLinearMap := LinearMap.inl ℝ V (P × Z × Y)
      norm_map' := fun v => by
        change max ‖v‖ ‖(0 : P × Z × Y)‖ = ‖v‖
        rw [norm_zero,max_eq_left (norm_nonneg v)] }
  have heq : (fun a => value μ w base0 q0 L0 g0 (ip a)) =
      fun a => up (value μ w base q L g a) := by
    funext a
    unfold value
    rw [← up.integral_comp_comm (fun b => w b • g (base b,(q+L a) b))]
    apply integral_congr_ae
    exact ae_of_all _ (fun b => by
      change w b • (g (base b,(q+L a) b),(0 : P × Z × Y)) =
        (w b • g (base b,(q+L a) b),0)
      simp (config := {congrConsts := false}) only [Prod.smul_mk,smul_zero])
  simp (config := {congrConsts := false}) only [Function.comp_def] at hback
  rw [heq] at hback
  exact hback.fst

theorem smooth (μ : Measure B) (w : B → ℝ) (hw : Integrable w μ)
    {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (base : C(B,Y)) (q : C(B,Z)) (L : P →L[ℝ] C(B,Z))
    (g : Y × Z → V) (Ω : Set (Y × Z)) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (value μ w base q L g) (domain base q L Ω) := by
  rw [contDiffOn_infty]
  intro n
  exact smooth_nat n μ w hw base q L g Ω hΩ hg
end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.FiniteProfileSmoothness
end


/- Frozen input: ActualRegulatorCylinder.lean -/

/-! P6580 source only. Populates the actual ALL-finite-subset regulator
coefficient expressions/WeightedGenerator. No assumed finite identity,
cylinder smoothness, full-F response realization or anomaly estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualRegulatorCylinder
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

def synthesis (I : Finset ℕ) : (I → ℝ) →L[ℝ] F :=
  ∑ j : I, (ContinuousLinearMap.proj j).smulRight (txMode (modes j.val))

theorem synthesis_apply (I : Finset ℕ) (a : I → ℝ) :
    synthesis I a = ∑ j : I, a j • txMode (modes j.val) := by
  simp (config := {congrConsts := false}) only [synthesis,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

theorem synthesis_coordinates (I : Finset ℕ) (u : F) :
    synthesis I (finiteCoefficientMap I u) = finiteProjection I u := by
  rw [synthesis_apply,finiteProjection_apply]
  change (∑ j : I, coefficient (modes j.val) u • txMode (modes j.val)) = _
  exact Finset.sum_coe_sort I (fun j => coefficient (modes j) u • txMode (modes j))

namespace Atom
theorem linear_family_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (p : Atom) (L : P →L[ℝ] F) :
    ContDiffOn ℝ ∞ (fun a => p.eval (L a)) (L ⁻¹' {u | p.Admit u}) := by
  have h := FiniteProfileSmoothness.smooth p.measure p.weight p.integrable p.base
    (0 : C(p.B,FiniteJet p.order)) ((jetAlong p.point p.order).comp L)
      p.density p.locus p.open_locus p.smooth_density
  have hfun : FiniteProfileSmoothness.value p.measure p.weight p.base 0
      ((jetAlong p.point p.order).comp L) p.density = (fun a => p.eval (L a)) := by
    funext a
    rfl
  have hdom : FiniteProfileSmoothness.domain p.base 0
      ((jetAlong p.point p.order).comp L) p.locus = L ⁻¹' {u | p.Admit u} := by
    ext a
    delta ActualSmoothConstraintDomain.Expressions.Atom.Admit
    simp (config := {congrConsts := false}) only [FiniteProfileSmoothness.domain,
      mem_preimage,mem_setOf_eq,zero_add,ContinuousLinearMap.comp_apply,jetAlong_apply]
  rwa [hfun,hdom] at h

theorem finite_family_smooth (p : Atom) (I : Finset ℕ) :
    ContDiffOn ℝ ∞ (fun a : I → ℝ => p.eval (synthesis I a))
      (synthesis I ⁻¹' {u | p.Admit u}) := by
  have h := FiniteProfileSmoothness.smooth p.measure p.weight p.integrable p.base
    (0 : C(p.B,FiniteJet p.order)) ((jetAlong p.point p.order).comp (synthesis I))
      p.density p.locus p.open_locus p.smooth_density
  have hfun : FiniteProfileSmoothness.value p.measure p.weight p.base 0
      ((jetAlong p.point p.order).comp (synthesis I)) p.density =
      (fun a : I → ℝ => p.eval (synthesis I a)) := by
    funext a
    rfl
  have hdom : FiniteProfileSmoothness.domain p.base 0
      ((jetAlong p.point p.order).comp (synthesis I)) p.locus =
      synthesis I ⁻¹' {u | p.Admit u} := by
    ext a
    delta ActualSmoothConstraintDomain.Expressions.Atom.Admit
    simp (config := {congrConsts := false}) only [FiniteProfileSmoothness.domain,mem_preimage,mem_setOf_eq,
      zero_add,ContinuousLinearMap.comp_apply,jetAlong_apply]
  rwa [hfun,hdom] at h
end Atom

namespace Expr
theorem finite_family_smooth (e : Expr) (I : Finset ℕ) :
    ContDiffOn ℝ ∞ (fun a : I → ℝ => e.eval (synthesis I a))
      (synthesis I ⁻¹' {u | e.Admit u}) := by
  have hv : ContDiffOn ℝ ∞ (fun a : I → ℝ => e.values (synthesis I a))
      (synthesis I ⁻¹' {u | e.Admit u}) := by
    apply contDiffOn_pi.mpr
    intro i
    exact (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualRegulatorCylinder.Atom.finite_family_smooth (e.atoms i) I).mono (fun a ha => ha.1 i)
  exact e.smooth_outer.comp hv (fun a ha => ha.2)
end Expr

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Arbitrary smooth finite-coordinate scalar profiles are real members of
the ACTUAL eligible grammar. No cylinder-inclusion theorem is a field. -/
def cylinder (I : Finset ℕ) (f : (I → ℝ) → ℝ) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω) :
    Eligible c hepsilon :=
  ⟨{ I := I, finiteI := inferInstance, atoms := fun j => fourierAtom (modes j.val),
     outer := f,outerLocus := Ω,open_outerLocus := hΩ,smooth_outer := hf },fun a => by
    refine ⟨fun j => fourierAtom_admit _ _,?_⟩
    change (fun j : I => (fourierAtom (modes j.val)).eval (S c modes hepsilon a)) ∈ Ω
    simp (config := {congrConsts := false}) only [fourierAtom_eval]
    exact ha a⟩

theorem cylinder_return (I : Finset ℕ) (f : (I → ℝ) → ℝ) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (a : Coefficients c modes epsilon) :
    Eligible.eval c hepsilon (cylinder c hepsilon I f Ω hΩ hf ha) (S c modes hepsilon a) =
      f (finiteCoefficientMap I (S c modes hepsilon a)) := by
  change f (fun j : I => (fourierAtom (modes j.val)).eval (S c modes hepsilon a)) = _
  simp (config := {congrConsts := false}) only [fourierAtom_eval]
  rfl

def pullbackExpr (I : Finset ℕ) (e : Eligible c hepsilon) : Expr where
  I := I
  finiteI := inferInstance
  atoms j := fourierAtom (modes j.val)
  outer a := e.val.eval (synthesis I a)
  outerLocus := synthesis I ⁻¹' {u | e.val.Admit u}
  open_outerLocus := e.val.admission_open.preimage (synthesis I).continuous
  smooth_outer := SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualRegulatorCylinder.Expr.finite_family_smooth e.val I

theorem pullbackExpr_eval (I : Finset ℕ) (e : Eligible c hepsilon) (u : F) :
    (pullbackExpr c hepsilon I e).eval u = e.val.eval (finiteProjection I u) := by
  change e.val.eval (synthesis I (fun j => (fourierAtom (modes j.val)).eval u)) = _
  simp (config := {congrConsts := false}) only [fourierAtom_eval]
  exact congrArg e.val.eval (synthesis_coordinates I u)

def pullback (I : Finset ℕ) (e : Eligible c hepsilon) : Eligible c hepsilon :=
  ⟨pullbackExpr c hepsilon I e,fun a => by
    refine ⟨fun j => fourierAtom_admit _ _,?_⟩
    change e.val.Admit (synthesis I (fun j => (fourierAtom (modes j.val)).eval (S c modes hepsilon a)))
    simp (config := {congrConsts := false}) only [fourierAtom_eval]
    change e.val.Admit (synthesis I (finiteCoefficientMap I (S c modes hepsilon a)))
    rw [synthesis_coordinates,finiteProjection_S c hepsilon]
    exact e.property _⟩

theorem pullback_return (I : Finset ℕ) (e : Eligible c hepsilon)
    (a : Coefficients c modes epsilon) :
    Eligible.eval c hepsilon (pullback c hepsilon I e) (S c modes hepsilon a) =
      Eligible.eval c hepsilon e
        (S c modes hepsilon (restrictCoefficient c modes hepsilon I a)) := by
  rw [show Eligible.eval c hepsilon (pullback c hepsilon I e) (S c modes hepsilon a) =
    e.val.eval (finiteProjection I (S c modes hepsilon a)) from pullbackExpr_eval c hepsilon I e _]
  rw [finiteProjection_S c hepsilon]
  rfl

theorem coordinate_differential (j : ℕ) (a : Coefficients c modes epsilon) (h : F) :
    (coordinateExpr c hepsilon j).val.differential (S c modes hepsilon a)
      ((coordinateExpr c hepsilon j).property a) h = coefficient (modes j) h := by
  have hd := (coordinateExpr c hepsilon j).val.line_rule (S c modes hepsilon a) h
    ((coordinateExpr c hepsilon j).property a)
  change HasDerivAt (fun t : ℝ => (fourierAtom (modes j)).eval
    (S c modes hepsilon a+t • h)) _ 0 at hd
  simp (config := {congrConsts := false}) only [fourierAtom_eval] at hd
  change HasDerivAt (fun t : ℝ => coefficientCLM (modes j) (S c modes hepsilon a+t • h)) _ 0 at hd
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul] at hd
  have hc : HasDerivAt (fun t : ℝ => coefficient (modes j) (S c modes hepsilon a)+t*coefficient (modes j) h)
      (coefficient (modes j) h) 0 := by
    simpa (config := {congrConsts := false}) only [one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (coefficient (modes j) h)).const_add
      (coefficient (modes j) (S c modes hepsilon a))
  exact hd.unique hc

def coefficientExpression (X : Generator c hepsilon) (j : ℕ) : Eligible c hepsilon :=
  X.toLocalGenerator.deriveExpr c hepsilon (coordinateExpr c hepsilon j)

theorem coefficientExpression_return (X : Generator c hepsilon) (j : ℕ)
    (a : Coefficients c modes epsilon) :
    Eligible.eval c hepsilon (coefficientExpression c hepsilon X j) (S c modes hepsilon a) =
      coefficient (modes j) (X.field a) := by
  exact ((coordinateExpr c hepsilon j).val.derive_eval X.order X.density X.locus
    X.open_locus X.smooth_density _ (X.field a) ((coordinateExpr c hepsilon j).property a)
      (X.field_eq a) (X.admitted a)).trans (coordinate_differential c hepsilon j a (X.field a))

theorem fourier_density_vertical (m : Mode) (y : ActualSmoothFiniteJetDomain.SmoothTangent.Source)
    (z dz : FiniteJet 1) :
    fderiv ℝ (fourierAtom m).density (y,z) (0,dz) =
      extractValue dz m.component * scalarMode m y := by
  let L : FiniteJet 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj m.component).comp extractValue
  have hv := L.hasFDerivAt.comp (y,z)
    (ContinuousLinearMap.snd ℝ Source (FiniteJet 1)).hasFDerivAt
  have hm := ((scalarMode_smooth m).differentiable (by simp (config := {congrConsts := false})) y).hasFDerivAt.comp (y,z)
    (ContinuousLinearMap.fst ℝ Source (FiniteJet 1)).hasFDerivAt
  have hd := hv.mul hm
  change HasFDerivAt (fun q : Source × FiniteJet 1 =>
    extractValue q.2 m.component * scalarMode m q.1) _ (y,z) at hd
  have he := congrArg (fun T : (Source × FiniteJet 1) →L[ℝ] ℝ => T (0,dz)) hd.fderiv
  change fderiv ℝ (fourierAtom m).density (y,z) (0,dz) =
    L z * fderiv ℝ (scalarMode m) y 0 + scalarMode m y * L dz at he
  simpa (config := {congrConsts := false}) only [map_zero,mul_zero,zero_mul,zero_add,L,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,mul_comm] using he

/-- Actual coefficient integrand, globally as a raw expression equality.
No unprojected full-F response object or geometric identity is assumed. -/
theorem coefficientExpression_density (X : Generator c hepsilon) (j : ℕ) (u : F) :
    Eligible.eval c hepsilon (coefficientExpression c hepsilon X j) u =
      ∫ x : Cube, scalarMode (modes j) x.val * X.density (x.val,jetAt X.order u x.val) (modes j).component
        ∂cubeMeasure := by
  change (fderiv ℝ (fun q : Fin 1 → ℝ => q 0) _)
    (fun i : Fin 1 => ((fourierAtom (modes j)).derive X.order X.density X.locus
      X.open_locus X.smooth_density).eval u) = _
  rw [show fderiv ℝ (fun q : Fin 1 → ℝ => q 0) _ = ContinuousLinearMap.proj (0:Fin 1) from
    (show fderiv ℝ (fun q : Fin 1 → ℝ => q 0) _ =
        (ContinuousLinearMap.proj (0:Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) from
      (ContinuousLinearMap.proj (0:Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).fderiv)]
  change ((fourierAtom (modes j)).derive X.order X.density X.locus X.open_locus X.smooth_density).eval u = _
  rw [show ((fourierAtom (modes j)).derive X.order X.density X.locus X.open_locus X.smooth_density).eval u =
      Primitive.primitive cubeMeasure (fun _ : Cube => (1:ℝ))
        (cubePoint.prodMk cubePoint) 0 (jetAlong cubePoint (X.order+1))
          (derivedDensity X.order 1 X.density (fourierAtom (modes j)).density) u from rfl]
  rw [← ActualSmoothConstraintDomain.ActualNativeFields.closed_value_is_primitive
    cubeMeasure (fun _ : Cube => (1:ℝ)) cubePoint cubePoint X.order 1 X.density
      (fourierAtom (modes j)).density u]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [derivedDensity]
  change (1:ℝ) • (fderiv ℝ (fourierAtom (modes j)).density
    (x.val,jetAt 1 u x.val) (0,prolongedJet X.order 1 X.density
      (x.val,jetAt (X.order+1) u x.val))) = _
  rw [fourier_density_vertical]
  change (1:ℝ) • (X.density (x.val,jetAt X.order u x.val) (modes j).component * scalarMode (modes j) x.val) = _
  simp (config := {congrConsts := false}) only [one_smul,mul_comm]

/-- The actual regulator is POPULATED by finite eligible coefficient DATA.
It contains P_Iu inside its nonlinear coefficients and P_I outside the
field. It is not P_IX(u), a prefix replacement or a supplied field identity. -/
def projectedGenerator (I : Finset ℕ) (X : Generator c hepsilon) : WeightedGenerator c hepsilon :=
  finiteFourierProtocol c hepsilon
    (fun j : Fin (Fintype.card I) => modes ((Fintype.equivFin I).symm j).val)
    (fun j => pullback c hepsilon I
      (coefficientExpression c hepsilon X ((Fintype.equivFin I).symm j).val))

theorem projectedGenerator_actual (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) :
    (projectedGenerator c hepsilon I X).field c hepsilon a =
      finiteProjection I (X.field (restrictCoefficient c modes hepsilon I a)) := by
  change (∑ j : Fin (Fintype.card I), Eligible.eval c hepsilon
    (pullback c hepsilon I (coefficientExpression c hepsilon X ((Fintype.equivFin I).symm j).val))
      (S c modes hepsilon a) • txMode (modes ((Fintype.equivFin I).symm j).val)) = _
  simp (config := {congrConsts := false}) only [pullback_return,coefficientExpression_return]
  rw [(Fintype.equivFin I).symm.sum_comp (fun j : I =>
    coefficient (modes j.val) (X.field (restrictCoefficient c modes hepsilon I a)) • txMode (modes j.val))]
  rw [finiteProjection_apply]
  exact Finset.sum_coe_sort (s := I)
    (f := fun j : ℕ => coefficient (modes j) (X.field (restrictCoefficient c modes hepsilon I a)) • txMode (modes j))

/-- Actual normed FINITE-parameter coefficient response. This is the
finite projected derivative consumed by graph constraints; no FULL-F
response realization is required or assumed. -/
def finiteVelocity (I : Finset ℕ) (X : Generator c hepsilon) (a : I → ℝ) : I → ℝ :=
  fun j => (coefficientExpression c hepsilon X j.val).val.eval (synthesis I a)

def velocityDomain (I : Finset ℕ) (X : Generator c hepsilon) : Set (I → ℝ) :=
  {a | ∀ j : I, (coefficientExpression c hepsilon X j.val).val.Admit (synthesis I a)}

theorem velocityDomain_open (I : Finset ℕ) (X : Generator c hepsilon) : IsOpen (velocityDomain c hepsilon I X) := by
  change IsOpen {a | ∀ j : I, (coefficientExpression c hepsilon X j.val).val.Admit (synthesis I a)}
  simp (config := {congrConsts := false}) only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro j
  exact (coefficientExpression c hepsilon X j.val).val.admission_open.preimage (synthesis I).continuous

theorem finiteVelocity_smooth (I : Finset ℕ) (X : Generator c hepsilon) :
    ContDiffOn ℝ ∞ (finiteVelocity c hepsilon I X) (velocityDomain c hepsilon I X) := by
  apply contDiffOn_pi.mpr
  intro j
  exact (SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualRegulatorCylinder.Expr.finite_family_smooth
    (coefficientExpression c hepsilon X j.val).val I).mono
    (fun a ha => ha j)

def modeWeight (j : ℕ) : C(Cube,ℝ) :=
  ⟨fun x => scalarMode (modes j) x.val,(scalarMode_smooth _).continuous.comp continuous_subtype_val⟩

def componentDensity (X : Generator c hepsilon) (j : ℕ) (q : Carrier X.order) : ℝ :=
  X.density q (modes j).component

def finiteDerivative (I : Finset ℕ) (X : Generator c hepsilon) (b : I → ℝ) :
    (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi (fun j => FiniteProfileSmoothness.derivative cubeMeasure (modeWeight j.val)
    cubePoint 0 ((jetAlong cubePoint X.order).comp (synthesis I))
      (componentDensity c hepsilon X j.val) b)

/-- Exact finite-coordinate derivative API for the rate/comparison consumer.
The output is the independently computed finite family integral derivative;
it is NOT a field asserting the desired projected-response identity. -/
theorem finiteVelocity_hasFDerivAt (I : Finset ℕ) (X : Generator c hepsilon) (b : I → ℝ)
    (ha : ∀ x : Cube, (x.val,jetAt X.order (synthesis I b) x.val) ∈ X.locus) :
    HasFDerivAt (finiteVelocity c hepsilon I X) (finiteDerivative c hepsilon I X b) b := by
  apply hasFDerivAt_pi.mpr
  intro j
  have hg : ContDiffOn ℝ ∞ (componentDensity c hepsilon X j.val) X.locus :=
    (ContinuousLinearMap.proj (modes j.val).component : TX →L[ℝ] ℝ).contDiff.comp_contDiffOn X.smooth_density
  have hf := FiniteProfileSmoothness.hasFDerivAt cubeMeasure (modeWeight j.val)
    (by simpa (config := {congrConsts := false}) only [integrableOn_univ] using
      (modeWeight j.val).continuous.continuousOn.integrableOn_compact (μ := cubeMeasure) isCompact_univ) cubePoint 0 ((jetAlong cubePoint X.order).comp (synthesis I))
      (componentDensity c hepsilon X j.val) X.locus X.open_locus hg b
        (by simpa (config := {congrConsts := false}) only [FiniteProfileSmoothness.domain,zero_add,ContinuousLinearMap.comp_apply,
          jetAlong_apply,ContinuousMap.coe_mk,cubePoint] using ha)
  have heq : (fun a : I → ℝ => finiteVelocity c hepsilon I X a j) =
      FiniteProfileSmoothness.value cubeMeasure (modeWeight j.val) cubePoint 0
        ((jetAlong cubePoint X.order).comp (synthesis I)) (componentDensity c hepsilon X j.val) := by
    funext a
    change Eligible.eval c hepsilon (coefficientExpression c hepsilon X j.val) (synthesis I a) = _
    rw [coefficientExpression_density]
    unfold FiniteProfileSmoothness.value
    rw [zero_add]
    rfl
  rw [heq]
  exact hf

def projectedResponse (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h : F) : F :=
  synthesis I (finiteDerivative c hepsilon I X
    (finiteCoefficientMap I (S c modes hepsilon a)) (finiteCoefficientMap I h))

theorem finiteDerivative_actual (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) :
    fderiv ℝ (finiteVelocity c hepsilon I X) (finiteCoefficientMap I (S c modes hepsilon a)) =
      finiteDerivative c hepsilon I X (finiteCoefficientMap I (S c modes hepsilon a)) := by
  apply (finiteVelocity_hasFDerivAt c hepsilon I X _ _).fderiv
  intro x
  rw [synthesis_coordinates,finiteProjection_S c hepsilon]
  exact X.admitted _ x.val

/-- Finite output coefficients of the vertical density response in an
ARBITRARY smooth direction. This is an integral formula, not a derivative
or a normed structure on the full Frechet carrier F. -/
def coefficientResponse (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h : F) : F :=
  synthesis I (fun j => ∫ x : Cube, scalarMode (modes j.val) x.val *
    fderiv ℝ (componentDensity c hepsilon X j.val)
      (x.val,jetAt X.order (finiteProjection I (S c modes hepsilon a)) x.val)
      (0,jetAt X.order h x.val) ∂cubeMeasure)

theorem finiteDerivative_apply (I : Finset ℕ) (X : Generator c hepsilon)
    (b d : I → ℝ)
    (ha : ∀ x : Cube, (x.val,jetAt X.order (synthesis I b) x.val) ∈ X.locus)
    (j : I) :
    finiteDerivative c hepsilon I X b d j =
      ∫ x : Cube, scalarMode (modes j.val) x.val *
        fderiv ℝ (componentDensity c hepsilon X j.val)
          (x.val,jetAt X.order (synthesis I b) x.val)
          (0,jetAt X.order (synthesis I d) x.val) ∂cubeMeasure := by
  let L := (jetAlong cubePoint X.order).comp (synthesis I)
  let g := componentDensity c hepsilon X j.val
  have hg : ContDiffOn ℝ ∞ g X.locus :=
    (ContinuousLinearMap.proj (modes j.val).component : TX →L[ℝ] ℝ).contDiff.comp_contDiffOn X.smooth_density
  have hgraph : Continuous (fun x : Cube => (x.val,jetAt X.order (synthesis I b) x.val)) :=
    cubePoint.continuous.prodMk (jetAlong cubePoint X.order (synthesis I b)).continuous
  have hD : Continuous (fun x : Cube => fderiv ℝ g
      (x.val,jetAt X.order (synthesis I b) x.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hg.continuousOn_fderiv_of_isOpen X.open_locus (by simp (config := {congrConsts := false}))).continuousAt
      (X.open_locus.mem_nhds (ha x))).comp
        (f := fun x : Cube => (x.val,jetAt X.order (synthesis I b) x.val))
        (g := fderiv ℝ g) hgraph.continuousAt
  have hc := (modeWeight j.val).continuous.smul
    (hD.clm_comp (Primitive.familyInsertion_continuous cubePoint L))
  simp (config := {congrConsts := false}) only [finiteDerivative,ContinuousLinearMap.pi_apply,
    FiniteProfileSmoothness.derivative,zero_add]
  change (∫ x : Cube, (modeWeight j.val) x •
    (fderiv ℝ g (x.val,jetAt X.order (synthesis I b) x.val)).comp
      (Primitive.familyInsertion cubePoint L x) ∂cubeMeasure) d = _
  have hi := hc.continuousOn.integrableOn_compact (μ := cubeMeasure) isCompact_univ
  simp (config := {congrConsts := false}) only [integrableOn_univ] at hi
  rw [ContinuousLinearMap.integral_apply hi d]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      Primitive.familyInsertion,ContinuousLinearMap.prod_apply,map_zero,
      ContinuousLinearMap.zero_apply,ContinuousMap.evalCLM_apply,L,
      ContinuousLinearMap.comp_apply,jetAlong_apply,smul_eq_mul] <;> rfl)

/-- The finite-coordinate derivative is the same response integral in
the projected input direction. The rate consumer may bound the integral
extension on Q_I Y without claiming a FULL-F derivative theorem. -/
theorem projectedResponse_coefficientResponse (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h : F) :
    projectedResponse c hepsilon I X a h =
      coefficientResponse c hepsilon I X a (finiteProjection I h) := by
  apply congrArg (synthesis I)
  funext j
  rw [finiteDerivative_apply]
  · simp (config := {congrConsts := false}) only [synthesis_coordinates]
  · intro x
    rw [synthesis_coordinates,finiteProjection_S c hepsilon]
    exact X.admitted _ x.val

theorem componentDensity_fderiv (X : Generator c hepsilon) (j : ℕ)
    (q : Carrier X.order) (hq : q ∈ X.locus) (v : Carrier X.order) :
    fderiv ℝ (componentDensity c hepsilon X j) q v =
      fderiv ℝ X.density q v (modes j).component := by
  have h := (ContinuousLinearMap.proj (modes j).component).hasFDerivAt.comp q
    ((X.smooth_density.contDiffAt (X.open_locus.mem_nhds hq)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  exact congrArg (fun T : Carrier X.order →L[ℝ] ℝ => T v) h.fderiv
end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualRegulatorCylinder
end


/- Frozen input: BoundedSmearingJets.lean -/

/-! P6582 SOURCE ONLY. ONE finite-jet consumer for the original arbitrary
bounded smearing family. Inputs below are only actual scalar/vector smearings,
their smoothness/support/derivative bounds and primitive geometric admission.
No family-output/response/tail bound is stored in a record.

The extra scalar/scalar/vector slots are precisely the original lapse/lapse/
shift jets. They are not a new field carrier replacing full SmoothTangent.F.
ROOT alone compiles/integrates; P6578/P6579 bytes are untouched. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintDomain.ZeroCollar
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source

/-- Exactly the original P6517§7 family data; no estimate on generated
geometric fields, derivatives in F, Fourier coefficients or defects. -/
structure Smearing (support : Set Src) (A : ℕ → ℝ) where
  lapse : Src → ℝ
  lapse2 : Src → ℝ
  shift : Src → Src
  lapse_smooth : ContDiff ℝ ∞ lapse
  lapse2_smooth : ContDiff ℝ ∞ lapse2
  shift_smooth : ContDiff ℝ ∞ shift
  lapse_support : tsupport lapse ⊆ support
  lapse2_support : tsupport lapse2 ⊆ support
  shift_support : tsupport shift ⊆ support
  lapse_bound : ∀ n : ℕ, ∀ x : Cube, ‖iteratedFDeriv ℝ n lapse x.val‖ ≤ A n
  lapse2_bound : ∀ n : ℕ, ∀ x : Cube, ‖iteratedFDeriv ℝ n lapse2 x.val‖ ≤ A n
  shift_bound : ∀ n : ℕ, ∀ x : Cube, ‖iteratedFDeriv ℝ n shift x.val‖ ≤ A n

abbrev AuxTensor (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => Src) W
abbrev AuxJet (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (m : ℕ) :=
  ∀ i : Fin (m+1), AuxTensor W i.val
abbrev SmearJet (m : ℕ) := AuxJet ℝ m × (AuxJet ℝ m × AuxJet Src m)
abbrev Wide (m : ℕ) := Carrier m × SmearJet m

private abbrev actualAuxJetGroup {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (m : ℕ) : NormedAddCommGroup (AuxJet W m) := Pi.normedAddCommGroup
attribute [local instance] actualAuxJetGroup
private abbrev actualAuxJetSpace {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (m : ℕ) : NormedSpace ℝ (AuxJet W m) := Pi.normedSpace
attribute [local instance] actualAuxJetSpace
private abbrev actualSmearJetGroup (m : ℕ) : NormedAddCommGroup (SmearJet m) := Prod.normedAddCommGroup
attribute [local instance] actualSmearJetGroup
private abbrev actualSmearJetSpace (m : ℕ) : NormedSpace ℝ (SmearJet m) := Prod.normedSpace
attribute [local instance] actualSmearJetSpace
private abbrev actualWideGroup (m : ℕ) : NormedAddCommGroup (Wide m) := Prod.normedAddCommGroup
attribute [local instance] actualWideGroup
private abbrev actualWideSpace (m : ℕ) : NormedSpace ℝ (Wide m) := Prod.normedSpace
attribute [local instance] actualWideSpace

private instance auxTensorFiniteDimensional {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (n : ℕ) :
    FiniteDimensional ℝ (AuxTensor W n) := by
  let e : AuxTensor W n →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Src) W :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective e ContinuousMultilinearMap.toMultilinearMap_injective

private def auxRestrict {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a b : ℕ) (hab : a ≤ b) : AuxJet W b →L[ℝ] AuxJet W a :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (⟨i.val,by omega⟩ : Fin (b+1))

private def auxShift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (m : ℕ) :
    AuxJet W (m+1) →L[ℝ] (Src →L[ℝ] AuxJet W m) := by
  let L : AuxJet W (m+1) →ₗ[ℝ] (Src →L[ℝ] AuxJet W m) :=
    { toFun := fun z => ContinuousLinearMap.pi fun i : Fin (m+1) =>
        (z (⟨i.val+1,by omega⟩ : Fin (m+2))).curryLeft
      map_add' := by intro z w; ext v i a; rfl
      map_smul' := by intro a z; ext v i w; rfl }
  refine { toLinearMap := L, cont := ?_ }
  change Continuous (fun z : AuxJet W (m+1) => L z)
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    (E := AuxJet W (m+1)) (F' := Src →L[ℝ] AuxJet W m) L

private def smearRestrict (a b : ℕ) (hab : a ≤ b) : SmearJet b →L[ℝ] SmearJet a :=
  ((auxRestrict a b hab).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((auxRestrict a b hab).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
     ((auxRestrict a b hab).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private def wideRestrict (a b : ℕ) (hab : a ≤ b) : Wide b →L[ℝ] Wide a :=
  ((ContinuousLinearMap.fst ℝ Src (FiniteJet b)).prod
     ((restrictJet a b hab).comp (ContinuousLinearMap.snd ℝ Src (FiniteJet b)))).prodMap
    (smearRestrict a b hab)

private def smearLift (m : ℕ) (z : SmearJet (m+1)) : Src →L[ℝ] SmearJet m :=
  (auxShift m z.1).prod ((auxShift m z.2.1).prod (auxShift m z.2.2))

private def wideLift (m : ℕ) (z : Wide (m+1)) : Src →L[ℝ] Wide m :=
  (tangentLift m z.1).prod (smearLift m z.2)

private theorem actual_clm_prod_smooth
    {E A B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : E → A →L[ℝ] B) (g : E → A →L[ℝ] C)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => (f z).prod (g z)) :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := A) (F := B) (G := C) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hf.prodMk hg)

private theorem actual_clm_comp_smoothOn
    {E A B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : E → B →L[ℝ] C) (g : E → A →L[ℝ] B) (Ω : Set E)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun z => (f z).comp (g z)) Ω := hf.clm_comp hg.contDiffOn

private theorem wideLift_smooth (m : ℕ) : ContDiff ℝ ∞ (wideLift m) := by
  have hu : ContDiff ℝ ∞ (fun z : Wide (m+1) => tangentLift m z.1) :=
    (tangentLift_smooth m).comp contDiff_fst
  have hn0 : ContDiff ℝ ∞ (auxShift (W := ℝ) m) :=
    (auxShift (W := ℝ) m).contDiff
  have hn : ContDiff ℝ ∞ (fun z : Wide (m+1) => auxShift (W := ℝ) m z.2.1) :=
    ContDiff.comp (f := fun z : Wide (m+1) => z.2.1)
      (g := fun q : AuxJet ℝ (m+1) => auxShift (W := ℝ) m q) hn0 contDiff_snd.fst
  have hl0 : ContDiff ℝ ∞ (auxShift (W := ℝ) m) :=
    (auxShift (W := ℝ) m).contDiff
  have hl : ContDiff ℝ ∞ (fun z : Wide (m+1) => auxShift (W := ℝ) m z.2.2.1) :=
    ContDiff.comp (f := fun z : Wide (m+1) => z.2.2.1)
      (g := fun q : AuxJet ℝ (m+1) => auxShift (W := ℝ) m q) hl0 contDiff_snd.snd.fst
  have hy0 : ContDiff ℝ ∞ (auxShift (W := Src) m) :=
    (auxShift (W := Src) m).contDiff
  have hy : ContDiff ℝ ∞ (fun z : Wide (m+1) => auxShift (W := Src) m z.2.2.2) :=
    ContDiff.comp (f := fun z : Wide (m+1) => z.2.2.2)
      (g := fun q : AuxJet Src (m+1) => auxShift (W := Src) m q) hy0 contDiff_snd.snd.snd
  exact actual_clm_prod_smooth _ _ hu
    (actual_clm_prod_smooth _ _ hn (actual_clm_prod_smooth _ _ hl hy))


def smearAt {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A) (m : ℕ) (x : Src) : SmearJet m :=
  ((fun i => iteratedFDeriv ℝ i.val d.lapse x),
   (fun i => iteratedFDeriv ℝ i.val d.lapse2 x),
   (fun i => iteratedFDeriv ℝ i.val d.shift x))

def wideAt {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A) (m : ℕ) (u : F) (x : Src) : Wide m :=
  ((x,jetAt m u x),smearAt d m x)

@[simp] private theorem wideRestrict_actual {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (a b : ℕ) (hab : a ≤ b) (u : F) (x : Src) :
    wideRestrict a b hab (wideAt d b u x) = wideAt d a u x := rfl

private theorem auxAt_hasFDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (f : Src → W) (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : Src) :
    HasFDerivAt (fun y : Src => (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val f y))
      (auxShift m (fun i => iteratedFDeriv ℝ i.val f x)) x := by
  change HasFDerivAt (fun (y : Src) (i : Fin (m+1)) => iteratedFDeriv ℝ i.val f y)
    (ContinuousLinearMap.pi (fun i : Fin (m+1) => (iteratedFDeriv ℝ (i.val+1) f x).curryLeft)) x
  apply hasFDerivAt_pi.mpr
  intro i
  have hc : ContDiff ℝ ∞ (iteratedFDeriv ℝ i.val f) :=
    hf.iteratedFDeriv_right (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have h : HasFDerivAt (iteratedFDeriv ℝ i.val f)
      (fderiv ℝ (iteratedFDeriv ℝ i.val f) x) x :=
    (hc.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  simpa (config := {congrConsts := false}) only [fderiv_iteratedFDeriv,Function.comp_apply] using h

private theorem wideAt_hasFDerivAt {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (m : ℕ) (u : F) (x : Src) :
    HasFDerivAt (wideAt d m u) (wideLift m (wideAt d (m+1) u x)) x :=
  (graph_hasFDerivAt m u x).prodMk
    ((auxAt_hasFDerivAt d.lapse d.lapse_smooth m x).prodMk
      ((auxAt_hasFDerivAt d.lapse2 d.lapse2_smooth m x).prodMk
        (auxAt_hasFDerivAt d.shift d.shift_smooth m x)))

theorem wideAt_smooth {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (m : ℕ) (u : F) : ContDiff ℝ ∞ (wideAt d m u) := by
  apply (contDiff_id.prodMk (jetAt_smooth m u)).prodMk
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr (fun i => d.lapse_smooth.iteratedFDeriv_right (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  · exact (contDiff_pi.mpr (fun i => d.lapse2_smooth.iteratedFDeriv_right (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top))).prodMk
      (contDiff_pi.mpr (fun i => d.shift_smooth.iteratedFDeriv_right (show (∞ : WithTop ℕ∞)+i.val ≤ ∞ from WithTop.coe_le_coe.mpr le_top)))

/-- The single recurrence adds actual source and original smearing jets
together. This fixed carrier is used only in this final family consumer. -/
def prolonged : (n : ℕ) → (Wide 1 → TX) → Wide (1+n) → Tensor n :=
  Nat.rec (motive := fun n => (Wide 1 → TX) → Wide (1+n) → Tensor n)
    (fun V q => (continuousMultilinearCurryFin0 ℝ Src TX).symm (V q))
    (fun n prev V q =>
      ((fderiv ℝ (prev V) (wideRestrict (1+n) (1+(n+1)) (by omega) q)).comp
        (wideLift (1+n) q)).uncurryLeft)

def prolongedLocus : (n : ℕ) → Set (Wide 1) → Set (Wide (1+n)) :=
  Nat.rec (motive := fun n => Set (Wide 1) → Set (Wide (1+n)))
    (fun Ω => Ω)
    (fun n prev Ω => wideRestrict (1+n) (1+(n+1)) (by omega) ⁻¹' prev Ω)

theorem prolongedLocus_open (n : ℕ) (Ω : Set (Wide 1)) (hΩ : IsOpen Ω) :
    IsOpen (prolongedLocus n Ω) := by
  induction n with
  | zero => exact hΩ
  | succ n ih => exact ih.preimage (wideRestrict _ _ (by omega)).continuous

theorem prolonged_smooth (n : ℕ) (V : Wide 1 → TX) (Ω : Set (Wide 1))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (prolonged n V) (prolongedLocus n Ω) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Src TX).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hV
  | succ n ih =>
      have hd := ih.fderiv_of_isOpen (m := ∞) (prolongedLocus_open n Ω hΩ) (by simp (config := {congrConsts := false}))
      have hc := hd.comp (wideRestrict (1+n) (1+(n+1)) (by omega)).contDiff.contDiffOn (fun _ h => h)
      have hcomp : ContDiffOn ℝ ∞
          (fun q : Wide (1+(n+1)) =>
            (fderiv ℝ (prolonged n V) (wideRestrict (1+n) (1+(n+1)) (by omega) q)).comp
              (wideLift (1+n) q)) (prolongedLocus (n+1) Ω) :=
        actual_clm_comp_smoothOn (E := Wide ((1+n)+1)) (A := Src)
          (B := Wide (1+n)) (C := Tensor n)
          (fun q : Wide ((1+n)+1) => fderiv ℝ (prolonged n V)
            (wideRestrict (1+n) (1+(n+1)) (by omega) q))
          (wideLift (1+n)) (prolongedLocus (n+1) Ω) hc
          (wideLift_smooth (1+n))
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Src) TX).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hcomp

@[simp] theorem prolongedLocus_actual {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (n : ℕ) (Ω : Set (Wide 1)) (u : F) (x : Src) :
    wideAt d (1+n) u x ∈ prolongedLocus n Ω ↔ wideAt d 1 u x ∈ Ω := by
  induction n with
  | zero => rfl
  | succ n ih => simpa (config := {congrConsts := false}) only [prolongedLocus,mem_preimage,wideRestrict_actual] using ih

theorem prolonged_actual {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (n : ℕ) (V : Wide 1 → TX) (Ω : Set (Wide 1))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) (u : F) (x : Src)
    (hx : wideAt d 1 u x ∈ Ω) :
    iteratedFDeriv ℝ n (fun y => V (wideAt d 1 u y)) x = prolonged n V (wideAt d (1+n) u x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      have hnear : ∀ᶠ y in 𝓝 x, wideAt d 1 u y ∈ Ω :=
        (wideAt_smooth d 1 u).continuous.continuousAt (hΩ.mem_nhds hx)
      have heq : (fun y => prolonged n V (wideAt d (1+n) u y)) =ᶠ[𝓝 x]
          iteratedFDeriv ℝ n (fun y => V (wideAt d 1 u y)) := hnear.mono (fun y hy => (ih y hy).symm)
      have hmem := (prolongedLocus_actual d n Ω u x).mpr hx
      have hp := (((prolonged_smooth n V Ω hΩ hV).contDiffAt
        ((prolongedLocus_open n Ω hΩ).mem_nhds hmem)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt.comp x
          (wideAt_hasFDerivAt d (1+n) u x)
      apply ContinuousMultilinearMap.ext
      intro v
      rw [iteratedFDeriv_succ_apply_left,← heq.fderiv_eq]
      change ((fderiv ℝ (prolonged n V ∘ wideAt d (1+n) u) x) (v 0)) (Fin.tail v) = _
      rw [hp.fderiv]
      rfl

def allJets (m : ℕ) (V : Wide 1 → TX) (q : Wide (1+m)) : FiniteJet m :=
  fun i => prolonged i.val V (wideRestrict (1+i.val) (1+m) (by omega) q)

def allJetsLocus (m : ℕ) (Ω : Set (Wide 1)) : Set (Wide (1+m)) :=
  {q | ∀ i : Fin (m+1), wideRestrict (1+i.val) (1+m) (by omega) q ∈ prolongedLocus i.val Ω}

@[simp] theorem allJetsLocus_actual {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (m : ℕ) (Ω : Set (Wide 1)) (u : F) (x : Src) :
    wideAt d (1+m) u x ∈ allJetsLocus m Ω ↔ wideAt d 1 u x ∈ Ω := by
  simp (config := {congrConsts := false}) only [allJetsLocus,Set.mem_setOf_eq,wideRestrict_actual,prolongedLocus_actual,forall_const]

theorem allJetsLocus_open (m : ℕ) (Ω : Set (Wide 1)) (hΩ : IsOpen Ω) :
    IsOpen (allJetsLocus m Ω) := by
  simp (config := {congrConsts := false}) only [allJetsLocus,Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (prolongedLocus_open i.val Ω hΩ).preimage (wideRestrict _ _ (by omega)).continuous

theorem allJets_smooth (m : ℕ) (V : Wide 1 → TX) (Ω : Set (Wide 1))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (allJets m V) (allJetsLocus m Ω) := by
  apply contDiffOn_pi.mpr
  intro i
  exact (prolonged_smooth i.val V Ω hΩ hV).comp
    (wideRestrict (1+i.val) (1+m) (by omega)).contDiff.contDiffOn (fun q hq => hq i)

@[simp] theorem allJets_actual {S : Set Src} {A : ℕ → ℝ}
    (d : Smearing S A) (m : ℕ) (V : Wide 1 → TX) (Ω : Set (Wide 1))
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω) (u : F) (x : Src)
    (hx : wideAt d 1 u x ∈ Ω) :
    (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val (fun y => V (wideAt d 1 u y)) x) =
      allJets m V (wideAt d (1+m) u x) := by
  funext i
  exact prolonged_actual d i.val V Ω hΩ hV u x hx

inductive Kind | normal | shift | beta deriving DecidableEq,Fintype

private def value0 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] : AuxJet W 1 →L[ℝ] W :=
  (continuousMultilinearCurryFin0 ℝ Src W).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (0 : Fin 2))
private def derivative1 : AuxJet ℝ 1 →L[ℝ] (Src →L[ℝ] ℝ) :=
  (continuousMultilinearCurryFin1 ℝ Src ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (1 : Fin 2))

def density (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (kind : Kind) (q : Wide 1) : TX :=
  match kind with
  | .normal => value0 q.2.1 • nativeToTX (ActualNativeNormalVariation.normal M hM (jetDensity T0 ell q.1))
  | .shift => nativeToTX ((jetDensity T0 ell q.1).2 (value0 q.2.2.2))
  | .beta => nativeToTX ((jetDensity T0 ell q.1).2
      ((ActualNativeNormalVariation.gram M hM (jetDensity T0 ell q.1)).inverse
        (value0 q.2.1 • derivative1 q.2.2.1-value0 q.2.2.1 • derivative1 q.2.1)))

def geometryLocus (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) : Set (Wide 1) :=
  {q | ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell q.1)}

def rawDensity {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A)
    (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (kind : Kind) : Carrier 1 → TX :=
  match kind with
  | .normal => normalDensity M hM T0 ell d.lapse
  | .shift => shiftDensity T0 ell d.shift
  | .beta => ActualStructureFunction.betaShiftDensity M hM T0 ell d.lapse d.lapse2

private theorem value0_actual {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Src → W) (x : Src) : value0 (fun i => iteratedFDeriv ℝ i.val f x) = f x := by
  change (continuousMultilinearCurryFin0 ℝ Src W) (iteratedFDeriv ℝ 0 f x) = f x
  simp (config := {congrConsts := false}) only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]

private theorem derivative1_actual (f : Src → ℝ) (x : Src) :
    derivative1 (fun i => iteratedFDeriv ℝ i.val f x) = fderiv ℝ f x := by
  ext v
  exact iteratedFDeriv_one_apply (fun _ => v)

/-- Universal finite smearing jets return to the ACTUAL native densities. -/
theorem density_actual {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A)
    (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (kind : Kind) (u : F) (x : Src) :
    density M hM T0 ell kind (wideAt d 1 u x) =
      rawDensity d M hM T0 ell kind (x,jetAt 1 u x) := by
  cases kind <;>
    simp (config := {congrConsts := false}) only [density,rawDensity,wideAt,smearAt,value0_actual,derivative1_actual,
      normalDensity,shiftDensity,ActualStructureFunction.betaShiftDensity,
      ActualStructureFunction.betaDensity]

theorem geometryLocus_open (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) :
    IsOpen (geometryLocus M hM T0 ell) :=
  (ActualSmoothConstraintAdmission.Geometry.spacelike_open M hM).preimage
    ((jetDensity_smooth T0 ell).continuous.comp continuous_fst)

theorem density_smooth (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (kind : Kind) :
    ContDiffOn ℝ ∞ (density M hM T0 ell kind) (geometryLocus M hM T0 ell) := by
  intro q hq
  have hJ := (jetDensity_smooth T0 ell).contDiffAt.comp q contDiff_fst.contDiffAt
  have hN : ContDiffAt ℝ ∞ (fun z : Wide 1 => value0 z.2.1) q :=
    (value0 (W := ℝ)).contDiff.contDiffAt.comp q contDiff_snd.fst.contDiffAt
  have hL : ContDiffAt ℝ ∞ (fun z : Wide 1 => value0 z.2.2.1) q :=
    (value0 (W := ℝ)).contDiff.contDiffAt.comp q contDiff_snd.snd.fst.contDiffAt
  have hY : ContDiffAt ℝ ∞ (fun z : Wide 1 => value0 z.2.2.2) q :=
    (value0 (W := Src)).contDiff.contDiffAt.comp q contDiff_snd.snd.snd.contDiffAt
  have hdN : ContDiffAt ℝ ∞ (fun z : Wide 1 => derivative1 z.2.1) q :=
    derivative1.contDiff.contDiffAt.comp q contDiff_snd.fst.contDiffAt
  have hdL : ContDiffAt ℝ ∞ (fun z : Wide 1 => derivative1 z.2.2.1) q :=
    derivative1.contDiff.contDiffAt.comp q contDiff_snd.snd.fst.contDiffAt
  cases kind with
  | normal => exact (hN.smul (nativeToTX.contDiff.contDiffAt.comp _
      ((ActualNativeNormalVariation.normal_smoothAt M hM _ hq).comp q hJ))).contDiffWithinAt
  | shift => exact (nativeToTX.contDiff.contDiffAt.comp _ (hJ.snd.clm_apply hY)).contDiffWithinAt
  | beta =>
      have hg := ((ActualNativeNormalVariation.gram_smooth M hM).contDiffAt
        (ActualNativeNormalVariation.nativeJetDomain_open.mem_nhds hq.1)).comp q hJ
      have hi := (ActualNativeNormalVariation.gram_isInvertible M hM _ hq).contDiffAt_map_inverse.comp q hg
      exact (nativeToTX.contDiff.contDiffAt.comp _
        (hJ.snd.clm_apply (hi.clm_apply ((hN.smul hdL).sub (hL.smul hdN))))).contDiffWithinAt

/-- Only finitely many original A_j are used for any requested order. -/
def smearRadius (A : ℕ → ℝ) (m : ℕ) : ℝ := 1+∑ j ∈ Finset.range (m+1), |A j|

theorem smearRadius_nonneg (A : ℕ → ℝ) (m : ℕ) : 0 ≤ smearRadius A m := by
  unfold smearRadius
  positivity

theorem bound_le_smearRadius (A : ℕ → ℝ) (m j : ℕ) (hj : j ≤ m) : A j ≤ smearRadius A m := by
  have h := Finset.single_le_sum (s := Finset.range (m+1)) (f := fun i => |A i|)
    (fun i hi => abs_nonneg (A i)) (Finset.mem_range.mpr (by omega : j < m+1))
  exact (le_abs_self _).trans (h.trans (by unfold smearRadius; linarith))

theorem smearAt_bound {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A) (m : ℕ) (x : Cube) :
    ‖smearAt d m x.val‖ ≤ smearRadius A m := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (smearRadius_nonneg A m)).mpr
    intro i
    exact (d.lapse_bound i.val x).trans (bound_le_smearRadius A m i.val (by omega))
  · rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (smearRadius_nonneg A m)).mpr
      intro i
      exact (d.lapse2_bound i.val x).trans (bound_le_smearRadius A m i.val (by omega))
    · apply (pi_norm_le_iff_of_nonneg (smearRadius_nonneg A m)).mpr
      intro i
      exact (d.shift_bound i.val x).trans (bound_le_smearRadius A m i.val (by omega))

def compactBox (B : Set F) (A : ℕ → ℝ) (m : ℕ) : Set (Wide (1+m)) :=
  jetImage B (1+m) ×ˢ Metric.closedBall (0 : SmearJet (1+m)) (smearRadius A (1+m))

theorem compactBox_compact (B : Set F) (hB : IsCompact B) (A : ℕ → ℝ) (m : ℕ) :
    IsCompact (compactBox B A m) :=
  (jetImage_compact B hB (1+m)).prod (isCompact_closedBall _ _)

theorem wideAt_mem_compactBox {S : Set Src} {A : ℕ → ℝ} (d : Smearing S A)
    (B : Set F) (u : F) (hu : u ∈ B) (m : ℕ) (x : Cube) :
    wideAt d (1+m) u x.val ∈ compactBox B A m :=
  ⟨actual_mem_jetImage B (1+m) u hu x,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact smearAt_bound d (1+m) x⟩

private theorem geometry_prolongedLocus (n : ℕ) (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (q : Wide (1+n)) :
    q ∈ prolongedLocus n (geometryLocus M hM T0 ell) ↔
      ActualNativeNormalVariation.Spacelike M hM
        (jetDensity T0 ell (q.1.1,restrictJet 1 (1+n) (by omega) q.1.2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change wideRestrict (1+n) (1+(n+1)) (by omega) q ∈ prolongedLocus n _ ↔ _
      rw [ih]
      rfl

/-- Domain membership depends only on the ORIGINAL admitted u-jet factor;
formal smearing jets in the closed ball are unrestricted. -/
theorem compactBox_subset_locus (B : Set F) (A : ℕ → ℝ) (m : ℕ)
    (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (hgeo : ∀ u ∈ B, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x.val)) :
    compactBox B A m ⊆ allJetsLocus m (geometryLocus M hM T0 ell) := by
  rintro ⟨q,z⟩ ⟨⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩,hz⟩ i
  apply (geometry_prolongedLocus i.val M hM T0 ell _).mpr
  change ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell (x.val,jetAt 1 u x.val))
  rw [jetDensity_actual]
  exact hgeo u hu x

/-- U-jet insertion: source and ALL smearing coordinates have variation0. -/
def uInsertion (m : ℕ) : FiniteJet (1+m) →L[ℝ] Wide (1+m) :=
  (ContinuousLinearMap.inr ℝ Src (FiniteJet (1+m))).prod (0 : FiniteJet (1+m) →L[ℝ] SmearJet (1+m))

def responseOperator (m : ℕ) (V : Wide 1 → TX) (q : Wide (1+m)) :
    FiniteJet (1+m) →L[ℝ] FiniteJet m :=
  (fderiv ℝ (allJets m V) q).comp (uInsertion m)

/-- THE family-quantifier step. Both constants are derived on a finite compact
product from primitive geometric admission and original A_j only. -/
theorem actual_bounded_family_jet_constants (B : Set F) (hB : IsCompact B)
    (A : ℕ → ℝ) (m : ℕ) (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (hgeo : ∀ u ∈ B, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x.val)) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ kind : Kind, ∀ q ∈ compactBox B A m,
        ‖allJets m (density M hM T0 ell kind) q‖ ≤ C ∧
        ‖responseOperator m (density M hM T0 ell kind) q‖ ≤ L := by
  have hc : ∀ kind : Kind, ∃ C : ℝ, ∀ q ∈ compactBox B A m,
      ‖allJets m (density M hM T0 ell kind) q‖ ≤ C := by
    intro kind
    exact (compactBox_compact B hB A m).exists_bound_of_continuousOn
      ((allJets_smooth m _ _ (geometryLocus_open M hM T0 ell)
        (density_smooth M hM T0 ell kind)).continuousOn.mono
          (compactBox_subset_locus B A m M hM T0 ell hgeo))
  have hl : ∀ kind : Kind, ∃ L : ℝ, ∀ q ∈ compactBox B A m,
      ‖responseOperator m (density M hM T0 ell kind) q‖ ≤ L := by
    intro kind
    have hs := (allJets_smooth m _ _ (geometryLocus_open M hM T0 ell)
      (density_smooth M hM T0 ell kind)).fderiv_of_isOpen (m := ∞)
        (allJetsLocus_open m _ (geometryLocus_open M hM T0 ell)) (by simp (config := {congrConsts := false}))
    exact (compactBox_compact B hB A m).exists_bound_of_continuousOn
      ((hs.clm_comp contDiffOn_const).continuousOn.mono
        (compactBox_subset_locus B A m M hM T0 ell hgeo))
  choose C hC using hc
  choose L hL using hl
  refine ⟨∑ k : Kind, |C k|,∑ k : Kind, |L k|,by positivity,by positivity,?_⟩
  intro kind q hq
  constructor
  · exact (hC kind q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k hk => abs_nonneg (C k)) (Finset.mem_univ kind)))
  · exact (hL kind q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k hk => abs_nonneg (L k)) (Finset.mem_univ kind)))

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets

end

attribute [local instance] SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualAuxJetGroup SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualAuxJetSpace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualSmearJetGroup SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualSmearJetSpace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualWideGroup SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.BoundedSmearingJets.actualWideSpace

/- Frozen input: ActualBoundedFamilyReturn.lean -/

/-! P6582 SOURCE ONLY. Actual bounded-family final consumer. The temporary
responseValue is just a smooth periodic SOURCE FUNCTION obtained by finite
real-line differentiation of the actual density. It asserts no derivative,
normed structure or Bastiani calculus on F. The exported finite response is
P6580's literal coefficientResponse. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualBoundedFamilyReturn
local notation "Src" => SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintDomain.ZeroCollar
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualMixedJetReturn ActualExpressionBracketReturn
open UniformNonlinearShellRate ActualShellReturn BoundedSmearingJets

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (M : ℝ) (hM : 0 < M) {S0 : Set Src} (hS : S0 ⊆ openCube) {A : ℕ → ℝ}
    (hgeo : ∀ a : Coefficients c modes epsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell (S c modes hepsilon a) x.val))

include hS hgeo in
private theorem support_admitted (d : Smearing S0 A) (a : Coefficients c modes epsilon)
    (x : Src) (hx : x ∈ S0) :
    ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell (S c modes hepsilon a) x) :=
  hgeo a ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube (hS hx)⟩

/-- Exactly the actual normal/shift/beta constructors. The same original
brick and primitive geometric admission populate every smearing instance. -/
def generator (d : Smearing S0 A) (kind : Kind) : Generator c hepsilon :=
  match kind with
  | .normal => normalGenerator c hepsilon M hM d.lapse d.lapse_smooth
      (d.lapse_support.trans hS)
      (fun a x hx => support_admitted c hepsilon M hM hS hgeo d a x (d.lapse_support hx))
  | .shift => shiftGenerator c hepsilon d.shift d.shift_smooth (d.shift_support.trans hS)
  | .beta => ActualStructureFunction.betaGenerator c hepsilon M hM d.lapse d.lapse2
      d.lapse_smooth d.lapse2_smooth (d.lapse_support.trans hS) (d.lapse2_support.trans hS)
      (fun a x hx => support_admitted c hepsilon M hM hS hgeo d a x
        (hx.elim (fun hx => d.lapse_support hx) (fun hx => d.lapse2_support hx)))

@[simp] theorem generator_order (d : Smearing S0 A) (kind : Kind) :
    (generator c hepsilon M hM hS hgeo d kind).order = 1 := by cases kind <;> rfl

def canonicalDensity (d : Smearing S0 A) (kind : Kind) : Carrier 1 → TX :=
  ActualSmoothConstraintDomain.JointPeriodization.density (rawDensity d M hM T0 ell kind)

def canonicalLocus (d : Smearing S0 A) (kind : Kind) : Set (Carrier 1) :=
  match kind with
  | .normal => ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹'
      normalLocus M hM T0 ell d.lapse
  | .shift => Set.univ
  | .beta => ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹'
      ActualStructureFunction.betaLocus M hM T0 ell d.lapse d.lapse2

include hS in
private theorem canonical_open (d : Smearing S0 A) (kind : Kind) :
    IsOpen (canonicalLocus (T0 := T0) (ell := ell) M hM d kind) := by
  cases kind with
  | normal => exact (normal_periodic_density M hM T0 ell d.lapse d.lapse_smooth (d.lapse_support.trans hS)).1
  | shift => exact isOpen_univ
  | beta => exact (ActualStructureFunction.beta_periodic_density M hM T0 ell d.lapse d.lapse2
      d.lapse_smooth d.lapse2_smooth (d.lapse_support.trans hS) (d.lapse2_support.trans hS)).1

include hS in
private theorem canonical_smooth (d : Smearing S0 A) (kind : Kind) :
    ContDiffOn ℝ ∞ (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (canonicalLocus (T0 := T0) (ell := ell) M hM d kind) := by
  cases kind with
  | normal => exact (normal_periodic_density M hM T0 ell d.lapse d.lapse_smooth (d.lapse_support.trans hS)).2
  | shift => exact (shift_periodic_density T0 ell d.shift d.shift_smooth (d.shift_support.trans hS)).contDiffOn
  | beta => exact (ActualStructureFunction.beta_periodic_density M hM T0 ell d.lapse d.lapse2
      d.lapse_smooth d.lapse2_smooth (d.lapse_support.trans hS) (d.lapse2_support.trans hS)).2

include hS hgeo in
private theorem canonical_admitted (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) (x : Src) :
    (x,jetAt 1 (S c modes hepsilon a) x) ∈ canonicalLocus (T0 := T0) (ell := ell) M hM d kind := by
  have h := (generator c hepsilon M hM hS hgeo d kind).admitted a x
  cases kind <;> exact h

private theorem generator_field_eq (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) :
    ((generator c hepsilon M hM hS hgeo d kind).field a).val =
      localField 1 (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (S c modes hepsilon a) := by
  have h := (generator c hepsilon M hM hS hgeo d kind).field_eq a
  cases kind <;> exact h

/-- Actual density equality on the ORIGINAL interior. The affine reference is
never periodized; only the already supported output density is wrapped. -/
private theorem canonical_raw_on_open (d : Smearing S0 A) (kind : Kind)
    (u : F) (x : Src) (hx : x ∈ openCube) :
    canonicalDensity (T0 := T0) (ell := ell) M hM d kind (x,jetAt 1 u x) =
      density M hM T0 ell kind (wideAt d 1 u x) := by
  change periodize (fun y => rawDensity d M hM T0 ell kind (y,jetAt 1 u x)) x = _
  rw [periodize_eq_on_openCube _ x hx]
  exact (density_actual d M hM T0 ell kind u x).symm

private theorem canonical_periodic (d : Smearing S0 A) (kind : Kind)
    (z : Fin 3 → ℤ) (x : Src) (j : FiniteJet 1) :
    canonicalDensity (T0 := T0) (ell := ell) M hM d kind (x+latticeShift z,j) = canonicalDensity (T0 := T0) (ell := ell) M hM d kind (x,j) := by
  change rawDensity d M hM T0 ell kind (cubeRepresentative (x+latticeShift z),j) = _
  rw [representative_shift]
  rfl

include hS hgeo in
private theorem response_line (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) (h : F) (x : Src) :
    HasDerivAt (fun t : ℝ => canonicalDensity (T0 := T0) (ell := ell) M hM d kind
      (jointJet 1 (S c modes hepsilon a) h (t,x)))
      (responseField 1 (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (S c modes hepsilon a) h x) 0 := by
  have hv := (((canonical_smooth (T0 := T0) (ell := ell) M hM hS d kind).contDiffAt
    ((canonical_open (T0 := T0) (ell := ell) M hM hS d kind).mem_nhds
      (canonical_admitted c hepsilon M hM hS hgeo d kind a x))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hv0 : HasFDerivAt (canonicalDensity (T0 := T0) (ell := ell) M hM d kind)
      (fderiv ℝ (canonicalDensity (T0 := T0) (ell := ell) M hM d kind)
        (x,jetAt 1 (S c modes hepsilon a) x))
      (jointJet 1 (S c modes hepsilon a) h (0,x)) := by
    simpa (config := {congrConsts := false}) only [jointJet_zero] using hv
  have hd := hv0.comp 0 (jointJet_line_rule 1 (S c modes hepsilon a) h x)
  simpa (config := {congrConsts := false}) only [responseField,jointJet_zero,ContinuousLinearMap.comp_apply,
    lineJetDerivative,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using hd.hasDerivAt

/-- A SOURCE function, earned by finite real-line differentiation. No F
derivative object or norm on F occurs. It is used only to apply the existing
universal Fourier theorem to the actual finite coefficient response. -/
def responseValue (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) (h : F) : F :=
  ⟨responseField 1 (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (S c modes hepsilon a) h,
   responseField_smooth 1 _ _ (canonical_open (T0 := T0) (ell := ell) M hM hS d kind) (canonical_smooth (T0 := T0) (ell := ell) M hM hS d kind)
     _ h (canonical_admitted c hepsilon M hM hS hgeo d kind a),by
    intro z x
    have he : (fun t : ℝ => canonicalDensity (T0 := T0) (ell := ell) M hM d kind
        (jointJet 1 (S c modes hepsilon a) h (t,x+latticeShift z))) =
        (fun t : ℝ => canonicalDensity (T0 := T0) (ell := ell) M hM d kind
        (jointJet 1 (S c modes hepsilon a) h (t,x))) := by
      funext t
      rw [jointJet_actual,jointJet_actual]
      have hj : jetAt 1 (S c modes hepsilon a+t • h) (x+latticeShift z) =
          jetAt 1 (S c modes hepsilon a+t • h) x := by
        funext i
        exact derivative_periodic i.val _ z x
      rw [hj,canonical_periodic (T0 := T0) (ell := ell) M hM d kind z x]
    have hp := response_line c hepsilon M hM hS hgeo d kind a h (x+latticeShift z)
    rw [he] at hp
    exact hp.unique (response_line c hepsilon M hM hS hgeo d kind a h x)⟩

private def sourceJets (m : ℕ) (f : F) (x : Src) : FiniteJet m :=
  fun i => iteratedFDeriv ℝ i.val f.val x

private theorem sourceJets_continuous (m : ℕ) (f : F) : Continuous (sourceJets m f) := by
  apply continuous_pi
  intro i
  exact (smooth f).continuous_iteratedFDeriv (show (i.val : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

private theorem jets_field_on_open (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) (m : ℕ) (x : Src) (hx : x ∈ openCube) :
    sourceJets m ((generator c hepsilon M hM hS hgeo d kind).field a) x =
      allJets m (density M hM T0 ell kind) (wideAt d (1+m) (S c modes hepsilon a) x) := by
  have hwide : wideAt d 1 (S c modes hepsilon a) x ∈ geometryLocus M hM T0 ell := by
    rw [geometryLocus,Set.mem_setOf_eq,wideAt,jetDensity_actual]
    exact hgeo a ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube hx⟩
  have heq : ((generator c hepsilon M hM hS hgeo d kind).field a).val =ᶠ[𝓝 x]
      (fun y => density M hM T0 ell kind (wideAt d 1 (S c modes hepsilon a) y)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [generator_field_eq c hepsilon M hM hS hgeo d kind a]
    exact canonical_raw_on_open (T0 := T0) (ell := ell) M hM d kind _ y hy
  funext i
  rw [← allJets_actual d m _ _ (geometryLocus_open M hM T0 ell)
    (density_smooth M hM T0 ell kind) _ x hwide]
  exact (heq.iteratedFDeriv ℝ i.val).self_of_nhds

/-- One finite-parameter derivative comparison; P6574 owns and supplies the
actual source/parameter exchange. Smearing jets remain constant in t. -/
private theorem jets_response_on_open (d : Smearing S0 A) (kind : Kind)
    (a : Coefficients c modes epsilon) (h : F) (m : ℕ) (x : Src) (hx : x ∈ openCube) :
    sourceJets m (responseValue c hepsilon M hM hS hgeo d kind a h) x =
      responseOperator m (density M hM T0 ell kind)
        (wideAt d (1+m) (S c modes hepsilon a) x) (jetAt (1+m) h x) := by
  let u := S c modes hepsilon a
  let qw : ℝ → Wide (1+m) := fun t =>
    (jointJet (1+m) u h (t,x),smearAt d (1+m) x)
  let qc : ℝ → Carrier (1+m) := fun t => jointJet (1+m) u h (t,x)
  have hw0 : qw 0 = wideAt d (1+m) u x := by simp (config := {congrConsts := false}) [qw,jointJet_zero,wideAt]
  have hc0 : qc 0 = (x,jetAt (1+m) u x) := jointJet_zero _ _ _ _
  have hwj : HasFDerivAt qw
      ((lineJetDerivative (1+m) h x).prod (0 : ℝ →L[ℝ] SmearJet (1+m))) 0 :=
    (jointJet_line_rule (1+m) u h x).prodMk (hasFDerivAt_const _ 0)
  have hcj := jointJet_line_rule (1+m) u h x
  have hwbase : wideAt d 1 u x ∈ geometryLocus M hM T0 ell := by
    change ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell (x,jetAt 1 u x))
    rw [jetDensity_actual]
    exact hgeo a ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube hx⟩
  have hwmem : qw 0 ∈ allJetsLocus m (geometryLocus M hM T0 ell) := by
    rw [hw0]
    exact (allJetsLocus_actual d m _ u x).mpr hwbase
  have hcmem := (jetLocus_actual 1 m (canonicalLocus (T0 := T0) (ell := ell) M hM d kind) u x).mpr
    (canonical_admitted c hepsilon M hM hS hgeo d kind a x)
  have hwd := (((allJets_smooth m _ _ (geometryLocus_open M hM T0 ell)
    (density_smooth M hM T0 ell kind)).contDiffAt
      ((allJetsLocus_open m _ (geometryLocus_open M hM T0 ell)).mem_nhds hwmem)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt.comp 0 hwj
  have hcp := (((prolongedJet_smooth 1 m (canonicalDensity (T0 := T0) (ell := ell) M hM d kind)
    (canonicalLocus (T0 := T0) (ell := ell) M hM d kind) (canonical_open (T0 := T0) (ell := ell) M hM hS d kind)
      (canonical_smooth (T0 := T0) (ell := ell) M hM hS d kind)).contDiffAt
        ((jetLocus_open 1 m _ (canonical_open (T0 := T0) (ell := ell) M hM hS d kind)).mem_nhds hcmem)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hcp0 : HasFDerivAt (prolongedJet 1 m (canonicalDensity (T0 := T0) (ell := ell) M hM d kind))
      (fderiv ℝ (prolongedJet 1 m (canonicalDensity (T0 := T0) (ell := ell) M hM d kind))
        (x,jetAt (1+m) u x)) (qc 0) := by
    simpa (config := {congrConsts := false}) only [qc,jointJet_zero] using hcp
  have hcd := hcp0.comp 0 hcj
  have hnwide : ∀ᶠ t in 𝓝 (0:ℝ), wideAt d 1 (u+t • h) x ∈ geometryLocus M hM T0 ell := by
    have hcont0 : Continuous (fun t : ℝ => (jointJet 1 u h (t,x),smearAt d 1 x)) :=
      ((jointJet_smooth 1 u h).continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const
    have hcont : Continuous (fun t : ℝ => wideAt d 1 (u+t • h) x) :=
      hcont0.congr (fun t => by rw [jointJet_actual]; rfl)
    exact hcont.continuousAt (by simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using
      (geometryLocus_open M hM T0 ell).mem_nhds hwbase)
  have hncanon : ∀ᶠ t in 𝓝 (0:ℝ), (x,jetAt 1 (u+t • h) x) ∈ canonicalLocus (T0 := T0) (ell := ell) M hM d kind := by
    have hc : Continuous (fun t : ℝ => jointJet 1 u h (t,x)) :=
      (jointJet_smooth 1 u h).continuous.comp (continuous_id.prodMk continuous_const)
    have hm : jointJet 1 u h (0,x) ∈ canonicalLocus (T0 := T0) (ell := ell) M hM d kind := by
      rw [jointJet_zero]
      exact canonical_admitted c hepsilon M hM hS hgeo d kind a x
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), jointJet 1 u h (t,x) ∈ canonicalLocus (T0 := T0) (ell := ell) M hM d kind :=
      hc.continuousAt ((canonical_open (T0 := T0) (ell := ell) M hM hS d kind).mem_nhds hm)
    exact hn.mono (fun t ht => by rw [jointJet_actual] at ht; exact ht)
  have heq : (fun t => allJets m (density M hM T0 ell kind) (qw t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => prolongedJet 1 m (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (qc t)) := by
    filter_upwards [hnwide,hncanon] with t hwt hct
    rw [show qw t = wideAt d (1+m) (u+t • h) x from by simp (config := {congrConsts := false}) [qw,jointJet_actual,wideAt]]
    rw [show qc t = (x,jetAt (1+m) (u+t • h) x) from by simp (config := {congrConsts := false}) [qc,jointJet_actual]]
    rw [← allJets_actual d m _ _ (geometryLocus_open M hM T0 ell)
      (density_smooth M hM T0 ell kind) _ x hwt,
      ← prolongedJet_actual 1 m _ _ (canonical_open (T0 := T0) (ell := ell) M hM hS d kind)
        (canonical_smooth (T0 := T0) (ell := ell) M hM hS d kind) _ x hct]
    funext i
    have hgerm : localField 1 (canonicalDensity (T0 := T0) (ell := ell) M hM d kind) (u+t • h) =ᶠ[𝓝 x]
        (fun y => density M hM T0 ell kind (wideAt d 1 (u+t • h) y)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact canonical_raw_on_open (T0 := T0) (ell := ell) M hM d kind _ y hy
    exact ((hgerm.iteratedFDeriv ℝ i.val).self_of_nhds).symm
  have hd := congrArg (fun L : ℝ →L[ℝ] FiniteJet m => L 1)
    (hwd.fderiv.symm.trans (heq.fderiv_eq.trans hcd.fderiv))
  have hmixed := prolonged_response_actual 1 m (canonicalDensity (T0 := T0) (ell := ell) M hM d kind)
    (canonicalLocus (T0 := T0) (ell := ell) M hM d kind) (canonical_open (T0 := T0) (ell := ell) M hM hS d kind)
    (canonical_smooth (T0 := T0) (ell := ell) M hM hS d kind) u h
    (canonical_admitted c hepsilon M hM hS hgeo d kind a) x
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,lineJetDerivative,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul,hw0,hc0] at hd
  rw [hmixed] at hd
  simpa (config := {congrConsts := false}) only [sourceJets,responseValue,responseOperator,uInsertion,hw0,hc0,
    ContinuousLinearMap.comp_apply,lineJetDerivative,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul] using hd.symm

/-- ONE constant over ALL original smearing data, not a finite list. Bounds
are earned from compact geometric jets × finite smearing-jet balls. -/
theorem actual_family_field_response_bounds (m : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ d : Smearing S0 A, ∀ kind : Kind, ∀ a : Coefficients c modes epsilon,
        p m ((generator c hepsilon M hM hS hgeo d kind).field a) ≤ C ∧
        ∀ h : F, p m (responseValue c hepsilon M hM hS hgeo d kind a h) ≤ L*p (1+m) h := by
  have hB := actualBrickImage_isCompact c modes hepsilon
  have hg : ∀ u ∈ BrickImage c modes hepsilon, ∀ x : Cube,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x.val) := by
    rintro u ⟨a,rfl⟩ x
    exact hgeo a x
  obtain ⟨C,L,hC,hL,hbound⟩ := actual_bounded_family_jet_constants
    (BrickImage c modes hepsilon) hB A m M hM T0 ell hg
  refine ⟨C,L,hC,hL,?_⟩
  intro d kind a
  have hbox (x : Cube) := wideAt_mem_compactBox d (BrickImage c modes hepsilon)
    (S c modes hepsilon a) ⟨a,rfl⟩ m x
  constructor
  · have hon : ∀ x ∈ openCube,
        ‖sourceJets m ((generator c hepsilon M hM hS hgeo d kind).field a) x‖ ≤ C := by
      intro x hx
      rw [jets_field_on_open c hepsilon M hM hS hgeo d kind a m x hx]
      exact (hbound kind _ (hbox ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube hx⟩)).1
    apply (ContinuousMap.norm_le _ hC).mpr
    intro x
    apply closure_minimal hon
      (isClosed_le (sourceJets_continuous m _).norm continuous_const)
      (ActualPeriodicBracketReturn.cube_mem_closure_open x.property)
  · intro h
    have hpos := mul_nonneg hL (norm_nonneg (J (1+m) h))
    have hon : ∀ x ∈ openCube,
        ‖sourceJets m (responseValue c hepsilon M hM hS hgeo d kind a h) x‖ ≤ L*p (1+m) h := by
      intro x hx
      rw [jets_response_on_open c hepsilon M hM hS hgeo d kind a h m x hx]
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      exact mul_le_mul (hbound kind _ (hbox ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube hx⟩)).2
        (jetAt_norm_le (1+m) h ⟨x,ActualSmoothConstraintAdmission.Geometry.openCube_subset_closedCube hx⟩)
        (norm_nonneg _) hL
    apply (ContinuousMap.norm_le _ hpos).mpr
    intro x
    apply closure_minimal hon
      (isClosed_le (sourceJets_continuous m _).norm continuous_const)
      (ActualPeriodicBracketReturn.cube_mem_closure_open x.property)

/-- Literal P6580 response integral equals finiteProjection of the derived
periodic source response VALUE. No full-F derivative assertion is needed. -/
theorem coefficientResponse_eq_projection (d : Smearing S0 A) (kind : Kind)
    (I : Finset ℕ) (a : Coefficients c modes epsilon) (h : F) :
    ActualRegulatorCylinder.coefficientResponse c hepsilon I
      (generator c hepsilon M hM hS hgeo d kind) a h =
      finiteProjection I (responseValue c hepsilon M hM hS hgeo d kind
        (restrictCoefficient c modes hepsilon I a) h) := by
  calc
    _ = ∑ j : I, coefficient (modes j.val) (responseValue c hepsilon M hM hS hgeo d kind (restrictCoefficient c modes hepsilon I a) h) • txMode (modes j.val) := by
      rw [ActualRegulatorCylinder.coefficientResponse,ActualRegulatorCylinder.synthesis_apply]
      apply Finset.sum_congr rfl
      intro j hj
      apply congrArg (fun t : ℝ => t • txMode (modes j.val))
      rw [← fourierAtom_eval (modes j.val)]
      conv_rhs =>
        delta Atom.eval fourierAtom Primitive.primitive Primitive.graph
        simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply,one_smul,ContinuousMap.coe_mk,cubePoint]
      change (∫ x : Cube, scalarMode (modes j.val) x.val *
          fderiv ℝ (ActualRegulatorCylinder.componentDensity c hepsilon
            (generator c hepsilon M hM hS hgeo d kind) j.val)
              (x.val,jetAt (generator c hepsilon M hM hS hgeo d kind).order
                (finiteProjection I (S c modes hepsilon a)) x.val)
              (0,jetAt (generator c hepsilon M hM hS hgeo d kind).order h x.val) ∂cubeMeasure) =
        ∫ x : Cube, (responseValue c hepsilon M hM hS hgeo d kind
          (restrictCoefficient c modes hepsilon I a) h).val x.val (modes j.val).component *
            scalarMode (modes j.val) x.val ∂cubeMeasure
      apply integral_congr_ae
      filter_upwards with x
      have ha := (generator c hepsilon M hM hS hgeo d kind).admitted
        (restrictCoefficient c modes hepsilon I a) x.val
      rw [finiteProjection_S c hepsilon]
      rw [ActualRegulatorCylinder.componentDensity_fderiv c hepsilon
        (generator c hepsilon M hM hS hgeo d kind) j.val _ ha]
      cases kind <;> exact mul_comm _ _
    _ = finiteProjection I (responseValue c hepsilon M hM hS hgeo d kind (restrictCoefficient c modes hepsilon I a) h) := by
      rw [finiteProjection_apply]
      exact Finset.sum_coe_sort (s := I) (f := fun j : ℕ => coefficient (modes j) (responseValue c hepsilon M hM hS hgeo d kind (restrictCoefficient c modes hepsilon I a) h) • txMode (modes j))

/-- ONE finite response constant, uniform in ALL smearing data, every finite
subset I (including empty), every original coefficient and arbitrary h∈F. -/
theorem actual_family_coefficient_response_bound (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ I : Finset ℕ, ∀ a : Coefficients c modes epsilon, ∀ h : F,
      p s (ActualRegulatorCylinder.coefficientResponse c hepsilon I
        (generator c hepsilon M hM hS hgeo d kind) a h) ≤ C*p (s+5) h := by
  obtain ⟨B,L,hB,hL,hbound⟩ := actual_family_field_response_bounds c hepsilon M hM hS hgeo (s+4)
  refine ⟨rateConstant s 0*L,mul_nonneg (rateConstant_nonneg _ _) hL,?_⟩
  intro d kind I a h
  rw [coefficientResponse_eq_projection c hepsilon M hM hS hgeo d kind I a h]
  apply (finiteProjection_bound _ I s).trans
  have hr := (hbound d kind (restrictCoefficient c modes hepsilon I a)).2 h
  have hi : 1+(s+4)=s+5 := by omega
  rw [hi] at hr
  exact (mul_le_mul_of_nonneg_left hr (rateConstant_nonneg _ _)).trans_eq (by ring)

/-- The original nonlinear output evaluated at the actual restricted base.
The family is arbitrary and may be infinite; only its original A_j are used. -/
theorem actual_family_shell_tail_bound (s q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Smearing S0 A, ∀ kind : Kind,
      ∀ a : Coefficients c modes epsilon, ∀ r : ℕ,
      let ar := restrictCoefficient c modes hepsilon (shellIndices r) a
      let Y := (generator c hepsilon M hM hS hgeo d kind).field ar
      p s (Y-shellProjection r Y) ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨B,L,hB,hL,hbound⟩ := actual_family_field_response_bounds c hepsilon M hM hS hgeo (s+2*q+4)
  refine ⟨rateConstant s q*B,mul_nonneg (rateConstant_nonneg _ _) hB,?_⟩
  intro d kind a r
  dsimp only
  apply (actual_original_shell_bound _ s q r).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (hbound d kind (restrictCoefficient c modes hepsilon (shellIndices r) a)).1
      (rateConstant_nonneg _ _)) (by positivity)

/-- ONE exact finite-output response defect on the SAME original brick and
literal Euclidean shell. P6580 owns its finite bracket/constraint identity. -/
def epsilonField (d e : Smearing S0 A) (k l : Kind)
    (a : Coefficients c modes epsilon) (r : ℕ) : F :=
  let I := shellIndices r
  let ar := restrictCoefficient c modes hepsilon I a
  let X := (generator c hepsilon M hM hS hgeo d k).field ar
  let Y := (generator c hepsilon M hM hS hgeo e l).field ar
  ActualRegulatorCylinder.coefficientResponse c hepsilon I
      (generator c hepsilon M hM hS hgeo d k) a (Y-shellProjection r Y)-
    ActualRegulatorCylinder.coefficientResponse c hepsilon I
      (generator c hepsilon M hM hS hgeo e l) a (X-shellProjection r X)

/-- FINAL P6517§7 FAMILY QUANTIFIER. C precedes EVERY original smearing,
kind, coefficient and cutoff. No field/tail/response bound or full-F response
realizer is supplied by the consumer. Only primitive family/geometry data occur. -/
theorem actual_bounded_smearing_family_defect (s q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : Smearing S0 A, ∀ k l : Kind,
      ∀ a : Coefficients c modes epsilon, ∀ r : ℕ,
        p s (epsilonField c hepsilon M hM hS hgeo d e k l a r) ≤ C/(1+(r:ℝ)^2)^q := by
  obtain ⟨R,hR,hresponse⟩ := actual_family_coefficient_response_bound c hepsilon M hM hS hgeo s
  obtain ⟨T,hT,htail⟩ := actual_family_shell_tail_bound c hepsilon M hM hS hgeo (s+5) q
  refine ⟨2*R*T,by positivity,?_⟩
  intro d e k l a r
  let I := shellIndices r
  let ar := restrictCoefficient c modes hepsilon I a
  let X := (generator c hepsilon M hM hS hgeo d k).field ar
  let Y := (generator c hepsilon M hM hS hgeo e l).field ar
  have h1 := hresponse d k I a (Y-shellProjection r Y)
  have h2 := hresponse e l I a (X-shellProjection r X)
  have ht1 := htail e l a r
  have ht2 := htail d k a r
  change p (s+5) (Y-shellProjection r Y) ≤ T/(1+(r:ℝ)^2)^q at ht1
  change p (s+5) (X-shellProjection r X) ≤ T/(1+(r:ℝ)^2)^q at ht2
  calc
    _ ≤ p s (ActualRegulatorCylinder.coefficientResponse c hepsilon I
        (generator c hepsilon M hM hS hgeo d k) a (Y-shellProjection r Y))+
        p s (ActualRegulatorCylinder.coefficientResponse c hepsilon I
        (generator c hepsilon M hM hS hgeo e l) a (X-shellProjection r X)) := by
      change ‖J s (_-_)‖ ≤ _
      rw [map_sub]
      exact norm_sub_le (J s _) (J s _)
    _ ≤ R*p (s+5) (Y-shellProjection r Y)+R*p (s+5) (X-shellProjection r X) := add_le_add h1 h2
    _ ≤ R*(T/(1+(r:ℝ)^2)^q)+R*(T/(1+(r:ℝ)^2)^q) :=
      add_le_add (mul_le_mul_of_nonneg_left ht1 hR) (mul_le_mul_of_nonneg_left ht2 hR)
    _ = _ := by ring

/-- Real decay on the original natural derivative observations. The same C
is uniform over the entire bounded family, all a and every original r. -/
theorem actual_bounded_smearing_family_real_decay (s : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : Smearing S0 A, ∀ k l : Kind,
      ∀ a : Coefficients c modes epsilon, ∀ r : ℕ,
        p s (epsilonField c hepsilon M hM hS hgeo d e k l a r) ≤
          C*Real.rpow (1+(r:ℝ)^2) (-t/2) := by
  obtain ⟨q,hq⟩ := exists_nat_ge (t/2)
  obtain ⟨C,hC,hbound⟩ := actual_bounded_smearing_family_defect c hepsilon M hM hS hgeo s q
  refine ⟨C,hC,?_⟩
  intro d e k l a r
  apply (hbound d e k l a r).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ = Real.rpow (1+(r:ℝ)^2) (-(q:ℝ)) := by
      simpa (config := {congrConsts := false}) only [Real.rpow_natCast] using
        (Real.rpow_neg (by positivity : 0 ≤ 1+(r:ℝ)^2) (q:ℝ)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (r:ℝ)]) (by linarith)

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualBoundedFamilyReturn

namespace SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualBoundedFamilyReturn
local notation "Src" => SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick ActualSmoothConstraintDomain.ZeroCollar
open ActualSmoothConstraintAdmission.Common
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open BoundedSmearingJets UniformNonlinearShellRate

/-- Actual original Common specialization: the admitted original epsilon is
chosen ONCE before all smearing data and cutoffs. Already-earned geometric
admission is discharged by chosenBrick_mem, not an unpaid caller premise. -/
theorem original_common_bounded_smearing_family_defect
    {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell) {S0 : Set Src} (hS : S0 ⊆ openCube)
    (A : ℕ → ℝ) (s q : ℕ) :
    let η := ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
    let hη := epsilon_pos c M hM pole z hz hT hell
    let admitted := fun (a : Coefficients c modes η) (x : Cube) =>
      (chosenBrick_mem c M hM pole z hz hT hell a).1 x
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e : Smearing S0 A, ∀ k l : Kind,
      ∀ a : Coefficients c modes η, ∀ r : ℕ,
        p s (epsilonField c hη M hM hS admitted d e k l a r) ≤ C/(1+(r:ℝ)^2)^q := by
  dsimp only
  exact actual_bounded_smearing_family_defect c
    (epsilon_pos c M hM pole z hz hT hell) M hM hS
      (fun a x => (chosenBrick_mem c M hM pole z hz hT hell a).1 x) s q

end SixBirdsQGGR.Continuum.ActualUniformConstraintDefect.ActualBoundedFamilyReturn

end

end
