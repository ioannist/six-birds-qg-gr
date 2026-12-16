import SixBirdsQGGR.Continuum.NativeD3SpatialAction
import SixBirdsQGGR.Continuum.NativeD3FactorCovariance
import SixBirdsQGGR.Continuum.NativeD3StrongContinuity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
P5461 / original V2.C3.BRACKETS. SOURCE ONLY / UNCOMPILED / UNCREDITED.
The three proposed owning imports denote exact frozen P5449/P5453/P5455
sources to be supplied in root's scratch tree. No canonical file is written.

Garding smoothing of the ACTUAL old-native action. The real integration
parameter is integration data, never a new state-space coordinate. Smooth
orbit vectors form an earned dense invariant complex subspace on the old
Bulk, entire H, and actual completed K. The derivative-at-zero generator is
complex linear, preserves this domain and is skew for the native inner product.
No graph-core/Stone/self-adjointness, arbitrary-multiplier invariance,
full spatial-smearing, normal-constraint or HDA claim is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology ENNReal ContDiff Convolution InnerProductSpace ComplexConjugate Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3DenseOrbitCore
open C2D3CompletedFieldReturn C3NativeD3SpatialAction C3NativeD3StrongContinuity

/-! Actual normalized C_c-infinity kernels on the existing REAL GROUP
PARAMETER. All normalization and approximate-identity premises are earned. -/

def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ)+1))/2
  rOut := 1 / ((n : ℝ)+1)
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)

def mollifier (n : ℕ) : ℝ → ℝ := (mollifierBump n).normed (volume : Measure ℝ)

theorem mollifier_smooth (n : ℕ) : ContDiff ℝ ∞ (mollifier n) :=
  (mollifierBump n).contDiff_normed

theorem mollifier_compact (n : ℕ) : HasCompactSupport (mollifier n) :=
  (mollifierBump n).hasCompactSupport_normed

theorem mollifier_integrable (n : ℕ) : Integrable (mollifier n) (volume : Measure ℝ) :=
  (mollifierBump n).integrable_normed

theorem mollifier_nonneg (n : ℕ) (t : ℝ) : 0 ≤ mollifier n t :=
  (mollifierBump n).nonneg_normed t

theorem mollifier_integral_one (n : ℕ) : ∫ t : ℝ, mollifier n t = 1 :=
  (mollifierBump n).integral_normed

theorem mollifier_radius_tendsto :
    Tendsto (fun n => (mollifierBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- The ACTUAL smooth orbit predicate, not an assumed regularity record. -/
def smoothDomain (U : ℝ → E →ₗᵢ[ℂ] E) : Submodule ℂ E where
  carrier := {v | ContDiff ℝ ∞ (fun s : ℝ => U s v)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun s : ℝ => U s (0 : E))
    simpa (config := {congrConsts := false}) only [map_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : E)))
  add_mem' := by
    intro v w hv hw
    change ContDiff ℝ ∞ (fun s : ℝ => U s v) at hv
    change ContDiff ℝ ∞ (fun s : ℝ => U s w) at hw
    change ContDiff ℝ ∞ (fun s : ℝ => U s (v+w))
    simpa (config := {congrConsts := false}) only [map_add] using hv.add hw
  smul_mem' := by
    intro c v hv
    change ContDiff ℝ ∞ (fun s : ℝ => U s v) at hv
    change ContDiff ℝ ∞ (fun s : ℝ => U s (c • v))
    simpa (config := {congrConsts := false}) only [map_smul] using ContDiff.const_smul c hv

/-- Reflected-kernel convention: S_phi(v)=integral phi(t) U_(-t)v dt.
It yields A(S_phi v)=S_(phi')v. The common normalized bumps are even. -/
def smoothed (U : ℝ → E →ₗᵢ[ℂ] E) (φ : ℝ → ℝ) (v : E) : E :=
  ∫ t : ℝ, φ t • U (-t) v

theorem smoothed_integrable (U : ℝ → E →ₗᵢ[ℂ] E)
    (hstrong : ∀ v, Continuous (fun s => U s v)) (φ : ℝ → ℝ)
    (hφc : HasCompactSupport φ) (hφ : Continuous φ) (v : E) :
    Integrable (fun t : ℝ => φ t • U (-t) v) (volume : Measure ℝ) :=
  (hφ.smul ((hstrong v).comp continuous_neg)).integrable_of_hasCompactSupport hφc.smul_right

theorem smoothed_eq_convolution (U : ℝ → E →ₗᵢ[ℂ] E) (φ : ℝ → ℝ) (v : E) :
    smoothed U φ v = (φ ⋆[lsmul ℝ ℝ] (fun t : ℝ => U t v)) 0 := by
  simp (config := {congrConsts := false}) only [smoothed, convolution, zero_sub, lsmul_apply]

/-- Isometry-integral commutation and the actual additive action law give
the genuine native orbit of a smoothed vector, with no smoothness premise. -/
theorem smoothed_action_convolution (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (φ : ℝ → ℝ) (v : E) (s : ℝ) :
    U s (smoothed U φ v) = (φ ⋆[lsmul ℝ ℝ] (fun t : ℝ => U t v)) s := by
  rw [smoothed, ← (U s).integral_comp_comm]
  change (∫ t : ℝ, U s (φ t • U (-t) v)) = ∫ t : ℝ, φ t • U (s-t) v
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change U s (φ t • U (-t) v) = φ t • U (s-t) v
  calc
    _ = φ t • U s (U (-t) v) := (U s).toLinearMap.map_smul_of_tower _ _
    _ = _ := by rw [hadd, sub_eq_add_neg]

/-- Exact translated-kernel return. The Hilbert vector remains in E. -/
theorem smoothed_action_translated_kernel (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (φ : ℝ → ℝ) (v : E) (s : ℝ) :
    U s (smoothed U φ v) = ∫ t : ℝ, φ (s-t) • U t v := by
  rw [smoothed_action_convolution U hadd, convolution_lsmul_swap]

/-- Literal kernel translation within the SAME smoothing family. Haar
translation in the integration parameter adds no Hilbert coordinate. -/
theorem smoothed_action_kernel_translate (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (φ : ℝ → ℝ) (v : E) (s : ℝ) :
    U s (smoothed U φ v) = smoothed U (fun t : ℝ => φ (t+s)) v := by
  rw [smoothed_action_convolution U hadd, smoothed]
  change (∫ t : ℝ, φ t • U (s-t) v) = ∫ t : ℝ, φ (t+s) • U (-t) v
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun t : ℝ => φ t • U (s-t) v) s
  calc
    _ = ∫ t : ℝ, φ (t+s) • U (s-(t+s)) v := h.symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      congr 1
      congr 1
      ring

theorem translated_kernel_compact (φ : ℝ → ℝ) (hφc : HasCompactSupport φ) (s : ℝ) :
    HasCompactSupport (fun t : ℝ => φ (t+s)) :=
  hφc.comp_homeomorph (Homeomorph.addRight s)

theorem translated_kernel_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => φ (t+s)) := hφ.comp (contDiff_id.add contDiff_const)

/-- Compact smooth scalar kernel plus actual strongly continuous orbit
earns smoothness in the parameter by the actual convolution theorem. -/
theorem smoothed_mem_smoothDomain (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v)
    (hstrong : ∀ v, Continuous (fun s => U s v)) (φ : ℝ → ℝ)
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v : E) :
    smoothed U φ v ∈ smoothDomain U := by
  change ContDiff ℝ ∞ (fun s : ℝ => U s (smoothed U φ v))
  have he : (fun s : ℝ => U s (smoothed U φ v)) =
      φ ⋆[lsmul ℝ ℝ] (fun t : ℝ => U t v) :=
    funext (smoothed_action_convolution U hadd φ v)
  rw [he]
  exact hφc.contDiff_convolution_left (lsmul ℝ ℝ) hφ (hstrong v).locallyIntegrable

theorem smoothed_hasDerivAt (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v)
    (hstrong : ∀ v, Continuous (fun s => U s v)) (φ : ℝ → ℝ)
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => U r (smoothed U φ v))
      ((deriv φ ⋆[lsmul ℝ ℝ] (fun t : ℝ => U t v)) s) s := by
  have he : (fun r : ℝ => U r (smoothed U φ v)) =
      φ ⋆[lsmul ℝ ℝ] (fun t : ℝ => U t v) :=
    funext (smoothed_action_convolution U hadd φ v)
  rw [he]
  exact hφc.hasDerivAt_convolution_left (lsmul ℝ ℝ) (hφ.of_le (by simp))
    (hstrong v).locallyIntegrable s

/-- All approximate identity premises come from the concrete normalized
bump family and actual orbit continuity, rather than a density input. -/
theorem smoothed_mollifier_tendsto (U : ℝ → E →ₗᵢ[ℂ] E)
    (hzero : ∀ v, U 0 v = v) (hstrong : ∀ v, Continuous (fun s => U s v)) (v : E) :
    Tendsto (fun n => smoothed U (mollifier n) v) atTop (𝓝 v) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ)) (φ := mollifierBump) mollifier_radius_tendsto (hstrong v) 0
  simpa (config := {congrConsts := false}) only [← smoothed_eq_convolution, hzero] using h

theorem smoothDomain_dense (U : ℝ → E →ₗᵢ[ℂ] E)
    (hzero : ∀ v, U 0 v = v) (hadd : ∀ s t v, U s (U t v) = U (s+t) v)
    (hstrong : ∀ v, Continuous (fun s => U s v)) : Dense (smoothDomain U : Set E) := by
  intro v
  apply mem_closure_of_tendsto (smoothed_mollifier_tendsto U hzero hstrong v)
  exact Eventually.of_forall (fun n => smoothed_mem_smoothDomain U hadd hstrong
    (mollifier n) (mollifier_compact n) (mollifier_smooth n) v)

theorem smoothDomain_invariant (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (v : smoothDomain U) (s : ℝ) :
    U s v.val ∈ smoothDomain U := by
  change ContDiff ℝ ∞ (fun t : ℝ => U t (U s v.val))
  have hv : ContDiff ℝ ∞ (fun t : ℝ => U t v.val) := v.property
  have h : ContDiff ℝ ∞ (fun t : ℝ => U (t+s) v.val) :=
    hv.comp (contDiff_id.add (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => s)))
  simpa (config := {congrConsts := false}) only [hadd] using h

/-- Actual derivative-at-zero operator on the earned smooth orbit domain. -/
def orbitGenerator (U : ℝ → E →ₗᵢ[ℂ] E) : smoothDomain U →ₗ[ℂ] E where
  toFun v := deriv (fun s : ℝ => U s v.val) 0
  map_add' v w := by
    change deriv (fun s : ℝ => U s (v.val+w.val)) 0 = _
    simp (config := {congrConsts := false}) only [map_add]
    exact deriv_add
      ((contDiff_infty_iff_deriv.mp v.property).1.differentiableAt)
      ((contDiff_infty_iff_deriv.mp w.property).1.differentiableAt)
  map_smul' c v := by
    change deriv (fun s : ℝ => U s (c • v.val)) 0 = _
    simp (config := {congrConsts := false}) only [map_smul]
    exact deriv_const_smul c ((contDiff_infty_iff_deriv.mp v.property).1.differentiableAt)

theorem orbitGenerator_hasDerivAt_zero (U : ℝ → E →ₗᵢ[ℂ] E) (v : smoothDomain U) :
    HasDerivAt (fun t : ℝ => U t v.val) (orbitGenerator U v) 0 :=
  (contDiff_infty_iff_deriv.mp v.property).1.differentiableAt.hasDerivAt

theorem orbitGenerator_smoothed (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v)
    (hstrong : ∀ v, Continuous (fun s => U s v)) (φ : ℝ → ℝ)
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v : E) :
    orbitGenerator U ⟨smoothed U φ v, smoothed_mem_smoothDomain U hadd hstrong φ hφc hφ v⟩ =
      smoothed U (deriv φ) v := by
  exact (smoothed_hasDerivAt U hadd hstrong φ hφc hφ v 0).deriv.trans
    (smoothed_eq_convolution U (deriv φ) v).symm

/-- The derivative-kernel integral is genuine too: the derivative kernel
has compact support and is continuous, so no nonintegrable default is used. -/
theorem smoothed_deriv_integrable (U : ℝ → E →ₗᵢ[ℂ] E)
    (hstrong : ∀ v, Continuous (fun s => U s v)) (φ : ℝ → ℝ)
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v : E) :
    Integrable (fun t : ℝ => deriv φ t • U (-t) v) (volume : Measure ℝ) :=
  smoothed_integrable U hstrong (deriv φ) hφc.deriv
    (contDiff_infty_iff_deriv.mp hφ).2.continuous v

/-- The derivative at every parameter is the transported actual generator. -/
theorem orbitGenerator_hasDerivAt (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (v : smoothDomain U) (s : ℝ) :
    HasDerivAt (fun t : ℝ => U t v.val) (U s (orbitGenerator U v)) s := by
  have hz : HasDerivAt (fun t : ℝ => t-s) 1 s := by
    simpa (config := {congrConsts := false}) using (hasDerivAt_id s).sub_const s
  have hbase : HasDerivAt (fun t : ℝ => U t v.val) (orbitGenerator U v) (s-s) := by
    simpa (config := {congrConsts := false}) using orbitGenerator_hasDerivAt_zero U v
  have hshift := hbase.scomp (h := fun t : ℝ => t-s) s hz
  have hlinear := (((U s).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s hshift
  have he : (fun t : ℝ => U s (U (t-s) v.val)) = (fun t : ℝ => U t v.val) := by
    funext t
    rw [hadd]
    congr 1
    ring
  change HasDerivAt (fun t : ℝ => U s (U (t-s) v.val)) (U s (1 • orbitGenerator U v)) s at hlinear
  rw [he] at hlinear
  simpa (config := {congrConsts := false}) using hlinear

theorem orbitGenerator_preserves_smoothDomain (U : ℝ → E →ₗᵢ[ℂ] E)
    (hadd : ∀ s t v, U s (U t v) = U (s+t) v) (v : smoothDomain U) :
    orbitGenerator U v ∈ smoothDomain U := by
  change ContDiff ℝ ∞ (fun s : ℝ => U s (orbitGenerator U v))
  have he : (fun s : ℝ => U s (orbitGenerator U v)) = deriv (fun t : ℝ => U t v.val) :=
    funext (fun s => (orbitGenerator_hasDerivAt U hadd v s).deriv.symm)
  rw [he]
  exact (contDiff_infty_iff_deriv.mp v.property).2

theorem orbitGenerator_skew_inner (U : ℝ → E →ₗᵢ[ℂ] E)
    (hzero : ∀ v, U 0 v = v) (v w : smoothDomain U) :
    inner ℂ (orbitGenerator U v) w.val + inner ℂ v.val (orbitGenerator U w) = 0 := by
  have hi := HasDerivAt.inner ℂ (orbitGenerator_hasDerivAt_zero U v)
    (orbitGenerator_hasDerivAt_zero U w)
  have he : (fun t : ℝ => inner ℂ (U t v.val) (U t w.val)) =
      (fun _ : ℝ => inner ℂ v.val w.val) :=
    funext (fun t => (U t).inner_map_map _ _)
  rw [he] at hi
  have h := hi.unique (hasDerivAt_const 0 (inner ℂ v.val w.val))
  simpa (config := {congrConsts := false}) only [hzero, add_comm] using h

end

/-! Earn the actual completed-field group applicability from the actual
pure-tensor action and carried completed-operator extensionality. -/

theorem actual_field_zero (M : ℝ) (hM : 0 < M) (v : K M hM) : fieldAction M hM 0 v = v := by
  have h : (fieldAction M hM 0).toContinuousLinearMap = ContinuousLinearMap.id ℂ (K M hM) := by
    apply C3NativeD3FactorCovariance.completed_operator_ext
    intro a b c d
    simp (config := {congrConsts := false}) [fieldAction_pure]
  exact congrArg (fun T => T v) h

theorem actual_field_add (M : ℝ) (hM : 0 < M) (s t : ℝ) (v : K M hM) :
    fieldAction M hM s (fieldAction M hM t v) = fieldAction M hM (s+t) v := by
  have h : (fieldAction M hM s).toContinuousLinearMap.comp (fieldAction M hM t).toContinuousLinearMap =
      (fieldAction M hM (s+t)).toContinuousLinearMap := by
    apply C3NativeD3FactorCovariance.completed_operator_ext
    intro a b c d
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      fieldAction_pure, modeAction_add]
  exact congrArg (fun T => T v) h

/-! Actual native landings. These discharge ALL generic group/continuity
premises from the fixed old-native construction, not a supplied core law. -/

abbrev BulkSmoothDomain (M : ℝ) (hM : 0 < M) := smoothDomain (bulkAction M hM)
abbrev ModeSmoothDomain (M : ℝ) (hM : 0 < M) := smoothDomain (modeAction M hM)
abbrev FieldSmoothDomain (M : ℝ) (hM : 0 < M) := smoothDomain (fieldAction M hM)

def bulkGenerator (M : ℝ) (hM : 0 < M) : BulkSmoothDomain M hM →ₗ[ℂ] C2NativeLocalizedQuantum.Bulk M hM :=
  orbitGenerator (bulkAction M hM)
def modeGenerator (M : ℝ) (hM : 0 < M) : ModeSmoothDomain M hM →ₗ[ℂ] H M hM :=
  orbitGenerator (modeAction M hM)
def fieldGenerator (M : ℝ) (hM : 0 < M) : FieldSmoothDomain M hM →ₗ[ℂ] K M hM :=
  orbitGenerator (fieldAction M hM)

theorem bulk_smooth_dense (M : ℝ) (hM : 0 < M) :
    Dense (BulkSmoothDomain M hM : Set (C2NativeLocalizedQuantum.Bulk M hM)) :=
  smoothDomain_dense (bulkAction M hM) (bulkAction_zero M hM) (bulkAction_add M hM)
    (bulkAction_strong_continuous M hM)

theorem mode_smooth_dense (M : ℝ) (hM : 0 < M) : Dense (ModeSmoothDomain M hM : Set (H M hM)) :=
  smoothDomain_dense (modeAction M hM) (modeAction_zero M hM) (modeAction_add M hM)
    (modeAction_strong_continuous M hM)

theorem field_smooth_dense (M : ℝ) (hM : 0 < M) : Dense (FieldSmoothDomain M hM : Set (K M hM)) :=
  smoothDomain_dense (fieldAction M hM) (actual_field_zero M hM) (actual_field_add M hM)
    (fieldAction_strong_continuous M hM)

theorem bulk_mollified_generator (M : ℝ) (hM : 0 < M) (n : ℕ)
    (v : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkGenerator M hM
      ⟨smoothed (bulkAction M hM) (mollifier n) v,
        smoothed_mem_smoothDomain (bulkAction M hM) (bulkAction_add M hM)
          (bulkAction_strong_continuous M hM) (mollifier n)
          (mollifier_compact n) (mollifier_smooth n) v⟩ =
      smoothed (bulkAction M hM) (deriv (mollifier n)) v :=
  orbitGenerator_smoothed (bulkAction M hM) (bulkAction_add M hM)
    (bulkAction_strong_continuous M hM) (mollifier n)
    (mollifier_compact n) (mollifier_smooth n) v

/-- Every old zero-weight auxiliary vector is an actual smooth constant
orbit vector, not merely approximable after discarding its label. -/
theorem mode_auxiliary_smooth (M : ℝ) (hM : 0 < M) (u : C2NativeLocalizedQuantum.Aux M hM) :
    WithLp.toLp 2 (0,u) ∈ ModeSmoothDomain M hM := by
  change ContDiff ℝ ∞ (fun s : ℝ => modeAction M hM s (WithLp.toLp 2 (0,u)))
  simpa (config := {congrConsts := false}) only [modeAction_auxiliary] using
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (WithLp.toLp 2 (0,u) : H M hM)))

theorem mode_auxiliary_generator_zero (M : ℝ) (hM : 0 < M)
    (u : C2NativeLocalizedQuantum.Aux M hM) :
    modeGenerator M hM ⟨WithLp.toLp 2 (0,u),mode_auxiliary_smooth M hM u⟩ = 0 := by
  change deriv (fun s : ℝ => modeAction M hM s (WithLp.toLp 2 (0,u))) 0 = 0
  simp (config := {congrConsts := false}) only [modeAction_auxiliary, deriv_const]

theorem bulk_smooth_invariant (M : ℝ) (hM : 0 < M) (v : BulkSmoothDomain M hM) (s : ℝ) :
    bulkAction M hM s v.val ∈ BulkSmoothDomain M hM :=
  smoothDomain_invariant (bulkAction M hM) (bulkAction_add M hM) v s

theorem mode_smooth_invariant (M : ℝ) (hM : 0 < M) (v : ModeSmoothDomain M hM) (s : ℝ) :
    modeAction M hM s v.val ∈ ModeSmoothDomain M hM :=
  smoothDomain_invariant (modeAction M hM) (modeAction_add M hM) v s

theorem field_smooth_invariant (M : ℝ) (hM : 0 < M) (v : FieldSmoothDomain M hM) (s : ℝ) :
    fieldAction M hM s v.val ∈ FieldSmoothDomain M hM :=
  smoothDomain_invariant (fieldAction M hM) (actual_field_add M hM) v s

theorem bulk_generator_preserves (M : ℝ) (hM : 0 < M) (v : BulkSmoothDomain M hM) :
    bulkGenerator M hM v ∈ BulkSmoothDomain M hM :=
  orbitGenerator_preserves_smoothDomain (bulkAction M hM) (bulkAction_add M hM) v

theorem mode_generator_preserves (M : ℝ) (hM : 0 < M) (v : ModeSmoothDomain M hM) :
    modeGenerator M hM v ∈ ModeSmoothDomain M hM :=
  orbitGenerator_preserves_smoothDomain (modeAction M hM) (modeAction_add M hM) v

theorem field_generator_preserves (M : ℝ) (hM : 0 < M) (v : FieldSmoothDomain M hM) :
    fieldGenerator M hM v ∈ FieldSmoothDomain M hM :=
  orbitGenerator_preserves_smoothDomain (fieldAction M hM) (actual_field_add M hM) v

theorem bulk_generator_skew (M : ℝ) (hM : 0 < M) (v w : BulkSmoothDomain M hM) :
    inner ℂ (bulkGenerator M hM v) w.val + inner ℂ v.val (bulkGenerator M hM w) = 0 :=
  orbitGenerator_skew_inner (bulkAction M hM) (bulkAction_zero M hM) v w

theorem mode_generator_skew (M : ℝ) (hM : 0 < M) (v w : ModeSmoothDomain M hM) :
    inner ℂ (modeGenerator M hM v) w.val + inner ℂ v.val (modeGenerator M hM w) = 0 :=
  orbitGenerator_skew_inner (modeAction M hM) (modeAction_zero M hM) v w

theorem field_generator_skew (M : ℝ) (hM : 0 < M) (v w : FieldSmoothDomain M hM) :
    inner ℂ (fieldGenerator M hM v) w.val + inner ℂ v.val (fieldGenerator M hM w) = 0 :=
  orbitGenerator_skew_inner (fieldAction M hM) (actual_field_zero M hM) v w

end SixBirdsQGGR.Continuum.C3NativeD3DenseOrbitCore
end
