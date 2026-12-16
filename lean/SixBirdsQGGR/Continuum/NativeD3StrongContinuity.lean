import SixBirdsQGGR.Continuum.NativeD3SpatialAction
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
P5455, original V2.C3.BRACKETS. SOURCE ONLY / UNCOMPILED / UNCREDITED.
The proposed owning import denotes the exact frozen P5449 source, which root
must supply in its scratch tree. No canonical or frozen source is changed.

Actual native half-density shear, genuine C_c density for the existing native
metric measure, compact-parameter support transport, dominated convergence,
and uniform-isometry extension give strong continuity on every OLD Bulk/H/K
vector. No density/continuity/core endpoint is assumed as a record field.
There is no smooth-core, infinitesimal-generator, Stone or HDA claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal CompactlySupported TensorProduct InnerProductSpace Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3StrongContinuity
open C2GlobalSphere C2GlobalNativeSampling C2D3CompletedFieldReturn
open C3NativeD3SpatialAction

/-! These are applicability proofs on the existing native topology/measure.
FullTarget is the actual OPEN UV<1 product subtype, with the entire sphere.
Its local compactness and second countability, and the accepted finite-on-
compacts native measure, earn local finiteness and regularity. -/

theorem native_local_compact : LocallyCompactSpace FullTarget :=
  productDomain_open.locallyCompactSpace
theorem native_second_countable : SecondCountableTopology FullTarget := by infer_instance
theorem native_sigma_compact : SigmaCompactSpace FullTarget := by
  letI : LocallyCompactSpace FullTarget := native_local_compact
  letI : SecondCountableTopology FullTarget := native_second_countable
  infer_instance

theorem native_measure_locally_finite (M : ℝ) (hM : 0 < M) :
    IsLocallyFiniteMeasure (nativeMeasure M hM) := by
  letI : LocallyCompactSpace FullTarget := native_local_compact
  infer_instance

theorem native_measure_regular (M : ℝ) (hM : 0 < M) :
    (nativeMeasure M hM).Regular := by
  letI : SigmaCompactSpace FullTarget := native_sigma_compact
  letI : IsLocallyFiniteMeasure (nativeMeasure M hM) := native_measure_locally_finite M hM
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (nativeMeasure M hM)

/-- Genuine C_c density in the OLD weighted native L2 space. No finite-total-
mass, smooth-density, or replacement reference-space assumption is used. -/
theorem native_Cc_dense (M : ℝ) (hM : 0 < M) :
    DenseRange (C2NativeLocalizedQuantum.targetVector M hM :
      C_c(FullTarget, ℂ) → C2NativeLocalizedQuantum.Bulk M hM) := by
  letI : LocallyCompactSpace FullTarget := native_local_compact
  letI : (nativeMeasure M hM).Regular := native_measure_regular M hM
  apply Metric.denseRange_iff.mpr
  intro u ε hε
  have he : ENNReal.ofReal (ε/2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε)
  obtain ⟨g, hgcompact, hgdist, hgcont, hgLp⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) he
  let f : C_c(FullTarget, ℂ) := ⟨⟨g, hgcont⟩, hgcompact⟩
  refine ⟨f, ?_⟩
  have hsub : eLpNorm (fun x => (u-C2NativeLocalizedQuantum.targetVector M hM f) x)
      2 (nativeMeasure M hM) = eLpNorm (fun x => u x-g x) 2 (nativeMeasure M hM) := by
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub u (C2NativeLocalizedQuantum.targetVector M hM f),
      C2NativeLocalizedQuantum.targetVector_ae M hM f] with x hsub hf
    exact hsub.trans (congrArg (fun z : ℂ => u x-z) hf)
  have hn : ‖u-C2NativeLocalizedQuantum.targetVector M hM f‖ ≤ ε/2 := by
    rw [Lp.norm_def, hsub]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hgdist
  rw [dist_eq_norm]
  exact hn.trans_lt (half_lt_self hε)

/-! Joint continuity and an ACTUAL common compact support. -/

theorem phi_joint_continuous : Continuous (fun q : ℝ × FullTarget => phi q.1 q.2) := by
  have huv : Continuous (fun q : ℝ × FullTarget => shear q.1 q.2.val.1) :=
    shear_joint_continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have hp : Continuous (fun q : ℝ × FullTarget => q.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  exact (huv.prodMk hp).subtype_mk (fun q => (phi q.1 q.2).property)

theorem halfDensity_joint_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (fun q : ℝ × FullTarget => halfDensity M hM q.1 q.2) :=
  (((realWeight_continuous M hM).comp phi_joint_continuous).div
    ((realWeight_continuous M hM).comp continuous_snd)
    (fun q => ne_of_gt (realWeight_pos M hM q.2))).sqrt

theorem profileAction_joint_continuous (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) :
    Continuous (fun q : ℝ × FullTarget => profileAction M hM q.1 f q.2) :=
  (Complex.continuous_ofReal.comp (halfDensity_joint_continuous M hM)).mul
    (f.continuous.comp phi_joint_continuous)

def parameterWindow (s₀ : ℝ) : Set ℝ := Icc (s₀-1) (s₀+1)

theorem parameterWindow_compact (s₀ : ℝ) : IsCompact (parameterWindow s₀) := isCompact_Icc
theorem parameterWindow_center (s₀ : ℝ) : s₀ ∈ parameterWindow s₀ := by
  constructor <;> linarith
theorem parameterWindow_nhds (s₀ : ℝ) : parameterWindow s₀ ∈ 𝓝 s₀ :=
  Icc_mem_nhds (by linarith) (by linarith)

/-- Compact saturation of the actual old support by inverse native shears
over a compact parameter window. No compactness endpoint is assumed. -/
def transportSupport (s₀ : ℝ) (f : C_c(FullTarget, ℂ)) : Set FullTarget :=
  (fun q : ℝ × FullTarget => phi (-q.1) q.2) ''
    (parameterWindow s₀ ×ˢ tsupport (f : FullTarget → ℂ))

private theorem compact_action_saturation {X : Type*} [TopologicalSpace X]
    (A : ℝ → X → X) (hA : Continuous (fun q : ℝ × X => A q.1 q.2))
    (I : Set ℝ) (S : Set X) (hI : IsCompact I) (hS : IsCompact S) :
    IsCompact ((fun q : ℝ × X => A (-q.1) q.2) '' (I ×ˢ S)) :=
  (hI.prod hS).image (hA.comp (continuous_fst.neg.prodMk continuous_snd))

theorem transportSupport_compact (s₀ : ℝ) (f : C_c(FullTarget, ℂ)) :
    IsCompact (transportSupport s₀ f) :=
  compact_action_saturation phi phi_joint_continuous
    (parameterWindow s₀) (tsupport (f : FullTarget → ℂ))
    (parameterWindow_compact s₀) f.hasCompactSupport

theorem profileAction_zero_outside (M : ℝ) (hM : 0 < M) (s₀ s : ℝ)
    (f : C_c(FullTarget, ℂ)) (hs : s ∈ parameterWindow s₀) (x : FullTarget)
    (hx : x ∉ transportSupport s₀ f) : profileAction M hM s f x = 0 := by
  have hf : f (phi s x) = 0 := by
    by_contra hne
    have hy : phi s x ∈ tsupport (f : FullTarget → ℂ) := subset_tsupport f hne
    exact hx ⟨(s,phi s x), ⟨hs,hy⟩, phi_neg s x⟩
  simp (config := {congrConsts := false}) [profileAction, hf]

/-- A finite uniform bound is earned by joint continuity on the compact
parameter-window times actual transported support. The native metric
half-density, including its varying radial weight, is included in the bound. -/
theorem profileAction_common_bound (M : ℝ) (hM : 0 < M) (s₀ : ℝ)
    (f : C_c(FullTarget, ℂ)) : ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ parameterWindow s₀, ∀ x,
      ‖profileAction M hM s f x‖ ≤ (transportSupport s₀ f).indicator (fun _ => C) x := by
  have hcompact := (parameterWindow_compact s₀).prod (transportSupport_compact s₀ f)
  obtain ⟨C, hC, hb⟩ :=
    (hcompact.image (profileAction_joint_continuous M hM f)).isBounded.exists_pos_norm_le
  refine ⟨C,hC,?_⟩
  intro s hs x
  by_cases hx : x ∈ transportSupport s₀ f
  · rw [indicator_of_mem hx]
    exact hb _ ⟨(s,x), ⟨hs,hx⟩, rfl⟩
  · rw [profileAction_zero_outside M hM s₀ s f hs x hx, indicator_of_notMem hx]
    simp (config := {congrConsts := false})

/-- Dominated convergence for the actual native squared difference, with
one compact finite-native-mass buffer for a whole parameter neighborhood. -/
theorem native_profile_square_error_tendsto (M : ℝ) (hM : 0 < M) (s₀ : ℝ)
    (f : C_c(FullTarget, ℂ)) :
    Tendsto (fun s => ∫ x, ‖profileAction M hM s f x-profileAction M hM s₀ f x‖^2
      ∂nativeMeasure M hM) (𝓝 s₀) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := profileAction_common_bound M hM s₀ f
  let S := transportSupport s₀ f
  let D : FullTarget → ℝ := S.indicator (fun _ => (2*C)^2)
  have hS : IsCompact S := transportSupport_compact s₀ f
  have hD : Integrable D (nativeMeasure M hM) :=
    (integrable_indicator_iff hS.measurableSet).mpr
      (integrableOn_const hS.measure_lt_top.ne enorm_ne_top)
  have hbound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ x ∂nativeMeasure M hM,
      ‖‖profileAction M hM s f x-profileAction M hM s₀ f x‖^2‖ ≤ D x := by
    filter_upwards [parameterWindow_nhds s₀] with s hs
    apply ae_of_all
    intro x
    have hsx := hb s hs x
    have h₀x := hb s₀ (parameterWindow_center s₀) x
    by_cases hx : x ∈ S
    · simp (config := {congrConsts := false}) only [S, indicator_of_mem hx] at hsx h₀x
      simp (config := {congrConsts := false}) only [D, indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖profileAction M hM s f x-profileAction M hM s₀ f x‖ : ℝ))]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le _ _).trans (by linarith)
    · have hz := profileAction_zero_outside M hM s₀ s f hs x hx
      have h₀z := profileAction_zero_outside M hM s₀ s₀ f (parameterWindow_center s₀) x hx
      simp (config := {congrConsts := false}) [D, hx, hz, h₀z]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := nativeMeasure M hM)
    (F := fun s x => ‖profileAction M hM s f x-profileAction M hM s₀ f x‖^2)
    (f := fun _ => (0 : ℝ)) D
    (Eventually.of_forall (fun s =>
      ((((profileAction_joint_continuous M hM f).comp
        (continuous_const.prodMk continuous_id)).sub
        ((profileAction_joint_continuous M hM f).comp
          (continuous_const.prodMk continuous_id))).norm.pow 2).aestronglyMeasurable)) hbound hD
    (ae_of_all _ (fun x => by
      have hc := (profileAction_joint_continuous M hM f).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => x)))
      simpa (config := {congrConsts := false}) using (((hc.tendsto s₀).sub_const (profileAction M hM s₀ f x)).norm.pow 2)))
  simpa (config := {congrConsts := false}) using hlim

theorem bulkAction_targetVector_ae (M : ℝ) (hM : 0 < M) (s : ℝ)
    (f : C_c(FullTarget, ℂ)) :
    bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f) =ᵐ[nativeMeasure M hM]
      profileAction M hM s f := by
  filter_upwards [bulkAction_ae M hM s (C2NativeLocalizedQuantum.targetVector M hM f),
    (phi_quasiMeasurePreserving M hM s).ae (C2NativeLocalizedQuantum.targetVector_ae M hM f)]
    with x hx hf
  simpa (config := {congrConsts := false}) [profileAction, hf] using hx

theorem bulkAction_Cc_continuous (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    Continuous (fun s => bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f)) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  have he (s : ℝ) :
      ‖bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f) -
        bulkAction M hM s₀ (C2NativeLocalizedQuantum.targetVector M hM f)‖^2 =
      ∫ x, ‖profileAction M hM s f x-profileAction M hM s₀ f x‖^2 ∂nativeMeasure M hM := by
    rw [C2NativeLocalizedQuantum.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub
      (bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f))
      (bulkAction M hM s₀ (C2NativeLocalizedQuantum.targetVector M hM f)),
      bulkAction_targetVector_ae M hM s f, bulkAction_targetVector_ae M hM s₀ f]
      with x hsub hs h₀
    rw [hsub, Pi.sub_apply, hs, h₀]
  have hsq : Tendsto (fun s => ‖bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f) -
      bulkAction M hM s₀ (C2NativeLocalizedQuantum.targetVector M hM f)‖^2) (𝓝 s₀) (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [he] using native_profile_square_error_tendsto M hM s₀ f
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn : Tendsto (fun s => ‖bulkAction M hM s (C2NativeLocalizedQuantum.targetVector M hM f) -
      bulkAction M hM s₀ (C2NativeLocalizedQuantum.targetVector M hM f)‖) (𝓝 s₀) (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hn)

/-- Joint strong continuity on the unchanged old Bulk, earned from genuine
C_c density and the constructed uniform isometries. No operator-norm
parameter continuity, finite-dimensional approximation or core is assumed. -/
theorem bulkAction_joint_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (fun q : C2NativeLocalizedQuantum.Bulk M hM × ℝ => bulkAction M hM q.2 q.1) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 (native_Cc_dense M hM)
  · rintro u ⟨f,rfl⟩
    exact bulkAction_Cc_continuous M hM f
  · intro s
    exact (bulkAction M hM s).isometry.lipschitz

private theorem continuous_orbit_of_joint {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (F : X × Y → Z) (hF : Continuous F) (x : X) : Continuous (fun y => F (x,y)) :=
  hF.comp (continuous_const.prodMk continuous_id)

theorem bulkAction_strong_continuous (M : ℝ) (hM : 0 < M)
    (u : C2NativeLocalizedQuantum.Bulk M hM) : Continuous (fun s => bulkAction M hM s u) :=
  continuous_orbit_of_joint _ (bulkAction_joint_continuous M hM) u

/-! Identity on all original Aux vectors, and actual tensor completion. -/

theorem modeAction_strong_continuous (M : ℝ) (hM : 0 < M) (u : H M hM) :
    Continuous (fun s => modeAction M hM s u) := by
  change Continuous (fun s => WithLp.toLp 2
    (bulkAction M hM s (WithLp.ofLp u).1, (WithLp.ofLp u).2))
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    ((bulkAction_strong_continuous M hM (WithLp.ofLp u).1).prodMk continuous_const)

theorem modeAction_joint_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (fun q : H M hM × ℝ => modeAction M hM q.2 q.1) := by
  exact continuous_prod_of_dense_continuous_lipschitzWith _ 1 dense_univ
    (fun u _ => modeAction_strong_continuous M hM u)
    (fun s => (modeAction M hM s).isometry.lipschitz)

theorem fieldAction_pure_continuous (M : ℝ) (hM : 0 < M)
    (v : InternalHilbert) (b c d : H M hM) :
    Continuous (fun s => fieldAction M hM s (C2CompletedHilbertTensor.pure v b c d)) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  simp (config := {congrConsts := false}) only [fieldAction_pure]
  exact C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds
    ((modeAction_strong_continuous M hM b).tendsto s₀)
    ((modeAction_strong_continuous M hM c).tendsto s₀)
    ((modeAction_strong_continuous M hM d).tendsto s₀)

def algebraicEmbedding (M : ℝ) (hM : 0 < M) :
    C2CompletedHilbertTensor.Algebraic InternalHilbert (H M hM) (H M hM) (H M hM)
      →L[ℂ] K M hM := UniformSpace.Completion.toComplL

private theorem algebraic_orbit_continuous {A B C D E : Type*}
    [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    [AddCommMonoid C] [Module ℂ C] [AddCommMonoid D] [Module ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℝ → (A ⊗[ℂ] B ⊗[ℂ] C ⊗[ℂ] D →ₗ[ℂ] E))
    (hpure : ∀ (a : A) (b : B) (c : C) (d : D),
      Continuous (fun s => F s (a ⊗ₜ[ℂ] b ⊗ₜ[ℂ] c ⊗ₜ[ℂ] d)))
    (y : A ⊗[ℂ] B ⊗[ℂ] C ⊗[ℂ] D) : Continuous (fun s => F s y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false}) only [map_zero]; exact continuous_const
  | add y z hy hz => simpa (config := {congrConsts := false}) only [map_add] using hy.add hz
  | tmul u d =>
    induction u using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, map_zero]; exact continuous_const
    | add y z hy hz => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add] using hy.add hz
    | tmul w c =>
      induction w using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, map_zero]; exact continuous_const
      | add y z hy hz => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add] using hy.add hz
      | tmul a b => exact hpure a b c d

theorem fieldAction_algebraic_continuous (M : ℝ) (hM : 0 < M)
    (y : C2CompletedHilbertTensor.Algebraic InternalHilbert (H M hM) (H M hM) (H M hM)) :
    Continuous (fun s => fieldAction M hM s (algebraicEmbedding M hM y)) := by
  exact algebraic_orbit_continuous
    (fun s => (fieldAction M hM s).toLinearMap.comp (algebraicEmbedding M hM).toLinearMap)
    (fun a b c d => fieldAction_pure_continuous M hM a b c d) y

/-- Joint strong continuity on EVERY vector of the actual completed K_M.
The dense set is the full algebraic tensor, not a finite D3 code space. -/
theorem fieldAction_joint_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (fun q : K M hM × ℝ => fieldAction M hM q.2 q.1) := by
  have hd : DenseRange (algebraicEmbedding M hM) := UniformSpace.Completion.denseRange_coe
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 hd
  · rintro u ⟨y,rfl⟩
    exact fieldAction_algebraic_continuous M hM y
  · intro s
    exact (fieldAction M hM s).isometry.lipschitz

theorem fieldAction_strong_continuous (M : ℝ) (hM : 0 < M) (u : K M hM) :
    Continuous (fun s => fieldAction M hM s u) :=
  continuous_orbit_of_joint _ (fieldAction_joint_continuous M hM) u

end SixBirdsQGGR.Continuum.C3NativeD3StrongContinuity
end
