import Mathlib
import SixBirdsQGGR.Continuum.C2MassCommonBulk
import SixBirdsQGGR.Continuum.C2NativeLocalizedQuantum
import SixBirdsQGGR.Continuum.C2CompletedHilbertTensor

/-!
Original V2.C2.JOINT: full native one-particle comparison across positive masses.
SOURCE ONLY / UNCOMPILED. The root owns all compiler and object qualification.

Hstar is ONE fixed Hilbert space. The actual countably infinite native Sample
tags are reindexed bijectively, including ALL zero-weight labels. No endpoint
isometry, orthonormality or convergence field is supplied. Native normalized
event-ket strong convergence is transported from the accepted construction.
The fourfold lift uses the actual completed Hilbert tensor, with fixed internal
carrier. The auxiliary enumeration is chosen separately at each M; no continuity
or differentiability in M, physical protocol admission, joint causal/metric/
dynamics return, Kerr or evaporation theorem is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open MeasureTheory Filter
open scoped Classical
open scoped Topology ENNReal InnerProductSpace CompactlySupported

namespace SixBirdsQGGR.Continuum.C2CommonMassFullHilbert
open C2GlobalSphere C2GlobalNativeSampling

abbrev CommonAux := lp (fun _ : ℕ => ℂ) 2
abbrev Hstar := WithLp 2 (C2MassCommonBulk.CommonBulk × CommonAux)

/-- Actual nonempty finite Sample carriers at every stage earn infinitude. -/
instance tag_infinite (M : ℝ) (hM : 0 < M) : Infinite (C2NativeLocalizedQuantum.Tag M hM) := by
  let s : ℕ → C2NativeLocalizedQuantum.Tag M hM := fun n =>
    ⟨n, Classical.choice (sample_nonempty M hM n)⟩
  exact Infinite.of_injective s (fun _ _ h => congrArg Sigma.fst h)

/-- Countability is the accepted actual sigma-of-finite-Sample proof instance. -/
def tagEquiv (M : ℝ) (hM : 0 < M) : C2NativeLocalizedQuantum.Tag M hM ≃ ℕ :=
  Classical.choice (inferInstance : Nonempty (C2NativeLocalizedQuantum.Tag M hM ≃ ℕ))

/-- Explicit complex l2 reindexing. Summability and norm are earned from the
actual `lp` definition and Mathlib's bijective series reindexing theorems. -/
private def lpReindexFun {α β : Type*} (e : α ≃ β)
    (u : lp (fun _ : α => ℂ) 2) : lp (fun _ : β => ℂ) 2 := by
  have hs : Summable (fun i : α => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp u).summable (by norm_num)
  have ht : Summable (fun j : β => ‖u (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal) :=
    e.symm.summable_iff.mpr hs
  exact ⟨fun j => u (e.symm j), memℓp_gen (E := fun _ : β => ℂ) (p := 2) ht⟩

private def lpReindex {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun := lpReindexFun e
  invFun := lpReindexFun e.symm
  left_inv u := by
    apply lp.ext
    funext i
    change u (e.symm (e i)) = u i
    rw [e.symm_apply_apply]
  right_inv v := by
    apply lp.ext
    funext j
    change v (e (e.symm j)) = v j
    rw [e.apply_symm_apply]
  map_add' u v := by apply lp.ext; rfl
  map_smul' c u := by apply lp.ext; rfl
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact e.symm.tsum_eq (fun i => ‖u i‖ ^ (2 : ℝ≥0∞).toReal)

def auxUnitary (M : ℝ) (hM : 0 < M) : C2NativeLocalizedQuantum.Aux M hM ≃ₗᵢ[ℂ] CommonAux :=
  lpReindex (tagEquiv M hM)

theorem auxUnitary_apply (M : ℝ) (hM : 0 < M) (u : C2NativeLocalizedQuantum.Aux M hM) (k : ℕ) :
    auxUnitary M hM u k = u ((tagEquiv M hM).symm k) := rfl

theorem auxUnitary_single (M : ℝ) (hM : 0 < M) (t : C2NativeLocalizedQuantum.Tag M hM) (c : ℂ) :
    auxUnitary M hM (lp.single 2 t c) = lp.single 2 (tagEquiv M hM t) c := by
  classical
  apply lp.ext
  funext k
  rw [auxUnitary_apply]
  by_cases hk : k = tagEquiv M hM t
  · subst k
    simp (config := {congrConsts := false}) only [Equiv.symm_apply_apply, lp.single_apply_self]
  · have ht : (tagEquiv M hM).symm k ≠ t := by
      intro h
      apply hk
      calc
        k = tagEquiv M hM ((tagEquiv M hM).symm k) :=
          ((tagEquiv M hM).apply_symm_apply k).symm
        _ = tagEquiv M hM t := congrArg (tagEquiv M hM) h
    rw [lp.single_apply_ne (E := fun _ : C2NativeLocalizedQuantum.Tag M hM => ℂ) 2 t c ht,
      lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 _ c hk]

/-- The FULL actual native Hilbert space, with no discarded auxiliary labels. -/
def E (M : ℝ) (hM : 0 < M) : C2NativeLocalizedQuantum.H M hM ≃ₗᵢ[ℂ] Hstar :=
  LinearIsometryEquiv.withLpProdCongr 2 (C2MassCommonBulk.bulkUnitary M hM) (auxUnitary M hM)

theorem E_apply (M : ℝ) (hM : 0 < M) (u : C2NativeLocalizedQuantum.H M hM) :
    E M hM u = WithLp.toLp 2
      (C2MassCommonBulk.bulkUnitary M hM (WithLp.ofLp u).1,
        auxUnitary M hM (WithLp.ofLp u).2) := rfl

def commonBulkEmbedding : C2MassCommonBulk.CommonBulk →ₗᵢ[ℂ] Hstar := by
  let L : C2MassCommonBulk.CommonBulk →ₗ[ℂ] Hstar :=
    { toFun := fun u => WithLp.toLp 2 (u, 0)
      map_add' := by
        intro u v
        change WithLp.toLp 2 (u + v, (0 : CommonAux)) =
          WithLp.toLp 2 (u + v, (0 : CommonAux) + 0)
        rw [zero_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (c • u, (0 : CommonAux)) =
          WithLp.toLp 2 (c • u, c • (0 : CommonAux))
        rw [smul_zero] }
  exact L.isometryOfInner (by intro u v; simp (config := {congrConsts := false}) [L, WithLp.prod_inner_apply])

theorem E_bulkEmbedding (M : ℝ) (hM : 0 < M) (u : C2NativeLocalizedQuantum.Bulk M hM) :
    E M hM (C2NativeLocalizedQuantum.bulkEmbedding M hM u) =
      commonBulkEmbedding (C2MassCommonBulk.bulkUnitary M hM u) := by
  change WithLp.toLp 2 (C2MassCommonBulk.bulkUnitary M hM u, auxUnitary M hM 0) =
    WithLp.toLp 2 (C2MassCommonBulk.bulkUnitary M hM u, 0)
  rw [map_zero]

/-- Exact complex representative return in the fixed mass-one native measure. -/
theorem E_bulk_ae (M : ℝ) (hM : 0 < M) (u : C2NativeLocalizedQuantum.Bulk M hM) :
    ((WithLp.ofLp (E M hM (C2NativeLocalizedQuantum.bulkEmbedding M hM u))).1 : FullTarget → ℂ)
      =ᵐ[nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos]
        (fun x => ((M ^ 2 : ℝ) : ℂ) * u x) :=
  C2MassCommonBulk.bulkUnitary_ae M hM u

def commonBasis (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : Hstar :=
  E M hM (C2NativeLocalizedQuantum.basis M hM n i)

theorem commonBasis_orthonormal (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Orthonormal ℂ (commonBasis M hM n) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [commonBasis, commonBasis, (E M hM).inner_map_map]
  exact orthonormal_iff_ite.mp (C2NativeLocalizedQuantum.basis_orthonormal M hM n) i j

/-- An actual zero-weight Sample label is retained as its own common l2 axis. -/
theorem commonBasis_zero_weight (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (hi : weight M hM n i = 0) :
    commonBasis M hM n i =
      WithLp.toLp 2 (0, lp.single 2 (tagEquiv M hM ⟨n, i⟩) (1 : ℂ)) := by
  have hn : ¬ 0 < (weight M hM n i).toReal := by rw [hi]; simp (config := {congrConsts := false})
  rw [commonBasis, C2NativeLocalizedQuantum.basis, if_neg hn]
  change WithLp.toLp 2
    (C2MassCommonBulk.bulkUnitary M hM 0, auxUnitary M hM (lp.single 2 ⟨n, i⟩ 1)) = _
  rw [map_zero, auxUnitary_single]

def stageI (M : ℝ) (hM : 0 < M) (n : ℕ) :
    EuclideanSpace ℂ (Sample M hM n) →ₗᵢ[ℂ] Hstar :=
  (E M hM).toLinearIsometry.comp (C2NativeLocalizedQuantum.stageIsometry M hM n)

/-- Full finite-label isometry; no weight positivity hypothesis. -/
theorem stageI_norm (M : ℝ) (hM : 0 < M) (n : ℕ)
    (u : EuclideanSpace ℂ (Sample M hM n)) : ‖stageI M hM n u‖ = ‖u‖ :=
  (stageI M hM n).norm_map u

theorem stageI_single (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    stageI M hM n (EuclideanSpace.single i (1 : ℂ)) = commonBasis M hM n i := by
  classical
  change E M hM (∑ j : Sample M hM n,
    (EuclideanSpace.single i (1 : ℂ)) j • C2NativeLocalizedQuantum.basis M hM n j) = _
  simp (config := {congrConsts := false}) [EuclideanSpace.single_apply, commonBasis]

theorem stageI_zero_weight (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (hi : weight M hM n i = 0) :
    stageI M hM n (EuclideanSpace.single i (1 : ℂ)) =
      WithLp.toLp 2 (0, lp.single 2 (tagEquiv M hM ⟨n, i⟩) (1 : ℂ)) := by
  rw [stageI_single, commonBasis_zero_weight M hM n i hi]

theorem finite_event_return (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) :
    stageI M hM n (C2NativeLocalizedQuantum.eventKet M hM n f) =
      commonBulkEmbedding (C2MassCommonBulk.bulkUnitary M hM (C2NativeLocalizedQuantum.sampleVector M hM n f)) := by
  change E M hM (C2NativeLocalizedQuantum.stageIsometry M hM n (C2NativeLocalizedQuantum.eventKet M hM n f)) = _
  rw [C2NativeLocalizedQuantum.finite_event_isometry_return, E_bulkEmbedding]

def commonTarget (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) : Hstar :=
  commonBulkEmbedding (C2MassCommonBulk.bulkUnitary M hM (C2NativeLocalizedQuantum.normalizedTarget M hM f))

theorem commonTarget_ae (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    ((WithLp.ofLp (commonTarget M hM f)).1 : FullTarget → ℂ)
      =ᵐ[nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos]
        (fun x => ((M ^ 2 : ℝ) : ℂ) * f x / (‖C2NativeLocalizedQuantum.targetVector M hM f‖ : ℂ)) := by
  change (C2MassCommonBulk.bulkUnitary M hM (C2NativeLocalizedQuantum.normalizedTarget M hM f) : FullTarget → ℂ)
    =ᵐ[nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos] _
  have hn := C2NativeLocalizedQuantum.normalizedTarget_ae M hM f
  rw [C2MassCommonBulk.same_ae_filter M hM] at hn
  filter_upwards [C2MassCommonBulk.bulkUnitary_ae M hM (C2NativeLocalizedQuantum.normalizedTarget M hM f), hn]
    with x hu hv
  rw [hu, hv, mul_div_assoc]

/-- SAME actual normalized event kets, for EVERY M>0 and complex C_c profile
with positive actual native energy, converge strongly in ONE fixed Hilbert space. -/
theorem normalized_event_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < C2NativeLocalizedQuantum.energy M hM f) :
    Tendsto (fun n => stageI M hM n (C2NativeLocalizedQuantum.normalize (C2NativeLocalizedQuantum.eventKet M hM n f)))
      atTop (𝓝 (commonTarget M hM f)) := by
  change Tendsto
    (fun n => E M hM (C2NativeLocalizedQuantum.stageIsometry M hM n
      (C2NativeLocalizedQuantum.normalize (C2NativeLocalizedQuantum.eventKet M hM n f)))) atTop
    (𝓝 (commonBulkEmbedding (C2MassCommonBulk.bulkUnitary M hM (C2NativeLocalizedQuantum.normalizedTarget M hM f))))
  rw [← E_bulkEmbedding]
  exact ((E M hM).continuous.tendsto _).comp
    (C2NativeLocalizedQuantum.normalized_finite_event_commonHilbert_tendsto M hM f hf)

theorem commonTarget_norm (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < C2NativeLocalizedQuantum.energy M hM f) :
    ‖commonTarget M hM f‖ = 1 := by
  rw [commonTarget, commonBulkEmbedding.norm_map, (C2MassCommonBulk.bulkUnitary M hM).norm_map,
    C2NativeLocalizedQuantum.normalizedTarget_norm M hM f hf]

section CompletedTensor
variable (Internal : Type*) [NormedAddCommGroup Internal] [InnerProductSpace ℂ Internal]

abbrev CommonTensor := C2CompletedHilbertTensor.Completed (A := Internal) (B := Hstar) (C := Hstar) (D := Hstar)

/-- Actual extension on the completed fourfold Hilbert tensor, not a product
space surrogate. Internal is fixed while all three native full carriers vary. -/
def tensorMap (M : ℝ) (hM : 0 < M) :
    C2CompletedHilbertTensor.Completed (A := Internal) (B := C2NativeLocalizedQuantum.H M hM)
      (C := C2NativeLocalizedQuantum.H M hM) (D := C2NativeLocalizedQuantum.H M hM) →ₗᵢ[ℂ] CommonTensor Internal :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id : Internal →ₗᵢ[ℂ] Internal)
    (E M hM).toLinearIsometry (E M hM).toLinearIsometry (E M hM).toLinearIsometry

theorem tensorMap_pure (M : ℝ) (hM : 0 < M) (a : Internal)
    (u v w : C2NativeLocalizedQuantum.H M hM) :
    tensorMap Internal M hM (C2CompletedHilbertTensor.pure a u v w) =
      C2CompletedHilbertTensor.pure a (E M hM u) (E M hM v) (E M hM w) := by
  exact C2CompletedHilbertTensor.completedMap_pure _ _ _ _ a u v w

theorem tensorMap_stage_pure (M : ℝ) (hM : 0 < M) (n : ℕ) (a : Internal)
    (u v w : EuclideanSpace ℂ (Sample M hM n)) :
    tensorMap Internal M hM (C2CompletedHilbertTensor.pure a
      (C2NativeLocalizedQuantum.stageIsometry M hM n u)
      (C2NativeLocalizedQuantum.stageIsometry M hM n v)
      (C2NativeLocalizedQuantum.stageIsometry M hM n w)) =
      C2CompletedHilbertTensor.pure a (stageI M hM n u) (stageI M hM n v)
        (stageI M hM n w) := by
  exact tensorMap_pure Internal M hM a _ _ _

/-- One fixed completed tensor receives the actual three normalized native
event-ket sequences. This is fixed-M strong convergence, not joint geometry. -/
theorem tensor_normalized_event_tendsto (M : ℝ) (hM : 0 < M) (a : Internal)
    (f g h : C_c(FullTarget, ℂ))
    (hf : 0 < C2NativeLocalizedQuantum.energy M hM f) (hg : 0 < C2NativeLocalizedQuantum.energy M hM g)
    (hh : 0 < C2NativeLocalizedQuantum.energy M hM h) :
    Tendsto (fun n => C2CompletedHilbertTensor.pure a
      (stageI M hM n (C2NativeLocalizedQuantum.normalize (C2NativeLocalizedQuantum.eventKet M hM n f)))
      (stageI M hM n (C2NativeLocalizedQuantum.normalize (C2NativeLocalizedQuantum.eventKet M hM n g)))
      (stageI M hM n (C2NativeLocalizedQuantum.normalize (C2NativeLocalizedQuantum.eventKet M hM n h)))) atTop
      (𝓝 (C2CompletedHilbertTensor.pure a (commonTarget M hM f) (commonTarget M hM g)
        (commonTarget M hM h))) :=
  C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds
    (normalized_event_tendsto M hM f hf) (normalized_event_tendsto M hM g hg)
    (normalized_event_tendsto M hM h hh)

end CompletedTensor
end SixBirdsQGGR.Continuum.C2CommonMassFullHilbert
end
