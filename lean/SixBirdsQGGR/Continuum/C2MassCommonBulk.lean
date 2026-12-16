import Mathlib
import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import SixBirdsQGGR.Continuum.KruskalMassRecovery

/-!
Original V2.C2.JOINT. SOURCE ONLY / UNCOMPILED.

The exact SAME dimensionless native carrier FullTarget and its actual native
measure are used at every real mass M>0. The accepted measure law mu_M=M^4 mu_1
constructs a complex-linear unitary u |-> M^2 u from L2(mu_M) to L2(mu_1).
No finite total volume, probability normalization, endpoint-law record or
unproved measure equivalence is assumed. This constructs a common BULK carrier;
the P4957 zero-weight auxiliary labels, full tensor/site/protocol identification,
parameter regularity, joint metric/causal convergence and dynamics remain open.
An abstract conjugated bounded operator is not automatically a physical protocol.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace SixBirdsQGGR.Continuum.C2MassCommonBulk
open C2GlobalSphere C2GlobalNativeSampling

abbrev Bulk (M : ℝ) (hM : 0 < M) := Lp ℂ 2 (nativeMeasure M hM)
abbrev CommonBulk := Bulk 1 C2KruskalMassRecovery.oneMass_pos

theorem native_scaling (M : ℝ) (hM : 0 < M) :
    nativeMeasure M hM = C2KruskalMassRecovery.massFactor M •
      nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos :=
  C2KruskalMassRecovery.nativeMeasure_scaling M hM

theorem inverse_native_scaling (M : ℝ) (hM : 0 < M) :
    nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos =
      (C2KruskalMassRecovery.massFactor M)⁻¹ • nativeMeasure M hM := by
  rw [native_scaling M hM, smul_smul,
    ENNReal.inv_mul_cancel (C2KruskalMassRecovery.massFactor_pos M hM).ne'
      (C2KruskalMassRecovery.massFactor_lt_top M).ne, one_smul]

theorem same_ae_filter (M : ℝ) (hM : 0 < M) :
    ae (nativeMeasure M hM) =
      ae (nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos) := by
  rw [native_scaling M hM, Measure.ae_ennreal_smul_measure_eq
    (C2KruskalMassRecovery.massFactor_pos M hM).ne']

theorem memLp_to_common (M : ℝ) (hM : 0 < M) {f : FullTarget → ℂ}
    (hf : MemLp f 2 (nativeMeasure M hM)) :
    MemLp f 2 (nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos) := by
  apply hf.of_measure_le_smul (c := (C2KruskalMassRecovery.massFactor M)⁻¹)
  · exact ENNReal.inv_ne_top.mpr (C2KruskalMassRecovery.massFactor_pos M hM).ne'
  · exact (inverse_native_scaling M hM).le

theorem memLp_from_common (M : ℝ) (hM : 0 < M) {f : FullTarget → ℂ}
    (hf : MemLp f 2 (nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos)) :
    MemLp f 2 (nativeMeasure M hM) := by
  rw [native_scaling]
  exact hf.smul_measure (C2KruskalMassRecovery.massFactor_lt_top M).ne

/-- Actual representative construction: M^2 times the same complex function. -/
def toCommon (M : ℝ) (hM : 0 < M) (u : Bulk M hM) : CommonBulk :=
  ((memLp_to_common M hM (Lp.memLp u)).const_smul ((M ^ 2 : ℝ) : ℂ)).toLp
    (((M ^ 2 : ℝ) : ℂ) • (u : FullTarget → ℂ))

theorem toCommon_ae (M : ℝ) (hM : 0 < M) (u : Bulk M hM) :
    (toCommon M hM u : FullTarget → ℂ) =ᵐ[nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos]
      (fun x => ((M ^ 2 : ℝ) : ℂ) * u x) :=
  ((memLp_to_common M hM (Lp.memLp u)).const_smul ((M ^ 2 : ℝ) : ℂ)).coeFn_toLp

theorem toCommon_add (M : ℝ) (hM : 0 < M) (u v : Bulk M hM) :
    toCommon M hM (u + v) = toCommon M hM u + toCommon M hM v := by
  apply Lp.ext
  have huv := Lp.coeFn_add u v
  rw [same_ae_filter M hM] at huv
  filter_upwards [toCommon_ae M hM (u + v),
    Lp.coeFn_add (toCommon M hM u) (toCommon M hM v),
    toCommon_ae M hM u, toCommon_ae M hM v, huv] with x hs ht hu hv hsum
  simpa (config := {congrConsts := false}) only [Pi.add_apply, hs, ht, hu, hv, hsum] using
    mul_add (((M ^ 2 : ℝ) : ℂ)) (u x) (v x)

theorem toCommon_smul (M : ℝ) (hM : 0 < M) (c : ℂ) (u : Bulk M hM) :
    toCommon M hM (c • u) = c • toCommon M hM u := by
  apply Lp.ext
  have hcu := Lp.coeFn_smul c u
  rw [same_ae_filter M hM] at hcu
  filter_upwards [toCommon_ae M hM (c • u),
    Lp.coeFn_smul c (toCommon M hM u), toCommon_ae M hM u, hcu] with x hs ht hu hx
  simp only [Pi.smul_apply, smul_eq_mul] at ht hx
  rw [hs, ht, hu, hx]
  ring

/-- The ordinary integral-inner-product identity, with no finiteness assumption. -/
theorem norm_sq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have he : inner ℂ u u = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K]
    calc
      _ = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => (Complex.ofReal_pow ‖u x‖ 2).symm)
      _ = _ := integral_complex_ofReal (μ := μ) (f := fun x : X => ‖u x‖ ^ 2)
  calc
    ‖u‖ ^ 2 = (inner ℂ u u).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
    _ = _ := by rw [he]; rfl

theorem toCommon_norm (M : ℝ) (hM : 0 < M) (u : Bulk M hM) :
    ‖toCommon M hM u‖ = ‖u‖ := by
  let I : ℝ := ∫ x, ‖u x‖ ^ 2 ∂nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos
  have hleft : ‖toCommon M hM u‖ ^ 2 = M ^ 4 * I := by
    rw [norm_sq_integral]
    calc
      _ = ∫ x, M ^ 4 * ‖u x‖ ^ 2 ∂nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos := by
        apply integral_congr_ae
        filter_upwards [toCommon_ae M hM u] with x hx
        rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg M), mul_pow]
        ring
      _ = _ := integral_const_mul _ _
  have hright : ‖u‖ ^ 2 = M ^ 4 * I := by
    rw [norm_sq_integral]
    calc
      _ = ∫ x, ‖u x‖ ^ 2 ∂(C2KruskalMassRecovery.massFactor M •
          nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos) :=
        congrArg (fun ν : Measure FullTarget => ∫ x, ‖u x‖ ^ 2 ∂ν) (native_scaling M hM)
      _ = _ := by
        rw [integral_smul_measure]
        simp (config := {congrConsts := false}) only [C2KruskalMassRecovery.massFactor,
          ENNReal.toReal_ofReal (pow_nonneg hM.le 4), smul_eq_mul, I]
  nlinarith [norm_nonneg (toCommon M hM u), norm_nonneg u]

def bulkIsometry (M : ℝ) (hM : 0 < M) : Bulk M hM →ₗᵢ[ℂ] CommonBulk where
  toFun := toCommon M hM
  map_add' := toCommon_add M hM
  map_smul' := toCommon_smul M hM
  norm_map' := toCommon_norm M hM

theorem toCommon_surjective (M : ℝ) (hM : 0 < M) :
    Function.Surjective (toCommon M hM) := by
  intro v
  let c : ℂ := ((M ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (pow_ne_zero 2 hM.ne')
  let f : FullTarget → ℂ := c⁻¹ • (v : FullTarget → ℂ)
  have hf1 : MemLp f 2 (nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos) :=
    (Lp.memLp v).const_smul c⁻¹
  have hfM := memLp_from_common M hM hf1
  let u : Bulk M hM := hfM.toLp f
  refine ⟨u, ?_⟩
  apply Lp.ext
  have hu := hfM.coeFn_toLp
  rw [same_ae_filter M hM] at hu
  filter_upwards [toCommon_ae M hM u, hu] with x hx hy
  rw [hx, hy]
  change c * (c⁻¹ * v x) = v x
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- A constructed unitary into ONE mass-independent native bulk Hilbert space. -/
def bulkUnitary (M : ℝ) (hM : 0 < M) : Bulk M hM ≃ₗᵢ[ℂ] CommonBulk :=
  LinearIsometryEquiv.ofSurjective (bulkIsometry M hM) (toCommon_surjective M hM)

theorem bulkUnitary_ae (M : ℝ) (hM : 0 < M) (u : Bulk M hM) :
    (bulkUnitary M hM u : FullTarget → ℂ) =ᵐ[nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos]
      (fun x => ((M ^ 2 : ℝ) : ℂ) * u x) :=
  toCommon_ae M hM u

theorem bulkUnitary_toLp (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ)
    (hf : MemLp f 2 (nativeMeasure 1 C2KruskalMassRecovery.oneMass_pos)) :
    bulkUnitary M hM ((memLp_from_common M hM hf).toLp f) =
      (hf.const_smul ((M ^ 2 : ℝ) : ℂ)).toLp (((M ^ 2 : ℝ) : ℂ) • f) := by
  apply Lp.ext
  have hfM := (memLp_from_common M hM hf).coeFn_toLp
  rw [same_ae_filter M hM] at hfM
  filter_upwards [bulkUnitary_ae M hM ((memLp_from_common M hM hf).toLp f),
    hfM, (hf.const_smul ((M ^ 2 : ℝ) : ℂ)).coeFn_toLp] with x hu hv hw
  rw [hu, hv, hw]
  rfl

private theorem transport_return_core {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : E ≃ₗᵢ[ℂ] H) (f : F ≃ₗᵢ[ℂ] H) (u : E) :
    f ((e.trans f.symm) u) = e u :=
  f.apply_symm_apply (e u)

private theorem transport_comp_core {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : E ≃ₗᵢ[ℂ] H) (f : F ≃ₗᵢ[ℂ] H) (g : G ≃ₗᵢ[ℂ] H) (u : E) :
    (f.trans g.symm) ((e.trans f.symm) u) = (e.trans g.symm) u :=
  congrArg (fun v : H => g.symm v) (f.apply_symm_apply (e u))

def massTransport (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    Bulk M hM ≃ₗᵢ[ℂ] Bulk N hN :=
  (bulkUnitary M hM).trans (bulkUnitary N hN).symm

theorem massTransport_return (M N : ℝ) (hM : 0 < M) (hN : 0 < N) (u : Bulk M hM) :
    bulkUnitary N hN (massTransport M N hM hN u) = bulkUnitary M hM u := by
  exact transport_return_core (bulkUnitary M hM) (bulkUnitary N hN) u

theorem massTransport_comp (M N P : ℝ) (hM : 0 < M) (hN : 0 < N) (hP : 0 < P)
    (u : Bulk M hM) :
    massTransport N P hN hP (massTransport M N hM hN u) = massTransport M P hM hP u := by
  exact transport_comp_core (bulkUnitary M hM) (bulkUnitary N hN) (bulkUnitary P hP) u

/-- Honest topology transport; an actual source convergence proof is still needed. -/
theorem common_tendsto {ι : Type*} {l : Filter ι} (M : ℝ) (hM : 0 < M)
    (u : ι → Bulk M hM) (v : Bulk M hM) (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => bulkUnitary M hM (u i)) l (𝓝 (bulkUnitary M hM v)) :=
  ((bulkUnitary M hM).continuous.tendsto v).comp h

theorem bulk_inner_return (M : ℝ) (hM : 0 < M) (u v : Bulk M hM) :
    inner ℂ (bulkUnitary M hM u) (bulkUnitary M hM v) = inner ℂ u v :=
  (bulkUnitary M hM).toLinearIsometry.inner_map_map u v

end SixBirdsQGGR.Continuum.C2MassCommonBulk
end
