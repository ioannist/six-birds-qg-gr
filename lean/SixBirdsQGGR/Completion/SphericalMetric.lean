import SixBirdsQGGR.Completion.IncomingConeReadout
import SixBirdsQGGR.Continuum.CausalFamily
import SixBirdsQGGR.Continuum.KruskalMassRecovery

/-!
For the two spherical members of the original C2 family, reconstruct the
metric by the native weights or the finite order decoder. The comparison
is pointwise in the event and both arbitrary tangent vectors.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SixBirdsQGGR.Continuum.C2Spherical
open C2CausalFamilyOriginalReturn C2GlobalSphere

inductive Parameter where
  | kruskal (M : ℝ) (hM : 0 < M)
  | evaporating (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)

def member : Parameter → Member
  | .kruskal M hM => .kruskal M hM
  | .evaporating μ κ hμ hκ => .evaporating μ κ hμ hκ

section Calibration
open C2GlobalSphereVolume C2KruskalExhaustion C2KruskalMassRecovery C2GlobalNativeSampling

theorem unit_stage_pos :
    ∀ᶠ n in atTop, 0 < spacetimeMeasure 1 oneMass_pos (stage n) := by
  obtain ⟨n₀, hs⟩ := compact_cofinal closedProbe_compact closedProbe_native
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact unit_probe_mass_pos.trans_le
    (measure_mono (probe_subset_closed.trans (hs.trans (stage_monotone hn))))

/-- Only the measured numerator depends on the unknown mass. -/
def scale (M : ℝ) (hM : 0 < M) (n : ℕ) : ℝ :=
  Real.sqrt ((∑ i : Sample M hM n, (weight M hM n i).toReal) / mass 1 oneMass_pos n)

theorem scale_eventually (M : ℝ) (hM : 0 < M) :
    ∀ᶠ n in atTop, scale M hM n = M ^ 2 := by
  filter_upwards [unit_stage_pos] with n hp
  have hm := ENNReal.toReal_pos hp.ne' (stage_mass_lt_top 1 oneMass_pos n).ne
  rw [scale, weights_total_real, mass_actual, mass_actual, spacetimeMeasure_scaling M hM,
      Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, massFactor,
      ENNReal.toReal_ofReal (pow_nonneg hM.le 4), mul_div_cancel_right₀ _ hm.ne',
      show M ^ 4 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

end Calibration

open C2KruskalMassRecovery C2IncomingConeReadout

def metric : (p : Parameter) → ℕ → MetricComparison (member p)
  | .kruskal M hM => fun n x u v =>
      scale M hM n * productPairing 1 oneMass_pos x.val u v
  | .evaporating μ κ hμ _ => fun n x u v =>
      -finiteLapseDecoder μ κ hμ x n * u.1 0 * v.1 0 + u.1 0 * v.1 1 + u.1 1 * v.1 0 +
        (x.val.1 1) ^ 2 * round x.val.2 u.2 v.2

theorem metric_tendsto (p : Parameter) :
    Tendsto (metric p) atTop (𝓝 (metricTarget (member p))) := by
  cases p with
  | kruskal M hM =>
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_eventually M hM] with n hn
    funext x u v
    exact (metric_scaling M hM x.val u v).trans (congrArg (· *
      productPairing 1 oneMass_pos x.val u v) hn.symm)
  | evaporating μ κ hμ hκ =>
    change Tendsto (_ : ℕ → EvaporatingMetricComparison) atTop (𝓝 _)
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun u =>
      tendsto_pi_nhds.mpr fun v => ?_
    exact (((((finiteLapseDecoder_tendsto μ κ hμ hκ x).neg.mul_const
      (u.1 0)).mul_const (v.1 0)).add_const (u.1 0 * v.1 1)).add_const
      (u.1 1 * v.1 0)).add_const ((x.val.1 1) ^ 2 * round x.val.2 u.2 v.2)

end SixBirdsQGGR.Continuum.C2Spherical
end
