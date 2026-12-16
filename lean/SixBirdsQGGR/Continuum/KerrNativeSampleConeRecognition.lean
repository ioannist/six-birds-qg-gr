import SixBirdsQGGR.Continuum.KerrNativeOrderConeLimit
import SixBirdsQGGR.Continuum.KerrNativeConeSampleRealization

/-! Original V2.C2.FAMILY/JOINT. The readout below uses only ORIGINAL finite
sample labels, their induced order, their declared coordinate embedding and
positive comparison scales. It contains no metric or cone predicate. The two
independently earned directions identify its limit with the actual base cone.
This local recognition does not claim full metric-scale or joint completion. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter
open scoped Classical Topology Manifold

namespace SixBirdsQGGR.Continuum.C2KerrNativeSampleConeRecognition
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrAttachedMetric C2KerrNativeLocalOrders
open C2KerrNativeTimelikeSampling
open C2KerrAttachedGlobalOrientation (globalField)

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- Observable limit predicate on the original finite data, with one cofinal
stage sequence and actual ordered labels. Zero-weight labels remain. -/
def sampledSecantLimit (v : Coord) : Prop :=
  ∃ (stage : ℕ → ℕ) (δ : ℕ → ℝ)
    (i j : (k : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
    (∀ k, k ≤ stage k) ∧ Tendsto stage atTop atTop ∧
    (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ k, @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
      (i k) (j k)) ∧
    Tendsto (fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))
      atTop (𝓝 u0) ∧
    Tendsto (fun k => (δ k)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val) -
        allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))) atTop (𝓝 v)

/-- Exact TWO-SIDED recognition: the metric-free finite-data limit predicate
equals the actual closed oriented cone at every true base chart point. -/
theorem sampledSecantLimit_iff_closed_cone
    (hu0 : u0 ∈ (allChart P a p).target) (v : Coord) :
    sampledSecantLimit P a p u0 v ↔
      coordinateNorm P a p u0 v ≤ 0 ∧ coordinateOrientation P a p u0 v ≤ 0 := by
  constructor
  · rintro ⟨stage,δ,i,j,_,_,hδ,hδ0,horder,hx,hsec⟩
    exact C2KerrNativeOrderConeLimit.sampled_order_secant_closed_cone
      P a p u0 hu0 stage i j δ v horder hδ hδ0 hx hsec
  · rintro ⟨hn,ho⟩
    exact C2KerrNativeConeSampleRealization.closed_cone_sample_realization
      P a p u0 hu0 v hn ho

/-- Literal return through the TRUE native derivative and actual global time
orientation. The observation remains the original finite-data predicate. -/
theorem sampledSecantLimit_iff_native_closed_cone
    (hu0 : u0 ∈ (allChart P a p).target) (v : Coord) :
    sampledSecantLimit P a p u0 v ↔
      metric P (allParameter P a p u0) (allDerivativeEquiv P a p u0 hu0 v)
        (allDerivativeEquiv P a p u0 hu0 v) ≤ 0 ∧
      metric P (allParameter P a p u0) (allDerivativeEquiv P a p u0 hu0 v)
        (globalField P (allParameter P a p u0)) ≤ 0 := by
  rw [coordinateNorm_return P a p u0 v hu0,
    coordinateOrientation_return P a p u0 v hu0]
  exact sampledSecantLimit_iff_closed_cone P a p u0 hu0 v

end SixBirdsQGGR.Continuum.C2KerrNativeSampleConeRecognition
end
