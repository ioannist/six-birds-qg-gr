import SixBirdsQGGR.Completion.SamplerFullReturn
import SixBirdsQGGR.Completion.SphericalSamplers

/-!
V2.C2.FAMILY and V2.C2.JOINT on the full spherical parameter domain.
Every native order, site and weight belongs to the stage used for both
the geometric record and the complex field. The geometric record is fixed
at a given parameter. Raw preparations vary in a compact subset of ℓ².
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Continuum.C2Spherical
open C2CausalFamilyOriginalReturn C2SamplerCellQuantum C2SamplerMixedContinuum
open C2SamplerMixedMeasurement C2SamplerMeasurementLimit C2SamplerRegionalLimit
open C2SamplerRawEnsembleCompactness C2SamplerRawGraph C2SamplerFullReturn

attribute [local instance] C2SamplerRawGraph.quantumGraphTopology

abbrev Mat := Fin 2

abbrev Comparison (p : Parameter) := MetricComparison (member p) × MeasureComparison (member p)

def geometry (p : Parameter) (n : ℕ) : Comparison p :=
  (metric p n, finiteMeasureReadout (member p) n)

def limit (p : Parameter) : Comparison p :=
  (metricTarget (member p), targetMeasureReadout (member p))

theorem geometry_tendsto (p : Parameter) :
    Tendsto (geometry p) atTop (𝓝 (limit p)) :=
  (metric_tendsto p).prodMk_nhds (family_measure_product_return (member p))

/-- Keep the raw sites, volumes, finite causal comparisons and all
reconstructed geometric readouts for the original parameter. -/
abbrev Record (p : Parameter) := (n : ℕ) →
  (Label (member p) n → Event (member p) × ℝ≥0∞) ×
  ((c : Context (member p)) → OrderedLabel (member p) c n →
    OrderedLabel (member p) c n → Bool) × Comparison p

def record (p : Parameter) : Record p := by
  classical
  exact fun n => (fun i => (site (member p) n i, C2CausalFamilyOriginalReturn.weight (member p) n i),
    fun c i j => decide (@LE.le _ (finiteOrder (member p) c n).toPreorder.toLE i j),
    geometry p n)

/-- All protocols use the same labels at the same native stage S(k).
Only the amplitude truncation N(k) is chosen separately. Compactness
concerns the admitted raw family, with convergence for each member.
The final clause also returns the limits for every normalized bulk ensemble. -/
def Realization (p : Parameter) (u : ℕ → BulkField (sampler p) Mat) : Prop :=
  let P := sampler p
  Agreement p ∧ Tendsto (geometry p) atTop (𝓝 (limit p)) ∧
  IsCompact (admitted u) ∧ IsClosed (admitted u) ∧ (admitted u).Nonempty ∧
  (∃ f : ℕ → NativeRaw P Mat, Function.Injective f ∧ ∀ i, f i ∈ admitted u) ∧
  IsCompact (retain P Mat (record p) '' admitted u) ∧
  IsClosed {z | Valid P Mat (record p) u z} ∧
  (∀ (x : NativeRaw P Mat) (hx : x ∈ admitted u),
    Valid P Mat (record p) u (retain P Mat (record p) x) ∧
    ∀ (w : List (Letter P)) (regions : ℕ → Region P)
      (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ),
      Tendsto S atTop atTop → Tendsto N atTop atTop →
      FullRegionalMemberReturn P Mat (fun k => geometry p (S k)) (limit p)
        (asEnsemble x hx.2) w regions tests S N) ∧
  ∀ (v : Ensemble (BulkField P Mat)) (w : List (Letter P)) (regions : ℕ → Region P)
    (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ),
    Tendsto S atTop atTop → Tendsto N atTop atTop →
    FullRegionalMemberReturn P Mat (fun k => geometry p (S k)) (limit p) v w regions tests S N

theorem realization (p : Parameter) (u : ℕ → BulkField (sampler p) Mat)
    (hu : ∀ i, ‖u i‖ = 1) : Realization p u := by
  letI : T2Space (MetricComparison (member p)) := by
    cases p with
    | kruskal M hM => change T2Space KruskalMetricComparison; infer_instance
    | evaporating μ κ hμ hκ => change T2Space EvaporatingMetricComparison; infer_instance
  obtain ⟨hg, hc, hv⟩ := graph_return (sampler p) Mat (record p) u hu
  have hall (v : Ensemble (BulkField (sampler p) Mat)) (w : List (Letter (sampler p)))
      (regions : ℕ → Region (sampler p)) (tests : ℕ → RegionalOperator (sampler p) Mat)
      (S N : ℕ → ℕ) (hS : Tendsto S atTop atTop) (hN : Tendsto N atTop atTop) :
      FullRegionalMemberReturn (sampler p) Mat (fun k => geometry p (S k)) (limit p)
        v w regions tests S N :=
    full_regional_member_return (sampler p) Mat _ _ ((geometry_tendsto p).comp hS)
      v w regions tests S hS N hN
  exact ⟨agreement p, geometry_tendsto p, admitted_compact u hu, admitted_closed u hu,
    ⟨pairPreparation u 0, pairPreparation_admitted u hu 0⟩,
    ⟨pairPreparation u, pairPreparation_injective u hu, pairPreparation_admitted u hu⟩,
    hg, hc, fun x hx => ⟨hv x hx, hall (asEnsemble x hx.2)⟩, hall⟩

section Volume
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd C2EvaporatingNativeVolume
open C2KruskalMassRecovery

theorem incoming_positive : 0 < physicalVolume univ := by
  rw [physicalVolume_apply MeasurableSet.univ]
  apply (setLIntegral_pos_iff radialWeight_measurable).mpr
  let B : Set E2 := {u | 0 < u 1}
  have ho : IsOpen B := isOpen_lt continuous_const (angleProj 1).continuous
  have hb : 0 < (volume : Measure E2) B :=
    ho.measure_pos _ ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), show (0 : ℝ) < 1 by norm_num⟩
  have hs : 0 < surface univ := by
    rw [surface_total_area]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hbox : 0 < ((volume : Measure E2).prod surface) (B ×ˢ (univ : Set Sphere)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨hb, hs⟩
  apply hbox.trans_le
  apply measure_mono
  intro x hx
  have hr : 0 < x.1 1 := hx.1
  exact ⟨(ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne', ⟨⟨x, hr⟩, mem_univ _, rfl⟩⟩

theorem measured_stage (p : Parameter) :
    ∃ n, 0 < C2Sampler.nativeVolume (sampler p) (C2Sampler.targetStage (sampler p) n) := by
  cases p with
  | kruskal M hM =>
    obtain ⟨n, hn⟩ := unit_stage_pos.exists
    refine ⟨n, ?_⟩
    change 0 < C2GlobalNativeSampling.nativeMeasure M hM (C2KruskalExhaustion.targetStage n)
    rw [C2GlobalNativeSampling.nativeMeasure_stage, spacetimeMeasure_scaling M hM,
      Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos_iff.mpr ⟨massFactor_pos M hM, hn⟩
  | evaporating μ κ hμ hκ =>
    change ∃ n, 0 < physicalVolume (C2EvaporatingNativeSampling.targetStage n)
    by_contra! h
    have hz : physicalVolume (⋃ n, C2EvaporatingNativeSampling.targetStage n) = 0 :=
      measure_iUnion_null (fun n => le_antisymm (h n) bot_le)
    rw [C2EvaporatingNativeSampling.iUnion_targetStage] at hz
    exact incoming_positive.ne' hz

end Volume

/-- Select a positive native cell. Its normalized column has no auxiliary component. -/
theorem exists_mode (p : Parameter) : ∃ v : Bulk (sampler p), ‖v‖ = 1 := by
  let P := sampler p
  obtain ⟨n, hn⟩ := measured_stage p
  have hex : ∃ i : C2Sampler.Sample P n, 0 < C2Sampler.weight P n i := by
    by_contra! h
    have hz : C2Sampler.nativeVolume P (⋃ i, nativeCell P n i) = 0 :=
      measure_iUnion_null (fun i => (nativeCell_mass P n i).trans (le_antisymm (h i) bot_le))
    rw [nativeCell_cover] at hz
    exact hn.ne' hz
  obtain ⟨i, hi⟩ := hex
  have hw := ENNReal.toReal_pos hi.ne' (C2Sampler.weight_lt_top P n i).ne
  have hu := (basis_orthonormal P n).1 i
  rw [basis, if_pos hw, (bulkEmbedding P).norm_map] at hu
  exact ⟨_, hu⟩

/-- The two columns have distinct ordered material labels. -/
def directions (p : Parameter) (v : Bulk (sampler p)) (n : ℕ) : BulkField (sampler p) Mat :=
  let a : Mat := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  let b : Mat := if a = 0 then 1 else 0
  C2CompletedHilbertTensor.pure
    (EuclideanSpace.single (a, b) (1 : ℂ) : EuclideanSpace ℂ (Material Mat)) v v v

theorem unit_directions (p : Parameter) (v : Bulk (sampler p)) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖directions p v n‖ = 1 := by
  simp only [directions, C2CompletedHilbertTensor.pure_norm, EuclideanSpace.norm_single,
    norm_one, hv, one_mul]

theorem spherical_joint :
    ∀ p : Parameter, ∃ u : ℕ → BulkField (sampler p) (Fin 2),
      (∀ i, ‖u i‖ = 1) ∧ Realization p u := by
  intro p
  obtain ⟨v, hv⟩ := exists_mode p
  exact ⟨directions p v, unit_directions p v hv, realization p _ (unit_directions p v hv)⟩

end SixBirdsQGGR.Continuum.C2Spherical
end
