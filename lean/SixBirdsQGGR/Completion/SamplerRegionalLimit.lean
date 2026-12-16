import SixBirdsQGGR.Completion.SamplerReadout
import SixBirdsQGGR.Completion.SamplerRegionalMaterialRouting
import Mathlib.Topology.Compactness.Compact

/-!
V2.C2.JOINT. Transfer of Continuum/KerrNativeJointRegionalReadout.
Use the product of the supplied geometric comparison topology with the
operator norm and bounded complex observables on each named region.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Matrix ComplexOrder ENNReal
open scoped Matrix.Norms.Elementwise

attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace SixBirdsQGGR.Continuum.C2SamplerRegionalLimit
open C2Sampler
open C2SamplerCellQuantum C2SamplerMixedContinuum C2SamplerMixedMeasurement
open C2SamplerMeasurementLimit C2SamplerFullRegionalQuantumReturn
open C2SamplerRegionalMaterialRouting
open C2SamplerReadout
variable (P : Parameters) (MaterialType : Type) [Fintype MaterialType] [DecidableEq MaterialType]

abbrev RegionalOperator := RegionalAmbient P MaterialType →L[ℂ] RegionalAmbient P MaterialType

def routedTarget (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (B : Region P) : ℕ → RegionalEnvironmentAmbient P MaterialType :=
  fun i => nativeMaterialRouting P MaterialType B
    (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w i)

def regionalTarget (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (B : Region P) : RegionalOperator P MaterialType :=
  reducedEnsemble (environmentBasis P MaterialType) (routedTarget P MaterialType v w B)

def regionalBornTarget (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (B : Region P) (T : RegionalOperator P MaterialType) : ℂ :=
  born (routedTarget P MaterialType v w B) (localObservableLift (environmentBasis P MaterialType) T)

private theorem born_cutoff_actual {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (z : ℕ → F) (N : ℕ) (A : F →L[ℂ] F) :
    born (cutoff z N) A = ∑ i ∈ Finset.range N, inner ℂ (z i) (A (z i)) := by
  unfold born
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    simp (config := {congrConsts := false}) [cutoff,if_neg hi])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cutoff,if_pos (Finset.mem_range.mp hi)]

/-- Actual support is EARNED on all original rows/columns; no labels are
removed and no unrestricted false Source intertwiner is assumed. -/
theorem same_stage_zero_label_support
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (S N : ℕ → ℕ)
    (k : ℕ) (r s : Source P MaterialType (S k))
    (hr : zeroPosition P MaterialType (S k) r) :
    let e := bulkFieldEnsemble P MaterialType v
    (postMatrix P MaterialType e.amplitude w (S k) (N k) r s = 0 ∧
      postMatrix P MaterialType e.amplitude w (S k) (N k) s r = 0) ∧
    (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
      (S k) (N k) r s = 0 ∧
      normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
        (S k) (N k) s r = 0) := by
  exact ⟨postMatrix_zero_label P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude
      (fun i => bulkFieldEnsemble_supported P MaterialType v i) w (S k) (N k) r s hr,
    normalized_post_source_zero_label P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude
      (fun i => bulkFieldEnsemble_supported P MaterialType v i) w (S k) (N k) r s hr⟩

/-- Exact finite SAME-stage partial-trace square on the actually earned support.
Includes all eight occupancy sectors and nonvacuum environment histories. -/
theorem same_stage_raw_regional_square
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P)
    (S N : ℕ → ℕ) (k : ℕ) :
    let e := bulkFieldEnsemble P MaterialType v
    rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (postMatrix P MaterialType e.amplitude w (S k) (N k)) =
    reducedEnsemble (environmentBasis P MaterialType)
      (cutoff (fun i => stageMaterialRouting P MaterialType (S k) B
        (postInput P MaterialType e.amplitude w (S k) i)) (N k)) :=
  actual_post_source_regional_reduction P MaterialType
    (bulkFieldEnsemble P MaterialType v).amplitude
    (fun i => bulkFieldEnsemble_supported P MaterialType v i) w (S k) (N k) B

/-- GENUINE two-independent-index raw regional operator and COMPLEX Born law.
This is not native_full_regional_cofinal_return, which only has N(k)=S(k).
Initial energy pays domination, not the possibly zero routed target energy. -/
theorem same_stage_raw_regional_return
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P MaterialType v
    Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (postMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
        (𝓝 (regionalTarget P MaterialType v w B)) ∧
    (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
      rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
        (postMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
          (𝓝 (regionalBornTarget P MaterialType v w B T))) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have he : ∀ i, fieldBulk P MaterialType (e.amplitude i) = e.amplitude i :=
    fun i => bulkFieldEnsemble_supported P MaterialType v i
  let u := fun k => cutoff (fun i => stageMaterialRouting P MaterialType (S k) B
    (postInput P MaterialType e.amplitude w (S k) i)) (N k)
  have hu (i : ℕ) : Tendsto (fun k => u k i) atTop
      (𝓝 (routedTarget P MaterialType v w B i)) := by
    exact cutoff_tendsto _ _
      (fun j => (routed_postInput_tendsto P MaterialType e.amplitude he w B j).comp hS) N hN i
  have hd (k i : ℕ) : ‖u k i‖ ≤ ‖e.amplitude i‖ := by
    dsimp only [u,cutoff]
    split_ifs
    · rw [routed_postInput_norm P MaterialType e.amplitude he w (S k) i B]
      exact postInput_contractive P MaterialType e.amplitude w (S k) i
    · rw [norm_zero]
      exact norm_nonneg _
  have hred := reducedEnsemble_tendsto (environmentBasis P MaterialType)
    (routedTarget P MaterialType v w B) u (fun i => ‖e.amplitude i‖)
    e.summable_energy (fun _ => norm_nonneg _) hu hd
  have hbase (i : ℕ) : ‖nativeMaterialRouting P MaterialType B (e.amplitude i)‖ = ‖e.amplitude i‖ :=
    native_material_routing_bulk_norm P MaterialType B _ (he i)
  have hbaseEnergy : energy (fun i => nativeMaterialRouting P MaterialType B (e.amplitude i)) =
      energy e.amplitude := by
    funext i
    change ‖nativeMaterialRouting P MaterialType B (e.amplitude i)‖^2 = ‖e.amplitude i‖^2
    rw [hbase]
  have hbaseSum : Summable (energy (fun i => nativeMaterialRouting P MaterialType B (e.amplitude i))) :=
    hbaseEnergy.symm ▸ e.summable_energy
  have hthree := initial_energy_three_limits
    (fun i => nativeMaterialRouting P MaterialType B (e.amplitude i))
    (routedTarget P MaterialType v w B) hbaseSum u hu
    (fun k i => by rw [hbase]; exact hd k i)
  refine ⟨?_,?_⟩
  · simpa (config := {congrConsts := false}) only [regionalTarget,
      same_stage_raw_regional_square P MaterialType v w B S N,u] using hred
  · intro T
    have hborn := hthree.2.1 (localObservableLift (environmentBasis P MaterialType) T)
    exact hborn.congr (fun k => (born_cutoff_actual
      (fun i => stageMaterialRouting P MaterialType (S k) B
        (postInput P MaterialType e.amplitude w (S k) i)) (N k)
        (localObservableLift (environmentBasis P MaterialType) T)).trans
      (rawRegionalReadout_post P MaterialType e.amplitude he w (S k) (N k) B T).symm)

/-- Outcome from normalized ORIGINAL input uses 1/sourceMass, not posterior
normalization. Both operator and fixed COMPLEX regional test limits are earned. -/
theorem same_stage_normalized_regional_outcome
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P MaterialType v
    Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
        (𝓝 (regionalTarget P MaterialType v w B)) ∧
    (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
      rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
        (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
          (𝓝 (regionalBornTarget P MaterialType v w B T))) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have hm : Tendsto (fun k => sourceMass P MaterialType e.amplitude (S k) (N k))
      atTop (𝓝 (1 : ℝ)) :=
    (same_stage_raw_quantum P MaterialType v w S hS N hN).2.2.1
  have hc : Tendsto (fun k => ((sourceMass P MaterialType e.amplitude (S k) (N k))⁻¹ : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv,inv_one,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  have hr := same_stage_raw_regional_return P MaterialType v w B S hS N hN
  refine ⟨?_,?_⟩
  · simpa (config := {congrConsts := false}) only [outcomeMatrix,rawRegionalOperator_smul,one_smul] using hc.smul hr.1
  · intro T
    simpa (config := {congrConsts := false}) only [outcomeMatrix,map_smul,smul_eq_mul,one_mul] using hc.mul (hr.2 T)

/-- Literal ORIGINAL initial source, not a renamed sampled post-input. -/
theorem empty_outcome_eq_initial (x : ℕ → K P MaterialType) (n q : ℕ) :
    outcomeMatrix P MaterialType x [] n q = normalizedSourceMatrix P MaterialType x n q := by
  rw [outcomeMatrix,(empty_word_original_source P MaterialType x n q).1]
  rfl

theorem regionalTarget_empty (v : Ensemble (BulkField P MaterialType)) (B : Region P) :
    regionalTarget P MaterialType v [] B = reducedEnsemble (environmentBasis P MaterialType)
      (fun i => nativeMaterialRouting P MaterialType B ((bulkFieldEnsemble P MaterialType v).amplitude i)) := by
  rfl

/-- Full normalized initial regional q_Q at arbitrary independent S(k),N(k). -/
theorem same_stage_initial_regional_return
    (v : Ensemble (BulkField P MaterialType)) (B : Region P)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P MaterialType v
    Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop
        (𝓝 (regionalTarget P MaterialType v [] B)) ∧
    (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
      rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
        (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop
          (𝓝 (regionalBornTarget P MaterialType v [] B T))) := by
  simpa (config := {congrConsts := false}) only [empty_outcome_eq_initial] using
    same_stage_normalized_regional_outcome P MaterialType v [] B S hS N hN

/-- Exact faithful original SITE-state return on the earned initial-mass tail. -/
theorem same_stage_initial_regional_square
    (v : Ensemble (BulkField P MaterialType)) (B : Region P) (S N : ℕ → ℕ)
    (k : ℕ) (hm : 0 < sourceMass P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude (S k) (N k)) :
    let e := bulkFieldEnsemble P MaterialType v
    let ρ := normalizedSource P MaterialType e.amplitude (S k) (N k) hm
    let R := regionLabels P (S k) B.val
    rawRegionalOperator P MaterialType (S k) R (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k)) =
      originalRegionalAmbientDensity P MaterialType (S k) ρ R ∧
    (C2SamplerRegionalQuantumAdapter.regionalState P MaterialType (S k) ρ R).matrix =
      (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})) * ambientHistoryKernel P MaterialType (S k) R
        (rawRegionalOperator P MaterialType (S k) R
          (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) * (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})).conjTranspose :=
  original_normalized_regional_square P MaterialType
    (bulkFieldEnsemble P MaterialType v).amplitude (S k) (N k) hm B

/-- Target routed energy is the ACTUAL word mass, not an assumed regional
normalization. This also supplies the bound needed at zero outcome. -/
theorem routed_target_energy
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P) :
    let e := bulkFieldEnsemble P MaterialType v
    Summable (energy (routedTarget P MaterialType v w B)) ∧
    mass (routedTarget P MaterialType v w B) = mass (targetAmplitude P MaterialType e.amplitude w) ∧
    ‖regionalTarget P MaterialType v w B‖ ≤ mass (targetAmplitude P MaterialType e.amplitude w) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have he : ∀ i, fieldBulk P MaterialType (e.amplitude i) = e.amplitude i :=
    fun i => bulkFieldEnsemble_supported P MaterialType v i
  have hn (i : ℕ) : ‖routedTarget P MaterialType v w B i‖ = ‖targetAmplitude P MaterialType e.amplitude w i‖ :=
    routed_target_norm P MaterialType e.amplitude he w B i
  have hs := target_summable P MaterialType e w
  have henergy : energy (routedTarget P MaterialType v w B) =
      energy (targetAmplitude P MaterialType e.amplitude w) := by
    funext i
    change ‖routedTarget P MaterialType v w B i‖^2 =
      ‖targetAmplitude P MaterialType e.amplitude w i‖^2
    rw [hn]
  have hz : Summable (energy (routedTarget P MaterialType v w B)) := henergy.symm ▸ hs
  have hm : mass (routedTarget P MaterialType v w B) =
      mass (targetAmplitude P MaterialType e.amplitude w) := congrArg tsum henergy
  refine ⟨hz,hm,?_⟩
  have hb : ‖regionalTarget P MaterialType v w B‖ ≤ mass (routedTarget P MaterialType v w B) :=
    tsum_of_norm_bounded hz.hasSum (fun i =>
      reducedPure_norm (environmentBasis P MaterialType) (routedTarget P MaterialType v w B i))
  exact hb.trans_eq hm

/-- Valid positive-posterior regional return, with the literal original SITE
partial-trace square on every earned positive stage. No extra diagonal. -/
theorem same_stage_regional_positive_posterior
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w)) :
    let e := bulkFieldEnsemble P MaterialType v
    (∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) ∧
      0 < postMass P MaterialType e.amplitude w (S k) (N k)) ∧
    (∀ k (hk : 0 < postMass P MaterialType e.amplitude w (S k) (N k)),
      let ρ := posterior P MaterialType e.amplitude w (S k) (N k) hk
      let X := normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k)
      let R := regionLabels P (S k) B.val
      rawRegionalOperator P MaterialType (S k) R X = originalRegionalAmbientDensity P MaterialType (S k) ρ R ∧
      (C2SamplerRegionalQuantumAdapter.regionalState P MaterialType (S k) ρ R).matrix =
        (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})) * ambientHistoryKernel P MaterialType (S k) R
          (rawRegionalOperator P MaterialType (S k) R X) * (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})).conjTranspose) ∧
    Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k))) atTop
      (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) • regionalTarget P MaterialType v w B)) ∧
    (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
      rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
        (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k))) atTop
      (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) * regionalBornTarget P MaterialType v w B T))) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have hm : Tendsto (fun k => sourceMass P MaterialType e.amplitude (S k) (N k))
      atTop (𝓝 (1 : ℝ)) :=
    (same_stage_raw_quantum P MaterialType v w S hS N hN).2.2.1
  have hpm : Tendsto (fun k => postMass P MaterialType e.amplitude w (S k) (N k)) atTop
      (𝓝 (mass (targetAmplitude P MaterialType e.amplitude w))) :=
    (same_stage_raw_quantum P MaterialType v w S hS N hN).2.2.2.2.2
  have hc : Tendsto (fun k => ((postMass P MaterialType e.amplitude w (S k) (N k))⁻¹ : ℂ)) atTop
      (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ))) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto _).comp (hpm.inv₀ hp.ne')
  have hr := same_stage_raw_regional_return P MaterialType v w B S hS N hN
  refine ⟨(hm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (hpm.eventually (Ioi_mem_nhds hp)),?_,?_,?_⟩
  · intro k hk
    let R := regionLabels P (S k) B.val
    let rho := posterior P MaterialType e.amplitude w (S k) (N k) hk
    have heq : rawRegionalOperator P MaterialType (S k) R
        (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k)) =
        originalRegionalAmbientDensity P MaterialType (S k) rho R := rfl
    refine ⟨heq,?_⟩
    exact (original_regional_ambient_recovery P MaterialType (S k) rho R).trans
      (congrArg (fun X : RegionalOperator P MaterialType =>
        (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})) *
          ambientHistoryKernel P MaterialType (S k) R X *
            (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})).conjTranspose) heq.symm)
  · simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,
      rawRegionalOperator_smul,postMass,postMatrix] using hc.smul hr.1
  · intro T
    simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,
      postMass,postMatrix,map_smul,smul_eq_mul] using hc.mul (hr.2 T)

/-- Zero outcome gives zero regional outcome/readouts/probability. It gives
NO normalized posterior convergence; all early zero stages remain total. -/
theorem same_stage_regional_zero_outcome
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (B : Region P)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w) = 0) :
    let e := bulkFieldEnsemble P MaterialType v
    Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0) ∧
    (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
      rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
        (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0)) ∧
    Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop (𝓝 0) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have hs := (routed_target_energy P MaterialType v w B).1
  have hm := (routed_target_energy P MaterialType v w B).2.1
  have hbound := (routed_target_energy P MaterialType v w B).2.2
  have hR : regionalTarget P MaterialType v w B = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [hp] using hbound
  have hBorn (T : RegionalOperator P MaterialType) : regionalBornTarget P MaterialType v w B T = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [regionalBornTarget,hm,hp,mul_zero] using
      born_norm_le (routedTarget P MaterialType v w B) hs (localObservableLift (environmentBasis P MaterialType) T)
  have hr := same_stage_normalized_regional_outcome P MaterialType v w B S hS N hN
  have hz := same_stage_zero_outcome P MaterialType v w S hS N hN hp
  simpa (config := {congrConsts := false}) only [hR,hBorn] using And.intro hr.1 (And.intro hr.2 hz.2.2)


variable {G : Type*}

abbrev RegionalCoordinates := (ℕ → RegionalOperator P MaterialType) ×
  ((ℕ → RegionalOperator P MaterialType) × ((ℕ → ℂ) × ((ℕ → ℂ) × ℝ)))
abbrev JointCarrier (G : Type*) := G × RegionalCoordinates P MaterialType

def jointSample (f : ℕ → G)
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType) (S N : ℕ → ℕ) (k : ℕ) :
    JointCarrier P MaterialType G :=
  let e := bulkFieldEnsemble P MaterialType v
  ((f k),
    ((fun m => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) (regions m).val)
      (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))),
    ((fun m => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) (regions m).val)
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))),
    ((fun m => rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) (regions m).val) (tests m)
      (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))),
    ((fun m => rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) (regions m).val) (tests m)
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))),
      probability P MaterialType e.amplitude w (S k) (N k))))))

def jointTarget (g : G)
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType) : JointCarrier P MaterialType G :=
  (g,
    ((fun m => regionalTarget P MaterialType v [] (regions m)),
    ((fun m => regionalTarget P MaterialType v w (regions m)),
    ((fun m => regionalBornTarget P MaterialType v [] (regions m) (tests m)),
    ((fun m => regionalBornTarget P MaterialType v w (regions m) (tests m)),
      mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w))))))

variable [TopologicalSpace G]

/-- ACTUAL product-topology joint convergence. Component applicability is
proved by the two-index native laws, not supplied as regional/joint inputs. -/
theorem metric_regional_product_return
    (f : ℕ → G) (g : G)
    (hf : Tendsto f atTop (𝓝 g))
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (jointSample P MaterialType f v w regions tests S N) atTop
      (𝓝 (jointTarget P MaterialType g v w regions tests)) := by
  have hi := fun m => same_stage_initial_regional_return P MaterialType v (regions m) S hS N hN
  have ho := fun m => same_stage_normalized_regional_outcome P MaterialType v w (regions m) S hS N hN
  obtain ⟨hfield,hpos,hinput,hinputb,hout,houtb,hprob⟩ := same_stage_fullK_quantum P MaterialType v w S hS N hN
  have hprod := hf.prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun m => (hi m).1)).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun m => (ho m).1)).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun m => (hi m).2 (tests m))).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun m => (ho m).2 (tests m))).prodMk_nhds hprob))))
  simpa (config := {congrConsts := false}) only [jointSample,jointTarget] using hprod

/-- Compactness ONLY of this proved convergent READOUT sequence and its limit.
This theorem makes no claim about raw witnesses or closed physical validity. -/
theorem metric_regional_readout_range_compact
    (f : ℕ → G) (g : G)
    (hf : Tendsto f atTop (𝓝 g))
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    IsCompact (insert (jointTarget P MaterialType g v w regions tests)
      (range (jointSample P MaterialType f v w regions tests S N))) :=
  (metric_regional_product_return P MaterialType f g hf v w regions tests S hS N hN).isCompact_insert_range

abbrev PosteriorJointCarrier (G : Type*) := G ×
  ((ℕ → RegionalOperator P MaterialType) × (ℕ → ℂ))

def posteriorJointSample (f : ℕ → G)
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType) (S N : ℕ → ℕ) (k : ℕ) :
    PosteriorJointCarrier P MaterialType G :=
  let e := bulkFieldEnsemble P MaterialType v
  let X := normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k)
  ((f k),
    ((fun m => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) (regions m).val) X),
    (fun m => rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) (regions m).val) (tests m) X)))

def posteriorJointTarget (g : G)
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType) : PosteriorJointCarrier P MaterialType G :=
  let p := mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w)
  (g,
    ((fun m => ((p⁻¹ : ℂ) • regionalTarget P MaterialType v w (regions m))),
    (fun m => ((p⁻¹ : ℂ) * regionalBornTarget P MaterialType v w (regions m) (tests m)))))

theorem metric_regional_posterior_product_return
    (f : ℕ → G) (g : G)
    (hf : Tendsto f atTop (𝓝 g))
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P MaterialType)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w)) :
    Tendsto (posteriorJointSample P MaterialType f v w regions tests S N) atTop
      (𝓝 (posteriorJointTarget P MaterialType g v w regions tests)) := by
  have hr := fun m => same_stage_regional_positive_posterior P MaterialType v w (regions m) S hS N hN hp
  have hprod := hf.prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun m => (hr m).2.2.1)).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun m => (hr m).2.2.2 (tests m))))
  simpa (config := {congrConsts := false}) only [posteriorJointSample,posteriorJointTarget] using hprod

/-- OUTPUT-only exact finite posterior q_Q validity. No limit predicate or
support assertion is taken as an input; positivity is the honest finite guard. -/
def PosteriorFiniteSquare (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P MaterialType v
  ∀ k (hk : 0 < postMass P MaterialType e.amplitude w (S k) (N k)),
    let ρ := posterior P MaterialType e.amplitude w (S k) (N k) hk
    let X := normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k)) (S k) (N k)
    let R := regionLabels P (S k) B.val
    rawRegionalOperator P MaterialType (S k) R X = originalRegionalAmbientDensity P MaterialType (S k) ρ R ∧
    (C2SamplerRegionalQuantumAdapter.regionalState P MaterialType (S k) ρ R).matrix =
      (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})) * ambientHistoryKernel P MaterialType (S k) R
        (rawRegionalOperator P MaterialType (S k) R X) * (historyEncoder (M := MaterialType) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})).conjTranspose

def RegionalZeroReturn (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P MaterialType v
  Tendsto (fun k => rawRegionalOperator P MaterialType (S k) (regionLabels P (S k) B.val)
    (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0) ∧
  (∀ T : RegionalOperator P MaterialType, Tendsto (fun k =>
    rawRegionalReadout P MaterialType (S k) (regionLabels P (S k) B.val) T
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0)) ∧
  Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop (𝓝 0)

end SixBirdsQGGR.Continuum.C2SamplerRegionalLimit

attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
