import SixBirdsQGGR.Completion.SamplerRawGraph
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
V2.C2.JOINT. Regional return adapted from Continuum/KerrNativePhysicalRawRegionalJoint.
The independent geometric return includes both the metric and all volume tests.
The applications concern the positive Kruskal and incoming families.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace ENNReal
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2SamplerFullReturn
open C2Sampler
open C2SamplerCellQuantum C2SamplerMixedContinuum C2SamplerMixedMeasurement
open C2SamplerMeasurementLimit C2SamplerFullRegionalQuantumReturn
open C2SamplerRegionalMaterialRouting
open C2SamplerReadout C2SamplerRegionalLimit
open C2SamplerRawEnsembleCompactness

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

/-- Full ORIGINAL normalized initial SITE recovery with the finite positivity
guard. This names an OUTPUT square, not an assumed regional convergence law. -/
def InitialFiniteSquare (v : Ensemble (BulkField P Mat)) (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  ∀ k (hk : 0 < sourceMass P Mat e.amplitude (S k) (N k)),
    let ρ := normalizedSource P Mat e.amplitude (S k) (N k) hk
    let R := regionLabels P (S k) B.val
    rawRegionalOperator P Mat (S k) R (normalizedSourceMatrix P Mat e.amplitude (S k) (N k)) =
      originalRegionalAmbientDensity P Mat (S k) ρ R ∧
    (C2SamplerRegionalQuantumAdapter.regionalState P Mat (S k) ρ R).matrix =
      (historyEncoder (M := Mat) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})) *
        ambientHistoryKernel P Mat (S k) R
          (rawRegionalOperator P Mat (S k) R (normalizedSourceMatrix P Mat e.amplitude (S k) (N k))) *
        (historyEncoder (M := Mat) (D := {i : C2Sampler.Sample P (S k) // i ∈ R})).conjTranspose

/-- Genuine original-label partial trace on every unnormalized finite stage. -/
def RawFiniteSquare (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  ∀ k, rawRegionalOperator P Mat (S k) (regionLabels P (S k) B.val)
    (postMatrix P Mat e.amplitude w (S k) (N k)) =
      reducedEnsemble (environmentBasis P Mat)
        (cutoff (fun i => stageMaterialRouting P Mat (S k) B
          (postInput P Mat e.amplitude w (S k) i)) (N k))

/-- Unnormalized full regional operator-norm and every fixed COMPLEX Born
return. These remain valid at zero input/output mass. OUTPUT only. -/
def RawRegionalReturn (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  Tendsto (fun k => rawRegionalOperator P Mat (S k) (regionLabels P (S k) B.val)
    (postMatrix P Mat e.amplitude w (S k) (N k))) atTop
      (𝓝 (regionalTarget P Mat v w B)) ∧
  ∀ T : RegionalOperator P Mat, Tendsto (fun k =>
    rawRegionalReadout P Mat (S k) (regionLabels P (S k) B.val) T
      (postMatrix P Mat e.amplitude w (S k) (N k))) atTop
        (𝓝 (regionalBornTarget P Mat v w B T))

/-- Guarded finite Bayes identity. No inverse is cancelled at zero. -/
def FiniteBayes (v : Ensemble (BulkField P Mat)) (w : List (Letter P)) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  ∀ k (_hm : 0 < sourceMass P Mat e.amplitude (S k) (N k))
    (hp : 0 < postMass P Mat e.amplitude w (S k) (N k)),
    (posterior P Mat e.amplitude w (S k) (N k) hp).matrix =
      ((probability P Mat e.amplitude w (S k) (N k))⁻¹ : ℂ) •
        outcomeMatrix P Mat e.amplitude w (S k) (N k)

variable {G : Type*} [TopologicalSpace G]

/-- Joint product limit and all finite and regional comparisons.
Each protocol and each raw input stays fixed as both cutoffs grow. -/
def FullRegionalMemberReturn (f : ℕ → G) (g : G)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  FullKReadoutReturn P Mat v w S N ∧
  (∀ k, outcomeMatrix P Mat e.amplitude w (S k) (N k) =
    sourceWordMatrix P Mat (S k) w * normalizedSourceMatrix P Mat e.amplitude (S k) (N k) *
      (sourceWordMatrix P Mat (S k) w).conjTranspose) ∧
  (∀ B, InitialFiniteSquare P Mat v B S N ∧ RawFiniteSquare P Mat v w B S N ∧
    RawRegionalReturn P Mat v w B S N) ∧
  FiniteBayes P Mat v w S N ∧
  Tendsto (jointSample P Mat f v w regions tests S N) atTop
    (𝓝 (jointTarget P Mat g v w regions tests)) ∧
  ((0 < mass (targetAmplitude P Mat e.amplitude w)) →
    PositivePosteriorReturn P Mat v w S N ∧
    Tendsto (posteriorJointSample P Mat f v w regions tests S N) atTop
      (𝓝 (posteriorJointTarget P Mat g v w regions tests)) ∧
    (∀ B, PosteriorFiniteSquare P Mat v w B S N)) ∧
  ((mass (targetAmplitude P Mat e.amplitude w) = 0) →
    ZeroOutcomeReturn P Mat v w S N ∧ ∀ B, RegionalZeroReturn P Mat v w B S N)

/-- This implication takes the geometric limit as an input. SphericalJoint
constructs it from finite probes on the original sampler. -/
theorem full_regional_member_return (f : ℕ → G) (g : G)
    (hf : Tendsto f atTop (𝓝 g))
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    FullRegionalMemberReturn P Mat f g v w regions tests S N := by
  refine ⟨same_stage_fullK_quantum P Mat v w S hS N hN,
    same_stage_original_outcome_update P Mat v w S N, ?_, ?_,
    metric_regional_product_return P Mat f _ hf v w regions tests S hS N hN, ?_, ?_⟩
  · intro B
    exact ⟨fun k hk => same_stage_initial_regional_square P Mat v B S N k hk,
      ⟨fun k => same_stage_raw_regional_square P Mat v w B S N k,
        same_stage_raw_regional_return P Mat v w B S hS N hN⟩⟩
  · intro k hm hp
    exact posterior_bayes P Mat (bulkFieldEnsemble P Mat v).amplitude w (S k) (N k) hm hp
  · intro hp
    refine ⟨same_stage_positive_posterior P Mat v w S hS N hN hp,
      metric_regional_posterior_product_return P Mat f _ hf v w regions tests S hS N hN hp, ?_⟩
    intro B
    exact (same_stage_regional_positive_posterior P Mat v w B S hS N hN hp).2.1
  · intro hp
    exact ⟨same_stage_zero_outcome P Mat v w S hS N hN hp,
      fun B => same_stage_regional_zero_outcome P Mat v w B S hS N hN hp⟩

end SixBirdsQGGR.Continuum.C2SamplerFullReturn
end
