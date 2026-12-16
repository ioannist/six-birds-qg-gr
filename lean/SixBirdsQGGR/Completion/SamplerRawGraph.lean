import SixBirdsQGGR.Completion.SamplerRawEnsembleCompactness
import SixBirdsQGGR.Completion.SamplerRegionalLimit
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
V2.C2.JOINT. Transfer of the quantum history graph in Continuum/KerrNativeRawJointWitness
and KerrNativePhysicalRawRegionalJoint. In the applications below the geometric record
is fixed by the same native sampler. Retain the entire sequence and the raw amplitudes
alongside all source matrices, histories, regional operators and test results.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace ENNReal
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2SamplerRawGraph
open C2Sampler
open C2SamplerCellQuantum C2SamplerMixedContinuum C2SamplerMixedMeasurement
open C2SamplerMeasurementLimit C2SamplerFullRegionalQuantumReturn
open C2SamplerRegionalMaterialRouting
open C2SamplerReadout C2SamplerRegionalLimit
open C2SamplerRawEnsembleCompactness

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

/-- Actual full regional linear map; continuity follows from the FINITE source
matrix domain, with operator norm on its completed regional codomain. -/
def regionalLinear (n : ℕ) (R : Finset (C2Sampler.Sample P n)) :
    CMatrix (Source P Mat n) (Source P Mat n) →ₗ[ℂ] RegionalOperator P Mat where
  toFun := rawRegionalOperator P Mat n R
  map_add' := rawRegionalOperator_add P Mat n R
  map_smul' := rawRegionalOperator_smul P Mat n R

theorem regional_operator_continuous (n : ℕ)
    (R : Finset (C2Sampler.Sample P n)) :
    Continuous (rawRegionalOperator P Mat n R) :=
  (regionalLinear P Mat n R).continuous_of_finiteDimensional

/-- No density normalization in this data space, and no erased raw labels.
All regions/tests are indexed with their ordinary PRODUCT topology. -/
abbrev RegionalHistoryData := (n : ℕ) → ℕ → List (Letter P) → Region P →
  RegionalOperator P Mat × (RegionalOperator P Mat → ℂ)

def regionalHistories (x : NativeRaw P Mat) : RegionalHistoryData P Mat :=
  fun n N w B =>
    (rawRegionalOperator P Mat n (regionLabels P n B.val)
      (postMatrix P Mat (nativeAmplitude P Mat x) w n N),
     fun T => rawRegionalReadout P Mat n (regionLabels P n B.val) T
      (postMatrix P Mat (nativeAmplitude P Mat x) w n N))

theorem regionalHistories_continuous : Continuous (regionalHistories P Mat) := by
  have hcoord (n N : ℕ) (w : List (Letter P)) (B : Region P) :
      Continuous (fun x : NativeRaw P Mat => regionalHistories P Mat x n N w B) :=
    ((regional_operator_continuous P Mat n (regionLabels P n B.val)).comp
      (native_postMatrix_continuous P Mat n N w)).prodMk
      (continuous_pi (fun T : RegionalOperator P Mat =>
        (rawRegionalReadout P Mat n (regionLabels P n B.val) T).continuous_of_finiteDimensional.comp
          (native_postMatrix_continuous P Mat n N w)))
  exact continuous_pi
    (A := fun _ : ℕ => ℕ → List (Letter P) → Region P → RegionalOperator P Mat × (RegionalOperator P Mat → ℂ))
    (T := fun _ => inferInstance)
    (fun n : ℕ => continuous_pi
      (A := fun _ : ℕ => List (Letter P) → Region P → RegionalOperator P Mat × (RegionalOperator P Mat → ℂ))
      (T := fun _ => inferInstance)
      (fun N : ℕ => continuous_pi
        (A := fun _ : List (Letter P) => Region P → RegionalOperator P Mat × (RegionalOperator P Mat → ℂ))
        (T := fun _ => inferInstance)
        (fun w : List (Letter P) => continuous_pi
          (A := fun _ : Region P => RegionalOperator P Mat × (RegionalOperator P Mat → ℂ))
          (T := fun _ => inferInstance)
          (fun B : Region P => hcoord n N w B))))

abbrev QuantumGraphData := (SourceData P Mat × HistoryData P Mat) × RegionalHistoryData P Mat

/-- Exactly the ordinary product of the existing source/history Pi topologies
and the ordinary regional operator/complex-test Pi topology. -/
local instance quantumGraphTopology : TopologicalSpace (QuantumGraphData P Mat) :=
  @instTopologicalSpaceProd (SourceData P Mat × HistoryData P Mat) (RegionalHistoryData P Mat)
    (@instTopologicalSpaceProd (SourceData P Mat) (HistoryData P Mat) inferInstance inferInstance)
    inferInstance

def quantumGraphData (x : NativeRaw P Mat) : QuantumGraphData P Mat :=
  ((sources P Mat x, histories P Mat x), regionalHistories P Mat x)

theorem quantumGraphData_continuous : Continuous (quantumGraphData P Mat) :=
  ((sources_continuous P Mat).prodMk (histories_continuous P Mat)).prodMk
    (regionalHistories_continuous P Mat)

/-- Full original finite regional quantum graph, literally for this raw
preparation. The normalization proof is data-irrelevant and labels survive. -/
theorem retained_regional_history_identity (x : NativeRaw P Mat) (hx : ‖x‖ = 1)
    (n N : ℕ) (w : List (Letter P)) (B : Region P) :
    let e := bulkFieldEnsemble P Mat (asEnsemble x hx)
    (regionalHistories P Mat x n N w B).1 =
      rawRegionalOperator P Mat n (regionLabels P n B.val) (postMatrix P Mat e.amplitude w n N) ∧
    ∀ T, (regionalHistories P Mat x n N w B).2 T =
      rawRegionalReadout P Mat n (regionLabels P n B.val) T (postMatrix P Mat e.amplitude w n N) :=
  ⟨rfl, fun _ => rfl⟩

variable {G : Type*}

def retain (g : G) (x : NativeRaw P Mat) : NativeRaw P Mat × G × QuantumGraphData P Mat :=
  (x, g, quantumGraphData P Mat x)

def Valid (g : G) (u : ℕ → BulkField P Mat)
    (z : NativeRaw P Mat × G × QuantumGraphData P Mat) : Prop :=
  z.1 ∈ admitted u ∧ z.2.1 = g ∧ z.2.2 = quantumGraphData P Mat z.1

theorem valid_eq (g : G) (u : ℕ → BulkField P Mat) :
    {z | Valid P Mat g u z} = retain P Mat g '' admitted u := by
  ext z
  constructor
  · rintro ⟨hx, hg, hq⟩
    exact ⟨z.1, hx, Prod.ext rfl (Prod.ext hg.symm hq.symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl, rfl⟩

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem graph_return [TopologicalSpace G] [T2Space G] (g : G)
    (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (retain P Mat g '' admitted u) ∧ IsClosed {z | Valid P Mat g u z} ∧
    ∀ x ∈ admitted u, Valid P Mat g u (retain P Mat g x) := by
  have hc : Continuous (retain P Mat g) :=
    continuous_id.prodMk (continuous_const.prodMk (quantumGraphData_continuous P Mat))
  have hk := (admitted_compact u hu).image hc
  refine ⟨hk, ?_, fun _ hx => ⟨hx, rfl, rfl⟩⟩
  exact ((admitted_closed u hu).preimage continuous_fst).inter
    ((isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.comp continuous_snd)
        ((quantumGraphData_continuous P Mat).comp continuous_fst)))

end SixBirdsQGGR.Continuum.C2SamplerRawGraph
end
