import SixBirdsQGGR.Continuum.KerrNativePhysicalProbeFibers
import SixBirdsQGGR.Continuum.KerrNativeJointRegionalReadout
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
P5892 / original V2.C2.JOINT, with FAMILY/CONSUMPTION interfaces.
SOURCE ONLY. P5864/P5868 are prospective exact source dependencies; root owns
compiler/API repair and qualification. No checked or original target credit.

A CLOSED subset of the ORIGINAL raw joint carrier, with physical endpoint,
positive secant-scale and shrinking window laws earned from native sampling.
Both raw coordinates are literally retained. The graph additionally retains
EVERY original finite unnormalized full-regional history and complex test.
Only unnormalized histories are continuous across zero outcome strata.

C/radius/cutoff precede EVERY extra B and EVERY dominating original S;
D/delta metadata are fixed AFTER S. Every admitted raw member then has full
original regional quantum and spatially uniform metric returns at literal S,
with an INDEPENDENT cofinal ensemble cutoff N. Quantum convergence is stated
PER MEMBER, not uniformly over members; no common positivity threshold is
claimed. Arbitrary entangled prescribed complex directions, bounded REAL
coefficients, all labels/zero weights, both material slots and all sectors.
No global physical operational admission, all-phase/all-family coverage,
finite global gluing, full alphabet, or original C2 promotion follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Manifold ENNReal
open scoped Matrix.Norms.Elementwise UniformConvergence

namespace SixBirdsQGGR.Continuum.C2KerrNativePhysicalRawRegionalJoint
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum C2KerrNativeMixedMeasurement
open C2KerrNativeMeasurementLimit C2KerrNativeFullRegionalQuantumReturn
open C2KerrNativeRegionalMaterialRouting C2KerrNativeCompactMetricReadout
open C2KerrNativeJointCompactReadout C2KerrNativeJointRegionalReadout
open C2KerrNativeRawEnsembleCompactness C2KerrNativeRawJointWitness
open C2KerrNativePhysicalProbeFibers
open C2KerrAllChartLocalConnection

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev MetricMatrix := C2FiniteMetricReconstruction.Mat
variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

/-- Actual full regional linear map; continuity follows from the FINITE source
matrix domain, with operator norm on its completed regional codomain. -/
def regionalLinear (n : ℕ) (R : Finset (C2KerrNativeSampling.Sample P n)) :
    CMatrix (Source P Mat n) (Source P Mat n) →ₗ[ℂ] RegionalOperator P Mat where
  toFun := rawRegionalOperator P Mat n R
  map_add' := rawRegionalOperator_add P Mat n R
  map_smul' := rawRegionalOperator_smul P Mat n R

theorem regional_operator_continuous (n : ℕ)
    (R : Finset (C2KerrNativeSampling.Sample P n)) :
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

variable (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

section RawFamily
variable {Kset : Set Coord} (C : ℕ → Finset Kset) (S : ℕ → ℕ)
variable (D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k))
variable (δ : (k : ℕ) → C k → ℝ)

/-- This is a subset of the SAME raw carrier used by P5864, not a readout
quotient. The first factor contains all original left/right sampled labels.
Physical inequalities contain no desired metric/quantum limit. -/
def physicalAdmitted (u : ℕ → BulkField P Mat) : Set (JointAmbient P a p Mat C S D) :=
  {g | ∀ k c, ProbeLaw P a p c.val.val (S k)
    (reconstructGeometry P a p C S D g k c) (δ k c) (accuracy k)} ×ˢ admitted u

theorem physicalAdmitted_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed (physicalAdmitted P Mat a p C S D δ u) :=
  (physicalGeometry_closed P a p C S D δ).prod (admitted_closed u hu)

theorem physicalAdmitted_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (physicalAdmitted P Mat a p C S D δ u) :=
  (isCompact_univ.of_isClosed_subset (physicalGeometry_closed P a p C S D δ)
    (Set.subset_univ _)).prod (admitted_compact u hu)

theorem physicalAdmitted_nonempty (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (hprobe : ∀ k c, ProbeLaw P a p c.val.val (S k) (D k c) (δ k c) (accuracy k)) :
    (physicalAdmitted P Mat a p C S D δ u).Nonempty := by
  let g : PhysicalGeometry P a p C S D δ := fun k c =>
    physicalAnchor P a p c.val.val (S k) (D k c) (δ k c) (accuracy k) (hprobe k c)
  exact ⟨(forgetPhysical P a p C S D δ g, pairPreparation u 0),
    every_physical_member P a p C S D δ g, pairPreparation_admitted u hu 0⟩

/-- Explicit infinitely many DISTINCT raw witnesses inside the physically
admitted family. This asserts raw separation, not distinct density states. -/
theorem physicalAdmitted_pair_family (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (hprobe : ∀ k c, ProbeLaw P a p c.val.val (S k) (D k c) (δ k c) (accuracy k)) :
    ∃ f : ℕ → JointAmbient P a p Mat C S D,
      Function.Injective f ∧ ∀ i, f i ∈ physicalAdmitted P Mat a p C S D δ u := by
  let g : PhysicalGeometry P a p C S D δ := fun k c =>
    physicalAnchor P a p c.val.val (S k) (D k c) (δ k c) (accuracy k) (hprobe k c)
  refine ⟨fun i => (forgetPhysical P a p C S D δ g, pairPreparation u i), ?_, ?_⟩
  · intro i j h
    exact pairPreparation_injective u hu (congrArg Prod.snd h)
  · intro i
    exact ⟨every_physical_member P a p C S D δ g, pairPreparation_admitted u hu i⟩

/-- BOTH original raw coordinates remain literally first. Nothing identifies
ensembles that happen to have the same density matrix or regional readout. -/
def retainRegional (z : JointAmbient P a p Mat C S D) :
    JointAmbient P a p Mat C S D × QuantumGraphData P Mat :=
  (z, quantumGraphData P Mat z.2)

theorem retainRegional_raw_return (z : JointAmbient P a p Mat C S D) :
    (retainRegional P Mat a p C S D z).1.1 = z.1 ∧
      (retainRegional P Mat a p C S D z).1.2 = z.2 := ⟨rfl, rfl⟩

theorem retainRegional_injective : Function.Injective (retainRegional P Mat a p C S D) := by
  intro x y h
  exact congrArg Prod.fst h

theorem retainRegional_continuous : Continuous (retainRegional P Mat a p C S D) :=
  continuous_id.prodMk ((quantumGraphData_continuous P Mat).comp continuous_snd)

theorem retained_physical_regional_graph_compact
    (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (retainRegional P Mat a p C S D '' physicalAdmitted P Mat a p C S D δ u) :=
  (physicalAdmitted_compact P Mat a p C S D δ u hu).image
    (retainRegional_continuous P Mat a p C S D)

/-- OUTPUT validity: primitive physical probes/preparation plus the exact
unnormalized source/history/regional graph. No desired return is a field. -/
def PhysicalRegionalValid (u : ℕ → BulkField P Mat)
    (z : JointAmbient P a p Mat C S D × QuantumGraphData P Mat) : Prop :=
  z.1 ∈ physicalAdmitted P Mat a p C S D δ u ∧ z.2 = quantumGraphData P Mat z.1.2

theorem physicalRegionalValidity_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed {z | PhysicalRegionalValid P Mat a p C S D δ u z} :=
  ((physicalAdmitted_closed P Mat a p C S D δ u hu).preimage continuous_fst).inter
    (isClosed_eq continuous_snd
      ((quantumGraphData_continuous P Mat).comp (continuous_snd.comp continuous_fst)))

theorem retained_physical_regional_valid (u : ℕ → BulkField P Mat)
    (z : JointAmbient P a p Mat C S D)
    (hz : z ∈ physicalAdmitted P Mat a p C S D δ u) :
    PhysicalRegionalValid P Mat a p C S D δ u (retainRegional P Mat a p C S D z) := ⟨hz, rfl⟩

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
end RawFamily

/-- Full ORIGINAL normalized initial SITE recovery with the finite positivity
guard. This names an OUTPUT square, not an assumed regional convergence law. -/
def InitialFiniteSquare (v : Ensemble (BulkField P Mat)) (B : Region P) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P Mat v
  ∀ k (hk : 0 < sourceMass P Mat e.amplitude (S k) (N k)),
    let ρ := normalizedSource P Mat e.amplitude (S k) (N k) hk
    let R := regionLabels P (S k) B.val
    rawRegionalOperator P Mat (S k) R (normalizedSourceMatrix P Mat e.amplitude (S k) (N k)) =
      originalRegionalAmbientDensity P Mat (S k) ρ R ∧
    (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat (S k) ρ R).matrix =
      (historyEncoder (M := Mat) (D := {i : C2KerrNativeSampling.Sample P (S k) // i ∈ R})) *
        ambientHistoryKernel P Mat (S k) R
          (rawRegionalOperator P Mat (S k) R (normalizedSourceMatrix P Mat e.amplitude (S k) (N k))) *
        (historyEncoder (M := Mat) (D := {i : C2KerrNativeSampling.Sample P (S k) // i ∈ R})).conjTranspose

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
  ∀ k (hm : 0 < sourceMass P Mat e.amplitude (S k) (N k))
    (hp : 0 < postMass P Mat e.amplitude w (S k) (N k)),
    (posterior P Mat e.amplitude w (S k) (N k) hp).matrix =
      ((probability P Mat e.amplitude w (S k) (N k))⁻¹ : ℂ) •
        outcomeMatrix P Mat e.amplitude w (S k) (N k)

/-- OUTPUT full regional/member interface. Actual UniformFun × countable
regional-operator/complex/probability product convergence; operator norm in
each regional coordinate. No sup over regions, protocols or raw preparations.
The full-K clause is additional; it does not stand in for regional q_Q. -/
def FullRegionalMemberReturn (Kset : Set Coord) (f : ℕ → Coord → MetricMatrix)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ) : Prop :=
  let g := C2KerrNativeDensityTransport.coefficientMatrix P a p
  let e := bulkFieldEnsemble P Mat v
  FullKReadoutReturn P Mat v w S N ∧
  (∀ B, InitialFiniteSquare P Mat v B S N ∧ RawFiniteSquare P Mat v w B S N ∧
    RawRegionalReturn P Mat v w B S N) ∧
  FiniteBayes P Mat v w S N ∧
  Tendsto (jointSample P Mat Kset f v w regions tests S N) atTop
    (𝓝 (jointTarget P Mat Kset g v w regions tests)) ∧
  ((0 < mass (targetAmplitude P Mat e.amplitude w)) →
    (∀ᶠ k in atTop, 0 < sourceMass P Mat e.amplitude (S k) (N k) ∧
      0 < postMass P Mat e.amplitude w (S k) (N k)) ∧
    Tendsto (posteriorJointSample P Mat Kset f v w regions tests S N) atTop
      (𝓝 (posteriorJointTarget P Mat Kset g v w regions tests)) ∧
    (∀ B, PosteriorFiniteSquare P Mat v w B S N)) ∧
  ((mass (targetAmplitude P Mat e.amplitude w) = 0) →
    ∀ B, RegionalZeroReturn P Mat v w B S N)

/-- Component applicability is proved from native laws, without an assumed
quantum/metric joint limit. This helper takes the independently EARNED metric
return; the native endpoint below constructs it from primitive probes. -/
theorem full_regional_member_return (Kset : Set Coord) (f : ℕ → Coord → MetricMatrix)
    (hf : TendstoUniformlyOn f (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    FullRegionalMemberReturn P Mat a p Kset f v w regions tests S N := by
  refine ⟨same_stage_fullK_quantum P Mat v w S hS N hN, ?_, ?_,
    metric_regional_product_return P Mat Kset f _ hf v w regions tests S hS N hN, ?_, ?_⟩
  · intro B
    exact ⟨fun k hk => same_stage_initial_regional_square P Mat v B S N k hk,
      ⟨fun k => same_stage_raw_regional_square P Mat v w B S N k,
        same_stage_raw_regional_return P Mat v w B S hS N hN⟩⟩
  · intro k hm hp
    exact posterior_bayes P Mat (bulkFieldEnsemble P Mat v).amplitude w (S k) (N k) hm hp
  · intro hp
    refine ⟨(same_stage_positive_posterior P Mat v w S hS N hN hp).1,
      metric_regional_posterior_product_return P Mat Kset f _ hf v w regions tests S hS N hN hp, ?_⟩
    intro B
    exact (same_stage_regional_positive_posterior P Mat v w B S hS N hN hp).2.1
  · intro hp B
    exact same_stage_regional_zero_outcome P Mat v w B S hS N hN hp

/-- MAIN scoped same-witness native endpoint. Physical admission, compactness,
nonemptiness, closed full-regional graph and actual metric/quantum returns are
ALL OUTPUTS. Only native compact chart data and prescribed unit complex bulk
directions are mathematical inputs. D/delta freeze AFTER every chosen S.
Quantum return is EVERY member, not an unproved uniform-over-member limit. -/
theorem native_physical_raw_full_regional_joint
    (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (Kset : Set Coord) (hK : IsCompact Kset)
    (hsub : Kset ⊆ (allChart P a p).target) :
    ∃ (C : ℕ → Finset Kset) (radius : (k : ℕ) → C k → ℝ) (Ngeom : ℕ → ℕ),
      (∀ k c, 0 < radius k c) ∧
      (∀ k x, x ∈ Kset → ∃ c : C k, dist x c.val.val < radius k c) ∧
      ∀ B S : ℕ → ℕ, (∀ k, max (max k (Ngeom k)) (B k) ≤ S k) →
        ∃ (D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k))
          (δ : (k : ℕ) → C k → ℝ),
          Tendsto S atTop atTop ∧
          (∀ k c, k ≤ (D k c).precision ∧ ValidPacket P a p c.val.val (S k) (D k c) ∧
            ProbeLaw P a p c.val.val (S k) (D k c) (δ k c) (accuracy k) ∧
            WindowLaw P a p c.val.val (S k) (D k c) (accuracy k)) ∧
          IsCompact (physicalAdmitted P Mat a p C S D δ u) ∧
          (physicalAdmitted P Mat a p C S D δ u).Nonempty ∧
          IsCompact (retainRegional P Mat a p C S D '' physicalAdmitted P Mat a p C S D δ u) ∧
          IsClosed {z | PhysicalRegionalValid P Mat a p C S D δ u z} ∧
          ∀ (z : JointAmbient P a p Mat C S D) (hz : z ∈ physicalAdmitted P Mat a p C S D δ u),
            (∀ k c, k ≤ (reconstructGeometry P a p C S D z.1 k c).precision ∧
              ValidPacket P a p c.val.val (S k) (reconstructGeometry P a p C S D z.1 k c) ∧
              ProbeLaw P a p c.val.val (S k) (reconstructGeometry P a p C S D z.1 k c)
                (δ k c) (accuracy k) ∧
              WindowLaw P a p c.val.val (S k) (reconstructGeometry P a p C S D z.1 k c) (accuracy k)) ∧
            (∀ k x, x ∈ Kset → dist
              (compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k) x)
              (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2 * accuracy k) ∧
            TendstoUniformlyOn
              (fun k => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k))
              (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset ∧
            (∀ r c : Fin 4, TendstoUniformlyOn
              (fun k x => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k) x r c)
              (fun x => C2KerrNativeDensityTransport.coefficientMatrix P a p x r c) atTop Kset) ∧
            ∀ (w : List (Letter P)) (regions : ℕ → Region P)
              (tests : ℕ → RegionalOperator P Mat) (N : ℕ → ℕ), Tendsto N atTop atTop →
              FullRegionalMemberReturn P Mat a p Kset
                (fun k => compactReadout P a p Kset (C k) (radius k) (S k)
                  (reconstructGeometry P a p C S D z.1 k))
                (asEnsemble z.2 hz.2.2) w regions tests S N := by
  obtain ⟨C,radius,Ngeom,hrad,hcover,hflex⟩ :=
    native_physical_probe_component P a p Kset hK hsub
  refine ⟨C,radius,Ngeom,hrad,hcover,?_⟩
  intro B S hdom
  obtain ⟨D,δ,hS,hanchor,_,_,hall⟩ := hflex B S hdom
  refine ⟨D,δ,hS,hanchor,physicalAdmitted_compact P Mat a p C S D δ u hu,
    physicalAdmitted_nonempty P Mat a p C S D δ u hu (fun k c => (hanchor k c).2.2.1),
    retained_physical_regional_graph_compact P Mat a p C S D δ u hu,
    physicalRegionalValidity_closed P Mat a p C S D δ u hu,?_⟩
  intro z hz
  let g : PhysicalGeometry P a p C S D δ := fun k c => ⟨z.1 k c, hz.1 k c⟩
  have hg := hall g
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  intro w regions tests N hN
  exact full_regional_member_return P Mat a p Kset _ hg.2.2.1
    (asEnsemble z.2 hz.2.2) w regions tests S hS N hN

end SixBirdsQGGR.Continuum.C2KerrNativePhysicalRawRegionalJoint
