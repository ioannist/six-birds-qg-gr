import SixBirdsQGGR.Continuum.KerrNativePhysicalRawRegionalJoint
import SixBirdsQGGR.Continuum.KerrNativeCountablePhysicalAtlas

/-!
P5909 / ORIGINAL V2.C2.JOINT positive family. SOURCE ONLY / UNCOMPILED.
PhysicalRawRegionalJoint and CountablePhysicalAtlas are the CURRENT ACCEPTED
canonical P5908/P5910 sources. Root owns this NEW consumer's compiler/API gates.

Derive the actual full-native countable compact comparison cover, common
finite-prefix cutoff and EVERY supplied dominating ORIGINAL S. Actual D/delta
freeze AFTER S. The geometric coordinate is the ORIGINAL raw-label product,
restricted by the earned PhysicalRawLocus, never a decoded-readout quotient.
Pair with the actual compact NativeRaw/admitted preparation locus and retain
BOTH raw coordinates first in the complete unnormalized full-regional graph.

Actual GLOBAL metric-product x original regional operator/complex/probability
product Tendsto at literal S and INDEPENDENT N is proved. Quantum convergence
is explicitly EVERY MEMBER separately. Positive posterior guards and all
original finite squares/Bayes stay; zero outcomes get only unnormalized laws.
All original labels/zeros, ordered materials/sectors, arbitrary entangled
prescribed complex directions and inactive zero metric branch are preserved.
No all-phase/universal-preparation coverage, uniform quantum thresholds,
finite global gluing or derivatives are added as positive-family gates.
No full C2 promotion/foreclosure; original causal-set assumptions/controls and
matched stationary AND evaporating consumers remain separately scoped.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Manifold ENNReal
open scoped Matrix.Norms.Elementwise UniformConvergence

namespace SixBirdsQGGR.Continuum.C2KerrNativeGlobalPhysicalJoint
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeCompactMetricReadout
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum C2KerrNativeMixedMeasurement
open C2KerrNativeMeasurementLimit C2KerrNativeRawEnsembleCompactness
open C2KerrNativeJointCompactReadout C2KerrNativeJointRegionalReadout
open C2KerrNativePhysicalRawRegionalJoint C2KerrNativePhysicalProbeFibers
open C2KerrNativeCountablePhysicalAtlas

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev MetricMatrix := C2FiniteMetricReconstruction.Mat
variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- EXACT ordinary source/history and regional operator/test product topology,
matching the accepted P5908 graph; no normalized graph is introduced. -/
local instance globalGraphDataTopology : TopologicalSpace (QuantumGraphData P Mat) :=
  @instTopologicalSpaceProd (SourceData P Mat × HistoryData P Mat) (RegionalHistoryData P Mat)
    (@instTopologicalSpaceProd (SourceData P Mat) (HistoryData P Mat) inferInstance inferInstance)
    inferInstance

section Raw
variable (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
variable (C : (j k : ℕ) → Finset (K j)) (S : ℕ → ℕ)
variable (D : PrefixPackets P a p K C S)
variable (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ)

/-- Underlying raw labels remain the ORIGINAL P5895 observational arrays.
Physical validity is a CLOSED restriction below, not a readout replacement. -/
abbrev GlobalRaw := RawLabels P a p K C S D × NativeRaw P Mat

local instance globalRawTopology : TopologicalSpace (GlobalRaw P Mat a p K C S D) :=
  @instTopologicalSpaceProd (RawLabels P a p K C S D) (NativeRaw P Mat) inferInstance inferInstance

def globalAdmitted (u : ℕ → BulkField P Mat) : Set (GlobalRaw P Mat a p K C S D) :=
  PhysicalRawLocus P a p K C S D δ ×ˢ admitted u

/-- Lossless proof-carrying adapter, used only to CONSUME the atlas's earned
returns. It changes no label and carries no desired metric value or limit. -/
def physicalAtlasOf (g : RawLabels P a p K C S D)
    (hg : g ∈ PhysicalRawLocus P a p K C S D δ) : RawAtlas P a p K C S D δ :=
  fun k j c => ⟨g k j c,hg k j c⟩

theorem physicalAtlasOf_raw_return (g : RawLabels P a p K C S D)
    (hg : g ∈ PhysicalRawLocus P a p K C S D δ) :
    forgetPhysicalAtlas P a p K C S D δ (physicalAtlasOf P a p K C S D δ g hg) = g := rfl

theorem globalAdmitted_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (globalAdmitted P Mat a p K C S D δ u) :=
  (physicalRawLocus_compact P a p K C S D δ).prod (admitted_compact u hu)

theorem globalAdmitted_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed (globalAdmitted P Mat a p K C S D δ u) :=
  (physicalRawLocus_closed P a p K C S D δ).prod (admitted_closed u hu)

theorem globalAdmitted_nonempty (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (h : Nonempty (RawAtlas P a p K C S D δ)) :
    (globalAdmitted P Mat a p K C S D δ u).Nonempty := by
  let g := Classical.choice h
  have hg : forgetPhysicalAtlas P a p K C S D δ g ∈ PhysicalRawLocus P a p K C S D δ := by
    rw [←forgetPhysicalAtlas_range P a p K C S D δ]
    exact ⟨g,rfl⟩
  exact ⟨(forgetPhysicalAtlas P a p K C S D δ g,pairPreparation u 0),
    hg,pairPreparation_admitted u hu 0⟩

/-- BOTH raw coordinates are literal first coordinates. The attached data
are exactly P5908's complete ORIGINAL source/word/full-regional operator and
complex-test arrays, continuous only in their UNNORMALIZED form. -/
def retainGlobal (z : GlobalRaw P Mat a p K C S D) :
    GlobalRaw P Mat a p K C S D × QuantumGraphData P Mat :=
  (z,quantumGraphData P Mat z.2)

theorem retainGlobal_raw_return (z : GlobalRaw P Mat a p K C S D) :
    (retainGlobal P Mat a p K C S D z).1.1 = z.1 ∧
      (retainGlobal P Mat a p K C S D z).1.2 = z.2 := ⟨rfl,rfl⟩

theorem retained_global_graph_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (retainGlobal P Mat a p K C S D '' globalAdmitted P Mat a p K C S D δ u) :=
  (globalAdmitted_compact P Mat a p K C S D δ u hu).image
    (continuous_id.prodMk ((quantumGraphData_continuous P Mat).comp continuous_snd))

/-- OUTPUT closed validity: primitive original physical/preparation admission
and exact unnormalized graph equality. No desired limit is a validity field. -/
def GlobalValid (u : ℕ → BulkField P Mat)
    (z : GlobalRaw P Mat a p K C S D × QuantumGraphData P Mat) : Prop :=
  z.1 ∈ globalAdmitted P Mat a p K C S D δ u ∧ z.2 = quantumGraphData P Mat z.1.2

theorem globalValidity_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed {z | GlobalValid P Mat a p K C S D δ u z} :=
  ((globalAdmitted_closed P Mat a p K C S D δ u hu).preimage continuous_fst).inter
    (isClosed_eq continuous_snd
      ((quantumGraphData_continuous P Mat).comp (continuous_snd.comp continuous_fst)))

end Raw

/-- Actual global comparison. Quantum coordinates are EXACTLY the accepted
jointSample/jointTarget SECOND coordinates, not a new q_Q definition. -/
abbrev GlobalComparison (K : ℕ → Set Coord) := AtlasMetricCarrier K × RegionalCoordinates P Mat
abbrev GlobalPosteriorComparison (K : ℕ → Set Coord) :=
  AtlasMetricCarrier K × ((ℕ → RegionalOperator P Mat) × (ℕ → ℂ))

local instance globalComparisonTopology (K : ℕ → Set Coord) :
    TopologicalSpace (GlobalComparison P Mat K) :=
  @instTopologicalSpaceProd (AtlasMetricCarrier K) (RegionalCoordinates P Mat) inferInstance inferInstance
local instance globalPosteriorComparisonTopology (K : ℕ → Set Coord) :
    TopologicalSpace (GlobalPosteriorComparison P Mat K) :=
  @instTopologicalSpaceProd (AtlasMetricCarrier K) ((ℕ → RegionalOperator P Mat) × (ℕ → ℂ))
    inferInstance inferInstance

def globalSample (K : ℕ → Set Coord) (f : ℕ → ℕ → Coord → MetricMatrix)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ) (k : ℕ) :
    GlobalComparison P Mat K :=
  (atlasCoordinate K (f k),
    (jointSample P Mat (K 0) (fun t => f t 0) v w regions tests S N k).2)

def globalTarget (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) : GlobalComparison P Mat K :=
  (atlasCoordinate K (fun j => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)),
    (jointTarget P Mat (K 0) (C2KerrNativeDensityTransport.coefficientMatrix P (a 0) (p 0))
      v w regions tests).2)

def globalPosteriorSample (K : ℕ → Set Coord) (f : ℕ → ℕ → Coord → MetricMatrix)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) (S N : ℕ → ℕ) (k : ℕ) :
    GlobalPosteriorComparison P Mat K :=
  (atlasCoordinate K (f k),
    (posteriorJointSample P Mat (K 0) (fun t => f t 0) v w regions tests S N k).2)

def globalPosteriorTarget (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat) : GlobalPosteriorComparison P Mat K :=
  (atlasCoordinate K (fun j => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)),
    (posteriorJointTarget P Mat (K 0) (C2KerrNativeDensityTransport.coefficientMatrix P (a 0) (p 0))
      v w regions tests).2)

/-- OUTPUT interface: per-chart accepted full original finite squares, strong
field/full-K observables, regional/raw/posterior/Bayes/zero laws, AND actual
GLOBAL product Tendsto. Only positive outcomes get normalized posterior data. -/
def GlobalMemberReturn (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
    (f : ℕ → ℕ → Coord → MetricMatrix) (v : Ensemble (BulkField P Mat))
    (w : List (Letter P)) (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat)
    (S N : ℕ → ℕ) : Prop :=
  (∀ j, FullRegionalMemberReturn P Mat (a j) (p j) (K j) (fun k => f k j)
    v w regions tests S N) ∧
  Tendsto (globalSample P Mat K f v w regions tests S N) atTop
    (𝓝 (globalTarget P Mat a p K v w regions tests)) ∧
  ((0 < mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude w)) →
    Tendsto (globalPosteriorSample P Mat K f v w regions tests S N) atTop
      (𝓝 (globalPosteriorTarget P Mat a p K v w regions tests)))

/-- Quantum components are literally the accepted regional product law
projected by continuous_snd. Spatial compact-uniform convergence is EARNED in
the native endpoint; here it is consumed to prove the ACTUAL global product. -/
theorem global_product_return
    (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
    (f : ℕ → ℕ → Coord → MetricMatrix)
    (hf : ∀ j, TendstoUniformlyOn (fun k => f k j)
      (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)) atTop (K j))
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (regions : ℕ → Region P) (tests : ℕ → RegionalOperator P Mat)
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    GlobalMemberReturn P Mat a p K f v w regions tests S N := by
  have hr (j : ℕ) := full_regional_member_return P Mat (a j) (p j) (K j) (fun k => f k j)
    (hf j) v w regions tests S hS N hN
  have hg := atlasCoordinate_tendsto K f
    (fun j => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)) hf
  have hq : Tendsto (fun k => (jointSample P Mat (K 0) (fun t => f t 0)
      v w regions tests S N k).2) atTop
      (𝓝 (jointTarget P Mat (K 0) (C2KerrNativeDensityTransport.coefficientMatrix P (a 0) (p 0))
        v w regions tests).2) :=
    (continuous_snd.tendsto _).comp (hr 0).2.2.2.1
  refine ⟨hr,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [globalSample,globalTarget] using hg.prodMk_nhds hq
  · intro hp
    have hpost : Tendsto (fun k => (posteriorJointSample P Mat (K 0) (fun t => f t 0)
        v w regions tests S N k).2) atTop
        (𝓝 (posteriorJointTarget P Mat (K 0)
          (C2KerrNativeDensityTransport.coefficientMatrix P (a 0) (p 0)) v w regions tests).2) :=
      (continuous_snd.tendsto _).comp ((hr 0).2.2.2.2.1 hp).2.1
    simpa (config := {congrConsts := false}) only [globalPosteriorSample,globalPosteriorTarget] using hg.prodMk_nhds hpost

/-- OUTPUT-only final global native positive-family contract. Countable
coverage is DERIVED below, never a primitive input. Original raw labels and
actual quantum amplitudes remain the witness coordinates. -/
def GlobalRealization (u : ℕ → BulkField P Mat) : Prop :=
  ∃ (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord),
    (∀ j, IsCompact (K j)) ∧
    (∀ j, K j ⊆ (allChart P (a j) (p j)).target) ∧
    (∀ x : Attached P, ∃ j, x ∈ allParameter P (a j) (p j) '' K j) ∧
    ∃ (C : (j k : ℕ) → Finset (K j)) (radius : (j k : ℕ) → C j k → ℝ)
      (Ngeom : (j k : ℕ) → C j k → ℕ),
      (∀ j k c, 0 < radius j k c) ∧
      (∀ j k x, x ∈ K j → ∃ c : C j k, dist x c.val.val < radius j k c) ∧
      ∀ B S : ℕ → ℕ, (∀ k, max (max k (masterCutoff K C Ngeom k)) (B k) ≤ S k) →
        ∃ (D : PrefixPackets P a p K C S)
          (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ),
          Tendsto S atTop atTop ∧
          (∀ k j c, k ≤ (D k j c).precision ∧
            ValidPacket P (a j.val) (p j.val) c.val.val (S k) (D k j c) ∧
            ProbeLaw P (a j.val) (p j.val) c.val.val (S k) (D k j c) (δ k j c) (accuracy k) ∧
            WindowLaw P (a j.val) (p j.val) c.val.val (S k) (D k j c) (accuracy k)) ∧
          IsCompact (globalAdmitted P Mat a p K C S D δ u) ∧
          IsClosed (globalAdmitted P Mat a p K C S D δ u) ∧
          (globalAdmitted P Mat a p K C S D δ u).Nonempty ∧
          IsCompact (retainGlobal P Mat a p K C S D '' globalAdmitted P Mat a p K C S D δ u) ∧
          IsClosed {z | GlobalValid P Mat a p K C S D δ u z} ∧
          ∀ (z : GlobalRaw P Mat a p K C S D) (hz : z ∈ globalAdmitted P Mat a p K C S D δ u),
            let g := physicalAtlasOf P a p K C S D δ z.1 hz.1
            GlobalValid P Mat a p K C S D δ u (retainGlobal P Mat a p K C S D z) ∧
            (∀ k j c, k ≤ (reconstructPrefix P a p K C S D δ g k j c).precision ∧
              ValidPacket P (a j.val) (p j.val) c.val.val (S k)
                (reconstructPrefix P a p K C S D δ g k j c) ∧
              ProbeLaw P (a j.val) (p j.val) c.val.val (S k)
                (reconstructPrefix P a p K C S D δ g k j c) (δ k j c) (accuracy k) ∧
              WindowLaw P (a j.val) (p j.val) c.val.val (S k)
                (reconstructPrefix P a p K C S D δ g k j c) (accuracy k)) ∧
            (∀ j k, j ≤ k → ∀ x ∈ K j,
              dist (prefixReadout P a p K C S D δ radius g j k x)
                (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j) x) < 2 * accuracy k) ∧
            (∀ j, TendstoUniformlyOn (fun k => prefixReadout P a p K C S D δ radius g j k)
              (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)) atTop (K j)) ∧
            (∀ (j : ℕ) (r c : Fin 4), TendstoUniformlyOn
              (fun k x => prefixReadout P a p K C S D δ radius g j k x r c)
              (fun x => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j) x r c) atTop (K j)) ∧
            ∀ (w : List (Letter P)) (regions : ℕ → Region P)
              (tests : ℕ → RegionalOperator P Mat) (N : ℕ → ℕ), Tendsto N atTop atTop →
              GlobalMemberReturn P Mat a p K
                (fun k j => prefixReadout P a p K C S D δ radius g j k)
                (asEnsemble z.2 hz.2.2) w regions tests S N

/-- MAIN actual full-native global positive-family construction. ONLY P,
finite material structure and prescribed COMPLEX unit preparation directions
are inputs. All chart coverage, finite cutoffs, original physical packets,
raw compactness/nonemptiness/closed graph and joint GLOBAL returns are earned.
Quantum convergence is memberwise, with independent cofinal N and honest
positive guards. This is not an original C2 promotion or foreclosure. -/
theorem native_global_physical_joint (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    GlobalRealization P Mat u := by
  obtain ⟨a,p,K,hK,hsub,hcover,hreal⟩ := native_covering_countable_physical_atlas P
  obtain ⟨C,radius,Ngeom,hrad,hcov,hflex⟩ := hreal
  refine ⟨a,p,K,hK,hsub,hcover,C,radius,Ngeom,hrad,hcov,?_⟩
  intro B S hdom
  obtain ⟨D,δ,hS,hanchor,hcompact,hnonempty,hlocus,hclosed,hall⟩ := hflex B S hdom
  refine ⟨D,δ,hS,hanchor,
    globalAdmitted_compact P Mat a p K C S D δ u hu,
    globalAdmitted_closed P Mat a p K C S D δ u hu,
    globalAdmitted_nonempty P Mat a p K C S D δ u hu hnonempty,
    retained_global_graph_compact P Mat a p K C S D δ u hu,
    globalValidity_closed P Mat a p K C S D δ u hu,?_⟩
  intro z hz
  let g := physicalAtlasOf P a p K C S D δ z.1 hz.1
  have hg := hall g
  refine ⟨⟨hz,rfl⟩,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_⟩
  intro w regions tests N hN
  exact global_product_return P Mat a p K
    (fun k j => prefixReadout P a p K C S D δ radius g j k) hg.2.2.1
    (asEnsemble z.2 hz.2.2) w regions tests S hS N hN

end SixBirdsQGGR.Continuum.C2KerrNativeGlobalPhysicalJoint
