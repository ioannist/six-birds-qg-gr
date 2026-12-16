import SixBirdsQGGR.Continuum.KerrNativeJointCompactReadout
import SixBirdsQGGR.Continuum.KerrNativeRawEnsembleCompactness
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

/-!
P5864. Original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED, UNACCEPTED.
The RawEnsembleCompactness import is the FROZEN SOURCE-ONLY P5857, NOT an
accepted canonical owner. Root must provide/qualify that exact source.

For each actual original packet D, freeze its precision/window/denominator;
vary its complete finite original left/right label arrays while preserving
EVERY active original signedQueryBool. This finite observational fiber is
compact in its inherited finite discrete topology. Decoder equality is earned
from actual finite data, separately from lawfulness and quantitative accuracy.
The countable product retains raw labels, not merely decoded metric matrices.

Native quantifier order: C/radius/Ngeom BEFORE B,S; fresh original D AT S;
only THEN freeze D's metadata and quantify all raw fiber members. No packet
metadata uniformity across S. Combine this scoped component with P5857's
dyadic original raw ensemble preparation locus. Both raw coordinates remain
first coordinates of the closed finite SOURCE/UNNORMALIZED-HISTORY graph.
No unrestricted ValidPacket/full-family/physical-admission compactness, full
alphabet, normalized zero-outcome continuity or original C2 closure follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrNativeRawJointWitness
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeCompactMetricReadout C2KerrNativeJointCompactReadout
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum C2KerrNativeMixedMeasurement
open C2KerrNativeMeasurementLimit C2KerrNativeRawEnsembleCompactness

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev MetricMatrix := C2FiniteMetricReconstruction.Mat

variable (P : Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

section Packet
variable (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)

/-- Complete original finite label arrays. The topology is the EXISTING
finite-product/subtype topology of actual native sampled sites. -/
abbrev LabelArrays :=
  (Fin (D.precision + 1) → C2KerrNativeSampling.PatchSample P a p u n) ×
    (Fin (D.precision + 1) → C2KerrNativeSampling.PatchSample P a p u n)

/-- Every active finite observation is the ACTUAL original order-comparison
Bool; no metric-error predicate, native sign target or returned limit. -/
def SameObservations (v : LabelArrays P a p u n D) : Prop :=
  ∀ m : Fin (D.precision + 1),
    C2KerrNativeSignedQuerySamples.signedQueryBool P a p u n (v.1 m) (v.2 m) =
      C2KerrNativeSignedQuerySamples.signedQueryBool P a p u n (D.left m) (D.right m)

abbrev Fiber := {v : LabelArrays P a p u n D // SameObservations P a p u n D v}

instance labelArraysDiscrete : DiscreteTopology (LabelArrays P a p u n D) := inferInstance
instance fiberFinite : Fintype (Fiber P a p u n D) := Fintype.ofFinite _
instance fiberDiscrete : DiscreteTopology (Fiber P a p u n D) := inferInstance
instance fiberCompact : CompactSpace (Fiber P a p u n D) := inferInstance

theorem observations_closed :
    IsClosed {v : LabelArrays P a p u n D | SameObservations P a p u n D v} :=
  isClosed_discrete _

def originalFiber : Fiber P a p u n D := ⟨(D.left, D.right), fun _ => rfl⟩
instance fiberNonempty : Nonempty (Fiber P a p u n D) := ⟨originalFiber P a p u n D⟩

/-- Reconstruction has literally all FIVE original fields, not only a decoder. -/
def reconstruct (v : LabelArrays P a p u n D) : FinitePacket P a p u n where
  precision := D.precision
  left := v.1
  right := v.2
  region := D.region
  denominator := D.denominator

theorem reconstruct_metadata (v : LabelArrays P a p u n D) :
    (reconstruct P a p u n D v).precision = D.precision ∧
    (reconstruct P a p u n D v).region = D.region ∧
    (reconstruct P a p u n D v).denominator = D.denominator := ⟨rfl, rfl, rfl⟩

theorem reconstruct_labels (v : LabelArrays P a p u n D) :
    (reconstruct P a p u n D v).left = v.1 ∧
    (reconstruct P a p u n D v).right = v.2 := ⟨rfl, rfl⟩

/-- Metadata lawfulness transfers even WITHOUT observational equality.
It says nothing about any desired metric accuracy. -/
theorem reconstruct_valid (hD : ValidPacket P a p u n D)
    (v : LabelArrays P a p u n D) :
    ValidPacket P a p u n (reconstruct P a p u n D v) := by
  exact hD

theorem reconstruct_bits (v : Fiber P a p u n D) :
    packetBits P a p u n (reconstruct P a p u n D v.val) = packetBits P a p u n D := by
  funext r m
  exact v.property (finiteIndex D.precision m)

/-- Actual finite-data candidate law, INCLUDING its fallback branch, earns
the exact matrix identity. No continuity/metric-limit premise is supplied. -/
theorem reconstruct_matrix (v : Fiber P a p u n D) :
    packetMatrix P a p u n (reconstruct P a p u n D v.val) = packetMatrix P a p u n D := by
  have hc := C2FiniteMetricReconstruction.candidate_finite_data
    C2FiniteMetricReconstruction.fixedProbes C2FiniteMetricReconstruction.fixedProbes
    (packetBits P a p u n (reconstruct P a p u n D v.val))
    (packetBits P a p u n D) D.precision 0 0 (fun _ _ => rfl)
    (fun m _ => congrFun (congrFun (reconstruct_bits P a p u n D v) 0) m)
  change C2FiniteMetricReconstruction.rescale
    (C2KerrNativeRegionMass.selectedMass P n D.region / D.denominator)
    (C2FiniteMetricReconstruction.candidate C2FiniteMetricReconstruction.fixedProbes
      (packetBits P a p u n (reconstruct P a p u n D v.val)) D.precision 0) = _
  rw [hc]
  rfl

/-- Extract all actual labels from any packet with the same precision.
The casts carry equality proofs only; no original label is replaced. -/
def packetArrays (E : FinitePacket P a p u n) (h : E.precision = D.precision) :
    LabelArrays P a p u n D :=
  (fun m => E.left (Fin.cast (congrArg (fun q : ℕ => q + 1) h.symm) m),
   fun m => E.right (Fin.cast (congrArg (fun q : ℕ => q + 1) h.symm) m))

theorem packetArrays_reconstruct (v : LabelArrays P a p u n D) :
    packetArrays P a p u n D (reconstruct P a p u n D v) rfl = v := by
  apply Prod.ext <;> funext m <;> rfl

theorem reconstruct_packetArrays (E : FinitePacket P a p u n)
    (hprecision : E.precision = D.precision) (hregion : E.region = D.region)
    (hdenominator : E.denominator = D.denominator) :
    reconstruct P a p u n D (packetArrays P a p u n D E hprecision) = E := by
  cases D
  cases E
  cases hprecision
  cases hregion
  cases hdenominator
  rfl

/-- Independently specified original-packet observational fiber. -/
def OriginalFiberPredicate (E : FinitePacket P a p u n) : Prop :=
  ∃ h : E.precision = D.precision,
    E.region = D.region ∧ E.denominator = D.denominator ∧
      SameObservations P a p u n D (packetArrays P a p u n D E h)

abbrev OriginalFiber := {E : FinitePacket P a p u n // OriginalFiberPredicate P a p u n D E}

def toOriginalFiber (v : Fiber P a p u n D) : OriginalFiber P a p u n D :=
  ⟨reconstruct P a p u n D v.val, rfl, rfl, rfl, by
    simpa (config := {congrConsts := false}) only [packetArrays_reconstruct] using v.property⟩

def fromOriginalFiber (E : OriginalFiber P a p u n D) : Fiber P a p u n D :=
  ⟨packetArrays P a p u n D E.val E.property.choose, E.property.choose_spec.2.2⟩

/-- Exact lossless adapter to literal ORIGINAL packets with fixed metadata.
The finite topology is on original raw labels, not decoded matrices. -/
def originalFiberEquiv : Fiber P a p u n D ≃ OriginalFiber P a p u n D where
  toFun := toOriginalFiber P a p u n D
  invFun := fromOriginalFiber P a p u n D
  left_inv v := by
    apply Subtype.ext
    exact packetArrays_reconstruct P a p u n D v.val
  right_inv E := by
    apply Subtype.ext
    exact reconstruct_packetArrays P a p u n D E.val E.property.choose
      E.property.choose_spec.1 E.property.choose_spec.2.1

end Packet

section Geometry
variable {Kset : Set Coord} (C : ℕ → Finset Kset) (S : ℕ → ℕ)
variable (D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k))

/-- Countable product of actual finite observational fibers. The topology
is the full dependent product, not discrete and not a decoded-readout quotient. -/
abbrev GeometryRaw := (k : ℕ) → (c : C k) → Fiber P a p c.val.val (S k) (D k c)

instance geometryCompact : CompactSpace (GeometryRaw P a p C S D) := inferInstance
instance geometryNonempty : Nonempty (GeometryRaw P a p C S D) :=
  ⟨fun k c => originalFiber P a p c.val.val (S k) (D k c)⟩

def reconstructGeometry (g : GeometryRaw P a p C S D) :
    (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k) :=
  fun k c => reconstruct P a p c.val.val (S k) (D k c) (g k c).val

/-- Product of the explicit lossless original-packet adapters. -/
def geometryOriginalEquiv : GeometryRaw P a p C S D ≃
    ((k : ℕ) → (c : C k) → OriginalFiber P a p c.val.val (S k) (D k c)) where
  toFun g k c := originalFiberEquiv P a p c.val.val (S k) (D k c) (g k c)
  invFun e k c := (originalFiberEquiv P a p c.val.val (S k) (D k c)).symm (e k c)
  left_inv g := by
    funext k c
    exact (originalFiberEquiv P a p c.val.val (S k) (D k c)).left_inv (g k c)
  right_inv e := by
    funext k c
    exact (originalFiberEquiv P a p c.val.val (S k) (D k c)).right_inv (e k c)

theorem geometry_valid (hD : ∀ k c, ValidPacket P a p c.val.val (S k) (D k c))
    (g : GeometryRaw P a p C S D) :
    ∀ k c, ValidPacket P a p c.val.val (S k) (reconstructGeometry P a p C S D g k c) :=
  fun k c => reconstruct_valid P a p c.val.val (S k) (D k c) (hD k c) (g k c).val

theorem geometry_packet_matrix (g : GeometryRaw P a p C S D) (k : ℕ) (c : C k) :
    packetMatrix P a p c.val.val (S k) (reconstructGeometry P a p C S D g k c) =
      packetMatrix P a p c.val.val (S k) (D k c) :=
  reconstruct_matrix P a p c.val.val (S k) (D k c) (g k c)

theorem geometry_readout_eq (radius : (k : ℕ) → C k → ℝ)
    (g : GeometryRaw P a p C S D) (k : ℕ) :
    compactReadout P a p Kset (C k) (radius k) (S k)
        (reconstructGeometry P a p C S D g k) =
      compactReadout P a p Kset (C k) (radius k) (S k) (D k) := by
  funext x
  unfold compactReadout
  split_ifs with h
  · exact geometry_packet_matrix P a p C S D g k h.choose
  · rfl

end Geometry

/-- Native applicability has NO metric-limit/correct-packet INPUT.
Earn actual C/radius/Ngeom first, then EVERY B,S, then fresh D at S, THEN
all members of the genuinely compact original raw observational product.
ValidPacket transfer and quantitative accuracy remain distinct conclusions. -/
theorem native_raw_geometric_component
    (Kset : Set Coord) (hK : IsCompact Kset)
    (hsub : Kset ⊆ (allChart P a p).target) :
    ∃ (C : ℕ → Finset Kset) (radius : (k : ℕ) → C k → ℝ) (Ngeom : ℕ → ℕ),
      (∀ k c, 0 < radius k c) ∧
      (∀ k x, x ∈ Kset → ∃ c : C k, dist x c.val.val < radius k c) ∧
      ∀ B S : ℕ → ℕ, (∀ k, max (max k (Ngeom k)) (B k) ≤ S k) →
        ∃ D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k),
          Tendsto S atTop atTop ∧
          (∀ k c, ValidPacket P a p c.val.val (S k) (D k c)) ∧
          CompactSpace (GeometryRaw P a p C S D) ∧ Nonempty (GeometryRaw P a p C S D) ∧
          ∀ g : GeometryRaw P a p C S D,
            (∀ k c, ValidPacket P a p c.val.val (S k) (reconstructGeometry P a p C S D g k c)) ∧
            (∀ k x, x ∈ Kset →
              dist (compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D g k) x)
                (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2/((k : ℝ)+1)) ∧
            TendstoUniformlyOn
              (fun k => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D g k))
              (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset ∧
            (∀ r c : Fin 4, TendstoUniformlyOn
              (fun k x => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D g k) x r c)
              (fun x => C2KerrNativeDensityTransport.coefficientMatrix P a p x r c) atTop Kset) := by
  obtain ⟨C,radius,Ngeom,hrad,hcover,hflex⟩ :=
    compact_metric_for_every_dominating_stage P a p Kset hK hsub
  refine ⟨C,radius,Ngeom,hrad,hcover,?_⟩
  intro B S hS
  obtain ⟨D,hcofinal,hvalid,herror,huniform,hcoeff⟩ := hflex B S hS
  refine ⟨D,hcofinal,hvalid,inferInstance,inferInstance,?_⟩
  intro g
  have heq (k : ℕ) := geometry_readout_eq P a p C S D radius g k
  refine ⟨geometry_valid P a p C S D hvalid g,?_,?_,?_⟩
  · intro k x hx
    rw [heq k]
    exact herror k x hx
  · simpa (config := {congrConsts := false}) only [heq] using huniform
  · intro r c
    simpa (config := {congrConsts := false}) only [heq] using hcoeff r c

section Joint
variable (Mat : Type) [Fintype Mat] [DecidableEq Mat]
variable {Kset : Set Coord} (C : ℕ → Finset Kset) (S : ℕ → ℕ)
variable (D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k))

abbrev JointAmbient := GeometryRaw P a p C S D × NativeRaw P Mat
abbrev QuantumData := SourceData P Mat × HistoryData P Mat

/-- A scoped product of ACTUAL original packet fibers and the P5857 raw
preparation locus. This is not unrestricted geometry/quantum admission. -/
def jointAdmitted (u : ℕ → BulkField P Mat) : Set (JointAmbient P a p Mat C S D) :=
  Set.univ ×ˢ admitted u

theorem jointAdmitted_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (jointAdmitted P a p Mat C S D u) :=
  isCompact_univ.prod (admitted_compact u hu)

theorem jointAdmitted_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed (jointAdmitted P a p Mat C S D u) :=
  isClosed_univ.prod (admitted_closed u hu)

def jointQuantumData (z : JointAmbient P a p Mat C S D) : QuantumData P Mat :=
  (sources P Mat z.2, histories P Mat z.2)

theorem jointQuantumData_continuous : Continuous (jointQuantumData P a p Mat C S D) :=
  ((sources_continuous P Mat).comp continuous_snd).prodMk
    ((histories_continuous P Mat).comp continuous_snd)

/-- Retain BOTH raw components as first coordinates. The second coordinate
is the full original unnormalized finite source/history array, not readout-only. -/
def retain (z : JointAmbient P a p Mat C S D) :
    JointAmbient P a p Mat C S D × QuantumData P Mat :=
  (z, jointQuantumData P a p Mat C S D z)

theorem retain_raw_return (z : JointAmbient P a p Mat C S D) :
    (retain P a p Mat C S D z).1.1 = z.1 ∧
      (retain P a p Mat C S D z).1.2 = z.2 := ⟨rfl,rfl⟩

theorem retain_continuous : Continuous (retain P a p Mat C S D) :=
  continuous_id.prodMk (jointQuantumData_continuous P a p Mat C S D)

theorem retained_joint_graph_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact (retain P a p Mat C S D '' jointAdmitted P a p Mat C S D u) :=
  (jointAdmitted_compact P a p Mat C S D u hu).image (retain_continuous P a p Mat C S D)

/-- Explicit scoped admission plus exact finite raw-history graph validity.
No physical admission, normalized zero-outcome or target continuity field. -/
def JointValid (u : ℕ → BulkField P Mat)
    (z : JointAmbient P a p Mat C S D × QuantumData P Mat) : Prop :=
  z.1 ∈ jointAdmitted P a p Mat C S D u ∧
    z.2 = jointQuantumData P a p Mat C S D z.1

theorem jointValidity_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed {z | JointValid P a p Mat C S D u z} :=
  ((jointAdmitted_closed P a p Mat C S D u hu).preimage continuous_fst).inter
    (isClosed_eq continuous_snd ((jointQuantumData_continuous P a p Mat C S D).comp continuous_fst))

theorem retained_joint_valid (u : ℕ → BulkField P Mat)
    (z : JointAmbient P a p Mat C S D) (hz : z ∈ jointAdmitted P a p Mat C S D u) :
    JointValid P a p Mat C S D u (retain P a p Mat C S D z) := ⟨hz,rfl⟩

/-- Earn a nonempty, infinite quantum component on any independently supplied
unit complex bulk directions. No product-state or all-phase-family claim. -/
theorem jointAdmitted_nonempty (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    (jointAdmitted P a p Mat C S D u).Nonempty := by
  let g : GeometryRaw P a p C S D := fun k c => originalFiber P a p c.val.val (S k) (D k c)
  exact ⟨(g, pairPreparation u 0), Set.mem_univ _, pairPreparation_admitted u hu 0⟩

/-- Small exact same-stage consumer of ACCEPTED full-K return. Original
regional q_Q/full-family closure is still separate. The predicate is OUTPUT.
Geometry readout returns come from native_raw_geometric_component, not an input
metric limit. Quantum member is the actual original normalized Ensemble. -/
theorem joint_member_same_stage_fullK
    (hS : Tendsto S atTop atTop) (u : ℕ → BulkField P Mat)
    (z : JointAmbient P a p Mat C S D) (hz : z ∈ jointAdmitted P a p Mat C S D u)
    (w : List (Letter P)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    FullKReadoutReturn P Mat (asEnsemble z.2 hz.2.2) w S N :=
  same_stage_fullK_quantum P Mat (asEnsemble z.2 hz.2.2) w S hS N hN

end Joint

/-- Actual native instance composing the independently proved raw compact
components with earned SAME-S packet accuracy. The ONLY mathematical inputs
are native chart compactness and independent quantum preparation directions.
All compactness/closed-validity/metric-return assertions below are OUTPUTS.
This remains a scoped component, not full physical original admission. -/
theorem native_raw_joint_component (Mat : Type) [Fintype Mat] [DecidableEq Mat]
    (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (Kset : Set Coord) (hK : IsCompact Kset)
    (hsub : Kset ⊆ (allChart P a p).target) :
    ∃ (C : ℕ → Finset Kset) (radius : (k : ℕ) → C k → ℝ) (Ngeom : ℕ → ℕ),
      (∀ k c, 0 < radius k c) ∧
      (∀ k x, x ∈ Kset → ∃ c : C k, dist x c.val.val < radius k c) ∧
      ∀ B S : ℕ → ℕ, (∀ k, max (max k (Ngeom k)) (B k) ≤ S k) →
        ∃ D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k),
          Tendsto S atTop atTop ∧
          (∀ k c, ValidPacket P a p c.val.val (S k) (D k c)) ∧
          IsCompact (jointAdmitted P a p Mat C S D u) ∧
          (jointAdmitted P a p Mat C S D u).Nonempty ∧
          IsCompact (retain P a p Mat C S D '' jointAdmitted P a p Mat C S D u) ∧
          IsClosed {z | JointValid P a p Mat C S D u z} ∧
          ∀ z ∈ jointAdmitted P a p Mat C S D u,
            (∀ k x, x ∈ Kset →
              dist (compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k) x)
                (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2/((k : ℝ)+1)) ∧
            TendstoUniformlyOn
              (fun k => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k))
              (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset ∧
            (∀ r c : Fin 4, TendstoUniformlyOn
              (fun k x => compactReadout P a p Kset (C k) (radius k) (S k)
                (reconstructGeometry P a p C S D z.1 k) x r c)
              (fun x => C2KerrNativeDensityTransport.coefficientMatrix P a p x r c) atTop Kset) := by
  obtain ⟨C,radius,Ngeom,hrad,hcover,hflex⟩ :=
    native_raw_geometric_component P a p Kset hK hsub
  refine ⟨C,radius,Ngeom,hrad,hcover,?_⟩
  intro B S hS
  obtain ⟨D,hcofinal,hvalid,_,_,hall⟩ := hflex B S hS
  refine ⟨D,hcofinal,hvalid,jointAdmitted_compact P a p Mat C S D u hu,
    jointAdmitted_nonempty P a p Mat C S D u hu,
    retained_joint_graph_compact P a p Mat C S D u hu,
    jointValidity_closed P a p Mat C S D u hu,?_⟩
  intro z hz
  exact (hall z.1).2

end SixBirdsQGGR.Continuum.C2KerrNativeRawJointWitness
