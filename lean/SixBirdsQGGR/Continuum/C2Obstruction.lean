import Lean.Util.CollectAxioms
import Lean.Util.CollectAxioms
import Mathlib
import SixBirdsQGGR.Continuum.KerrNativeGlobalPhysicalJoint
import SixBirdsQGGR.Continuum.KerrNativeQuantumEscape


/-!
P6017 ORIGINAL V2.C2.NEGATIVE. SOURCE ONLY; root owns checking.
The accepted C1 ghost-limit mechanism, generalized ONLY from normed payloads
to topological payloads so it applies to the actual C2 raw product topology.
This is an analytic certificate, not a finite decision procedure. Neither
noncompactness, no-positive-return nor soundness is a certificate field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Topology

namespace SixBirdsQGGR.Continuum.C2Obstruction

/-- Original admissions and full payload, fixed before any representation or
certificate. In particular no positivity/strength filter is added here. -/
structure Family (Embedding Payload : Type*) where
  admissible : Set Embedding
  Source : Embedding → Type*
  sourceValid : ∀ e, Source e → Prop
  payload : ∀ e, Source e → Payload

variable {Embedding Payload : Type*} [TopologicalSpace Payload]
  (F : Family Embedding Payload)

def Allowed (e : Embedding) : Set Payload :=
  {p | ∃ x : F.Source e, F.sourceValid e x ∧ F.payload e x = p}

variable {W : Type*} [TopologicalSpace W]

def ReturnValid (e : Embedding) (accepted : Set W) (ret : W → Payload) : Prop :=
  ∀ w ∈ accepted, ret w ∈ Allowed F e

def ReturnCovers (e : Embedding) (accepted : Set W) (ret : W → Payload) : Prop :=
  ∀ x : F.Source e, F.sourceValid e x → ∃ w ∈ accepted, ret w = F.payload e x

/-- Coverage is the original full source class, not a selected sequence. -/
theorem return_image_eq_allowed (e : Embedding) (accepted : Set W) (ret : W → Payload)
    (hv : ReturnValid F e accepted ret) (hc : ReturnCovers F e accepted ret) :
    ret '' accepted = Allowed F e := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hv w hw
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,he⟩ := hc x hx
    exact ⟨w,hw,he⟩

def CompactExactReturn (e : Embedding) (accepted : Set W) (ret : W → Payload) : Prop :=
  IsCompact accepted ∧ ContinuousOn ret accepted ∧
    ReturnValid F e accepted ret ∧ ReturnCovers F e accepted ret

theorem compact_return_allowed_compact (e : Embedding) (accepted : Set W)
    (ret : W → Payload) (h : CompactExactReturn F e accepted ret) :
    IsCompact (Allowed F e) := by
  have hi := h.1.image_of_continuousOn h.2.1
  rw [return_image_eq_allowed F e accepted ret h.2.2.1 h.2.2.2] at hi
  exact hi

variable (B : Type*) [TopologicalSpace B] [T2Space B]

/-- Data indexed over EVERY admitted embedding. A sequence's nonexistence
does not silently remove an empty or weak admitted member. -/
structure GhostCertificate where
  probe : {e : Embedding // e ∈ F.admissible} → Payload → B
  sequence : ∀ e : {e : Embedding // e ∈ F.admissible}, ℕ → F.Source e.val
  ghost : {e : Embedding // e ∈ F.admissible} → B

variable {B}

def Accepted (c : GhostCertificate F B) : Prop :=
  ∀ e : {e : Embedding // e ∈ F.admissible},
    Continuous (c.probe e) ∧
    (∀ n, F.sourceValid e.val (c.sequence e n)) ∧
    Tendsto (fun n => c.probe e (F.payload e.val (c.sequence e n))) atTop (𝓝 (c.ghost e)) ∧
    c.ghost e ∉ c.probe e '' Allowed F e.val

/-- The independent law is closedness of compact subsets of a Hausdorff
probe space and preservation of a closed set under a convergent sequence. -/
theorem accepted_no_compact_exact_return (c : GhostCertificate F B)
    (hc : Accepted F c) (e : {e : Embedding // e ∈ F.admissible})
    (accepted : Set W) (ret : W → Payload) :
    ¬ CompactExactReturn F e.val accepted ret := by
  intro hret
  have hclosed : IsClosed (c.probe e '' Allowed F e.val) :=
    ((compact_return_allowed_compact F e.val accepted ret hret).image (hc e).1).isClosed
  apply (hc e).2.2.2
  apply hclosed.mem_of_tendsto (hc e).2.2.1
  exact Eventually.of_forall (fun n =>
    ⟨F.payload e.val (c.sequence e n), ⟨c.sequence e n,(hc e).2.1 n,rfl⟩,rfl⟩)

/-- Same-family/same-original-payload lawful positive refutation. -/
theorem positive_witness_refutes_certificate (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible) (accepted : Set W)
    (ret : W → Payload) (hret : CompactExactReturn F e accepted ret) : ¬ Accepted F c :=
  fun hc => accepted_no_compact_exact_return F c hc ⟨e,he⟩ accepted ret hret

/-- Empty admission makes acceptance vacuous; it is not physical evidence. -/
theorem accepted_empty_family (c : GhostCertificate F B)
    (hempty : F.admissible = ∅) : Accepted F c := by
  intro e
  have he : e.val ∈ (∅ : Set Embedding) := hempty ▸ e.property
  exact False.elim he

def empty_family_certificate (hempty : F.admissible = ∅) : GhostCertificate F B where
  probe e := False.elim (show False from by
    simpa only [hempty,mem_empty_iff_false] using e.property)
  sequence e := False.elim (show False from by
    simpa only [hempty,mem_empty_iff_false] using e.property)
  ghost e := False.elim (show False from by
    simpa only [hempty,mem_empty_iff_false] using e.property)

/-- An admitted embedding with no valid source is retained in the index;
the certificate cannot supply the required valid sequence there. -/
theorem empty_valid_source_refutes_acceptance (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible)
    (hempty : ∀ x : F.Source e, ¬ F.sourceValid e x) : ¬ Accepted F c := by
  intro hc
  exact hempty (c.sequence ⟨e,he⟩ 0) ((hc ⟨e,he⟩).2.1 0)

/-- Exactly one allowed payload, however weak, has a lawful compact return. -/
theorem singleton_allowed_positive_return (e : Embedding) (p : Payload)
    (hallowed : Allowed F e = {p}) :
    CompactExactReturn F e (Set.univ : Set Unit) (fun _ => p) := by
  refine ⟨isCompact_univ,continuous_const.continuousOn,?_,?_⟩
  · intro w hw
    rw [hallowed]
    exact mem_singleton p
  · intro x hx
    have hp : F.payload e x ∈ Allowed F e := ⟨x,hx,rfl⟩
    rw [hallowed] at hp
    exact ⟨(),mem_univ (),(mem_singleton_iff.mp hp).symm⟩

theorem zero_allowed_refutes_certificate [Zero Payload] (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible) (hallowed : Allowed F e = {0}) :
    ¬ Accepted F c :=
  positive_witness_refutes_certificate F c e he Set.univ (fun _ : Unit => 0)
    (singleton_allowed_positive_return F e 0 hallowed)

/-- A compact weak projection supplies no full-payload coverage law. -/
theorem constant_projection_compact (s : Set Payload) (b : B) :
    IsCompact ((fun _ : Payload => b) '' s) := by
  have hf : ((fun _ : Payload => b) '' s).Finite :=
    (finite_singleton b).subset (by rintro y ⟨x,hx,rfl⟩; exact mem_singleton b)
  exact hf.isCompact

end SixBirdsQGGR.Continuum.C2Obstruction

/- Root-owned checking must inspect these exported theorem axioms. -/
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.return_image_eq_allowed
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.compact_return_allowed_compact
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.accepted_no_compact_exact_return
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.positive_witness_refutes_certificate
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.accepted_empty_family
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.empty_valid_source_refutes_acceptance
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.singleton_allowed_positive_return
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.zero_allowed_refutes_certificate
#print axioms SixBirdsQGGR.Continuum.C2Obstruction.constant_projection_compact

end


/-!
P6017 ORIGINAL V2.C2.NEGATIVE. SOURCE ONLY; root owns checking.
Actual original raw graph, full admission coverage, and a matching positive
refutation. The last theorem earns the SAME frozen data's physical joint
return from the accepted Kerr construction. No quantum return is inferred
from raw compactness. No evaporating/Kruskal/global-family foreclosure.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Manifold ENNReal
open scoped Matrix.Norms.Elementwise UniformConvergence

namespace SixBirdsQGGR.Continuum.C2KerrOriginalObstruction
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeCompactMetricReadout
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum C2KerrNativeMixedMeasurement
open C2KerrNativeMeasurementLimit C2KerrNativeRawEnsembleCompactness
open C2KerrNativeJointCompactReadout C2KerrNativeJointRegionalReadout
open C2KerrNativePhysicalRawRegionalJoint C2KerrNativePhysicalProbeFibers
open C2KerrNativeCountablePhysicalAtlas C2KerrNativeGlobalPhysicalJoint

abbrev Coord := C2FiniteMetricReconstruction.Coord
variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance graphDataTopology : TopologicalSpace (QuantumGraphData P Mat) :=
  @instTopologicalSpaceProd (SourceData P Mat × HistoryData P Mat) (RegionalHistoryData P Mat)
    (@instTopologicalSpaceProd (SourceData P Mat) (HistoryData P Mat) inferInstance inferInstance)
    inferInstance

/-- The accepted escape theorem's literal original finite densities and
strong full-K operator norm. This enlarged family has no compact container;
no assertion identifies it with any fixed compact admission family below. -/
def OriginalFiniteEscape : Prop :=
  ∃ (S : ℕ → ℕ) (ρ : (n : ℕ) → Density (Source P Mat (S n))),
    Tendsto S atTop atTop ∧
    ∀ L : Set (C2KerrNativeCellQuantum.K P Mat →L[ℂ] C2KerrNativeCellQuantum.K P Mat),
      IsCompact L → ¬ ∀ n,
        FiniteOperator.lift (fieldIsometry P Mat (S n)) (ρ n).matrix ∈ L

theorem actual_original_finite_escape (mleft mright : Mat) : OriginalFiniteEscape P Mat := by
  obtain ⟨S,ρ,hS,hrest⟩ :=
    C2KerrNativeQuantumEscape.exists_original_finite_escaping_family P Mat mleft mright
  exact ⟨S,ρ,hS,hrest.2.2.2⟩

section Frozen
variable (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
variable (C : (j k : ℕ) → Finset (K j)) (S : ℕ → ℕ)
variable (D : PrefixPackets P a p K C S)
variable (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ)
variable (u : ℕ → BulkField P Mat)

/-- Full original payload: geometric raw arrays, original quantum preparation,
and EVERY finite unnormalized source/history/regional operator/test array.
Keeping the raw factors makes this lossless before physical decoding. -/
abbrev OriginalPayload := GlobalRaw P Mat a p K C S D × QuantumGraphData P Mat

/-- A frozen embedding choice; ALL of its originally admitted raw sources
remain. The sole index records this scoped choice, not all Kerr embeddings. -/
def originalFamily : C2Obstruction.Family Unit (OriginalPayload P Mat a p K C S D) where
  admissible := Set.univ
  Source := fun _ => GlobalRaw P Mat a p K C S D
  sourceValid := fun _ z => z ∈ globalAdmitted P Mat a p K C S D δ u
  payload := fun _ z => retainGlobal P Mat a p K C S D z

/-- Exact equality of BOTH full raw parents and complete original quantum
arrays. A single finite word/test or a geometric marginal is insufficient. -/
theorem original_payload_eq_iff (x y : OriginalPayload P Mat a p K C S D) :
    x = y ↔ x.1.1 = y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hg,hq,hdata⟩
    exact Prod.ext (Prod.ext hg hq) hdata

theorem allowed_eq_original_graph :
    C2Obstruction.Allowed (originalFamily P Mat a p K C S D δ u) () =
      retainGlobal P Mat a p K C S D '' globalAdmitted P Mat a p K C S D δ u := rfl

theorem retain_original_continuous : Continuous (retainGlobal P Mat a p K C S D) :=
  continuous_id.prodMk ((quantumGraphData_continuous P Mat).comp continuous_snd)

/-- Constructed full original source coverage, with identity raw witness.
Its nonemptiness and physical convergence are earned separately below. -/
theorem original_compact_exact_return (hu : ∀ i, ‖u i‖ = 1) :
    C2Obstruction.CompactExactReturn (originalFamily P Mat a p K C S D δ u) ()
      (globalAdmitted P Mat a p K C S D δ u) (retainGlobal P Mat a p K C S D) := by
  refine ⟨globalAdmitted_compact P Mat a p K C S D δ u hu,
    (retain_original_continuous P Mat a p K C S D).continuousOn,?_,?_⟩
  · intro z hz
    exact ⟨z,hz,rfl⟩
  · intro z hz
    exact ⟨z,hz,rfl⟩

variable {B : Type*} [TopologicalSpace B] [T2Space B]

/-- Every accepted ghost certificate on THIS full frozen admission family
would contradict its actual compact continuous original graph return. -/
theorem same_family_positive_refutes_certificate (hu : ∀ i, ‖u i‖ = 1)
    (c : C2Obstruction.GhostCertificate (originalFamily P Mat a p K C S D δ u) B) :
    ¬ C2Obstruction.Accepted (originalFamily P Mat a p K C S D δ u) c :=
  C2Obstruction.positive_witness_refutes_certificate
    (originalFamily P Mat a p K C S D δ u) c () (mem_univ ())
    (globalAdmitted P Mat a p K C S D δ u) (retainGlobal P Mat a p K C S D)
    (original_compact_exact_return P Mat a p K C S D δ u hu)

/-- An arbitrary failed sequence or noncompact alternative representation
does not change the proved same-family refutation. No coverage inference is
made from that failure. This includes the accepted quantum escape control. -/
theorem failed_representation_does_not_foreclose {X : Type*} [TopologicalSpace X]
    (x : ℕ → X) (_hx : ¬ IsCompact (Set.range x)) (hu : ∀ i, ‖u i‖ = 1)
    (c : C2Obstruction.GhostCertificate (originalFamily P Mat a p K C S D δ u) B) :
    ¬ C2Obstruction.Accepted (originalFamily P Mat a p K C S D δ u) c :=
  same_family_positive_refutes_certificate P Mat a p K C S D δ u hu c

/-- Actual accepted escaping ORIGINAL finite q_Q data coexist with refutation
of every certificate on this fixed admitted raw family. Escape is a control,
not a full-family certificate and not a coverage theorem. -/
theorem actual_escape_is_not_a_certificate (mleft mright : Mat)
    (hu : ∀ i, ‖u i‖ = 1)
    (c : C2Obstruction.GhostCertificate (originalFamily P Mat a p K C S D δ u) B) :
    OriginalFiniteEscape P Mat ∧
      ¬ C2Obstruction.Accepted (originalFamily P Mat a p K C S D δ u) c :=
  ⟨actual_original_finite_escape P Mat mleft mright,
    same_family_positive_refutes_certificate P Mat a p K C S D δ u hu c⟩

/-- This is the physical bridge, not an input to the compactness theorem.
Every original admitted member, every fixed word/region/test list, and every
independently cofinal N have the accepted full joint metric/field/observable
return. GlobalMemberReturn retains its positive-posterior and zero guards. -/
def LawfulMemberReturns (radius : (j k : ℕ) → C j k → ℝ) : Prop :=
  ∀ (z : GlobalRaw P Mat a p K C S D)
    (hz : z ∈ globalAdmitted P Mat a p K C S D δ u),
    let g := physicalAtlasOf P a p K C S D δ z.1 hz.1
    ∀ (w : List (Letter P)) (regions : ℕ → Region P)
      (tests : ℕ → RegionalOperator P Mat) (N : ℕ → ℕ), Tendsto N atTop atTop →
      GlobalMemberReturn P Mat a p K
        (fun k j => prefixReadout P a p K C S D δ radius g j k)
        (asEnsemble z.2 hz.2.2) w regions tests S N

end Frozen

/-- A genuine nonempty stationary Kerr instance earns compact exact coverage
AND the same data's physical joint returns before refuting ALL certificates.
There is no desired-limit field or accepted ghost hypothesis. -/
theorem native_original_family_positive_refutation
    (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1)
    (B : Type*) [TopologicalSpace B] [T2Space B] :
    ∃ (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
      (C : (j k : ℕ) → Finset (K j)) (S : ℕ → ℕ)
      (D : PrefixPackets P a p K C S)
      (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ)
      (radius : (j k : ℕ) → C j k → ℝ),
      (∀ x : Attached P, ∃ j, x ∈ allParameter P (a j) (p j) '' K j) ∧
      Tendsto S atTop atTop ∧
      (globalAdmitted P Mat a p K C S D δ u).Nonempty ∧
      IsClosed {z | GlobalValid P Mat a p K C S D δ u z} ∧
      C2Obstruction.CompactExactReturn (originalFamily P Mat a p K C S D δ u) ()
        (globalAdmitted P Mat a p K C S D δ u) (retainGlobal P Mat a p K C S D) ∧
      LawfulMemberReturns P Mat a p K C S D δ u radius ∧
      ∀ c : C2Obstruction.GhostCertificate (originalFamily P Mat a p K C S D δ u) B,
        ¬ C2Obstruction.Accepted (originalFamily P Mat a p K C S D δ u) c := by
  obtain ⟨a,p,K,hK,hsub,hcover,C,radius,Ngeom,hrad,hcov,hflex⟩ :=
    native_global_physical_joint P Mat u hu
  let S : ℕ → ℕ := fun k => max (max k (masterCutoff K C Ngeom k)) 0
  obtain ⟨D,δ,hS,hanchor,hcompact,hclosed,hnonempty,hgraph,hvalid,hall⟩ :=
    hflex (fun _ => 0) S (fun _ => le_rfl)
  refine ⟨a,p,K,C,S,D,δ,radius,hcover,hS,hnonempty,hvalid,
    original_compact_exact_return P Mat a p K C S D δ u hu,?_,?_⟩
  · intro z hz
    exact (hall z hz).2.2.2.2.2
  · intro c
    exact same_family_positive_refutes_certificate P Mat a p K C S D δ u hu c

end SixBirdsQGGR.Continuum.C2KerrOriginalObstruction

/- Root-owned checking must inspect these exported theorem axioms. -/
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.actual_original_finite_escape
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.original_payload_eq_iff
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.allowed_eq_original_graph
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.retain_original_continuous
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.original_compact_exact_return
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.same_family_positive_refutes_certificate
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.failed_representation_does_not_foreclose
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.actual_escape_is_not_a_certificate
#print axioms SixBirdsQGGR.Continuum.C2KerrOriginalObstruction.native_original_family_positive_refutation

end
