import SixBirdsQGGR.Continuum.KerrNativePhysicalProbeFibers
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
P5895 / ORIGINAL V2.C2.JOINT/FAMILY. SOURCE ONLY; UNCOMPILED, UNACCEPTED.
P5864/P5868 are exact prospective dependencies; root owns qualification.
No compiler/scientific job, review, or original milestone credit.

Earn every chart/accuracy cover and native physical-packet tail first. The
MASTER cutoff at k takes only FINITE maxima over j : Fin(k+1) and their finite
centers. At literal S(k), only these active coordinates exist. Fresh packets
and strictly positive scales are fixed AFTER S and before ALL raw members.
The full dependent product retains actual original physical label fibers.
Inactive coordinate readouts are literally zero, with no future-stage data.
Every fixed chart gets all16 compact-uniform metric returns; the countable
product uses PRODUCT topology, not a sup over all charts at finite stages.

An independent Lindelof construction earns a countable cover by compact
coordinate sets in TRUE native chart targets. It is specialized to the same
realization theorem, not assumed as a global coverage field. No finite global
gluing, overlap compatibility, derivatives, full operational admission, quantum
composition, all-family/full-alphabet or original C2 completion is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal Matrix.Norms.Elementwise
open scoped UniformConvergence

namespace SixBirdsQGGR.Continuum.C2KerrNativeCountablePhysicalAtlas
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeCompactMetricReadout
open C2KerrNativePhysicalProbeFibers

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev MetricMatrix := C2FiniteMetricReconstruction.Mat
variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- All native points admit an OPEN neighborhood contained in the inverse
image of an actual COMPACT coordinate ball strictly inside a TRUE chart.
This uses the earned EF/corner/pole-covering parameterizations. -/
theorem native_compact_chart_neighborhood (z : Attached P) :
    ∃ (a : Piece) (p : Sphere) (K : Set Coord) (W : Set (Attached P)),
      IsCompact K ∧ K ⊆ (allChart P a p).target ∧ IsOpen W ∧ z ∈ W ∧
      W ⊆ allParameter P a p '' K := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((allChart P a p).open_target.mem_nhds hu)
  let W : Set (Attached P) := (allChart P a p).source ∩ (allChart P a p) ⁻¹' ball u r
  have hWo : IsOpen W := (allChart P a p).isOpen_inter_preimage isOpen_ball
  have hzs : z ∈ (allChart P a p).source := by
    rw [←hz]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hzu : allChart P a p z = u := by
    rw [←hz]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
  refine ⟨a,p,closedBall u r,W,isCompact_closedBall u r,hball,hWo,?_,?_⟩
  · exact ⟨hzs,by change allChart P a p z ∈ ball u r; rw [hzu]; exact mem_ball_self hr⟩
  · intro y hy
    refine ⟨allChart P a p y,ball_subset_closedBall hy.2,?_⟩
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hy.1

/-- ACTUAL full-native countable compact comparison cover, not a cover field
or an assumed countable atlas. The K_j need not be nested. Their inverse-chart
images cover every original native point, including corners and poles. -/
theorem native_countable_compact_chart_cover :
    ∃ (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord),
      (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ (allChart P (a j) (p j)).target) ∧
      ∀ z : Attached P, ∃ j, z ∈ allParameter P (a j) (p j) '' K j := by
  letI : SecondCountableTopology (Attached P) := attached_secondCountable P
  letI : Nonempty (Attached P) := attached_nonempty P
  choose a p K W hcompact htarget hopen hmem hsub using native_compact_chart_neighborhood P
  have hcover : (univ : Set (Attached P)) ⊆ ⋃ z, W z := by
    intro z _
    exact mem_iUnion.mpr ⟨z,hmem z⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover W hopen hcover
  refine ⟨a ∘ f,p ∘ f,K ∘ f,(fun j => hcompact (f j)),(fun j => htarget (f j)),?_⟩
  intro z
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hf (mem_univ z))
  exact ⟨j,hsub (f j) hj⟩

section Prefix
variable (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
variable (C : (j k : ℕ) → Finset (K j))

/-- Only k+1 charts at finite stage k. No infinite maximum is present. -/
def masterCutoff (N : (j k : ℕ) → C j k → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (k+1))).sup (fun j =>
    (Finset.univ : Finset (C j.val k)).sup (N j.val k))

theorem center_le_master (N : (j k : ℕ) → C j k → ℕ)
    (k : ℕ) (j : Fin (k+1)) (c : C j.val k) :
    N j.val k c ≤ masterCutoff K C N k := by
  have hc : N j.val k c ≤ (Finset.univ : Finset (C j.val k)).sup (N j.val k) :=
    Finset.le_sup (Finset.mem_univ c)
  have hj : (Finset.univ : Finset (C j.val k)).sup (N j.val k) ≤ masterCutoff K C N k := by
    unfold masterCutoff
    exact Finset.le_sup
      (f := fun j : Fin (k+1) => (Finset.univ : Finset (C j.val k)).sup (N j.val k))
      (Finset.mem_univ j)
  exact hc.trans hj

variable (S : ℕ → ℕ)

/-- Every packet at finite prefix k is a literal original packet AT S(k).
There are NO packet coordinates for j>k. -/
abbrev PrefixPackets := (k : ℕ) → (j : Fin (k+1)) → (c : C j.val k) →
  FinitePacket P (a j.val) (p j.val) c.val.val (S k)

variable (D : PrefixPackets P a p K C S)
variable (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ)

abbrev RawLabels := (k : ℕ) → (j : Fin (k+1)) → (c : C j.val k) →
  C2KerrNativeRawJointWitness.Fiber P (a j.val) (p j.val) c.val.val (S k) (D k j c)

/-- Full dependent product of ORIGINAL finite physical subfibers. All
precision, region, denominator and fixed positive scale data have been frozen.
Topology is the inherited finite topology then the full product topology. -/
abbrev RawAtlas := (k : ℕ) → (j : Fin (k+1)) → (c : C j.val k) →
  PhysicalFiber P (a j.val) (p j.val) c.val.val (S k) (D k j c) (δ k j c) (accuracy k)

instance rawLabelsCompact : CompactSpace (RawLabels P a p K C S D) := inferInstance
instance rawAtlasCompact : CompactSpace (RawAtlas P a p K C S D δ) := inferInstance

def forgetPhysicalAtlas (g : RawAtlas P a p K C S D δ) : RawLabels P a p K C S D :=
  fun k j c => (g k j c).val

theorem forgetPhysicalAtlas_injective : Function.Injective (forgetPhysicalAtlas P a p K C S D δ) := by
  intro g h he
  funext k j c
  apply Subtype.ext
  exact congrFun (congrFun (congrFun he k) j) c

theorem forgetPhysicalAtlas_continuous : Continuous (forgetPhysicalAtlas P a p K C S D δ) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro j
  apply continuous_pi
  intro c
  exact continuous_subtype_val.comp
    ((continuous_apply c).comp ((continuous_apply j).comp (continuous_apply k)))

/-- Primitive physical law on the ORIGINAL raw-label ambient. No limit,
compactness, correct-metric or target-family predicate occurs in admission. -/
def PhysicalRawLocus : Set (RawLabels P a p K C S D) :=
  {g | ∀ k j c, ProbeLaw P (a j.val) (p j.val) c.val.val (S k)
    (C2KerrNativeRawJointWitness.reconstruct P (a j.val) (p j.val) c.val.val (S k)
      (D k j c) (g k j c).val) (δ k j c) (accuracy k)}

theorem physicalRawLocus_closed : IsClosed (PhysicalRawLocus P a p K C S D δ) := by
  simp (config := {congrConsts := false}) only [PhysicalRawLocus,Set.setOf_forall]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro c
  have hev : Continuous (fun g : RawLabels P a p K C S D => g k j c) :=
    (continuous_apply c).comp ((continuous_apply j).comp (continuous_apply k))
  exact (physical_admission_closed P (a j.val) (p j.val) c.val.val (S k)
    (D k j c) (δ k j c) (accuracy k)).preimage hev

theorem physicalRawLocus_compact : IsCompact (PhysicalRawLocus P a p K C S D δ) :=
  isCompact_univ.of_isClosed_subset (physicalRawLocus_closed P a p K C S D δ) (subset_univ _)

theorem forgetPhysicalAtlas_range : range (forgetPhysicalAtlas P a p K C S D δ) =
    PhysicalRawLocus P a p K C S D δ := by
  ext g
  constructor
  · rintro ⟨v,rfl⟩
    exact fun k j c => (v k j c).property
  · intro hg
    exact ⟨fun k j c => ⟨g k j c,hg k j c⟩,rfl⟩

theorem rawAtlas_nonempty
    (hprobe : ∀ k j c, ProbeLaw P (a j.val) (p j.val) c.val.val (S k)
      (D k j c) (δ k j c) (accuracy k)) : Nonempty (RawAtlas P a p K C S D δ) :=
  ⟨fun k j c => physicalAnchor P (a j.val) (p j.val) c.val.val (S k)
    (D k j c) (δ k j c) (accuracy k) (hprobe k j c)⟩

def reconstructPrefix (g : RawAtlas P a p K C S D δ) : PrefixPackets P a p K C S :=
  fun k j c => C2KerrNativeRawJointWitness.reconstruct P (a j.val) (p j.val)
    c.val.val (S k) (D k j c) (g k j c).val.val

/-- Lossless ORIGINAL packet fields and raw labels; exact signed-query
observations and the actual decoder transfer separately from accuracy. -/
theorem reconstructPrefix_fields (g : RawAtlas P a p K C S D δ)
    (k : ℕ) (j : Fin (k+1)) (c : C j.val k) :
    (reconstructPrefix P a p K C S D δ g k j c).precision = (D k j c).precision ∧
    (reconstructPrefix P a p K C S D δ g k j c).region = (D k j c).region ∧
    (reconstructPrefix P a p K C S D δ g k j c).denominator = (D k j c).denominator ∧
    (reconstructPrefix P a p K C S D δ g k j c).left = (g k j c).val.val.1 ∧
    (reconstructPrefix P a p K C S D δ g k j c).right = (g k j c).val.val.2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reconstructPrefix_physical (g : RawAtlas P a p K C S D δ)
    (hD : ∀ k j c, ValidPacket P (a j.val) (p j.val) c.val.val (S k) (D k j c)) :
    ∀ k j c, ValidPacket P (a j.val) (p j.val) c.val.val (S k)
      (reconstructPrefix P a p K C S D δ g k j c) ∧
      ProbeLaw P (a j.val) (p j.val) c.val.val (S k)
        (reconstructPrefix P a p K C S D δ g k j c) (δ k j c) (accuracy k) := by
  intro k j c
  exact ⟨C2KerrNativeRawJointWitness.reconstruct_valid P (a j.val) (p j.val) c.val.val
    (S k) (D k j c) (hD k j c) (g k j c).val.val,(g k j c).property⟩

variable (radius : (j k : ℕ) → C j k → ℝ)

/-- Target-independent FINITE-prefix readout. Inactive j>k is literally 0.
The active branch only accesses actual prefix k data and original S(k). -/
def prefixReadout (g : RawAtlas P a p K C S D δ) (j k : ℕ) : Coord → MetricMatrix :=
  if h : j ≤ k then
    compactReadout P (a j) (p j) (K j) (C j k) (radius j k) (S k)
      (reconstructPrefix P a p K C S D δ g k ⟨j,Nat.lt_succ_of_le h⟩)
  else fun _ => 0

theorem prefixReadout_inactive (g : RawAtlas P a p K C S D δ) (j k : ℕ) (h : k < j) :
    prefixReadout P a p K C S D δ radius g j k = fun _ => 0 := by
  simp (config := {congrConsts := false}) only [prefixReadout,dif_neg (Nat.not_le_of_gt h)]

/-- Finite-prefix causality and literal-stage identity. The right side uses
ONLY the finitely many baseline packets at S(k), never any inactive chart,
future stage or inserted true metric. All physical raw members have this
same finite-data decoder because their actual original bits are preserved. -/
theorem prefixReadout_finite_stage (g : RawAtlas P a p K C S D δ)
    (j k : ℕ) (h : j ≤ k) :
    prefixReadout P a p K C S D δ radius g j k =
      compactReadout P (a j) (p j) (K j) (C j k) (radius j k) (S k)
        (D k ⟨j,Nat.lt_succ_of_le h⟩) := by
  rw [prefixReadout,dif_pos h]
  funext x
  unfold compactReadout
  split_ifs with hex
  · exact C2KerrNativeRawJointWitness.reconstruct_matrix P (a j) (p j)
      hex.choose.val.val (S k) (D k ⟨j,Nat.lt_succ_of_le h⟩ hex.choose)
      (g k ⟨j,Nat.lt_succ_of_le h⟩ hex.choose).val
  · rfl

end Prefix

/-- Product of compact-spatial UNIFORM-function metric coordinates. This is
the countable PRODUCT topology, not uniform convergence over all chart indices. -/
abbrev AtlasMetricCarrier (K : ℕ → Set Coord) := (j : ℕ) → (K j →ᵤ MetricMatrix)

def atlasCoordinate (K : ℕ → Set Coord) (f : ℕ → Coord → MetricMatrix) : AtlasMetricCarrier K :=
  fun j => UniformFun.ofFun (fun x : K j => f j x.val)

theorem atlasCoordinate_tendsto (K : ℕ → Set Coord) (f : ℕ → ℕ → Coord → MetricMatrix)
    (g : ℕ → Coord → MetricMatrix)
    (hf : ∀ j, TendstoUniformlyOn (fun k => f k j) (g j) atTop (K j)) :
    Tendsto (fun k => atlasCoordinate K (f k)) atTop (𝓝 (atlasCoordinate K g)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  simpa (config := {congrConsts := false}) only [atlasCoordinate,Function.comp_def,UniformFun.toFun_ofFun] using
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hf j)

/-- OUTPUT-only complete finite-prefix realization contract. No target-bearing
record is taken as mathematical input by either native endpoint below. -/
def AtlasRealization (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord) : Prop :=
  ∃ (C : (j k : ℕ) → Finset (K j)) (radius : (j k : ℕ) → C j k → ℝ)
    (N : (j k : ℕ) → C j k → ℕ),
    (∀ j k c, 0 < radius j k c) ∧
    (∀ j k x, x ∈ K j → ∃ c : C j k, dist x c.val.val < radius j k c) ∧
    ∀ B S : ℕ → ℕ, (∀ k, max (max k (masterCutoff K C N k)) (B k) ≤ S k) →
      ∃ (D : PrefixPackets P a p K C S)
        (δ : (k : ℕ) → (j : Fin (k+1)) → C j.val k → ℝ),
        Tendsto S atTop atTop ∧
        (∀ k j c, k ≤ (D k j c).precision ∧
          ValidPacket P (a j.val) (p j.val) c.val.val (S k) (D k j c) ∧
          ProbeLaw P (a j.val) (p j.val) c.val.val (S k) (D k j c) (δ k j c) (accuracy k) ∧
          WindowLaw P (a j.val) (p j.val) c.val.val (S k) (D k j c) (accuracy k)) ∧
        CompactSpace (RawAtlas P a p K C S D δ) ∧ Nonempty (RawAtlas P a p K C S D δ) ∧
        IsCompact (PhysicalRawLocus P a p K C S D δ) ∧
        IsClosed (PhysicalRawLocus P a p K C S D δ) ∧
        ∀ g : RawAtlas P a p K C S D δ,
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
          Tendsto (fun k => atlasCoordinate K
            (fun j => prefixReadout P a p K C S D δ radius g j k)) atTop
            (𝓝 (atlasCoordinate K (fun j => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j))))

/-- MAIN frozen-countable-family realization. Cutoffs/covers are earned
before every B/S; metadata freeze only AFTER S. No physical feasibility,
compactness, accuracy or limit assumption supplies the desired conclusion. -/
theorem native_countable_physical_atlas
    (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord)
    (hK : ∀ j, IsCompact (K j))
    (hsub : ∀ j, K j ⊆ (allChart P (a j) (p j)).target) :
    AtlasRealization P a p K := by
  choose C radius hrad hcover hosc using (fun j k =>
    exists_finite_metric_cover P (a j) (p j) (K j) (hK j) (hsub j)
      (accuracy k) (accuracy_positive k))
  have htail (j k : ℕ) (c : C j k) : ∃ N : ℕ, ∀ n ≥ N,
      ∃ (D : FinitePacket P (a j) (p j) c.val.val n) (δ : ℝ),
        k ≤ D.precision ∧ ValidPacket P (a j) (p j) c.val.val n D ∧
        ProbeLaw P (a j) (p j) c.val.val n D δ (accuracy k) ∧
        WindowLaw P (a j) (p j) c.val.val n D (accuracy k) ∧
        dist (packetMatrix P (a j) (p j) c.val.val n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j) c.val.val) < accuracy k :=
    eventually_atTop.mp (native_physical_packet_eventually_close P (a j) (p j)
      c.val.val (hsub j c.val.property) k (accuracy k) (accuracy_positive k))
  choose N hN using htail
  refine ⟨C,radius,N,hrad,hcover,?_⟩
  intro B S hS
  have hk : ∀ k, k ≤ S k := fun k =>
    (le_max_left k _).trans ((le_max_left _ _).trans (hS k))
  have hSN (k : ℕ) (j : Fin (k+1)) (c : C j.val k) : N j.val k c ≤ S k :=
    (center_le_master K C N k j c).trans
      ((le_max_right k _).trans ((le_max_left _ _).trans (hS k)))
  choose D δ hprec hvalid hprobe hwindow hpacket using
    (fun k (j : Fin (k+1)) c => hN j.val k c (S k) (hSN k j c))
  refine ⟨D,δ,tendsto_atTop_mono hk tendsto_id,
    (fun k j c => ⟨hprec k j c,hvalid k j c,hprobe k j c,hwindow k j c⟩),
    inferInstance,rawAtlas_nonempty P a p K C S D δ hprobe,
    physicalRawLocus_compact P a p K C S D δ,physicalRawLocus_closed P a p K C S D δ,?_⟩
  intro g
  have herror (j k : ℕ) (hjk : j ≤ k) (x : Coord) (hx : x ∈ K j) :
      dist (prefixReadout P a p K C S D δ radius g j k x)
        (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j) x) < 2 * accuracy k := by
    rw [prefixReadout_finite_stage P a p K C S D δ radius g j k hjk]
    exact compactReadout_error P (a j) (p j) (K j) (C j k) (radius j k) (S k)
      (D k ⟨j,Nat.lt_succ_of_le hjk⟩) (accuracy k)
      (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j))
      (hcover j k) (hpacket k ⟨j,Nat.lt_succ_of_le hjk⟩) (hosc j k) x hx
  have hlim : Tendsto (fun k => 2 * accuracy k) atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul accuracy_tendsto
  have huniform (j : ℕ) : TendstoUniformlyOn
      (fun k => prefixReadout P a p K C S D δ radius g j k)
      (C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)) atTop (K j) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro b hb
    filter_upwards [eventually_ge_atTop j,hlim.eventually (Iio_mem_nhds hb)] with k hjk hkb
    intro x hx
    rw [dist_comm]
    exact (herror j k hjk x hx).trans hkb
  refine ⟨?_,herror,huniform,?_,?_⟩
  · intro k j c
    refine ⟨hprec k j c,
      (reconstructPrefix_physical P a p K C S D δ g hvalid k j c).1,
      (g k j c).property,?_⟩
    exact hwindow k j c
  · intro j r c
    have heval : UniformContinuous (fun M : MetricMatrix => M r c) :=
      (Pi.uniformContinuous_proj (fun _ : Fin 4 => ℝ) c).comp
        (Pi.uniformContinuous_proj (fun _ : Fin 4 => Fin 4 → ℝ) r)
    simpa (config := {congrConsts := false}) only [Function.comp_def] using heval.comp_tendstoUniformlyOn (huniform j)
  · exact atlasCoordinate_tendsto K
      (fun k j => prefixReadout P a p K C S D δ radius g j k)
      (fun j => C2KerrNativeDensityTransport.coefficientMatrix P (a j) (p j)) huniform

/-- ACTUAL full-native countable comparison-family coverage and its common
finite-prefix physical raw realization. Coverage is DERIVED, not a premise.
This is still not global finite gluing or full physical operational admission. -/
theorem native_covering_countable_physical_atlas :
    ∃ (a : ℕ → Piece) (p : ℕ → Sphere) (K : ℕ → Set Coord),
      (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ (allChart P (a j) (p j)).target) ∧
      (∀ z : Attached P, ∃ j, z ∈ allParameter P (a j) (p j) '' K j) ∧
      AtlasRealization P a p K := by
  obtain ⟨a,p,K,hK,hsub,hcover⟩ := native_countable_compact_chart_cover P
  exact ⟨a,p,K,hK,hsub,hcover,native_countable_physical_atlas P a p K hK hsub⟩

end SixBirdsQGGR.Continuum.C2KerrNativeCountablePhysicalAtlas
