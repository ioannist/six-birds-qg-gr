import SixBirdsQGGR.Continuum.KerrNativeRawJointWitness
import SixBirdsQGGR.Continuum.KerrNativeCompactMetricReadout
import Mathlib.Topology.Compactness.Compact

/-!
P5868. ORIGINAL V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED, ZERO CREDIT.
KerrNativeRawJointWitness is frozen SOURCE-ONLY P5864; its P5857 dependency
also remains source-only. Root owns exposure, API repair and qualification.

Strengthen the actual P5864 observational fibers by finite positive-scale
endpoint/probe inequalities. Physical validity contains NO desired metric
limit/error or same-bit-only surrogate. Derive actual native anchors BEFORE
compactness. A separate strengthened bad-stage argument earns accurate
physical packets at EVERY sufficiently large literal original stage.

Native cover/cutoffs precede every B,S; actual D and its strictly positive
scale are chosen at S, then fixed before ALL subfiber members. No uniform
scales across supplied S. Original five packet fields/labels/orders/weights/
true volume denominators and full dense active probe prefixes are retained.
This repairs ONLY scoped probe applicability, not physical operational
admission, arbitrary-family coverage, regional q_Q or whole C2 closure.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrNativePhysicalProbeFibers
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeTimelikeSampling
open C2KerrNativeFiniteMetricReadout C2KerrNativeCompactMetricReadout

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev MetricMatrix := C2FiniteMetricReconstruction.Mat
def accuracy (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
theorem accuracy_positive (k : ℕ) : 0 < accuracy k := by unfold accuracy; positivity
theorem accuracy_antitone {k t : ℕ} (h : k ≤ t) : accuracy t ≤ accuracy k := by
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  exact_mod_cast Nat.add_le_add_right h 1
theorem accuracy_tendsto : Tendsto accuracy atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable (P : Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

def chartSite (u : Coord) (n : ℕ) (i : C2KerrNativeSampling.PatchSample P a p u n) : Coord :=
  allChart P a p (C2KerrNativeSampling.site P n i.val)

/-- Exact finite physical query law from the native signed-query construction.
All q+1 actual fixed dense probes are retained, regardless of causal sign.
Future orientation is NOT falsely imposed on spacelike/arbitrary probes. -/
def ProbeLaw (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) : Prop :=
  0 < δ ∧ δ < b ∧ ∀ m : Fin (D.precision + 1),
    ‖chartSite P a p u n (D.left m) -
      (u - (δ / 2) • C2FiniteMetricReconstruction.fixedProbes m.val)‖ < δ * b / 8 ∧
    ‖chartSite P a p u n (D.right m) -
      (u + (δ / 2) • C2FiniteMetricReconstruction.fixedProbes m.val)‖ < δ * b / 8 ∧
    ‖chartSite P a p u n (D.left m) - u‖ < 2 * b ∧
    ‖chartSite P a p u n (D.right m) - u‖ < 2 * b ∧
    ‖δ⁻¹ • (chartSite P a p u n (D.right m) - chartSite P a p u n (D.left m)) -
      C2FiniteMetricReconstruction.fixedProbes m.val‖ < b

def WindowLaw (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (b : ℝ) : Prop :=
  C2KerrNativeGlobalMeasure.coordinateSet P a p D.region ⊆ ball u b

theorem probeLaw_mono (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)
    (δ b c : ℝ) (hbc : b ≤ c) (h : ProbeLaw P a p u n D δ b) :
    ProbeLaw P a p u n D δ c := by
  refine ⟨h.1,h.2.1.trans_le hbc,?_⟩
  intro m
  obtain ⟨hl,hr,hx,hy,hs⟩ := h.2.2 m
  have hδ : δ * b / 8 ≤ δ * c / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hbc h.1.le]
  exact ⟨hl.trans_le hδ,hr.trans_le hδ,
    hx.trans_le (by linarith),hy.trans_le (by linarith),hs.trans_le hbc⟩

theorem windowLaw_mono (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)
    (b c : ℝ) (hbc : b ≤ c) (h : WindowLaw P a p u n D b) :
    WindowLaw P a p u n D c := by
  intro x hx
  exact (h hx).trans_le hbc

/-- An honest subfamily of the ACTUAL P5864 fiber, keeping its raw arrays. -/
abbrev PhysicalFiber (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) :=
  {v : C2KerrNativeRawJointWitness.Fiber P a p u n D |
    ProbeLaw P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val) δ b}

def physicalAnchor (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)
    (δ b : ℝ) (h : ProbeLaw P a p u n D δ b) : PhysicalFiber P a p u n D δ b :=
  ⟨C2KerrNativeRawJointWitness.originalFiber P a p u n D, h⟩

theorem physicalFiber_nonempty (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)
    (δ b : ℝ) (h : ProbeLaw P a p u n D δ b) :
    Nonempty (PhysicalFiber P a p u n D δ b) := ⟨physicalAnchor P a p u n D δ b h⟩

instance physicalFiberFinite (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) :
    Fintype (PhysicalFiber P a p u n D δ b) := Fintype.ofFinite _
instance physicalFiberDiscrete (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) :
    DiscreteTopology (PhysicalFiber P a p u n D δ b) := inferInstance
instance physicalFiberCompact (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) :
    CompactSpace (PhysicalFiber P a p u n D δ b) := inferInstance

/-- Strict inequalities are closed on the finite LABEL carrier. The positive
scale is FIXED, not a variable positive-real coordinate with a missing boundary. -/
theorem physical_admission_closed (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) (δ b : ℝ) :
    IsClosed {v : C2KerrNativeRawJointWitness.Fiber P a p u n D |
      ProbeLaw P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val) δ b} := isClosed_discrete _

theorem physical_reconstruction (u : Coord) (n : ℕ) (D : FinitePacket P a p u n)
    (δ b : ℝ) (v : PhysicalFiber P a p u n D δ b) (hD : ValidPacket P a p u n D) :
    ValidPacket P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val.val) ∧
    ProbeLaw P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val.val) δ b ∧
    packetBits P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val.val) = packetBits P a p u n D ∧
    packetMatrix P a p u n (C2KerrNativeRawJointWitness.reconstruct P a p u n D v.val.val) = packetMatrix P a p u n D :=
  ⟨C2KerrNativeRawJointWitness.reconstruct_valid P a p u n D hD v.val.val,v.property,
    C2KerrNativeRawJointWitness.reconstruct_bits P a p u n D v.val,C2KerrNativeRawJointWitness.reconstruct_matrix P a p u n D v.val⟩

/-- Native finite physical anchors WITHOUT any desired metric-limit input
or accuracy requirement. Actual signed-query sampling supplies all labels;
actual density construction supplies the lawful shrinking window/true volume. -/
theorem native_probe_prefix_anchors (u : Coord) (hu : u ∈ (allChart P a p).target) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∃ D : FinitePacket P a p u n, D.precision = q ∧
        ValidPacket P a p u n D ∧ ProbeLaw P a p u n D δ (accuracy q) ∧
        WindowLaw P a p u n D (accuracy q) := by
  obtain ⟨A,d,Nden,hregions,_,_,_⟩ :=
    C2KerrNativePointwiseDensityReadout.pointwise_density_from_original_selected_masses P a p u hu
  obtain ⟨δ,hδ,hδb,hlate⟩ :=
    C2KerrNativeSignedQuerySamples.finite_arbitrary_query_control P a p u hu
      C2FiniteMetricReconstruction.fixedProbes q (accuracy q) (accuracy_positive q)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hlate] with n hn
  choose l r hl hr hx hy hs using hn
  let D : FinitePacket P a p u n := ⟨q,l,r,A q,d q⟩
  obtain ⟨hb,ho,hm,hc,hnull,hsource,hcoord,hden,hpos,hfin,_,_,_⟩ := hregions q
  refine ⟨D,rfl,⟨hb,ho,hm,hc,hnull,hsource,hden,hpos,hfin⟩,?_,hcoord⟩
  exact ⟨hδ,hδb,fun m => ⟨hl m,hr m,hx m,hy m,hs m⟩⟩

/-- Strengthened ORIGINAL-stage tail: retain actual physical witnesses and
precision growth in the accepted bad-stage proof. Metric accuracy is a
SEPARATE earned conclusion, never part of ProbeLaw or a supplied premise. -/
theorem native_physical_packet_eventually_close (u : Coord)
    (hu : u ∈ (allChart P a p).target) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (D : FinitePacket P a p u n) (δ : ℝ),
      r ≤ D.precision ∧ ValidPacket P a p u n D ∧
      ProbeLaw P a p u n D δ (accuracy r) ∧ WindowLaw P a p u n D (accuracy r) ∧
      dist (packetMatrix P a p u n D)
        (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
  obtain ⟨A,d,Nden,hregions,_,_,hdensity⟩ :=
    C2KerrNativePointwiseDensityReadout.pointwise_density_from_original_selected_masses P a p u hu
  obtain ⟨δ,Nquery,hδpos,hδbound,hδlim,hqueries⟩ :=
    C2KerrNativeSignedQuerySamples.countable_native_signed_query_samples P a p u hu
      C2FiniteMetricReconstruction.fixedProbes
  by_contra hbad
  have hfreq := not_eventually.mp hbad
  have hchoose (q : ℕ) : ∃ n : ℕ,
      max (max q (Nquery q)) (Nden q) ≤ n ∧
      ¬ ∃ (D : FinitePacket P a p u n) (e : ℝ),
        r ≤ D.precision ∧ ValidPacket P a p u n D ∧
        ProbeLaw P a p u n D e (accuracy r) ∧ WindowLaw P a p u n D (accuracy r) ∧
        dist (packetMatrix P a p u n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
    obtain ⟨n,hnot,hn⟩ :=
      (hfreq.and_eventually (eventually_ge_atTop (max (max q (Nquery q)) (Nden q)))).exists
    exact ⟨n,hn,hnot⟩
  choose badStage hbadBound hbadStage using hchoose
  obtain ⟨s,i,j,b,hsExact,_,hsCofinal,hb,hfinite,_,hstrict⟩ := hqueries badStage
  have hsEq (q : ℕ) : s q = badStage q := by
    rw [hsExact]
    exact max_eq_right ((le_max_left _ _).trans (hbadBound q))
  have hsBad (q : ℕ) :
      ¬ ∃ (D : FinitePacket P a p u (s q)) (e : ℝ),
        r ≤ D.precision ∧ ValidPacket P a p u (s q) D ∧
        ProbeLaw P a p u (s q) D e (accuracy r) ∧ WindowLaw P a p u (s q) D (accuracy r) ∧
        dist (packetMatrix P a p u (s q) D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
    rw [hsEq q]
    exact hbadStage q
  have hsDensity (q : ℕ) : max q (Nden q) ≤ s q := by
    rw [hsEq q]
    exact max_le ((le_max_left q (Nquery q)).trans ((le_max_left _ _).trans (hbadBound q)))
      ((le_max_right _ _).trans (hbadBound q))
  let G : MetricMatrix := C2KerrNativeDensityTransport.coefficientMatrix P a p u
  let bits := queryBits P a p u s i j
  have hbits : b = bits := by funext q m; exact hb q m
  have hsigns : C2FiniteMetricReconstruction.StrictSignData G
      C2FiniteMetricReconstruction.fixedProbes bits := by
    intro m
    simpa (config := {congrConsts := false}) only [G,actualMatrix_quad P a p u hu,←hbits] using hstrict m
  have hG : G ≠ 0 := actualMatrix_ne_zero P a p u hu
  have hdet : G.det ≠ 0 := C2KerrNativeDensityTransport.coefficientMatrix_det_ne_zero P a p u hu
  obtain ⟨Nfit,hfit⟩ := C2FiniteMetricReconstruction.candidate_reconstruction
    G hG (actualMatrix_symmetric P a p u) (actualReferenceFrame P a p u hu)
    (actualReferenceFrame_pairing P a p u hu) C2FiniteMetricReconstruction.fixedProbes
    C2FiniteMetricReconstruction.fixedProbes_dense bits hsigns
  let t : ℕ → ℕ := fun q => max q (Nfit q)
  have ht : ∀ q, max q (Nfit q) ≤ t q := fun _ => le_rfl
  have htq : ∀ q, q ≤ t q := fun q => le_max_left _ _
  have htCofinal : Tendsto t atTop atTop := tendsto_atTop_mono htq tendsto_id
  have hDbase : Tendsto (observedDensity P s A d) atTop
      (𝓝 (C2FiniteMetricReconstruction.density G)) := by
    simpa (config := {congrConsts := false}) only [observedDensity,G,actualMatrix_density P a p u] using hdensity s hsDensity
  have hreturn := C2FiniteMetricReconstruction.density_rescaled_tendsto G hG hdet
    (fun q => C2FiniteMetricReconstruction.candidate C2FiniteMetricReconstruction.fixedProbes
      bits q (t q)) (hfit t ht).2
    (fun q => observedDensity P s A d (t q)) (hDbase.comp htCofinal)
  have hM : Tendsto (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t)
      atTop (𝓝 G) := by simpa (config := {congrConsts := false}) only [observedMatrix,bits] using hreturn.2
  have hwin : LawfulWindows P a p u A d := by
    intro q
    obtain ⟨hb',ho,hm,hc,hn,hs,hcoord,hd,hpos,hfin,_,_,_⟩ := hregions q
    exact ⟨hb',ho,hm,hc,hn,hs,hcoord,hd,hpos,hfin⟩
  have hgood : ∀ᶠ q in atTop,
      dist (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t q) G < ε := by
    simpa (config := {congrConsts := false}) only [Metric.mem_ball] using hM.eventually (Metric.ball_mem_nhds G hε)
  obtain ⟨q,hq,hqr⟩ := (hgood.and (eventually_ge_atTop r)).exists
  let D := sourcePacket P a p u s i j A d t q
  have hphysical : ProbeLaw P a p u (s (t q)) D (δ (t q)) (accuracy (t q)) := by
    refine ⟨hδpos (t q),hδbound (t q),?_⟩
    intro m
    exact hfinite (t q) m.val ((Nat.le_of_lt_succ m.isLt).trans (htq q))
  have hwindow : WindowLaw P a p u (s (t q)) D (accuracy (t q)) :=
    (hwin (t q)).2.2.2.2.2.2.1
  have heps := accuracy_antitone (hqr.trans (htq q))
  apply hsBad (t q)
  refine ⟨D,δ (t q),hqr,sourcePacket_valid P a p u s i j A d t q hwin,
    probeLaw_mono P a p u (s (t q)) D _ _ _ heps hphysical,
    windowLaw_mono P a p u (s (t q)) D _ _ heps hwindow,?_⟩
  rw [sourcePacket_matrix P a p u s i j A d t q]
  exact hq

/-- Physical finite inequalities earn the actual endpoint/normalized-secant
limits for EVERY fixed dense probe in ANY such raw packet family. The
precision lower bound makes every probe eventually active. No metric limit
or presumed sign-correctness is supplied. -/
theorem physical_family_limits (u : Coord) (S : ℕ → ℕ)
    (D : (k : ℕ) → FinitePacket P a p u (S k)) (δ : ℕ → ℝ)
    (hprec : ∀ k, k ≤ (D k).precision)
    (hprobe : ∀ k, ProbeLaw P a p u (S k) (D k) (δ k) (accuracy k)) :
    (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ m : ℕ,
      Tendsto (fun k => chartSite P a p u (S k) ((D k).left (finiteIndex (D k).precision m)))
        atTop (𝓝 u) ∧
      Tendsto (fun k => chartSite P a p u (S k) ((D k).right (finiteIndex (D k).precision m)))
        atTop (𝓝 u) ∧
      Tendsto (fun k => (δ k)⁻¹ •
        (chartSite P a p u (S k) ((D k).right (finiteIndex (D k).precision m)) -
          chartSite P a p u (S k) ((D k).left (finiteIndex (D k).precision m))))
        atTop (𝓝 (C2FiniteMetricReconstruction.fixedProbes m)) := by
  have hδpos : ∀ k, 0 < δ k := fun k => (hprobe k).1
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => (hδpos k).le))
      (Eventually.of_forall (fun k => (hprobe k).2.1.le)) accuracy_tendsto
  have htwo : Tendsto (fun k => 2 * accuracy k) atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul accuracy_tendsto
  refine ⟨hδpos,hδ0,?_⟩
  intro m
  have hactive : ∀ᶠ k in atTop, m ≤ k := eventually_ge_atTop m
  have hbound : ∀ᶠ k in atTop,
      ‖chartSite P a p u (S k) ((D k).left (finiteIndex (D k).precision m)) - u‖ < 2 * accuracy k ∧
      ‖chartSite P a p u (S k) ((D k).right (finiteIndex (D k).precision m)) - u‖ < 2 * accuracy k ∧
      ‖(δ k)⁻¹ •
        (chartSite P a p u (S k) ((D k).right (finiteIndex (D k).precision m)) -
          chartSite P a p u (S k) ((D k).left (finiteIndex (D k).precision m))) -
            C2FiniteMetricReconstruction.fixedProbes m‖ < accuracy k := by
    filter_upwards [hactive] with k hmk
    have hm := hmk.trans (hprec k)
    have hh := (hprobe k).2.2 (finiteIndex (D k).precision m)
    have hv : (finiteIndex (D k).precision m).val = m := by
      simp (config := {congrConsts := false}) only [finiteIndex,dif_pos hm]
    simpa (config := {congrConsts := false}) only [hv] using hh.2.2
  refine ⟨?_,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hbound.mono (fun k hk => hk.1.le)) htwo
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hbound.mono (fun k hk => hk.2.1.le)) htwo
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hbound.mono (fun k hk => hk.2.2.le)) accuracy_tendsto

/-- Actual native strict causal signs follow from honest physical probes;
they are not justified merely by copying the observational fiber bits.
The existing native theorem handles forward/reverse timelike orientation
and spacelike exclusion, and deliberately makes no null-sign assertion. -/
theorem physical_family_strict_signs (u : Coord) (hu : u ∈ (allChart P a p).target)
    (S : ℕ → ℕ) (D : (k : ℕ) → FinitePacket P a p u (S k)) (δ : ℕ → ℝ)
    (hprec : ∀ k, k ≤ (D k).precision)
    (hprobe : ∀ k, ProbeLaw P a p u (S k) (D k) (δ k) (accuracy k)) (m : ℕ) :
    (coordinateNorm P a p u (C2FiniteMetricReconstruction.fixedProbes m) < 0 →
      ∀ᶠ k in atTop, C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (S k)
        ((D k).left (finiteIndex (D k).precision m))
        ((D k).right (finiteIndex (D k).precision m)) = true) ∧
    (0 < coordinateNorm P a p u (C2FiniteMetricReconstruction.fixedProbes m) →
      ∀ᶠ k in atTop, C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (S k)
        ((D k).left (finiteIndex (D k).precision m))
        ((D k).right (finiteIndex (D k).precision m)) = false) := by
  obtain ⟨hδpos,hδ0,hlim⟩ := physical_family_limits P a p u S D δ hprec hprobe
  exact C2KerrNativeSignedQuerySamples.signed_query_strict_signs P a p u hu S
    (fun k => (D k).left (finiteIndex (D k).precision m))
    (fun k => (D k).right (finiteIndex (D k).precision m)) δ
    (C2FiniteMetricReconstruction.fixedProbes m) hδpos hδ0 (hlim m).1 (hlim m).2.2

section Products
variable {Kset : Set Coord} (C : ℕ → Finset Kset) (S : ℕ → ℕ)
variable (D : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k))
variable (δ : (k : ℕ) → C k → ℝ)

abbrev PhysicalGeometry := (k : ℕ) → (c : C k) →
  PhysicalFiber P a p c.val.val (S k) (D k c) (δ k c) (accuracy k)

instance physicalGeometryCompact : CompactSpace (PhysicalGeometry P a p C S D δ) := inferInstance

def forgetPhysical (g : PhysicalGeometry P a p C S D δ) : C2KerrNativeRawJointWitness.GeometryRaw P a p C S D :=
  fun k c => (g k c).val

theorem forgetPhysical_injective : Function.Injective (forgetPhysical P a p C S D δ) := by
  intro g h he
  funext k c
  apply Subtype.ext
  exact congrFun (congrFun he k) c

theorem physicalGeometry_nonempty
    (h : ∀ k c, ProbeLaw P a p c.val.val (S k) (D k c) (δ k c) (accuracy k)) :
    Nonempty (PhysicalGeometry P a p C S D δ) :=
  ⟨fun k c => physicalAnchor P a p c.val.val (S k) (D k c) (δ k c) (accuracy k) (h k c)⟩

theorem physicalGeometry_closed :
    IsClosed {g : C2KerrNativeRawJointWitness.GeometryRaw P a p C S D |
      ∀ k c, ProbeLaw P a p c.val.val (S k)
        (C2KerrNativeRawJointWitness.reconstruct P a p c.val.val (S k) (D k c) (g k c).val) (δ k c) (accuracy k)} := by
  simp (config := {congrConsts := false}) only [Set.setOf_forall]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro c
  have hev : Continuous (fun g : C2KerrNativeRawJointWitness.GeometryRaw P a p C S D => g k c) :=
    (continuous_apply c).comp (continuous_apply k)
  exact (physical_admission_closed P a p c.val.val (S k) (D k c) (δ k c) (accuracy k)).preimage hev

theorem every_physical_member (g : PhysicalGeometry P a p C S D δ) :
    ∀ k c, ProbeLaw P a p c.val.val (S k)
      (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D (forgetPhysical P a p C S D δ g) k c)
      (δ k c) (accuracy k) := fun k c => (g k c).property

end Products

/-- Native compact-spatial endpoint. Physical anchors are actually earned at
ALL large original stages, then max-merged over the finite cover. Every member
retains physical probes and exact decoder accuracy. No assumption of physical
nonemptiness, compactness, metric correctness or a desired limit is an input. -/
theorem native_physical_probe_component (Kset : Set Coord) (hK : IsCompact Kset)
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
          CompactSpace (PhysicalGeometry P a p C S D δ) ∧
          Nonempty (PhysicalGeometry P a p C S D δ) ∧
          ∀ g : PhysicalGeometry P a p C S D δ,
            (∀ k c,
              k ≤ (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D
                (forgetPhysical P a p C S D δ g) k c).precision ∧
              ValidPacket P a p c.val.val (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D
                  (forgetPhysical P a p C S D δ g) k c) ∧
              ProbeLaw P a p c.val.val (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D
                  (forgetPhysical P a p C S D δ g) k c) (δ k c) (accuracy k) ∧
              WindowLaw P a p c.val.val (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D
                  (forgetPhysical P a p C S D δ g) k c) (accuracy k)) ∧
            (∀ k x, x ∈ Kset →
              dist (compactReadout P a p Kset (C k) (radius k) (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D (forgetPhysical P a p C S D δ g) k) x)
                (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2 * accuracy k) ∧
            TendstoUniformlyOn
              (fun k => compactReadout P a p Kset (C k) (radius k) (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D (forgetPhysical P a p C S D δ g) k))
              (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset ∧
            (∀ r c : Fin 4, TendstoUniformlyOn
              (fun k x => compactReadout P a p Kset (C k) (radius k) (S k)
                (C2KerrNativeRawJointWitness.reconstructGeometry P a p C S D (forgetPhysical P a p C S D δ g) k) x r c)
              (fun x => C2KerrNativeDensityTransport.coefficientMatrix P a p x r c) atTop Kset) := by
  choose C radius hrad hcover hosc using (fun k =>
    exists_finite_metric_cover P a p Kset hK hsub (accuracy k) (accuracy_positive k))
  have htail (k : ℕ) (c : C k) : ∃ N : ℕ, ∀ n ≥ N,
      ∃ (D : FinitePacket P a p c.val.val n) (δ : ℝ),
        k ≤ D.precision ∧ ValidPacket P a p c.val.val n D ∧
        ProbeLaw P a p c.val.val n D δ (accuracy k) ∧ WindowLaw P a p c.val.val n D (accuracy k) ∧
        dist (packetMatrix P a p c.val.val n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val.val) < accuracy k :=
    eventually_atTop.mp (native_physical_packet_eventually_close P a p c.val.val
      (hsub c.val.property) k (accuracy k) (accuracy_positive k))
  choose N hN using htail
  let Ngeom : ℕ → ℕ := fun k => (Finset.univ : Finset (C k)).sup (N k)
  refine ⟨C,radius,Ngeom,hrad,hcover,?_⟩
  intro B S hS
  have hk : ∀ k, k ≤ S k := fun k =>
    (le_max_left k (Ngeom k)).trans ((le_max_left _ _).trans (hS k))
  have hSN (k : ℕ) (c : C k) : N k c ≤ S k :=
    (Finset.le_sup (Finset.mem_univ c)).trans
      ((le_max_right k (Ngeom k)).trans ((le_max_left _ _).trans (hS k)))
  choose D δ hprec hvalid hprobe hwindow hpacket using (fun k c => hN k c (S k) (hSN k c))
  have herror (k : ℕ) (x : Coord) (hx : x ∈ Kset) :
      dist (compactReadout P a p Kset (C k) (radius k) (S k) (D k) x)
        (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2 * accuracy k :=
    compactReadout_error P a p Kset (C k) (radius k) (S k) (D k) (accuracy k)
      (C2KerrNativeDensityTransport.coefficientMatrix P a p) (hcover k) (hpacket k) (hosc k) x hx
  have hlim : Tendsto (fun k => 2 * accuracy k) atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul accuracy_tendsto
  have huniform : TendstoUniformlyOn
      (fun k => compactReadout P a p Kset (C k) (radius k) (S k) (D k))
      (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop Kset := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro b hb
    filter_upwards [hlim.eventually (Iio_mem_nhds hb)] with k hkb
    intro x hx
    rw [dist_comm]
    exact (herror k x hx).trans hkb
  refine ⟨D,δ,tendsto_atTop_mono hk tendsto_id,
    (fun k c => ⟨hprec k c,hvalid k c,hprobe k c,hwindow k c⟩),inferInstance,
    physicalGeometry_nonempty P a p C S D δ hprobe,?_⟩
  intro g
  have heq (k : ℕ) := C2KerrNativeRawJointWitness.geometry_readout_eq P a p C S D radius (forgetPhysical P a p C S D δ g) k
  refine ⟨?_,?_,?_,?_⟩
  · intro k c
    refine ⟨hprec k c,
      C2KerrNativeRawJointWitness.reconstruct_valid P a p c.val.val (S k) (D k c)
        (hvalid k c) (g k c).val.val,
      (g k c).property,?_⟩
    exact hwindow k c
  · intro k x hx
    rw [heq k]
    exact herror k x hx
  · simpa (config := {congrConsts := false}) only [heq] using huniform
  · intro r c
    have heval : UniformContinuous (fun M : MetricMatrix => M r c) :=
      (Pi.uniformContinuous_proj (fun _ : Fin 4 => ℝ) c).comp
        (Pi.uniformContinuous_proj (fun _ : Fin 4 => Fin 4 → ℝ) r)
    have hh := heval.comp_tendstoUniformlyOn huniform
    simpa (config := {congrConsts := false}) only [heq,Function.comp_def] using hh

end SixBirdsQGGR.Continuum.C2KerrNativePhysicalProbeFibers
