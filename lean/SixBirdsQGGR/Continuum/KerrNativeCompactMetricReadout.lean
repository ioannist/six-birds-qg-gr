import SixBirdsQGGR.Continuum.KerrNativeFiniteMetricReadout
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
P5805 / original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED, UNCOUNTED.
Pending P5785/P5790/P5795 owners are dependencies, not checked evidence.

Construct a finite-data piecewise constant matrix field on EVERY fixed compact
true-chart K. All finite center packets at accuracy k use ONE literal ORIGINAL
sample stage S(k). The reconstruction formula uses finite ORIGINAL pairwise
comparability, original selected masses, true coordinate volume denominators,
and finite coordinate-center/radius metadata. It never evaluates the target
metric or frame. True metric continuity is used to EARN the cover metadata.

A new universal-original-tail companion is proved explicitly before compact
synchronization. It is not obtained by merging point-dependent original stages.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrNativeCompactMetricReadout
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeFiniteMetricReadout

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev Mat := C2FiniteMetricReconstruction.Mat

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- An ordinary FINITE observation object at a literal original stage n.
There is no target matrix, frame, sign, limit, or correctness field. -/
structure FinitePacket (u : Coord) (n : ℕ) where
  precision : ℕ
  left : Fin (precision+1) → C2KerrNativeSampling.PatchSample P a p u n
  right : Fin (precision+1) → C2KerrNativeSampling.PatchSample P a p u n
  region : Set (Attached P)
  denominator : ℝ

/-- Extend a finite alphabet by its first query, independently of the target.
Only active m≤precision are ever inspected by the decoder. -/
def finiteIndex (q m : ℕ) : Fin (q+1) :=
  if h : m ≤ q then ⟨m,Nat.lt_succ_of_le h⟩ else 0

def packetBits (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) : ℕ → ℕ → Bool :=
  fun _ m => C2KerrNativeSignedQuerySamples.signedQueryBool P a p u n
    (D.left (finiteIndex D.precision m)) (D.right (finiteIndex D.precision m))

/-- Target-independent matrix decoder from finite actual ORIGINAL data.
Every query and selected weight in this expression uses exactly n. -/
def packetMatrix (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) : Mat :=
  C2FiniteMetricReconstruction.rescale
    (C2KerrNativeRegionMass.selectedMass P n D.region / D.denominator)
    (C2FiniteMetricReconstruction.candidate C2FiniteMetricReconstruction.fixedProbes
      (packetBits P a p u n D) D.precision 0)

/-- Lawfulness has geometric/coordinate-volume content but NO desired metric
value, metric limit, sign law, or candidate-return field. -/
def ValidPacket (u : Coord) (n : ℕ) (D : FinitePacket P a p u n) : Prop :=
  (allChart P a p).symm u ∈ D.region ∧ IsOpen D.region ∧ MeasurableSet D.region ∧
    IsCompact (closure D.region) ∧
    C2KerrNativeGlobalMeasure.nativeVolume P (frontier D.region) = 0 ∧
    D.region ⊆ (allChart P a p).source ∧
    D.denominator = (volume (C2KerrNativeGlobalMeasure.coordinateSet P a p D.region)).toReal ∧
    0 < D.denominator ∧
    volume (C2KerrNativeGlobalMeasure.coordinateSet P a p D.region) < ∞

/-- Repackage one P5795 decoder as a FINITE same-original-stage packet. -/
def sourcePacket (u : Coord) (s : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (s n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) :
    FinitePacket P a p u (s (t k)) where
  precision := k
  left := fun m => i (t k) m.val
  right := fun m => j (t k) m.val
  region := A (t k)
  denominator := d (t k)

theorem sourcePacket_valid (u : Coord) (s : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (s n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ)
    (hA : LawfulWindows P a p u A d) :
    ValidPacket P a p u (s (t k)) (sourcePacket P a p u s i j A d t k) := by
  obtain ⟨hb,ho,hm,hc,hn,hs,hcoord,hd,hpos,hfin⟩ := hA (t k)
  exact ⟨hb,ho,hm,hc,hn,hs,hd,hpos,hfin⟩

theorem sourcePacket_matrix (u : Coord) (s : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (s n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) :
    packetMatrix P a p u (s (t k)) (sourcePacket P a p u s i j A d t k) =
      observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t k := by
  have hc := C2FiniteMetricReconstruction.candidate_finite_data
    C2FiniteMetricReconstruction.fixedProbes C2FiniteMetricReconstruction.fixedProbes
    (packetBits P a p u (s (t k)) (sourcePacket P a p u s i j A d t k))
    (queryBits P a p u s i j) k 0 (t k) (fun _ _ => rfl)
    (fun m hm => by
      change C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (s (t k))
        (i (t k) (finiteIndex k m).val) (j (t k) (finiteIndex k m).val) =
        C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (s (t k))
          (i (t k) m) (j (t k) m)
      simp (config := {congrConsts := false}) only [finiteIndex,dif_pos hm])
  change C2FiniteMetricReconstruction.rescale
      (C2KerrNativeRegionMass.selectedMass P (s (t k)) (A (t k)) / d (t k))
      (C2FiniteMetricReconstruction.candidate C2FiniteMetricReconstruction.fixedProbes
        (packetBits P a p u (s (t k)) (sourcePacket P a p u s i j A d t k)) k 0) = _
  rw [hc]
  rfl

/-- NEW universal ORIGINAL-stage tail companion. Every sufficiently large
literal original n admits an honest finite observation packet with the earned
matrix error. No sign, density or matrix limit is an input.

The proof is a genuine bad-stage contradiction: choose a bad original stage
above all ALREADY earned query/density thresholds, pass that arbitrary stage
as P5790's extra B, and earn a convergent finite decoder on those exact bad
stages. This pays the universal tail needed by finite-center synchronization. -/
theorem native_packet_eventually_close (u : Coord)
    (hu : u ∈ (allChart P a p).target) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ D : FinitePacket P a p u n,
      ValidPacket P a p u n D ∧
      dist (packetMatrix P a p u n D)
        (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
  obtain ⟨A,d,Nden,hregions,haverage,hrelative,hdensity⟩ :=
    C2KerrNativePointwiseDensityReadout.pointwise_density_from_original_selected_masses P a p u hu
  obtain ⟨δ,Nquery,hδpos,hδbound,hδlim,hqueries⟩ :=
    C2KerrNativeSignedQuerySamples.countable_native_signed_query_samples P a p u hu
      C2FiniteMetricReconstruction.fixedProbes
  by_contra hbad
  have hfreq := not_eventually.mp hbad
  have hchoose (q : ℕ) : ∃ n : ℕ,
      max (max q (Nquery q)) (Nden q) ≤ n ∧
      ¬ ∃ D : FinitePacket P a p u n, ValidPacket P a p u n D ∧
        dist (packetMatrix P a p u n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
    obtain ⟨n,hnBad,hnBound⟩ :=
      (hfreq.and_eventually (eventually_ge_atTop (max (max q (Nquery q)) (Nden q)))).exists
    exact ⟨n,hnBound,hnBad⟩
  choose r hrBound hrBad using hchoose
  obtain ⟨s,i,j,b,hsExact,hsBound,hsCofinal,hb,hfinite,hqueryLimits,hstrict⟩ := hqueries r
  have hsEq (q : ℕ) : s q = r q := by
    rw [hsExact]
    exact max_eq_right ((le_max_left _ _).trans (hrBound q))
  have hsBad (q : ℕ) :
      ¬ ∃ D : FinitePacket P a p u (s q), ValidPacket P a p u (s q) D ∧
        dist (packetMatrix P a p u (s q) D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p u) < ε := by
    rw [hsEq q]
    exact hrBad q
  have hsDensity (q : ℕ) : max q (Nden q) ≤ s q := by
    rw [hsEq q]
    exact max_le ((le_max_left q (Nquery q)).trans ((le_max_left _ _).trans (hrBound q)))
      ((le_max_right _ _).trans (hrBound q))
  let G : Mat := C2KerrNativeDensityTransport.coefficientMatrix P a p u
  let bits := queryBits P a p u s i j
  have hbits : b = bits := by funext q m; exact hb q m
  have hsigns : C2FiniteMetricReconstruction.StrictSignData G
      C2FiniteMetricReconstruction.fixedProbes bits := by
    intro m
    simpa (config := {congrConsts := false}) only [G,actualMatrix_quad P a p u hu,←hbits] using hstrict m
  have hG : G ≠ 0 := actualMatrix_ne_zero P a p u hu
  have hdet : G.det ≠ 0 :=
    C2KerrNativeDensityTransport.coefficientMatrix_det_ne_zero P a p u hu
  obtain ⟨Nfit,hfit⟩ := C2FiniteMetricReconstruction.candidate_reconstruction
    G hG (actualMatrix_symmetric P a p u) (actualReferenceFrame P a p u hu)
    (actualReferenceFrame_pairing P a p u hu) C2FiniteMetricReconstruction.fixedProbes
    C2FiniteMetricReconstruction.fixedProbes_dense bits hsigns
  let t : ℕ → ℕ := fun k => max k (Nfit k)
  have ht : ∀ k, max k (Nfit k) ≤ t k := fun _ => le_rfl
  have htCofinal : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => le_max_left k (Nfit k)) tendsto_id
  have hDbase : Tendsto (observedDensity P s A d) atTop
      (𝓝 (C2FiniteMetricReconstruction.density G)) := by
    simpa (config := {congrConsts := false}) only [observedDensity,G,actualMatrix_density P a p u] using hdensity s hsDensity
  have hreturn := C2FiniteMetricReconstruction.density_rescaled_tendsto G hG hdet
    (fun k => C2FiniteMetricReconstruction.candidate C2FiniteMetricReconstruction.fixedProbes
      bits k (t k)) (hfit t ht).2
    (fun k => observedDensity P s A d (t k)) (hDbase.comp htCofinal)
  have hM : Tendsto (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t)
      atTop (𝓝 G) := by simpa (config := {congrConsts := false}) only [observedMatrix,bits] using hreturn.2
  have hwin : LawfulWindows P a p u A d := by
    intro q
    obtain ⟨hb',ho,hm,hc,hn,hs,hcoord,hd,hpos,hfin,_,_,_⟩ := hregions q
    exact ⟨hb',ho,hm,hc,hn,hs,hcoord,hd,hpos,hfin⟩
  have hgood : ∀ᶠ k in atTop,
      dist (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t k) G < ε := by
    simpa (config := {congrConsts := false}) only [Metric.mem_ball] using hM.eventually (Metric.ball_mem_nhds G hε)
  obtain ⟨k,hk⟩ := hgood.exists
  apply hsBad (t k)
  refine ⟨sourcePacket P a p u s i j A d t k,
    sourcePacket_valid P a p u s i j A d t k hwin,?_⟩
  rw [sourcePacket_matrix P a p u s i j A d t k]
  exact hk

/-- The actual coefficient field is continuous at EVERY true chart point,
from all sixteen accepted analytic coefficient proofs. -/
theorem actualMatrix_continuousAt (u : Coord) (hu : u ∈ (allChart P a p).target) :
    ContinuousAt (C2KerrNativeDensityTransport.coefficientMatrix P a p) u := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (entry_analyticAt P a p u hu i j).continuousAt

/-- Finite coordinate balls with actual metric oscillation earned by true
continuity and compactness. Only centers/radii are passed to the decoder;
the target matrix is absent from its finite cover-membership tests. -/
theorem exists_finite_metric_cover (K : Set Coord) (hK : IsCompact K)
    (hsub : K ⊆ (allChart P a p).target) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C : Finset K) (radius : C → ℝ),
      (∀ c, 0 < radius c) ∧
      (∀ x ∈ K, ∃ c : C, dist x c.val.val < radius c) ∧
      (∀ c : C, ∀ x : Coord, dist x c.val.val < radius c →
        dist (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val.val)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < ε) := by
  have hlocal (c : K) : ∃ r : ℝ, 0 < r ∧ ∀ x : Coord, dist x c.val < r →
      dist (C2KerrNativeDensityTransport.coefficientMatrix P a p x)
        (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val) < ε :=
    Metric.continuousAt_iff.mp (actualMatrix_continuousAt P a p c.val (hsub c.property)) ε hε
  choose r hr hosc using hlocal
  obtain ⟨C,hcover⟩ := hK.elim_finite_subcover (fun c : K => Metric.ball c.val (r c))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩)
  refine ⟨C,(fun c => r c.val),(fun c => hr c.val),?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,hxball⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨⟨c,hc⟩,hxball⟩
  · intro c x hx
    rw [dist_comm]
    exact hosc c.val x hx

/-- FINITE spatial reconstruction formula. Membership uses only ordinary
coordinate distances to supplied finite centers and supplied radii. The target
metric/frame does not occur. Outside the finite cover the total fallback is 0. -/
def compactReadout (K : Set Coord) (C : Finset K) (radius : C → ℝ) (n : ℕ)
    (packets : (c : C) → FinitePacket P a p c.val.val n) (x : Coord) : Mat :=
  if h : ∃ c : C, dist x c.val.val < radius c then
    packetMatrix P a p h.choose.val.val n (packets h.choose)
  else 0

/-- Deterministic error return for ANY lawful finite-cover decoder data.
Center packet errors and earned oscillation estimates are kept distinct. -/
theorem compactReadout_error (K : Set Coord) (C : Finset K) (radius : C → ℝ) (n : ℕ)
    (packets : (c : C) → FinitePacket P a p c.val.val n)
    (ε : ℝ) (G : Coord → Mat)
    (hcover : ∀ x ∈ K, ∃ c : C, dist x c.val.val < radius c)
    (hpacket : ∀ c : C, dist (packetMatrix P a p c.val.val n (packets c)) (G c.val.val) < ε)
    (hosc : ∀ c : C, ∀ x : Coord, dist x c.val.val < radius c → dist (G c.val.val) (G x) < ε)
    (x : Coord) (hx : x ∈ K) :
    dist (compactReadout P a p K C radius n packets x) (G x) < 2*ε := by
  have hex := hcover x hx
  simp (config := {congrConsts := false}) only [compactReadout,dif_pos hex]
  calc
    dist (packetMatrix P a p hex.choose.val.val n (packets hex.choose)) (G x) ≤
        dist (packetMatrix P a p hex.choose.val.val n (packets hex.choose)) (G hex.choose.val.val) +
          dist (G hex.choose.val.val) (G x) := dist_triangle _ _ _
    _ < ε+ε := add_lt_add (hpacket hex.choose) (hosc hex.choose x hex.choose_spec)
    _ = 2*ε := by ring

/-- MAIN compact-spatial actual metric construction. At each accuracy k there
are finitely many actual centers and packets, ALL at the SAME literal original
stage S(k). Earn all original-tail thresholds before taking their finite max.
No target metric/sign/density/candidate limit or field convergence is an input. -/
theorem native_compact_metric_reconstruction
    (K : Set Coord) (hK : IsCompact K) (hsub : K ⊆ (allChart P a p).target) :
    ∃ (C : ℕ → Finset K) (radius : (k : ℕ) → C k → ℝ)
      (N : (k : ℕ) → C k → ℕ) (S : ℕ → ℕ)
      (packets : (k : ℕ) → (c : C k) → FinitePacket P a p c.val.val (S k)),
      (∀ k, S k = max k ((Finset.univ : Finset (C k)).sup (N k))) ∧
      (∀ k c n, N k c ≤ n → ∃ D : FinitePacket P a p c.val.val n,
        ValidPacket P a p c.val.val n D ∧
        dist (packetMatrix P a p c.val.val n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val.val) <
            1/((k : ℝ)+1)) ∧
      (∀ k, k ≤ S k) ∧ Tendsto S atTop atTop ∧
      (∀ k c, 0 < radius k c) ∧
      (∀ k x, x ∈ K → ∃ c : C k, dist x c.val.val < radius k c) ∧
      (∀ k c, ValidPacket P a p c.val.val (S k) (packets k c)) ∧
      (∀ k x, x ∈ K →
        dist (compactReadout P a p K (C k) (radius k) (S k) (packets k) x)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p x) <
            2/((k : ℝ)+1)) ∧
      TendstoUniformlyOn (fun k => compactReadout P a p K (C k) (radius k) (S k) (packets k))
        (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop K ∧
      (∀ i j : Fin 4,
        TendstoUniformlyOn
          (fun k x => compactReadout P a p K (C k) (radius k) (S k) (packets k) x i j)
          (fun x => C2KerrNativeDensityTransport.coefficientMatrix P a p x i j) atTop K) := by
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε : ∀ k, 0 < ε k := by intro k; dsimp [ε]; positivity
  choose C radius hrad hcover hosc using
    (fun k => exists_finite_metric_cover P a p K hK hsub (ε k) (hε k))
  have htail (k : ℕ) (c : C k) : ∃ N : ℕ, ∀ n ≥ N,
      ∃ D : FinitePacket P a p c.val.val n, ValidPacket P a p c.val.val n D ∧
        dist (packetMatrix P a p c.val.val n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val.val) < ε k :=
    eventually_atTop.mp (native_packet_eventually_close P a p c.val.val
      (hsub c.val.property) (ε k) (hε k))
  choose N hN using htail
  let S : ℕ → ℕ := fun k => max k ((Finset.univ : Finset (C k)).sup (N k))
  have hS (k : ℕ) : k ≤ S k := le_max_left _ _
  have hSN (k : ℕ) (c : C k) : N k c ≤ S k :=
    (Finset.le_sup (Finset.mem_univ c)).trans (le_max_right _ _)
  choose packets hvalid hpacket using (fun k c => hN k c (S k) (hSN k c))
  have herror (k : ℕ) (x : Coord) (hx : x ∈ K) :
      dist (compactReadout P a p K (C k) (radius k) (S k) (packets k) x)
        (C2KerrNativeDensityTransport.coefficientMatrix P a p x) < 2*ε k :=
    compactReadout_error P a p K (C k) (radius k) (S k) (packets k) (ε k)
      (C2KerrNativeDensityTransport.coefficientMatrix P a p) (hcover k) (hpacket k) (hosc k) x hx
  have hlim : Tendsto (fun k => 2*ε k) atTop (𝓝 (0 : ℝ)) := by
    have hh : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa (config := {congrConsts := false}) only [mul_zero] using tendsto_const_nhds.mul hh
  have huniform : TendstoUniformlyOn
      (fun k => compactReadout P a p K (C k) (radius k) (S k) (packets k))
      (C2KerrNativeDensityTransport.coefficientMatrix P a p) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro b hb
    filter_upwards [hlim.eventually (Iio_mem_nhds hb)] with k hk
    intro x hx
    rw [dist_comm]
    exact (herror k x hx).trans hk
  refine ⟨C,radius,N,S,packets,(fun _ => rfl),hN,hS,
    tendsto_atTop_mono hS tendsto_id,hrad,hcover,hvalid,?_,huniform,?_⟩
  · intro k x hx
    simpa (config := {congrConsts := false}) only [ε,mul_one_div] using herror k x hx
  · intro i j
    have heval : UniformContinuous (fun M : Mat => M i j) :=
      (Pi.uniformContinuous_proj (fun _ : Fin 4 => ℝ) j).comp
        (Pi.uniformContinuous_proj (fun _ : Fin 4 => Fin 4 → ℝ) i)
    simpa (config := {congrConsts := false}) only [Function.comp_def] using heval.comp_tendstoUniformlyOn huniform

end SixBirdsQGGR.Continuum.C2KerrNativeCompactMetricReadout
end
