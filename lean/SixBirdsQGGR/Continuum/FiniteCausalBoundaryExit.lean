import SixBirdsQGGR.Continuum.TimelikeGeodesicJoining
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Logic.Relation

/-!
P5296 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.
Ordinary analytic Lorentz chart metrics earn local two-step reachability.
Ambient connectedness earns finite timelike affine-chart chains. Every
nonempty proper open set then has an actual positive finite first exit on
one constructed timelike affine segment. All actual coordinate derivatives,
Gamma accelerations and negative norms remain valid at the exit endpoint.
Root alone owns compilation/axiom qualification. This source was not run.
Native isometric-operator/Carter/maximality applicability remains separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2FiniteCausalBoundaryExit
open C2AmbientLorentzChartConnection
variable {M : Type*} [TopologicalSpace M] {ι : Type*}
variable (chart : ι → OpenPartialHomeomorph M E4) (g : ι → E4 → Metric)

/-- Constructed OUTPUT retaining one actual coordinate affine-timelike
segment and its literal ambient chart-inverse endpoint returns. -/
structure AtlasTimelikeSegment (x y : M) where
  index : ι
  duration : ℝ
  duration_pos : 0 < duration
  coordinateStart : E4
  coordinateEnd : E4
  piece : C2LocalTimelikeGeodesicJoining.TimelikeAffineSegment
    (g index) (chart index).target duration coordinateStart coordinateEnd
  initial : (chart index).symm coordinateStart = x
  endpoint : (chart index).symm coordinateEnd = y

/-- The literal ambient curve, not merely an endpoint or scalar readout. -/
def ambientCurve {x y : M} (S : AtlasTimelikeSegment chart g x y) : ℝ → M :=
  (chart S.index).symm ∘ S.piece.curve

/-- One actual finite affine timelike piece, with either time orientation. -/
abbrev Step (x y : M) : Prop := Nonempty (AtlasTimelikeSegment chart g x y)

/-- The ordinary FINITE inductive reflexive-transitive closure of actual
pieces. Infinite chains, completeness and limit edges are not admitted. -/
abbrev Reach (x y : M) : Prop := Relation.ReflTransGen (Step chart g) x y

private theorem ambient_initial {x y : M} (S : AtlasTimelikeSegment chart g x y) :
    ambientCurve chart g S 0 = x := by
  change (chart S.index).symm (S.piece.curve 0) = x
  rw [S.piece.initial]
  exact S.initial

private theorem ambient_endpoint {x y : M} (S : AtlasTimelikeSegment chart g x y) :
    ambientCurve chart g S S.duration = y := by
  change (chart S.index).symm (S.piece.curve S.duration) = y
  rw [S.piece.endpoint]
  exact S.endpoint

private theorem ambient_continuousOn {x y : M} (S : AtlasTimelikeSegment chart g x y) :
    ContinuousOn (ambientCurve chart g S) S.piece.timeDomain :=
  (chart S.index).symm.continuousOn.comp S.piece.regularity.continuousOn S.piece.in_domain

section
variable
  (hcover : ∀ x : M,∃ i : ι,x ∈ (chart i).source)
  (hg : ∀ i : ι,ContDiffOn ℝ ω (g i) (chart i).target)
  (hs : ∀ i : ι,∀ u ∈ (chart i).target,∀ v w : E4,g i u v w = g i u w v)
  (hnd : ∀ i : ι,∀ u ∈ (chart i).target,∀ v : E4,
    (∀ w : E4,g i u v w = 0) → v = 0)
  (hneg : ∀ i : ι,∀ u ∈ (chart i).target,∃ v : E4,g i u v v < 0)
include hcover hg hs hnd hneg

/-- Local joining is EARNED in every actual open chart. W is genuinely open
in the ambient carrier, by the actual chart-inverse open-image theorem. -/
theorem actual_local_two_step (x : M) :
    ∃ (W : Set M) (b : M),IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W,∀ z ∈ W,Step chart g y b ∧ Step chart g b z := by
  obtain ⟨i,hix⟩ := hcover x
  have hu : chart i x ∈ (chart i).target := (chart i).map_source hix
  obtain ⟨N,h,b,hN,huN,hNU,hh,hb,hjoin⟩ :=
    C2LocalTimelikeGeodesicJoining.actual_local_two_piece_timelike_joining (g i)
      (chart i).open_target (hg i) (hs i) (hnd i) (chart i x) hu
      (hneg i (chart i x) hu)
  let W : Set M := (chart i).symm '' N
  have hW : IsOpen W := (chart i).isOpen_image_symm_of_subset_target hN hNU
  refine ⟨W,(chart i).symm b,hW,⟨chart i x,huN,(chart i).left_inv hix⟩,?_⟩
  rintro Y ⟨u,hu,rfl⟩ Z ⟨v,hv,rfl⟩
  obtain ⟨⟨S⟩,⟨T⟩⟩ := hjoin u hu v hv
  exact ⟨⟨{
      index := i,duration := h,duration_pos := hh,
      coordinateStart := u,coordinateEnd := b,piece := S,
      initial := rfl,endpoint := rfl }⟩,
    ⟨{
      index := i,duration := h,duration_pos := hh,
      coordinateStart := b,coordinateEnd := v,piece := T,
      initial := rfl,endpoint := rfl }⟩⟩

/-- Nearby points are mutually FINITELY reachable; this follows from the
actual local two-piece construction in both endpoint orders. -/
theorem actual_local_mutual_reach (x : M) :
    ∃ W : Set M,IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W,Reach chart g x y ∧ Reach chart g y x := by
  obtain ⟨W,b,hW,hxW,hjoin⟩ := actual_local_two_step chart g hcover hg hs hnd hneg x
  refine ⟨W,hW,hxW,?_⟩
  intro y hy
  obtain ⟨hxb,hby⟩ := hjoin x hxW y hy
  obtain ⟨hyb,hbx⟩ := hjoin y hy x hxW
  exact ⟨(Relation.ReflTransGen.single hxb).tail hby,
    (Relation.ReflTransGen.single hyb).tail hbx⟩

/-- Moretti Proposition 7.9's clopen finite-reachability argument, with
actual TIMELIKE local pieces earned above. Connectedness is an ordinary
explicit AMBIENT structural hypothesis. No source-native connectedness or
global future orientation is inferred. -/
theorem actual_finite_timelike_chain [ConnectedSpace M] (x y : M) :
    Reach chart g x y := by
  have hO : IsOpen {z : M | Reach chart g x z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W,hW,hzW,hlocal⟩ :=
      actual_local_mutual_reach chart g hcover hg hs hnd hneg z
    apply Filter.mem_of_superset (hW.mem_nhds hzW)
    intro w hw
    exact hz.trans (hlocal w hw).1
  have hC : IsOpen ({z : M | Reach chart g x z}ᶜ) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W,hW,hzW,hlocal⟩ :=
      actual_local_mutual_reach chart g hcover hg hs hnd hneg z
    apply Filter.mem_of_superset (hW.mem_nhds hzW)
    intro w hw hwReach
    exact hz (hwReach.trans (hlocal w hw).2)
  have hclopen : IsClopen {z : M | Reach chart g x z} :=
    ⟨isOpen_compl_iff.mp hC,hO⟩
  have heq := hclopen.eq_univ ⟨x,Relation.ReflTransGen.refl⟩
  have hy : y ∈ {z : M | Reach chart g x z} := by rw [heq]; exact mem_univ y
  exact hy
end

/-- Finite endpoint induction selects an actual piece starting inside A
and ending outside. There is no supplied first-exit/chain certificate in
the final theorem; its chain is constructed by actual_finite_timelike_chain. -/
private theorem crossing_piece (A : Set M) {x y : M}
    (hxy : Reach chart g x y) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ a b : M,a ∈ A ∧ b ∉ A ∧ Step chart g a b := by
  revert hy
  induction hxy with
  | refl =>
    intro hy
    exact (hy hx).elim
  | @tail b c hchain hstep ih =>
    intro hy
    by_cases hb : b ∈ A
    · exact ⟨b,c,hb,hy,hstep⟩
    · exact ih hb

/-- Constructed OUTPUT. The original segment and its OPEN time domain are
retained, so actual ordinary derivative, metric-negative norm and actual
Gamma acceleration survive at τ, including the case τ=duration. -/
structure FiniteBoundaryExit (A : Set M) where
  initialPoint : M
  finalPoint : M
  segment : AtlasTimelikeSegment chart g initialPoint finalPoint
  exitTime : ℝ
  exitTime_pos : 0 < exitTime
  exitTime_le : exitTime ≤ segment.duration
  initial_inside : initialPoint ∈ A
  ambient_in_chart : ∀ t ∈ segment.piece.timeDomain,
    ambientCurve chart g segment t ∈ (chart segment.index).source
  coordinate_return : ∀ t ∈ segment.piece.timeDomain,
    chart segment.index (ambientCurve chart g segment t) = segment.piece.curve t
  before_exit : ∀ t ∈ Ico 0 exitTime,ambientCurve chart g segment t ∈ A
  exit_outside : ambientCurve chart g segment exitTime ∉ A
  exit_boundary : ambientCurve chart g segment exitTime ∈ frontier A
  exitTime_in_domain : exitTime ∈ segment.piece.timeDomain
  negative_at_exit :
    g segment.index (segment.piece.curve exitTime)
      (deriv segment.piece.curve exitTime) (deriv segment.piece.curve exitTime) < 0
  acceleration_at_exit : HasDerivAt (deriv segment.piece.curve)
    (-Gamma (g segment.index) (segment.piece.curve exitTime)
      (deriv segment.piece.curve exitTime) (deriv segment.piece.curve exitTime)) exitTime

/-- Compact closed-time first exit of one already constructed piece.
This internal lemma constructs τ; it does not assume any exit property. -/
private theorem first_exit_on_piece (A : Set M) (hA : IsOpen A)
    {x y : M} (S : AtlasTimelikeSegment chart g x y) (hx : x ∈ A) (hy : y ∉ A) :
    Nonempty (FiniteBoundaryExit chart g A) := by
  let c := ambientCurve chart g S
  have hc : ContinuousOn c (Icc 0 S.duration) :=
    (ambient_continuousOn chart g S).mono S.piece.closed_subset
  let F : Set ℝ := Icc 0 S.duration ∩ c ⁻¹' Aᶜ
  have hFclosed : IsClosed F := hc.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed_compl
  have hFcompact : IsCompact F := isCompact_Icc.of_isClosed_subset hFclosed inter_subset_left
  have hFnonempty : F.Nonempty := by
    refine ⟨S.duration,⟨⟨S.duration_pos.le,le_rfl⟩,?_⟩⟩
    change c S.duration ∉ A
    change ambientCurve chart g S S.duration ∉ A
    rw [ambient_endpoint chart g S]
    exact hy
  obtain ⟨τ,hτ⟩ := hFcompact.exists_isLeast hFnonempty
  have hτpos : 0 < τ := by
    by_contra h
    have hτzero : τ = 0 := le_antisymm (le_of_not_gt h) hτ.1.1.1
    have hout : c 0 ∉ A := hτzero ▸ hτ.1.2
    apply hout
    change ambientCurve chart g S 0 ∈ A
    rw [ambient_initial chart g S]
    exact hx
  have hbefore : ∀ t ∈ Ico 0 τ,c t ∈ A := by
    intro t ht
    by_contra hout
    have htF : t ∈ F := ⟨⟨ht.1,ht.2.le.trans hτ.1.1.2⟩,hout⟩
    exact (not_le_of_gt ht.2) (hτ.2 htF)
  have hτJ : τ ∈ S.piece.timeDomain := S.piece.closed_subset hτ.1.1
  have hcAt : ContinuousAt c τ :=
    (ambient_continuousOn chart g S).continuousAt (S.piece.time_open.mem_nhds hτJ)
  have hleft : ∀ᶠ t in 𝓝[<] τ,c t ∈ A := by
    filter_upwards [Ioo_mem_nhdsLT hτpos] with t ht
    exact hbefore t ⟨ht.1.le,ht.2⟩
  have hclosure : c τ ∈ closure A :=
    mem_closure_of_tendsto (hcAt.tendsto.mono_left nhdsWithin_le_nhds) hleft
  have hboundary : c τ ∈ frontier A := by
    rw [hA.frontier_eq]
    exact ⟨hclosure,hτ.1.2⟩
  exact ⟨{
    initialPoint := x,finalPoint := y,segment := S,
    exitTime := τ,exitTime_pos := hτpos,exitTime_le := hτ.1.1.2,
    initial_inside := hx,
    ambient_in_chart := fun t ht => (chart S.index).map_target (S.piece.in_domain t ht),
    coordinate_return := fun t ht => (chart S.index).right_inv (S.piece.in_domain t ht),
    before_exit := hbefore,
    exit_outside := hτ.1.2,exit_boundary := hboundary,
    exitTime_in_domain := hτJ,
    negative_at_exit := S.piece.timelike τ hτJ,
    acceleration_at_exit := S.piece.acceleration τ hτJ }⟩

/-- The finite timelike affine-chart boundary-exit kernel for ANY nonempty
proper OPEN image in a connected ambient chart carrier. ALL desired local
joining, finite chain and first-exit properties are earned. Inputs are only
ordinary chart cover/analytic symmetric nondegenerate negative-vector metric
hypotheses, ambient connectedness and the nonempty proper open set.
The actual chart-inverse ambient curve reaches frontier A at 0<τ≤h; every
0≤t<τ is inside A. Its coordinate curve remains actual C2, affine for actual
Gamma and strictly negative for actual deriv, on OPEN time including τ.
No future-direction compatibility between successive pieces is asserted. -/
theorem actual_finite_causal_boundary_exit [ConnectedSpace M]
    (hcover : ∀ x : M,∃ i : ι,x ∈ (chart i).source)
    (hg : ∀ i : ι,ContDiffOn ℝ ω (g i) (chart i).target)
    (hs : ∀ i : ι,∀ u ∈ (chart i).target,∀ v w : E4,g i u v w = g i u w v)
    (hnd : ∀ i : ι,∀ u ∈ (chart i).target,∀ v : E4,
      (∀ w : E4,g i u v w = 0) → v = 0)
    (hneg : ∀ i : ι,∀ u ∈ (chart i).target,∃ v : E4,g i u v v < 0)
    (A : Set M) (hA : IsOpen A) (hAne : A.Nonempty) (hproper : A ≠ univ) :
    Nonempty (FiniteBoundaryExit chart g A) := by
  obtain ⟨x,hx⟩ := hAne
  obtain ⟨y,hy⟩ := (ne_univ_iff_exists_notMem A).mp hproper
  have hchain := actual_finite_timelike_chain chart g hcover hg hs hnd hneg x y
  obtain ⟨a,b,ha,hb,⟨S⟩⟩ := crossing_piece chart g A hchain hx hy
  exact first_exit_on_piece chart g A hA S ha hb

end SixBirdsQGGR.Continuum.C2FiniteCausalBoundaryExit
end
