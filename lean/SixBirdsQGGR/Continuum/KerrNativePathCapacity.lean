import SixBirdsQGGR.Continuum.KerrNativeSampling
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
P5655, original V2.C2.FAMILY. PROPOSED SOURCE ONLY, ZERO CHECKED CREDIT.
The intended Sampling owner must be accepted before this consumer is compiled.
For EACH actual Kerr temporal patch and EACH actual finite sampling stage:
extract finite genuine native-arc paths, fix one path per distinct comparable
sample pair ONCE, retain protocols by their ENTIRE native trace, and derive
finite directed cut-capacity profiles from actual finite metric-volume weights.
Weights have units volume squared, with no area/entropy/quantum interpretation.
No global Kerr order, causal convexity, ACCESS identification, physical named
patch identification, limit/capacity dictionary, or full FAMILY closure follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Classical BigOperators Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativePathCapacity
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- This is DATA for ONE actual ArcStep, including its genuine closed arc. -/
structure Segment (x y : LocalCarrier P a p u0) where
  l : ℝ
  r : ℝ
  ordered : l ≤ r
  arc : NativeArc P a p u0 l r
  first : arc.curve l = x.val
  last : arc.curve r = y.val

/-- A finite snoc list, with every join typed at its actual native endpoint. -/
inductive NativePath : LocalCarrier P a p u0 → LocalCarrier P a p u0 → Type
  | nil (x : LocalCarrier P a p u0) : NativePath x x
  | snoc {x y z : LocalCarrier P a p u0}
      (head : NativePath x y) (last : Segment P a p u0 y z) : NativePath x z

namespace NativePath
variable {P a p u0} {x y z : LocalCarrier P a p u0}

def length {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y) : ℕ :=
  NativePath.rec (motive := fun y (_ : NativePath P a p u0 x y) => ℕ)
    0 (fun {_ _} _ _ ih => ih + 1) path

/-- Includes both endpoints even for the empty path, and EVERY closed arc image. -/
def trace {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y) : Set (Attached P) :=
  NativePath.rec (motive := fun y (_ : NativePath P a p u0 x y) => Set (Attached P))
    {x.val}
    (fun {_ _} _ last ih => ih ∪ last.arc.curve '' Icc last.l last.r) path

theorem first_mem (path : NativePath P a p u0 x y) : x.val ∈ path.trace := by
  induction path with
  | nil => exact Set.mem_singleton x.val
  | snoc head last ih => exact Or.inl ih

theorem last_mem (path : NativePath P a p u0 x y) : y.val ∈ path.trace := by
  cases path with
  | nil => exact Set.mem_singleton x.val
  | snoc head last =>
    exact Or.inr ⟨last.r, right_mem_Icc.mpr last.ordered, last.last⟩

theorem trace_in_patch (path : NativePath P a p u0 x y) :
    path.trace ⊆ patch P a p u0 := by
  induction path with
  | nil =>
    intro q hq
    have hqx : q = x.val := Set.mem_singleton_iff.mp hq
    rw [hqx]
    exact x.property
  | snoc head last ih =>
    intro q hq
    rcases hq with hq | ⟨t, ht, rfl⟩
    · exact ih hq
    · exact last.arc.retained t ht

theorem reaches (path : NativePath P a p u0 x y) : LocalReach P a p u0 x y := by
  induction path with
  | nil => exact Relation.ReflTransGen.refl
  | snoc head last ih =>
    exact ih.tail ⟨last.l, last.r, last.ordered, last.arc, last.first, last.last⟩

theorem zero_length_eq (path : NativePath P a p u0 x y) (h : path.length = 0) :
    x = y := by
  cases path with
  | nil => rfl
  | snoc head last => simp (config := {congrConsts := false}) only [length, Nat.add_eq_zero, Nat.one_ne_zero, and_false] at h

end NativePath

/-- Prop-to-DATA extraction is through Nonempty; no forbidden elimination of a
ReflTransGen proof into Type and no assumed endpoint path field is used. -/
theorem native_path_exists {x y : LocalCarrier P a p u0}
    (h : LocalReach P a p u0 x y) : Nonempty (NativePath P a p u0 x y) := by
  induction h with
  | refl => exact ⟨NativePath.nil _⟩
  | tail h step ih =>
    obtain ⟨path⟩ := ih
    rcases step with ⟨l, r, hlr, arc, hx, hy⟩
    exact ⟨NativePath.snoc path ⟨l, r, hlr, arc, hx, hy⟩⟩

variable (n : ℕ)

abbrev SiteIndex := C2KerrNativeSampling.PatchSample P a p u0 n

/-- Exactly the distinct comparable ordered pairs of the ACTUAL native sites. -/
def Channel := {e : SiteIndex P a p u0 n × SiteIndex P a p u0 n //
  e.1 ≠ e.2 ∧ LocalReach P a p u0
    (C2KerrNativeSampling.patchSite P a p u0 n e.1)
    (C2KerrNativeSampling.patchSite P a p u0 n e.2)}

instance channel_fintype : Fintype (Channel P a p u0 n) := by
  unfold Channel
  exact Fintype.ofFinite _

/-- Chosen once on the BASE patch/stage alphabet; U is deliberately absent. -/
def chosenPath (e : Channel P a p u0 n) : NativePath P a p u0
    (C2KerrNativeSampling.patchSite P a p u0 n e.val.1)
    (C2KerrNativeSampling.patchSite P a p u0 n e.val.2) :=
  Classical.choice (native_path_exists P a p u0 e.property.2)

def channelTrace (e : Channel P a p u0 n) : Set (Attached P) :=
  (chosenPath P a p u0 n e).trace

theorem channel_trace_in_patch (e : Channel P a p u0 n) :
    channelTrace P a p u0 n e ⊆ patch P a p u0 :=
  (chosenPath P a p u0 n e).trace_in_patch

theorem channel_first_mem (e : Channel P a p u0 n) :
    C2KerrNativeSampling.site P n e.val.1.val ∈ channelTrace P a p u0 n e :=
  (chosenPath P a p u0 n e).first_mem

theorem channel_last_mem (e : Channel P a p u0 n) :
    C2KerrNativeSampling.site P n e.val.2.val ∈ channelTrace P a p u0 n e :=
  (chosenPath P a p u0 n e).last_mem

theorem channel_path_nonempty (e : Channel P a p u0 n) :
    0 < (chosenPath P a p u0 n e).length := by
  apply Nat.pos_of_ne_zero
  intro h
  exact e.property.1 (C2KerrNativeSampling.patchSite_injective P a p u0 n
    ((chosenPath P a p u0 n e).zero_length_eq h))

/-- Return to the actual accepted order on the SAME actual sample sites. -/
theorem channel_order_return (e : Channel P a p u0 n) :
    @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE
      e.val.1 e.val.2 :=
  (C2KerrNativeSampling.patch_order_return P a p u0 n _ _).mpr
    (chosenPath P a p u0 n e).reaches

theorem channel_clock_strict (e : Channel P a p u0 n) :
    clock P a p u0 (C2KerrNativeSampling.site P n e.val.1.val) <
      clock P a p u0 (C2KerrNativeSampling.site P n e.val.2.val) := by
  apply local_reach_clock_strict P a p u0 e.property.2
  intro h
  exact e.property.1 (C2KerrNativeSampling.patchSite_injective P a p u0 n h)

/-- Concrete cost, fixed before observation-domain selection. Units: volume².
Each finite real cell volume is the accepted ACTUAL native metric-volume weight.
Zero cell weights are allowed; no strict positivity is asserted. -/
def channelWeight (e : Channel P a p u0 n) : ℝ :=
  (C2KerrNativeSampling.weight P n e.val.1.val).toReal *
    (C2KerrNativeSampling.weight P n e.val.2.val).toReal

theorem channel_weight_nonneg (e : Channel P a p u0 n) :
    0 ≤ channelWeight P a p u0 n e :=
  mul_nonneg (C2KerrNativeSampling.weight_real_nonneg P n _)
    (C2KerrNativeSampling.weight_real_nonneg P n _)

/-- Explicit original-domain return, not a rational/counting surrogate. -/
theorem channel_weight_actual (e : Channel P a p u0 n) :
    channelWeight P a p u0 n e =
      ((C2KerrNativeGlobalMeasure.nativeVolume P)
        (Subtype.val '' C2KerrNativeSampling.cell P n e.val.1.val : Set (Attached P))).toReal *
      ((C2KerrNativeGlobalMeasure.nativeVolume P)
        (Subtype.val '' C2KerrNativeSampling.cell P n e.val.2.val : Set (Attached P))).toReal := by
  simp (config := {congrConsts := false}) only [channelWeight, C2KerrNativeSampling.weight_actual]

theorem channel_cells_finite (e : Channel P a p u0 n) :
    C2KerrNativeSampling.weight P n e.val.1.val < ∞ ∧
      C2KerrNativeSampling.weight P n e.val.2.val < ∞ :=
  ⟨C2KerrNativeSampling.weight_lt_top P n _, C2KerrNativeSampling.weight_lt_top P n _⟩

/-- Restrict fixed protocol DATA by full trace, never recompute paths in U. -/
def restrictChannels (E : Finset (Channel P a p u0 n)) (U : Set (Attached P)) :
    Finset (Channel P a p u0 n) := E.filter (fun e => channelTrace P a p u0 n e ⊆ U)

def retainedChannels (U : Set (Attached P)) : Finset (Channel P a p u0 n) :=
  restrictChannels P a p u0 n Finset.univ U

theorem mem_retained (U : Set (Attached P)) (e : Channel P a p u0 n) :
    e ∈ retainedChannels P a p u0 n U ↔ channelTrace P a p u0 n e ⊆ U := by
  simp (config := {congrConsts := false}) only [retainedChannels, restrictChannels, Finset.mem_filter, Finset.mem_univ, true_and]

theorem restriction_identity (E : Finset (Channel P a p u0 n)) :
    restrictChannels P a p u0 n E univ = E := by
  ext e
  simp (config := {congrConsts := false}) [restrictChannels]

theorem restriction_composition (E : Finset (Channel P a p u0 n))
    (U V : Set (Attached P)) :
    restrictChannels P a p u0 n (restrictChannels P a p u0 n E U) V =
      restrictChannels P a p u0 n E (U ∩ V) := by
  ext e
  simp (config := {congrConsts := false}) only [restrictChannels, Finset.mem_filter, Set.subset_inter_iff, and_assoc]

/-- The actual restriction along V⊆U is exactly the SAME fixed alphabet
filtered to V. This supplies identity at U by taking V=U. -/
theorem restriction_on_retained {U V : Set (Attached P)} (hVU : V ⊆ U) :
    restrictChannels P a p u0 n (retainedChannels P a p u0 n U) V =
      retainedChannels P a p u0 n V := by
  change restrictChannels P a p u0 n
    (restrictChannels P a p u0 n Finset.univ U) V =
      restrictChannels P a p u0 n Finset.univ V
  rw [restriction_composition, Set.inter_eq_right.mpr hVU]

theorem retained_intersection (U V : Set (Attached P)) :
    retainedChannels P a p u0 n (U ∩ V) =
      retainedChannels P a p u0 n U ∩ retainedChannels P a p u0 n V := by
  ext e
  simp (config := {congrConsts := false}) only [Finset.mem_inter, mem_retained, Set.subset_inter_iff]

theorem retained_base_patch :
    retainedChannels P a p u0 n (patch P a p u0) = Finset.univ := by
  ext e
  simp (config := {congrConsts := false}) only [mem_retained, Finset.mem_univ, iff_true]
  exact channel_trace_in_patch P a p u0 n e

theorem retained_mono {U V : Set (Attached P)} (hVU : V ⊆ U) :
    retainedChannels P a p u0 n V ⊆ retainedChannels P a p u0 n U := by
  intro e he
  exact (mem_retained P a p u0 n U e).mpr
    (((mem_retained P a p u0 n V e).mp he).trans hVU)

abbrev RetainedChannel (U : Set (Attached P)) :=
  {e : Channel P a p u0 n // e ∈ retainedChannels P a p u0 n U}

/-- This is an inclusion of retained protocol alphabets; the domain operation
itself is the partial/delete filter above, not a total map retaining lost paths. -/
def includeChannel {U V : Set (Attached P)} (hVU : V ⊆ U)
    (e : RetainedChannel P a p u0 n V) : RetainedChannel P a p u0 n U :=
  ⟨e.val, retained_mono P a p u0 n hVU e.property⟩

def restrictedWeight (U : Set (Attached P)) (e : RetainedChannel P a p u0 n U) : ℝ :=
  channelWeight P a p u0 n e.val

theorem include_channel_identity (U : Set (Attached P))
    (e : RetainedChannel P a p u0 n U) :
    includeChannel P a p u0 n (Set.Subset.refl U) e = e := rfl

theorem include_channel_composition {U V W : Set (Attached P)}
    (hWV : W ⊆ V) (hVU : V ⊆ U) (e : RetainedChannel P a p u0 n W) :
    includeChannel P a p u0 n hVU (includeChannel P a p u0 n hWV e) =
      includeChannel P a p u0 n (hWV.trans hVU) e := rfl

theorem weight_restriction {U V : Set (Attached P)} (hVU : V ⊆ U)
    (e : RetainedChannel P a p u0 n V) :
    restrictedWeight P a p u0 n U (includeChannel P a p u0 n hVU e) =
      restrictedWeight P a p u0 n V e := rfl

/-- Actual sampled vertices retained in an arbitrary actual observation domain. -/
def retainedSites (U : Set (Attached P)) : Finset (SiteIndex P a p u0 n) :=
  Finset.univ.filter (fun i => C2KerrNativeSampling.site P n i.val ∈ U)

theorem mem_retained_site (U : Set (Attached P)) (i : SiteIndex P a p u0 n) :
    i ∈ retainedSites P a p u0 n U ↔ C2KerrNativeSampling.site P n i.val ∈ U := by
  simp (config := {congrConsts := false}) [retainedSites]

theorem retained_channel_endpoints (U : Set (Attached P))
    (e : Channel P a p u0 n) (he : e ∈ retainedChannels P a p u0 n U) :
    e.val.1 ∈ retainedSites P a p u0 n U ∧ e.val.2 ∈ retainedSites P a p u0 n U := by
  have ht := (mem_retained P a p u0 n U e).mp he
  exact ⟨(mem_retained_site P a p u0 n U _).mpr
    (ht (channel_first_mem P a p u0 n e)),
    (mem_retained_site P a p u0 n U _).mpr (ht (channel_last_mem P a p u0 n e))⟩

/-- These boundary choices are finite input DATA, not physical horizon labels.
Disjointness and retention ensure an actual nonempty finite cut carrier. -/
structure Boundary (U : Set (Attached P)) where
  sources : Finset (SiteIndex P a p u0 n)
  sinks : Finset (SiteIndex P a p u0 n)
  sources_retained : sources ⊆ retainedSites P a p u0 n U
  sinks_retained : sinks ⊆ retainedSites P a p u0 n U
  separated : Disjoint sources sinks

def Cut {U : Set (Attached P)} (b : Boundary P a p u0 n U) :=
  {C : Finset (SiteIndex P a p u0 n) //
    C ⊆ retainedSites P a p u0 n U ∧ b.sources ⊆ C ∧ Disjoint C b.sinks}

instance cut_fintype {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    Fintype (Cut P a p u0 n b) := by
  unfold Cut
  exact Fintype.ofFinite _

def sourceCut {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    Cut P a p u0 n b := ⟨b.sources, b.sources_retained, Finset.Subset.refl _, b.separated⟩

instance cut_nonempty {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    Nonempty (Cut P a p u0 n b) := ⟨sourceCut P a p u0 n b⟩

/-- Directed incidence: selected native future channels leaving C. -/
def crossingChannels (U : Set (Attached P)) (C : Finset (SiteIndex P a p u0 n)) :
    Finset (Channel P a p u0 n) :=
  (retainedChannels P a p u0 n U).filter (fun e => e.val.1 ∈ C ∧ e.val.2 ∉ C)

/-- The profile is this function of finite cuts, before minimization. -/
def capacity (U : Set (Attached P)) (C : Finset (SiteIndex P a p u0 n)) : ℝ :=
  ∑ e ∈ crossingChannels P a p u0 n U C, channelWeight P a p u0 n e

def cutProfile {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (c : Cut P a p u0 n b) : ℝ := capacity P a p u0 n U c.val

theorem capacity_nonneg (U : Set (Attached P)) (C : Finset (SiteIndex P a p u0 n)) :
    0 ≤ capacity P a p u0 n U C :=
  Finset.sum_nonneg (fun e _ => channel_weight_nonneg P a p u0 n e)

/-- Exact edgewise restriction. It does not assert scalar min-cut naturality. -/
theorem crossing_restriction (U V : Set (Attached P))
    (C : Finset (SiteIndex P a p u0 n)) :
    crossingChannels P a p u0 n (U ∩ V) C =
      restrictChannels P a p u0 n (crossingChannels P a p u0 n U C) V := by
  ext e
  simp (config := {congrConsts := false}) only [crossingChannels, Finset.mem_filter, mem_retained, restrictChannels,
    Set.subset_inter_iff]
  tauto

theorem crossing_mono {U V : Set (Attached P)} (hVU : V ⊆ U)
    (C : Finset (SiteIndex P a p u0 n)) :
    crossingChannels P a p u0 n V C ⊆ crossingChannels P a p u0 n U C := by
  intro e he
  obtain ⟨he, hc⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨retained_mono P a p u0 n hVU he, hc⟩

def removedCapacity (U V : Set (Attached P)) (C : Finset (SiteIndex P a p u0 n)) : ℝ :=
  ∑ e ∈ crossingChannels P a p u0 n U C \ crossingChannels P a p u0 n V C,
    channelWeight P a p u0 n e

theorem removed_capacity_nonneg (U V : Set (Attached P))
    (C : Finset (SiteIndex P a p u0 n)) :
    0 ≤ removedCapacity P a p u0 n U V C :=
  Finset.sum_nonneg (fun e _ => channel_weight_nonneg P a p u0 n e)

/-- The exact removed-channel defect is for the SAME fixed vertex-side cut. -/
theorem capacity_removed_defect {U V : Set (Attached P)} (hVU : V ⊆ U)
    (C : Finset (SiteIndex P a p u0 n)) :
    capacity P a p u0 n U C = capacity P a p u0 n V C +
      removedCapacity P a p u0 n U V C := by
  have h := Finset.sum_sdiff (f := channelWeight P a p u0 n)
    (crossing_mono P a p u0 n hVU C)
  simpa (config := {congrConsts := false}) only [capacity, removedCapacity, add_comm] using h.symm

theorem capacity_mono {U V : Set (Attached P)} (hVU : V ⊆ U)
    (C : Finset (SiteIndex P a p u0 n)) :
    capacity P a p u0 n V C ≤ capacity P a p u0 n U C := by
  rw [capacity_removed_defect P a p u0 n hVU C]
  exact le_add_of_nonneg_right (removed_capacity_nonneg P a p u0 n U V C)

/-- Finite minimum existence is earned from the actual finite cut type. -/
theorem minimum_exists {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    ∃ c : Cut P a p u0 n b, ∀ d : Cut P a p u0 n b,
      cutProfile P a p u0 n b c ≤ cutProfile P a p u0 n b d := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Cut P a p u0 n b)) (cutProfile P a p u0 n b)
    ⟨sourceCut P a p u0 n b, Finset.mem_univ _⟩
  exact ⟨c, fun d => hmin d (Finset.mem_univ d)⟩

def minimumCut {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    Cut P a p u0 n b := Classical.choose (minimum_exists P a p u0 n b)

def minimumValue {U : Set (Attached P)} (b : Boundary P a p u0 n U) : ℝ :=
  cutProfile P a p u0 n b (minimumCut P a p u0 n b)

theorem minimum_lower_bound {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (c : Cut P a p u0 n b) : minimumValue P a p u0 n b ≤ cutProfile P a p u0 n b c :=
  Classical.choose_spec (minimum_exists P a p u0 n b) c

theorem minimum_attained {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    ∃ c : Cut P a p u0 n b, cutProfile P a p u0 n b c = minimumValue P a p u0 n b :=
  ⟨minimumCut P a p u0 n b, rfl⟩

theorem minimum_nonneg {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    0 ≤ minimumValue P a p u0 n b := capacity_nonneg P a p u0 n U _

/-- Reuse the SAME source/sink sets when both remain in the smaller domain. -/
def restrictBoundary {U V : Set (Attached P)} (b : Boundary P a p u0 n U)
    (hS : b.sources ⊆ retainedSites P a p u0 n V)
    (hT : b.sinks ⊆ retainedSites P a p u0 n V) : Boundary P a p u0 n V :=
  ⟨b.sources, b.sinks, hS, hT, b.separated⟩

def restrictCut {U V : Set (Attached P)} (b : Boundary P a p u0 n U)
    (hS : b.sources ⊆ retainedSites P a p u0 n V)
    (hT : b.sinks ⊆ retainedSites P a p u0 n V) (c : Cut P a p u0 n b) :
    Cut P a p u0 n (restrictBoundary P a p u0 n b hS hT) := by
  refine ⟨c.val ∩ retainedSites P a p u0 n V, Finset.inter_subset_right, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_inter.mpr ⟨c.property.2.1 hi, hS hi⟩
  · exact c.property.2.2.mono_left Finset.inter_subset_left

/-- Intersecting the cut's side with retained vertices changes no retained
channel incidence. This is the essential same-boundary min-cut adapter. -/
theorem crossing_cut_intersection (V : Set (Attached P))
    (C : Finset (SiteIndex P a p u0 n)) :
    crossingChannels P a p u0 n V (C ∩ retainedSites P a p u0 n V) =
      crossingChannels P a p u0 n V C := by
  ext e
  simp (config := {congrConsts := false}) only [crossingChannels, Finset.mem_filter]
  by_cases he : e ∈ retainedChannels P a p u0 n V
  · have hends := retained_channel_endpoints P a p u0 n V e he
    simp (config := {congrConsts := false}) only [he, true_and, Finset.mem_inter, hends.1, hends.2, and_true]
  · simp (config := {congrConsts := false}) only [he, false_and]

/-- Scalar min values can decrease: this inequality requires literal inclusion
V⊆U and the SAME source/sink sets retained in V. No equality is claimed. -/
theorem minimum_mono {U V : Set (Attached P)} (hVU : V ⊆ U)
    (b : Boundary P a p u0 n U)
    (hS : b.sources ⊆ retainedSites P a p u0 n V)
    (hT : b.sinks ⊆ retainedSites P a p u0 n V) :
    minimumValue P a p u0 n (restrictBoundary P a p u0 n b hS hT) ≤
      minimumValue P a p u0 n b := by
  let c := minimumCut P a p u0 n b
  have hmin := minimum_lower_bound P a p u0 n
    (restrictBoundary P a p u0 n b hS hT) (restrictCut P a p u0 n b hS hT c)
  have hcross := crossing_cut_intersection P a p u0 n V c.val
  change minimumValue P a p u0 n (restrictBoundary P a p u0 n b hS hT) ≤
    capacity P a p u0 n V (c.val ∩ retainedSites P a p u0 n V) at hmin
  have heq : capacity P a p u0 n V (c.val ∩ retainedSites P a p u0 n V) =
      capacity P a p u0 n V c.val := by
    unfold capacity
    rw [hcross]
  rw [heq] at hmin
  exact hmin.trans (capacity_mono P a p u0 n hVU c.val)

/-- Sharp control, conditional ONLY on an actual nondegenerate native arc.
The midpoint-deleted OPEN native domain contains both arc endpoints but loses
its full trace. Existence of such an arc is not smuggled into a record field. -/
theorem native_arc_interior_deletion {l r : ℝ} (arc : NativeArc P a p u0 l r)
    (hlr : l < r) :
    ∃ t ∈ Ioo l r, ∃ U : Set (Attached P), IsOpen U ∧ U ⊆ patch P a p u0 ∧
      arc.curve l ∈ U ∧ arc.curve r ∈ U ∧ ¬ arc.curve '' Icc l r ⊆ U := by
  let t : ℝ := (l + r) / 2
  have hlt : l < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  have htlr : t ∈ Icc l r := ⟨hlt.le, htr.le⟩
  have hl : arc.curve l ≠ arc.curve t := by
    intro h
    exact (arc.clock_strictMonoOn (left_mem_Icc.mpr hlr.le) htlr hlt).ne
      (congrArg (clock P a p u0) h)
  have hr : arc.curve r ≠ arc.curve t := by
    intro h
    exact (arc.clock_strictMonoOn htlr (right_mem_Icc.mpr hlr.le) htr).ne
      (congrArg (clock P a p u0) h.symm)
  refine ⟨t, ⟨hlt, htr⟩, patch P a p u0 \ {arc.curve t},
    (patch_open P a p u0).sdiff isClosed_singleton, Set.diff_subset,
    ⟨arc.retained l (left_mem_Icc.mpr hlr.le), ?_⟩,
    ⟨arc.retained r (right_mem_Icc.mpr hlr.le), ?_⟩, ?_⟩
  · exact fun h => hl (Set.mem_singleton_iff.mp h)
  · exact fun h => hr (Set.mem_singleton_iff.mp h)
  · intro h
    exact (h ⟨t, htlr, rfl⟩).2 (Set.mem_singleton (arc.curve t))

end SixBirdsQGGR.Continuum.C2KerrNativePathCapacity
end
