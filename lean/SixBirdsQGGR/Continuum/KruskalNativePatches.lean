import SixBirdsQGGR.Continuum.KruskalCausalBridges
import SixBirdsQGGR.Continuum.GlobalSphereVolume

/-!
P4895 SOURCE ONLY: no compiler/checker/axiom acceptance is claimed.
Original V2.C2.FAMILY, bounded declared native stationary Kruskal patch cover.

These domains are deliberate NEW CONSTRUCTION CHOICES, not domains supplied
by the source papers. On ALL FullTarget = UV<1 × ENTIRE actual Sphere:
  U_ext = {UV<0}, both stationary exterior wedges;
  U_rad = {U<0 or V<0}, accepted native radius-escape/radiative-access region;
  U_infall δ = {-δ<U and -δ<V}, for EVERY dimensionless real δ>0.
The native finite-arc order, actual metric/future cone, and ACTUAL spacetime
measure are restricted from the SAME full carrier. Ambient native arcs may
leave patches. No standard all-causal-curve/horizon/conformal-boundary, Hawking
radiation/entropy, finite global mass, discrete/capacity/quantum/joint, Kerr,
evaporation, metric reconstruction, or full original C2 completion is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2NativePatches
open C2GlobalSphere C2GlobalSphereVolume

def U_ext : Set FullTarget := {x | fullTargetU x * fullTargetV x < 0}
def U_rad : Set FullTarget := {x | fullTargetU x < 0 ∨ fullTargetV x < 0}
def U_infall (δ : ℝ) : Set FullTarget := {x | -δ < fullTargetU x ∧ -δ < fullTargetV x}

inductive PatchName where
  | ext | infall | rad
  deriving DecidableEq, Fintype

def region (δ : ℝ) : PatchName → Set FullTarget
  | .ext => U_ext
  | .infall => U_infall δ
  | .rad => U_rad

theorem ext_open : IsOpen U_ext :=
  isOpen_lt (continuous_fullTargetU.mul continuous_fullTargetV) continuous_const

theorem rad_eq_coordinateEscapeRegion : U_rad = coordinateEscapeRegion := rfl

theorem rad_open : IsOpen U_rad := coordinateEscapeRegion_isOpen

theorem infall_open (δ : ℝ) : IsOpen (U_infall δ) :=
  (isOpen_lt continuous_const continuous_fullTargetU).inter
    (isOpen_lt continuous_const continuous_fullTargetV)

theorem region_open (δ : ℝ) (i : PatchName) : IsOpen (region δ i) := by
  cases i
  · exact ext_open
  · exact infall_open δ
  · exact rad_open

theorem region_measurable (δ : ℝ) (i : PatchName) : MeasurableSet (region δ i) :=
  (region_open δ i).measurableSet

/-- Actual native point with an unrestricted actual sphere angle. -/
def point (U V : ℝ) (p : Sphere) (hUV : U * V < 1) : FullTarget :=
  ⟨(angles U V, p), by simpa (config := {congrConsts := false}) [productDomain, angles] using hUV⟩

@[simp] theorem point_U (U V : ℝ) (p : Sphere) (hUV : U * V < 1) :
    fullTargetU (point U V p hUV) = U := by simp (config := {congrConsts := false}) [point, fullTargetU, angles]

@[simp] theorem point_V (U V : ℝ) (p : Sphere) (hUV : U * V < 1) :
    fullTargetV (point U V p hUV) = V := by simp (config := {congrConsts := false}) [point, fullTargetV, angles]

@[simp] theorem point_angle (U V : ℝ) (p : Sphere) (hUV : U * V < 1) :
    (point U V p hUV).val.2 = p := rfl

theorem ext_subset_rad : U_ext ⊆ U_rad := by
  intro x hx
  change fullTargetU x * fullTargetV x < 0 at hx
  rcases mul_neg_iff.mp hx with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

/-- Both future horizons and the entire future quadrant are retained. -/
def futureQuadrant : Set FullTarget := {x | 0 ≤ fullTargetU x ∧ 0 ≤ fullTargetV x}

theorem futureQuadrant_subset_infall (δ : ℝ) (hδ : 0 < δ) :
    futureQuadrant ⊆ U_infall δ := by
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

theorem futureBoundary_subset_infall (δ : ℝ) (hδ : 0 < δ) :
    coordinateEscapeBoundary ⊆ U_infall δ := by
  intro x hx
  apply futureQuadrant_subset_infall δ hδ
  rcases hx with h | h
  · exact ⟨by linarith [h.1], h.2⟩
  · exact ⟨h.2, by linarith [h.1]⟩

theorem bifurcation_mem_infall (δ : ℝ) (hδ : 0 < δ) (p : Sphere) :
    fullTargetBifurcation p ∈ U_infall δ := by
  apply futureBoundary_subset_infall δ hδ
  rw [← frontier_coordinateEscapeRegion]
  exact fullTargetBifurcation_mem_frontier p

theorem bifurcation_not_mem_rad (p : Sphere) : fullTargetBifurcation p ∉ U_rad := by
  simp (config := {congrConsts := false}) [U_rad, fullTargetU, fullTargetV, fullTargetBifurcation, bifurcationSphere, angles]

theorem bifurcation_not_mem_ext (p : Sphere) : fullTargetBifurcation p ∉ U_ext := by
  simp (config := {congrConsts := false}) [U_ext, fullTargetU, fullTargetV, fullTargetBifurcation, bifurcationSphere, angles]

theorem ext_nonempty_all_angles (p : Sphere) :
    ∃ x ∈ U_ext, x.val.2 = p := by
  refine ⟨point (-(1/2)) (1/2) p (by norm_num), ?_, rfl⟩
  norm_num [U_ext]

theorem both_exterior_wedges_all_angles (p : Sphere) :
    point (-(1/2)) (1/2) p (by norm_num) ∈ U_ext ∧
      point (1/2) (-(1/2)) p (by norm_num) ∈ U_ext := by
  constructor <;> norm_num [U_ext]

theorem rad_nonempty_all_angles (p : Sphere) :
    ∃ x ∈ U_rad, x.val.2 = p := by
  obtain ⟨x, hx, hp⟩ := ext_nonempty_all_angles p
  exact ⟨x, ext_subset_rad hx, hp⟩

theorem region_nonempty (δ : ℝ) (hδ : 0 < δ) (i : PatchName) : (region δ i).Nonempty := by
  cases i
  · obtain ⟨x, hx, _⟩ := ext_nonempty_all_angles north
    exact ⟨x, hx⟩
  · exact ⟨fullTargetBifurcation north, bifurcation_mem_infall δ hδ north⟩
  · obtain ⟨x, hx, _⟩ := rad_nonempty_all_angles north
    exact ⟨x, hx⟩

theorem ext_ne_rad : U_ext ≠ U_rad := by
  let x := point (-(1/2)) (-(1/2)) north (by norm_num)
  have hx : x ∈ U_rad := by norm_num [x, U_rad]
  have hn : x ∉ U_ext := by norm_num [x, U_ext]
  intro h
  exact hn (h.symm ▸ hx)

theorem ext_ne_infall (δ : ℝ) (hδ : 0 < δ) : U_ext ≠ U_infall δ := by
  intro h
  exact bifurcation_not_mem_ext north (h.symm ▸ bifurcation_mem_infall δ hδ north)

theorem rad_ne_infall (δ : ℝ) (hδ : 0 < δ) : U_rad ≠ U_infall δ := by
  intro h
  exact bifurcation_not_mem_rad north (h.symm ▸ bifurcation_mem_infall δ hδ north)

theorem region_pairwise_distinct (δ : ℝ) (hδ : 0 < δ) :
    Pairwise (fun i j : PatchName => region δ i ≠ region δ j) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact ext_ne_infall δ hδ
  · exact ext_ne_rad
  · exact (ext_ne_infall δ hδ).symm
  · exact (hij rfl).elim
  · exact (rad_ne_infall δ hδ).symm
  · exact ext_ne_rad.symm
  · exact rad_ne_infall δ hδ
  · exact (hij rfl).elim

/-- All native points are covered; negative/negative white-hole points belong
to rad, future points and bifurcation belong to infall, with no collar bound. -/
theorem named_cover (δ : ℝ) (hδ : 0 < δ) : (U_ext ∪ U_infall δ) ∪ U_rad = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ U_rad
  · exact Or.inr hx
  · have hU : 0 ≤ fullTargetU x := by
      by_contra h
      exact hx (Or.inl (lt_of_not_ge h))
    have hV : 0 ≤ fullTargetV x := by
      by_contra h
      exact hx (Or.inr (lt_of_not_ge h))
    exact Or.inl (Or.inr (futureQuadrant_subset_infall δ hδ ⟨hU, hV⟩))

theorem region_cover (δ : ℝ) (hδ : 0 < δ) : (⋃ i : PatchName, region δ i) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ (U_ext ∪ U_infall δ) ∪ U_rad := by rw [named_cover δ hδ]; trivial
  rcases hx with (h | h) | h
  · exact mem_iUnion.mpr ⟨.ext, h⟩
  · exact mem_iUnion.mpr ⟨.infall, h⟩
  · exact mem_iUnion.mpr ⟨.rad, h⟩

/-- Every collar has an actual triple-overlap point at EVERY sphere angle. -/
theorem triple_overlap_all_angles (δ : ℝ) (hδ : 0 < δ) (p : Sphere) :
    ∃ x : FullTarget, x ∈ U_ext ∧ x ∈ U_infall δ ∧ x ∈ U_rad ∧ x.val.2 = p := by
  let x := point (-δ/2) (δ/2) p (by nlinarith [sq_nonneg δ])
  have he : x ∈ U_ext := by
    change fullTargetU x * fullTargetV x < 0
    simp (config := {congrConsts := false}) only [x, point_U, point_V]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hi : x ∈ U_infall δ := by
    change -δ < fullTargetU x ∧ -δ < fullTargetV x
    simp (config := {congrConsts := false}) only [x, point_U, point_V]
    constructor <;> linarith
  exact ⟨x, he, hi, ext_subset_rad he, rfl⟩

/-- Exact return to the ALREADY ACCEPTED actual-curve radius-escape predicate. -/
theorem rad_eq_native_escape (M : ℝ) (hM : 0 < M) :
    U_rad = {x : FullTarget | NativeRadiusEscapes M hM x.val} :=
  (nativeRadiusEscapeRegion_eq M hM).symm

theorem rad_frontier : frontier U_rad = coordinateEscapeBoundary :=
  frontier_coordinateEscapeRegion

theorem rad_frontier_radius (M : ℝ) (hM : 0 < M) (x : FullTarget)
    (hx : x ∈ frontier U_rad) : productRadius M hM x.val = 2 * M :=
  frontier_coordinateEscapeRegion_radius M hM x hx

theorem rad_frontier_subset_infall (δ : ℝ) (hδ : 0 < δ) :
    frontier U_rad ⊆ U_infall δ := by
  rw [rad_frontier]
  exact futureBoundary_subset_infall δ hδ

theorem causal_coordinates {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (hxy : NativeCausal M hM x y) :
    fullTargetU x ≤ fullTargetU y ∧ fullTargetV x ≤ fullTargetV y :=
  ⟨(nativeCausal_invariant hxy).1, (nativeCausal_invariant hxy).2.1⟩

theorem infall_future_invariant (δ : ℝ) {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (hx : x ∈ U_infall δ) (hxy : NativeCausal M hM x y) : y ∈ U_infall δ :=
  ⟨hx.1.trans_le (causal_coordinates hxy).1, hx.2.trans_le (causal_coordinates hxy).2⟩

theorem rad_past_invariant {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (hy : y ∈ U_rad) (hxy : NativeCausal M hM x y) : x ∈ U_rad := by
  rcases hy with h | h
  · exact Or.inl ((causal_coordinates hxy).1.trans_lt h)
  · exact Or.inr ((causal_coordinates hxy).2.trans_lt h)

/-- Actual order-convexity in the accepted native finite-arc order. -/
def NativeOrderConvex (M : ℝ) (hM : 0 < M) (s : Set FullTarget) : Prop :=
  ∀ {x z y : FullTarget}, x ∈ s → y ∈ s →
    NativeCausal M hM x z → NativeCausal M hM z y → z ∈ s

theorem infall_orderConvex (M : ℝ) (hM : 0 < M) (δ : ℝ) :
    NativeOrderConvex M hM (U_infall δ) := by
  intro x z y hx hy hxz hzy
  exact infall_future_invariant δ hx hxz

theorem rad_orderConvex (M : ℝ) (hM : 0 < M) : NativeOrderConvex M hM U_rad := by
  intro x z y hx hy hxz hzy
  exact rad_past_invariant hy hzy

theorem ext_orderConvex (M : ℝ) (hM : 0 < M) : NativeOrderConvex M hM U_ext := by
  intro x z y hx hy hxz hzy
  change fullTargetU x * fullTargetV x < 0 at hx
  change fullTargetU y * fullTargetV y < 0 at hy
  change fullTargetU z * fullTargetV z < 0
  have hxz' := causal_coordinates hxz
  have hzy' := causal_coordinates hzy
  rcases mul_neg_iff.mp hx with hx | hx
  · have hzU : 0 < fullTargetU z := hx.1.trans_le hxz'.1
    have hyU : 0 < fullTargetU y := hzU.trans_le hzy'.1
    have hyV : fullTargetV y < 0 := by
      by_contra h
      have hp := mul_nonneg hyU.le (le_of_not_gt h)
      exact (not_lt_of_ge hp) hy
    exact mul_neg_of_pos_of_neg hzU (hzy'.2.trans_lt hyV)
  · have hzV : 0 < fullTargetV z := hx.2.trans_le hxz'.2
    have hyV : 0 < fullTargetV y := hzV.trans_le hzy'.2
    have hyU : fullTargetU y < 0 := by
      by_contra h
      have hp := mul_nonneg (le_of_not_gt h) hyV.le
      exact (not_lt_of_ge hp) hy
    exact mul_neg_of_neg_of_pos (hzy'.1.trans_lt hyU) hzV

theorem region_orderConvex (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) :
    NativeOrderConvex M hM (region δ i) := by
  cases i
  · exact ext_orderConvex M hM
  · exact infall_orderConvex M hM δ
  · exact rad_orderConvex M hM

/- Generic subtype inclusions are actual maps; all laws below are constructed
from accepted ambient order and actual measure, not fields of a gluing record. -/
def «include» {s t : Set FullTarget} (h : s ⊆ t) (x : s) : t := ⟨x.val, h x.property⟩

theorem include_continuous {s t : Set FullTarget} (h : s ⊆ t) : Continuous («include» h) :=
  continuous_subtype_val.subtype_mk (fun x => h x.property)

theorem include_measurable {s t : Set FullTarget} (h : s ⊆ t) : Measurable («include» h) :=
  (include_continuous h).measurable

theorem include_injective {s t : Set FullTarget} (h : s ⊆ t) : Injective («include» h) := by
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : t => z.val) hxy)

def inducedOrder (M : ℝ) (hM : 0 < M) (s : Set FullTarget) : PartialOrder s where
  le := fun x y => NativeCausal M hM x.val y.val
  lt := fun x y => NativeCausal M hM x.val y.val ∧ ¬NativeCausal M hM y.val x.val
  le_refl := fun x => nativeCausal_refl M hM x.val
  le_trans := fun _ _ _ hxy hyz => nativeCausal_trans hxy hyz
  le_antisymm := fun x y hxy hyx => Subtype.ext (nativeCausal_antisymmetric M hM _ _ hxy hyx)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def inclusionOrderEmbedding (M : ℝ) (hM : 0 < M) (s : Set FullTarget) :
    @OrderEmbedding s FullTarget (inducedOrder M hM s).toPreorder.toLE
      (nativeCausalOrder M hM).toPreorder.toLE where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := fun {x y} => Iff.rfl

def includeOrderEmbedding (M : ℝ) (hM : 0 < M) {s t : Set FullTarget} (h : s ⊆ t) :
    @OrderEmbedding s t (inducedOrder M hM s).toPreorder.toLE
      (inducedOrder M hM t).toPreorder.toLE where
  toFun := «include» h
  inj' := include_injective h
  map_rel_iff' := fun {x y} => Iff.rfl

abbrev Patch (δ : ℝ) (i : PatchName) := ↥(region δ i)
abbrev Overlap (δ : ℝ) (i j : PatchName) := ↥(region δ i ∩ region δ j)
abbrev Triple (δ : ℝ) (i j k : PatchName) := ↥(region δ i ∩ (region δ j ∩ region δ k))

def patchTarget (δ : ℝ) (i : PatchName) : Patch δ i → FullTarget := Subtype.val
def overlapTarget (δ : ℝ) (i j : PatchName) : Overlap δ i j → FullTarget := Subtype.val
def overlapLeft (δ : ℝ) (i j : PatchName) : Overlap δ i j → Patch δ i := «include» inter_subset_left
def overlapRight (δ : ℝ) (i j : PatchName) : Overlap δ i j → Patch δ j := «include» inter_subset_right

theorem patchTarget_continuous (δ : ℝ) (i : PatchName) : Continuous (patchTarget δ i) :=
  continuous_subtype_val
theorem patchTarget_measurable (δ : ℝ) (i : PatchName) : Measurable (patchTarget δ i) :=
  continuous_subtype_val.measurable
theorem overlapTarget_continuous (δ : ℝ) (i j : PatchName) : Continuous (overlapTarget δ i j) :=
  continuous_subtype_val
theorem overlapLeft_continuous (δ : ℝ) (i j : PatchName) : Continuous (overlapLeft δ i j) :=
  include_continuous _
theorem overlapRight_continuous (δ : ℝ) (i j : PatchName) : Continuous (overlapRight δ i j) :=
  include_continuous _
theorem overlapTarget_measurable (δ : ℝ) (i j : PatchName) : Measurable (overlapTarget δ i j) :=
  continuous_subtype_val.measurable
theorem overlapLeft_measurable (δ : ℝ) (i j : PatchName) : Measurable (overlapLeft δ i j) :=
  (overlapLeft_continuous δ i j).measurable
theorem overlapRight_measurable (δ : ℝ) (i j : PatchName) : Measurable (overlapRight δ i j) :=
  (overlapRight_continuous δ i j).measurable

theorem overlap_measurable (δ : ℝ) (i j : PatchName) :
    MeasurableSet (region δ i ∩ region δ j) :=
  (region_measurable δ i).inter (region_measurable δ j)

def patchOrderEmbedding (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) :=
  inclusionOrderEmbedding M hM (region δ i)
def overlapOrderEmbedding (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :=
  inclusionOrderEmbedding M hM (region δ i ∩ region δ j)
def overlapLeftOrderEmbedding (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :=
  includeOrderEmbedding M hM (show region δ i ∩ region δ j ⊆ region δ i from inter_subset_left)
def overlapRightOrderEmbedding (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :=
  includeOrderEmbedding M hM (show region δ i ∩ region δ j ⊆ region δ j from inter_subset_right)

theorem overlap_target_compatibility (δ : ℝ) (i j : PatchName) (x : Overlap δ i j) :
    patchTarget δ i (overlapLeft δ i j x) =
      patchTarget δ j (overlapRight δ i j x) := rfl

/-- Actual identity-on-points overlap transition, with both directions built. -/
def overlapTransition (δ : ℝ) (i j : PatchName) : Overlap δ i j ≃ₜ Overlap δ j i where
  toFun x := ⟨x.val, x.property.2, x.property.1⟩
  invFun x := ⟨x.val, x.property.2, x.property.1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x => ⟨x.property.2, x.property.1⟩)
  continuous_invFun := continuous_subtype_val.subtype_mk (fun x => ⟨x.property.2, x.property.1⟩)

def tripleIJ (δ : ℝ) (i j k : PatchName) : Triple δ i j k → Overlap δ i j :=
  «include» (fun _ hx => ⟨hx.1, hx.2.1⟩)
def tripleJK (δ : ℝ) (i j k : PatchName) : Triple δ i j k → Overlap δ j k :=
  «include» (fun _ hx => hx.2)
def tripleIK (δ : ℝ) (i j k : PatchName) : Triple δ i j k → Overlap δ i k :=
  «include» (fun _ hx => ⟨hx.1, hx.2.2⟩)

theorem triple_cocycle_at_middle (δ : ℝ) (i j k : PatchName) (x : Triple δ i j k) :
    overlapRight δ i j (tripleIJ δ i j k x) =
      overlapLeft δ j k (tripleJK δ i j k x) := rfl

theorem triple_target_cocycle (δ : ℝ) (i j k : PatchName) (x : Triple δ i j k) :
    overlapTarget δ i j (tripleIJ δ i j k x) =
      overlapTarget δ i k (tripleIK δ i j k x) ∧
    overlapTarget δ i k (tripleIK δ i j k x) =
      overlapTarget δ j k (tripleJK δ i j k x) := ⟨rfl, rfl⟩

theorem overlap_order_compatibility (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName)
    (x y : Overlap δ i j) :
    NativeCausal M hM (patchTarget δ i (overlapLeft δ i j x))
      (patchTarget δ i (overlapLeft δ i j y)) ↔
    NativeCausal M hM (patchTarget δ j (overlapRight δ i j x))
      (patchTarget δ j (overlapRight δ i j y)) := Iff.rfl

/-- The ACTUAL ambient tangent fiber and metric are restricted, not rebuilt. -/
abbrev patchFiber (δ : ℝ) (i : PatchName) (x : Patch δ i) := Fiber x.val.val
theorem patch_fiber_dimension (δ : ℝ) (i : PatchName) (x : Patch δ i) :
    Module.finrank ℝ (patchFiber δ i x) = 4 := fiber_finrank x.val.val
def patchPairing (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) (x : Patch δ i)
    (u v : patchFiber δ i x) : ℝ := productPairing M hM x.val.val u v
def patchFuture (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) (x : Patch δ i)
    (u : patchFiber δ i x) : Prop := ProductFuture M hM x.val.val u
def patchOrientation (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) (x : Patch δ i) :
    patchFiber δ i x := productOrientation M hM x.val.val

theorem overlap_metric_compatibility (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName)
    (x : Overlap δ i j) (u v : Fiber x.val.val) :
    patchPairing M hM δ i (overlapLeft δ i j x) u v =
      patchPairing M hM δ j (overlapRight δ i j x) u v := rfl

theorem overlap_future_compatibility (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName)
    (x : Overlap δ i j) (u : Fiber x.val.val) :
    patchFuture M hM δ i (overlapLeft δ i j x) u ↔
      patchFuture M hM δ j (overlapRight δ i j x) u := Iff.rfl

theorem overlap_orientation_compatibility (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName)
    (x : Overlap δ i j) :
    patchOrientation M hM δ i (overlapLeft δ i j x) =
      patchOrientation M hM δ j (overlapRight δ i j x) := rfl

/-- Actual native measure, the SAME direct spacetime comap expression used by
P4890.nativeMeasure. No uncompiled P4876/P4890 import is needed by this packet. -/
def globalMeasure (M : ℝ) (hM : 0 < M) : Measure FullTarget :=
  (spacetimeMeasure M hM).comap (Subtype.val : FullTarget → ProductSpace)

theorem globalMeasure_actual (M : ℝ) (hM : 0 < M) (s : Set FullTarget) :
    globalMeasure M hM s = spacetimeMeasure M hM (Subtype.val '' s) :=
  comap_subtype_coe_apply productDomain_open.measurableSet _ _

theorem globalMeasure_ambient_return (M : ℝ) (hM : 0 < M) :
    (globalMeasure M hM).map Subtype.val = (spacetimeMeasure M hM).restrict productDomain :=
  map_comap_subtype_coe productDomain_open.measurableSet _

def volumeOn (M : ℝ) (hM : 0 < M) (s : Set FullTarget) : Measure s :=
  (globalMeasure M hM).comap Subtype.val

theorem volumeOn_pushforward (M : ℝ) (hM : 0 < M) (s : Set FullTarget)
    (hs : MeasurableSet s) :
    (volumeOn M hM s).map Subtype.val = (globalMeasure M hM).restrict s :=
  map_comap_subtype_coe hs _

theorem volumeOn_actual (M : ℝ) (hM : 0 < M) (s : Set FullTarget)
    (hs : MeasurableSet s) (a : Set s) :
    volumeOn M hM s a = spacetimeMeasure M hM ((fun x : s => x.val.val) '' a) := by
  rw [volumeOn, comap_subtype_coe_apply hs, globalMeasure_actual]
  simp (config := {congrConsts := false}) only [image_image, Function.comp_def]

/-- Exact volume compatibility for EVERY actual measurable subset inclusion.
No finiteness or sigma-finiteness assumption is needed. -/
theorem include_volume_return (M : ℝ) (hM : 0 < M) {s t : Set FullTarget}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    (volumeOn M hM s).map («include» h) =
      (volumeOn M hM t).restrict ((Subtype.val : t → FullTarget) ⁻¹' s) := by
  apply (MeasurableEmbedding.subtype_coe ht).map_injective
  rw [Measure.map_map continuous_subtype_val.measurable (include_continuous h).measurable]
  change (volumeOn M hM s).map Subtype.val =
    ((volumeOn M hM t).restrict ((Subtype.val : t → FullTarget) ⁻¹' s)).map Subtype.val
  rw [volumeOn_pushforward M hM s hs,
    ← Measure.restrict_map continuous_subtype_val.measurable hs,
    volumeOn_pushforward M hM t ht, Measure.restrict_restrict hs,
    inter_eq_left.mpr h]

def patchVolume (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) : Measure (Patch δ i) :=
  volumeOn M hM (region δ i)
def overlapVolume (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) : Measure (Overlap δ i j) :=
  volumeOn M hM (region δ i ∩ region δ j)

theorem patchVolume_pushforward (M : ℝ) (hM : 0 < M) (δ : ℝ) (i : PatchName) :
    (patchVolume M hM δ i).map (patchTarget δ i) =
      (globalMeasure M hM).restrict (region δ i) :=
  volumeOn_pushforward M hM _ (region_measurable δ i)

theorem overlapVolume_pushforward (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :
    (overlapVolume M hM δ i j).map (overlapTarget δ i j) =
      (globalMeasure M hM).restrict (region δ i ∩ region δ j) :=
  volumeOn_pushforward M hM _ (overlap_measurable δ i j)

theorem overlapLeft_volume_return (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :
    (overlapVolume M hM δ i j).map (overlapLeft δ i j) =
      (patchVolume M hM δ i).restrict
        ((patchTarget δ i) ⁻¹' (region δ i ∩ region δ j)) :=
  include_volume_return M hM (overlap_measurable δ i j) (region_measurable δ i) inter_subset_left

theorem overlapRight_volume_return (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :
    (overlapVolume M hM δ i j).map (overlapRight δ i j) =
      (patchVolume M hM δ j).restrict
        ((patchTarget δ j) ⁻¹' (region δ i ∩ region δ j)) :=
  include_volume_return M hM (overlap_measurable δ i j) (region_measurable δ j) inter_subset_right

theorem overlap_volume_global_compatibility (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :
    ((overlapVolume M hM δ i j).map (overlapLeft δ i j)).map (patchTarget δ i) =
      ((overlapVolume M hM δ i j).map (overlapRight δ i j)).map (patchTarget δ j) := by
  rw [Measure.map_map (patchTarget_measurable δ i) (overlapLeft_continuous δ i j).measurable,
    Measure.map_map (patchTarget_measurable δ j) (overlapRight_continuous δ i j).measurable]
  rfl

/-- The overlap coordinate switch preserves the ACTUAL pulled-back volume. -/
theorem overlapTransition_volume (M : ℝ) (hM : 0 < M) (δ : ℝ) (i j : PatchName) :
    (overlapVolume M hM δ i j).map (overlapTransition δ i j) = overlapVolume M hM δ j i := by
  apply (MeasurableEmbedding.subtype_coe (overlap_measurable δ j i)).map_injective
  rw [Measure.map_map continuous_subtype_val.measurable
    (overlapTransition δ i j).continuous.measurable]
  change (overlapVolume M hM δ i j).map (overlapTarget δ i j) =
    (overlapVolume M hM δ j i).map (overlapTarget δ j i)
  rw [overlapVolume_pushforward, overlapVolume_pushforward, inter_comm]

/-- Actual covering local volumes determine the global measure uniquely.
This gluing return does not sum overlapping masses or assume finite total mass. -/
theorem patch_volumes_determine_global (M : ℝ) (hM : 0 < M) (δ : ℝ) (hδ : 0 < δ)
    (ν : Measure FullTarget)
    (hν : ∀ i : PatchName, ν.restrict (region δ i) =
      (patchVolume M hM δ i).map (patchTarget δ i)) : ν = globalMeasure M hM := by
  apply Measure.ext_of_iUnion_eq_univ (region_cover δ hδ)
  intro i
  rw [hν i, patchVolume_pushforward]

end SixBirdsQGGR.Continuum.C2NativePatches
end
