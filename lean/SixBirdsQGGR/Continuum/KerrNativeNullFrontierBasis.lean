import SixBirdsQGGR.Continuum.KerrNativeSampling
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
P5704. ORIGINAL V2.C2.JOINT / V2.C2.CONSUMPTION. SOURCE ONLY.
Constructed actual native null-frontier ball basis, not a supplied basis or
nullity premise. P5701 remains pending and is NOT imported. Its exact region
hypotheses are returned as a conjunction, without assuming any of its limits.
Root owns compilation/axiom inspection/acceptance. No C2 closure is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal NNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeNullFrontierBasis
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeGlobalMeasure C2KerrNativeSampling

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

/-- Earned by actual local finiteness and native second countability, with
no finite-global-volume or proper-metric premise. -/
instance nativeVolume_sigmaFinite : SigmaFinite (nativeVolume P) :=
  MeasureTheory.sigmaFinite_of_locallyFinite

def badRadii (x : Attached P) : Set ℝ :=
  {r | 0 < nativeVolume P (sphere x r)}

/-- The distance level sets are actual spheres for the SAME auxiliary metric.
Only countably many can carry positive actual native volume at each center. -/
theorem badRadii_countable (x : Attached P) : (badRadii P x).Countable := by
  have h := Measure.countable_meas_level_set_pos
    (μ := nativeVolume P) (g := fun y : Attached P => dist y x)
    ((continuous_id.dist continuous_const).measurable)
  exact h

theorem sphere_null_of_not_bad (x : Attached P) (r : ℝ)
    (hr : r ∉ badRadii P x) : nativeVolume P (sphere x r) = 0 := by
  exact le_antisymm (le_of_not_gt hr) (zero_le _)

theorem frontier_ball_null_of_not_bad (x : Attached P) (r : ℝ)
    (hr : r ∉ badRadii P x) : nativeVolume P (frontier (ball x r)) = 0 :=
  measure_mono_null frontier_ball_subset_sphere (sphere_null_of_not_bad P x r hr)

/-- Every nonempty real interval has a good radius; positivity is requested
separately below, since an interval entirely below zero has no positive point. -/
theorem exists_good_radius_between (x : Attached P) (a b : ℝ) (hab : a < b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ nativeVolume P (sphere x r) = 0 := by
  obtain ⟨r,hr,hint⟩ := ((badRadii_countable P x).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨r,hint.1,hint.2,sphere_null_of_not_bad P x r hr⟩

/-- Positive good radii exist in every interval meeting the positive axis. -/
theorem exists_positive_good_radius (x : Attached P) (a b : ℝ)
    (hab : a < b) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ a < r ∧ r < b ∧ nativeVolume P (sphere x r) = 0 := by
  obtain ⟨r,hr,hrb,hn⟩ := exists_good_radius_between P x (max a 0) b
    (max_lt hab hb)
  exact ⟨r,(le_max_right a 0).trans_lt hr,(le_max_left a 0).trans_lt hr,hrb,hn⟩

def scale (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

/-- Freeze only the primitive per-center/per-scale good-radius choice.
Its nullity and all basis endpoints are subsequently proved. -/
def radius (x : Attached P) (n : ℕ) : ℝ :=
  Classical.choose (exists_good_radius_between P x (scale n/2) (scale n)
    (by have h := scale_pos n; linarith))

theorem radius_bounds (x : Attached P) (n : ℕ) :
    scale n/2 < radius P x n ∧ radius P x n < scale n :=
  ⟨(Classical.choose_spec (exists_good_radius_between P x (scale n/2) (scale n)
      (by have h := scale_pos n; linarith))).1,
    (Classical.choose_spec (exists_good_radius_between P x (scale n/2) (scale n)
      (by have h := scale_pos n; linarith))).2.1⟩

theorem radius_sphere_null (x : Attached P) (n : ℕ) :
    nativeVolume P (sphere x (radius P x n)) = 0 :=
  (Classical.choose_spec (exists_good_radius_between P x (scale n/2) (scale n)
    (by have h := scale_pos n; linarith))).2.2

theorem radius_pos (x : Attached P) (n : ℕ) : 0 < radius P x n :=
  (half_pos (scale_pos n)).trans (radius_bounds P x n).1

/-- Standard dense-sequence construction from the already earned actual
second countability and actual nonempty carrier; no density field supplied. -/
def center : ℕ → Attached P := denseSeq (Attached P)

theorem center_dense : DenseRange (center P) := denseRange_denseSeq (Attached P)

abbrev BallIndex := ℕ × ℕ

def basisBall (i : BallIndex) : Set (Attached P) :=
  ball (center P i.1) (radius P (center P i.1) i.2)

def ballFamily : Set (Set (Attached P)) := range (basisBall P)

theorem ballFamily_countable : (ballFamily P).Countable := countable_range _

theorem basisBall_open (i : BallIndex) : IsOpen (basisBall P i) := isOpen_ball

theorem basisBall_nonempty (i : BallIndex) : (basisBall P i).Nonempty :=
  ⟨center P i.1, mem_ball_self (radius_pos P _ _)⟩

theorem basisBall_frontier_null (i : BallIndex) :
    nativeVolume P (frontier (basisBall P i)) = 0 :=
  measure_mono_null frontier_ball_subset_sphere (radius_sphere_null P _ _)

/-- Direct return to the exact measurable/null-frontier conjunction in the
pending P5701 Region interface. It does not depend on P5701's acceptance. -/
theorem basisBall_region_hypotheses (i : BallIndex) :
    MeasurableSet (basisBall P i) ∧ nativeVolume P (frontier (basisBall P i)) = 0 :=
  ⟨(basisBall_open P i).measurableSet,basisBall_frontier_null P i⟩

/-- The chosen balls refine EVERY native open neighborhood. Scale and center
are chosen before using the good-radius bounds, so no endpoint is a premise. -/
theorem basisBall_refines (x : Attached P) (U : Set (Attached P))
    (hx : x ∈ U) (hU : IsOpen U) :
    ∃ i : BallIndex, x ∈ basisBall P i ∧ basisBall P i ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε/2)
  have hn' : scale n < ε/2 := hn
  obtain ⟨k,hk⟩ := (center_dense P).exists_dist_lt x
    (half_pos (scale_pos n))
  refine ⟨(k,n),?_,?_⟩
  · exact hk.trans (radius_bounds P (center P k) n).1
  · intro y hy
    apply hball
    have hyr : dist y (center P k) < radius P (center P k) n := hy
    have hcx : dist (center P k) x < scale n/2 := by simpa (config := {congrConsts := false}) only [dist_comm] using hk
    have hr := (radius_bounds P (center P k) n).2
    have htri := dist_triangle y (center P k) x
    change dist y x < ε
    linarith

theorem ballFamily_isTopologicalBasis : IsTopologicalBasis (ballFamily P) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨i,rfl⟩
    exact basisBall_open P i
  · intro x U hx hU
    obtain ⟨i,hxi,hi⟩ := basisBall_refines P x U hx hU
    exact ⟨basisBall P i,⟨i,rfl⟩,hxi,hi⟩

theorem basisBall_cover : (⋃ i : BallIndex, basisBall P i) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,_⟩ := basisBall_refines P x univ (mem_univ x) isOpen_univ
  exact mem_iUnion.mpr ⟨i,hi⟩

theorem ballFamily_borel_generation :
    borel (Attached P) = MeasurableSpace.generateFrom (ballFamily P) :=
  (ballFamily_isTopologicalBasis P).borel_eq_generateFrom

/-- A genuinely point-separating family on the actual metric carrier. -/
theorem basisBall_separates (x y : Attached P) (hxy : x ≠ y) :
    ∃ i : BallIndex, x ∈ basisBall P i ∧ y ∉ basisBall P i := by
  obtain ⟨i,hxi,hi⟩ := basisBall_refines P x (ball x (dist x y))
    (mem_ball_self (dist_pos.mpr hxy)) isOpen_ball
  refine ⟨i,hxi,?_⟩
  intro hy
  have h := hi hy
  have hn : dist x y < dist x y := by simpa (config := {congrConsts := false}) only [mem_ball,dist_comm] using h
  exact (lt_irrefl _) hn

/-- Distinct ACTUAL corner points make the nontriviality claim nonvacuous.
The construction keeps both roots and all corner tags in the original sum. -/
theorem exists_proper_basisBall :
    ∃ i : BallIndex, (basisBall P i).Nonempty ∧ basisBall P i ≠ univ := by
  let x : Attached P := Sum.inr ((false,0),north)
  let y : Attached P := Sum.inr ((true,0),north)
  have hxy : x ≠ y := by
    intro h
    dsimp only [x,y] at h
    have htag : (false : Bool) = true :=
      congrArg Prod.fst (congrArg Prod.fst (Sum.inr.inj h))
    cases htag
  obtain ⟨i,hi,hyi⟩ := basisBall_separates P x y hxy
  refine ⟨i,⟨x,hi⟩,?_⟩
  intro heq
  apply hyi
  rw [heq]
  exact mem_univ y

/-- One assembled actual-domain endpoint: a constructed countable Borel-
generating native basis, every member a valid null-frontier region, including
a nonempty proper member. None of these endpoints is an input field. -/
theorem native_null_frontier_basis :
    ∃ B : Set (Set (Attached P)), B.Countable ∧ IsTopologicalBasis B ∧
      borel (Attached P) = MeasurableSpace.generateFrom B ∧
      (∀ U ∈ B, MeasurableSet U ∧ nativeVolume P (frontier U) = 0) ∧
      ∃ U ∈ B, U.Nonempty ∧ U ≠ univ := by
  refine ⟨ballFamily P,ballFamily_countable P,ballFamily_isTopologicalBasis P,
    ballFamily_borel_generation P,?_,?_⟩
  · rintro U ⟨i,rfl⟩
    exact basisBall_region_hypotheses P i
  · obtain ⟨i,hi,hproper⟩ := exists_proper_basisBall P
    exact ⟨basisBall P i,⟨i,rfl⟩,hi,hproper⟩

end SixBirdsQGGR.Continuum.C2KerrNativeNullFrontierBasis

namespace SixBirdsQGGR.Continuum.C2KerrNativeNullFrontierBasis.Control

/-- Two-point discrete metric space with its inherited Borel structure. -/
abbrev TwoPoint := {x : ℝ // x=0 ∨ x=1}
def zeroPoint : TwoPoint := ⟨0,Or.inl rfl⟩
def onePoint : TwoPoint := ⟨1,Or.inr rfl⟩

theorem sphere_one : sphere zeroPoint 1 = ({onePoint} : Set TwoPoint) := by
  ext x
  rcases x with ⟨x,hx⟩
  rcases hx with h | h <;> subst x <;>
    norm_num [zeroPoint,onePoint,mem_sphere,Subtype.dist_eq,Real.dist_eq]

/-- Radius one is NOT sphere-null. This rejects the all-radii sphere-null
shortcut, not the weaker frontier-null statement (discrete frontiers vanish). -/
theorem positive_sphere_control :
    (Measure.count : Measure TwoPoint) (sphere zeroPoint 1) = 1 := by
  rw [sphere_one]
  exact Measure.count_singleton _

end SixBirdsQGGR.Continuum.C2KerrNativeNullFrontierBasis.Control
end
