import SixBirdsQGGR.Continuum.KerrNativeDensityTransport
import SixBirdsQGGR.Continuum.CountableLocalMeasureDescent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Logic.Encodable.Basic

/-!
P5574, V2.C2.FAMILY. ACTUAL PROOF SOURCE / UNCOMPILED / ZERO CHECKED CREDIT.
Stable module SixBirdsQGGR.Continuum.KerrNativeGlobalMeasure.
The actual E4 chart measures are pushed from actual source subtypes onto
the unchanged full Attached P. No globally measurable partial-map extension,
global volume, overlap equation or normalization endpoint is an input field.
Parent owns compilation/repairs/import/axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Classical Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeGlobalMeasure
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeDensityTransport

variable (P : C2KerrCornerAttachment.Parameters)

/-- The Borel sigma-algebra of the EXISTING native topology. -/
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

abbrev ChartTarget (a : Piece) (p : Sphere) := ↥(allChart P a p).target

/-- Restrict the genuine inverse chart to its target subtype before mapping. -/
def parameterMap (a : Piece) (p : Sphere) : ChartTarget P a p → Attached P :=
  Subtype.val ∘ (allChart P a p).toHomeomorphSourceTarget.symm

theorem parameterMap_apply (a : Piece) (p : Sphere) (u : ChartTarget P a p) :
    parameterMap P a p u = (allChart P a p).symm u.val := rfl

theorem parameterMap_native (a : Piece) (p : Sphere) (u : ChartTarget P a p) :
    parameterMap P a p u = allParameter P a p u.val := by
  rw [parameterMap_apply, allChart_inverse]

theorem parameterMap_mem_source (a : Piece) (p : Sphere) (u : ChartTarget P a p) :
    parameterMap P a p u ∈ (allChart P a p).source :=
  ((allChart P a p).toHomeomorphSourceTarget.symm u).property

theorem parameterMap_openEmbedding (a : Piece) (p : Sphere) :
    Topology.IsOpenEmbedding (parameterMap P a p) :=
  (allChart P a p).open_source.isOpenEmbedding_subtypeVal.comp
    (allChart P a p).toHomeomorphSourceTarget.symm.isOpenEmbedding

theorem parameterMap_measurableEmbedding (a : Piece) (p : Sphere) :
    MeasurableEmbedding (parameterMap P a p) :=
  (parameterMap_openEmbedding P a p).measurableEmbedding

/-- The ACTUAL E4 density measure induced on the genuine open chart target. -/
def sourceMeasure (a : Piece) (p : Sphere) : Measure (ChartTarget P a p) :=
  (coordinateMeasure P a p).comap (Subtype.val : ChartTarget P a p → Coord)

def localMeasure (a : Piece) (p : Sphere) : Measure (Attached P) :=
  (sourceMeasure P a p).map (parameterMap P a p)

/-- Coordinates of a native set, always through the genuine target subtype. -/
def coordinateSet (a : Piece) (p : Sphere) (S : Set (Attached P)) : Set Coord :=
  Subtype.val '' (parameterMap P a p ⁻¹' S)

theorem mem_coordinateSet (a : Piece) (p : Sphere) (S : Set (Attached P)) (u : Coord) :
    u ∈ coordinateSet P a p S ↔
      u ∈ (allChart P a p).target ∧ (allChart P a p).symm u ∈ S := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.property, by simpa (config := {congrConsts := false}) only [parameterMap_apply] using hv⟩
  · rintro ⟨hu, hS⟩
    exact ⟨⟨u, hu⟩, by simpa (config := {congrConsts := false}) only [parameterMap_apply] using hS, rfl⟩

theorem coordinateSet_measurable (a : Piece) (p : Sphere)
    (S : Set (Attached P)) (hS : MeasurableSet S) :
    MeasurableSet (coordinateSet P a p S) := by
  exact (MeasurableEmbedding.subtype_coe (allChart P a p).open_target.measurableSet).measurableSet_image.mpr
    ((parameterMap_measurableEmbedding P a p).measurable hS)

theorem localMeasure_apply (a : Piece) (p : Sphere)
    (S : Set (Attached P)) (hS : MeasurableSet S) :
    localMeasure P a p S = coordinateMeasure P a p (coordinateSet P a p S) := by
  rw [localMeasure, Measure.map_apply
    (parameterMap_measurableEmbedding P a p).measurable hS, sourceMeasure]
  exact _root_.comap_subtype_coe_apply (allChart P a p).open_target.measurableSet
    (coordinateMeasure P a p) (parameterMap P a p ⁻¹' S)

/-- Native support is proved from the actual range of the subtype map. -/
theorem localMeasure_support (a : Piece) (p : Sphere) :
    (localMeasure P a p).restrict (allChart P a p).source = localMeasure P a p := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,
    localMeasure_apply P a p _ (hS.inter (allChart P a p).open_source.measurableSet),
    localMeasure_apply P a p S hS]
  apply congrArg (coordinateMeasure P a p)
  ext u
  rw [mem_coordinateSet, mem_coordinateSet]
  constructor
  · rintro ⟨hu, hS, hsource⟩
    exact ⟨hu, hS⟩
  · rintro ⟨hu, hS⟩
    exact ⟨hu, hS, (allChart P a p).map_target hu⟩

theorem coordinateSet_overlap_source (a : Piece) (p : Sphere) (b : Piece) (q : Sphere)
    (S : Set (Attached P)) :
    coordinateSet P a p (S ∩ (allChart P b q).source) ⊆
      (transition P a p b q).source := by
  intro u hu
  obtain ⟨hleft, hS, hright⟩ := (mem_coordinateSet P a p _ u).mp hu
  change u ∈ (allChart P a p).target ∧
    (allChart P a p).symm u ∈ (allChart P b q).source
  exact ⟨hleft, hright⟩

/-- Actual native-set diagram on the overlap, including the reverse map. -/
theorem coordinateSet_transition_image
    (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) (S : Set (Attached P)) :
    transition P a p b q '' coordinateSet P a p (S ∩ (allChart P b q).source) =
      coordinateSet P b q (S ∩ (allChart P a p).source) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hleft, hS, hright⟩ := (mem_coordinateSet P a p _ u).mp hu
    have ht := coordinateSet_overlap_source P a p b q S hu
    have hp : (allChart P b q).symm (transition P a p b q u) =
        (allChart P a p).symm u := by
      change (allChart P b q).symm
        ((allChart P b q) ((allChart P a p).symm u)) = _
      exact (allChart P b q).left_inv hright
    apply (mem_coordinateSet P b q _ _).mpr
    refine ⟨transition_mem_right P a p b q u ht, ?_⟩
    rw [hp]
    exact ⟨hS, (allChart P a p).map_target hleft⟩
  · intro hv
    obtain ⟨hright, hS, hleft⟩ := (mem_coordinateSet P b q _ v).mp hv
    let y := (allChart P b q).symm v
    refine ⟨allChart P a p y, ?_, ?_⟩
    · apply (mem_coordinateSet P a p _ _).mpr
      refine ⟨(allChart P a p).map_source hleft, ?_⟩
      rw [(allChart P a p).left_inv hleft]
      exact ⟨hS, (allChart P b q).map_target hright⟩
    · change allChart P b q ((allChart P a p).symm (allChart P a p y)) = v
      rw [(allChart P a p).left_inv hleft]
      exact (allChart P b q).right_inv hright

/-- Pairwise native restriction compatibility is EARNED from the concrete
weighted-coordinate image law and the actual overlap set diagram. -/
theorem localMeasure_compatible (a : Piece) (p : Sphere) (b : Piece) (q : Sphere) :
    (localMeasure P a p).restrict (allChart P b q).source =
      (localMeasure P b q).restrict (allChart P a p).source := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    localMeasure_apply P a p _ (hS.inter (allChart P b q).open_source.measurableSet),
    localMeasure_apply P b q _ (hS.inter (allChart P a p).open_source.measurableSet)]
  have h := coordinateMeasure_transition_image P a p b q
    (coordinateSet P a p (S ∩ (allChart P b q).source))
    (coordinateSet_measurable P a p _
      (hS.inter (allChart P b q).open_source.measurableSet))
    (coordinateSet_overlap_source P a p b q S)
  rw [coordinateSet_transition_image P a p b q S] at h
  exact h.symm

def center (b : Bool) : Sphere := if b then south else north
abbrev Index := Piece × Bool
local instance indexEncodable : Encodable Index := Encodable.ofCountable Index
def defaultIndex : Index := (.corner (false, 0), false)
def enumeration (n : ℕ) : Index := (Encodable.decode n : Option Index).getD defaultIndex

theorem enumeration_surjective : Surjective enumeration :=
  Encodable.surjective_decode_getD Index defaultIndex

theorem chart_source_of_parameter (a : Piece) (p : Sphere) (z : Attached P)
    (hz : z ∈ (parameter P a).target)
    (hp : ((parameter P a).symm z).2 ∈ (chart p).source) :
    z ∈ (allChart P a p).source := by
  have hg : z ∈ (globalChart P a (nativeStereoChart p)).source :=
    ⟨hz, ⟨Set.mem_univ _, hp⟩⟩
  exact ⟨hg, Set.mem_univ _⟩

theorem indexed_cover (z : Attached P) :
    ∃ i : Index, z ∈ (allChart P i.1 (center i.2)).source := by
  obtain ⟨a, ha⟩ := parameter_cover P z
  rcases two_chart_cover ((parameter P a).symm z).2 with hn | hs
  · refine ⟨(a, false), chart_source_of_parameter P a north z ha ?_⟩
    simpa (config := {congrConsts := false}) only [northChart] using hn
  · refine ⟨(a, true), chart_source_of_parameter P a south z ha ?_⟩
    simpa (config := {congrConsts := false}) only [southChart] using hs

def coverSet (n : ℕ) : Set (Attached P) :=
  (allChart P (enumeration n).1 (center (enumeration n).2)).source
def coverMeasure (n : ℕ) : Measure (Attached P) :=
  localMeasure P (enumeration n).1 (center (enumeration n).2)

theorem coverSet_measurable (n : ℕ) : MeasurableSet (coverSet P n) :=
  (allChart P (enumeration n).1 (center (enumeration n).2)).open_source.measurableSet

theorem coverSet_iUnion : (⋃ n, coverSet P n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨i, hi⟩ := indexed_cover P z
  obtain ⟨n, hn⟩ := enumeration_surjective i
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simpa (config := {congrConsts := false}) only [coverSet, hn] using hi

theorem coverMeasure_support (n : ℕ) :
    (coverMeasure P n).restrict (coverSet P n) = coverMeasure P n :=
  localMeasure_support P _ _

theorem coverMeasure_compatible (i j : ℕ) :
    (coverMeasure P i).restrict (coverSet P j) =
      (coverMeasure P j).restrict (coverSet P i) :=
  localMeasure_compatible P _ _ _ _

/-- The ACTUAL disjoint-cell sum on the full original native Kerr carrier. -/
def nativeVolume : Measure (Attached P) :=
  C2CountableLocalMeasureDescent.descendedMeasure (coverSet P) (coverMeasure P)

theorem nativeVolume_restrict_enumerated (n : ℕ) :
    (nativeVolume P).restrict (coverSet P n) = coverMeasure P n :=
  C2CountableLocalMeasureDescent.descendedMeasure_restrict
    (coverSet P) (coverMeasure P) (coverSet_measurable P) (coverSet_iUnion P)
    (coverMeasure_support P) (coverMeasure_compatible P) n

/-- Literal native chart return for EVERY sphere center, even outside the
enumeration, derived from the actual compatibility law and countable cover. -/
theorem nativeVolume_restrict (a : Piece) (p : Sphere) :
    (nativeVolume P).restrict (allChart P a p).source = localMeasure P a p := by
  apply Measure.ext_of_iUnion_eq_univ (coverSet_iUnion P)
  intro n
  calc
    ((nativeVolume P).restrict (allChart P a p).source).restrict (coverSet P n) =
        ((nativeVolume P).restrict (coverSet P n)).restrict (allChart P a p).source :=
      Measure.restrict_comm (coverSet_measurable P n)
    _ = (coverMeasure P n).restrict (allChart P a p).source := by
      rw [nativeVolume_restrict_enumerated]
    _ = (localMeasure P a p).restrict (coverSet P n) :=
      localMeasure_compatible P _ _ a p

/-- Source-subtype pushforward return; no arbitrary total extension is used. -/
theorem nativeVolume_chart_pushforward (a : Piece) (p : Sphere) :
    (sourceMeasure P a p).map (parameterMap P a p) =
      (nativeVolume P).restrict (allChart P a p).source :=
  (nativeVolume_restrict P a p).symm

/-- Literal inverse pullback to the same actual E4-density source measure. -/
theorem nativeVolume_chart_pullback (a : Piece) (p : Sphere) :
    ((nativeVolume P).restrict (allChart P a p).source).comap (parameterMap P a p) =
      sourceMeasure P a p := by
  rw [nativeVolume_restrict, localMeasure]
  exact (parameterMap_measurableEmbedding P a p).comap_map (sourceMeasure P a p)

theorem nativeVolume_apply_within (a : Piece) (p : Sphere)
    (S : Set (Attached P)) (hS : MeasurableSet S)
    (hsub : S ⊆ (allChart P a p).source) :
    nativeVolume P S = coordinateMeasure P a p (coordinateSet P a p S) := by
  calc
    nativeVolume P S = ((nativeVolume P).restrict (allChart P a p).source) S :=
      (Measure.restrict_eq_self (nativeVolume P) hsub).symm
    _ = localMeasure P a p S := by rw [nativeVolume_restrict]
    _ = coordinateMeasure P a p (coordinateSet P a p S) := localMeasure_apply P a p S hS

theorem nativeVolume_unique (η : Measure (Attached P))
    (hη : ∀ a : Piece, ∀ p : Sphere,
      η.restrict (allChart P a p).source = localMeasure P a p) : η = nativeVolume P := by
  apply Measure.ext_of_iUnion_eq_univ (coverSet_iUnion P)
  intro n
  exact (hη _ _).trans (nativeVolume_restrict_enumerated P n).symm

end SixBirdsQGGR.Continuum.C2KerrNativeGlobalMeasure
end
