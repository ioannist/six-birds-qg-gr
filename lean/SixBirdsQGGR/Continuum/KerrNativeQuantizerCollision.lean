import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
P5934 / original V2.C2.CONSUMPTION. SOURCE ONLY; root owns checking.
The ORIGINAL native determinant-density volume is nonatomic. ORIGINAL raw
quantizer collisions are measurable, disappear eventually off the diagonal,
and have vanishing product mass under a fixed finite compact dominator.
Full original selected cell-weight squares tend to zero: cells are NOT trimmed
to the observation region, no zero label is dropped and no weight is rescaled.
No full capacity/profile limit, arbitrary-U path stability or C4 return follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeQuantizerCollision
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeDensityTransport C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeMeasurementLimit C2KerrNativeRegionMass

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P
local instance nativeSigmaFinite : SigmaFinite (nativeVolume P) := inferInstance

/-- Actual chart-density/Lebesgue singleton return on the original native
carrier; no nonatomicity or collision decay is a record hypothesis. -/
theorem nativeVolume_singleton (x : Attached P) : nativeVolume P {x} = 0 := by
  obtain ⟨i,hx⟩ := indexed_cover P x
  let a := i.1
  let p := center i.2
  have hsub : {x} ⊆ (allChart P a p).source := singleton_subset_iff.mpr hx
  rw [nativeVolume_apply_within P a p {x} (measurableSet_singleton x) hsub]
  have hc : (coordinateSet P a p {x}).Subsingleton := by
    intro u hu v hv
    obtain ⟨hut,hux⟩ := (mem_coordinateSet P a p {x} u).mp hu
    obtain ⟨hvt,hvx⟩ := (mem_coordinateSet P a p {x} v).mp hv
    have he : (allChart P a p).symm u = (allChart P a p).symm v :=
      (mem_singleton_iff.mp hux).trans (mem_singleton_iff.mp hvx).symm
    calc
      u = allChart P a p ((allChart P a p).symm u) :=
        ((allChart P a p).right_inv hut).symm
      _ = allChart P a p ((allChart P a p).symm v) := congrArg (allChart P a p) he
      _ = v := (allChart P a p).right_inv hvt
  change (volume.withDensity (densityWeight P a p)) (coordinateSet P a p {x}) = 0
  exact withDensity_absolutelyContinuous volume (densityWeight P a p) (hc.measure_zero volume)

instance nativeVolume_noAtoms : NoAtoms (nativeVolume P) where
  measure_singleton := nativeVolume_singleton P

def pairVolume : Measure (Attached P × Attached P) :=
  (nativeVolume P).prod (nativeVolume P)

def nativeDiagonal : Set (Attached P × Attached P) := {z | z.1 = z.2}

theorem nativeDiagonal_measurable : MeasurableSet (nativeDiagonal P) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

/-- Actual product-measure nullity of the whole native diagonal. -/
theorem nativeDiagonal_null : pairVolume P (nativeDiagonal P) = 0 := by
  rw [pairVolume, Measure.prod_apply (nativeDiagonal_measurable P)]
  calc
    (∫⁻ x : Attached P, nativeVolume P (Prod.mk x ⁻¹' nativeDiagonal P) ∂nativeVolume P) =
        ∫⁻ _ : Attached P, (0 : ℝ≥0∞) ∂nativeVolume P := by
      apply lintegral_congr
      intro x
      apply Set.Subsingleton.measure_zero
      intro y hy z hz
      exact hy.symm.trans hz
    _ = 0 := lintegral_zero

/-- The exact original same-fiber incidence, using all finite raw labels. -/
def sameCell (n : ℕ) : Set (Attached P × Attached P) :=
  ⋃ i : Sample P n, nativeCell P n i ×ˢ nativeCell P n i

theorem sameCell_measurable (n : ℕ) : MeasurableSet (sameCell P n) :=
  MeasurableSet.iUnion (fun i => (nativeCell_measurable P n i).prod (nativeCell_measurable P n i))

/-- Shared original label gives a shared actual physical site. Each endpoint
is within mesh/2 of that site; the stronger full bound is dist < mesh. -/
theorem sameCell_distance (n : ℕ) {x y : Attached P} (h : (x,y) ∈ sameCell P n) :
    dist x y < mesh P n := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have hx := nativeCell_site_distance P n i hi.1
  have hy := nativeCell_site_distance P n i hi.2
  have ht := dist_triangle x (site P n i) y
  rw [dist_comm (site P n i) y] at ht
  linarith

theorem raw_label_eq_distance (n : ℕ) (x y : Carrier P n)
    (h : label P n x = label P n y) : dist x.val y.val < mesh P n := by
  apply sameCell_distance P n
  apply mem_iUnion.mpr
  refine ⟨label P n x, ?_, ?_⟩
  · exact ⟨x,rfl,rfl⟩
  · have he : raw P n y = (label P n x).val := (congrArg Subtype.val h).symm
    exact ⟨y,he,rfl⟩

/-- Fixed distinct native points cannot remain in the same original raw cell.
No point is sampled again, no chosen path is changed and no proper metric is used. -/
theorem sameCell_eventually_not (x y : Attached P) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, (x,y) ∉ sameCell P n := by
  have hp : 0 < dist x y := dist_pos.mpr hxy
  filter_upwards [(mesh_tendsto_zero P).eventually (Iio_mem_nhds hp)] with n hn
  intro hc
  have hd := sameCell_distance P n hc
  linarith

/-- One finite-dominator DCT on the ACTUAL original pair carrier. A_n may be
any measurable collision subevents; all finite domination is stated before
the conclusion and is a geometric set inclusion, never a target-limit field. -/
theorem collision_subsets_measure_tendsto_zero
    (A : ℕ → Set (Attached P × Attached P)) (hA : ∀ n, MeasurableSet (A n))
    (hsub : ∀ n, A n ⊆ sameCell P n)
    (C : Set (Attached P)) (hC : MeasurableSet C) (hCfin : nativeVolume P C < ∞)
    (hbound : ∀ᶠ n in atTop, A n ⊆ C ×ˢ C) :
    Tendsto (fun n => pairVolume P (A n)) atTop (𝓝 0) := by
  let F : ℕ → (Attached P × Attached P) → ℝ≥0∞ := fun n => (A n).indicator (fun _ => 1)
  let bound : (Attached P × Attached P) → ℝ≥0∞ := (C ×ˢ C).indicator (fun _ => 1)
  have hm : ∀ᶠ n in atTop, Measurable (F n) :=
    Eventually.of_forall (fun n => measurable_const.indicator (hA n))
  have hb : ∀ᶠ n in atTop, ∀ᵐ z ∂pairVolume P, F n z ≤ bound z := by
    filter_upwards [hbound] with n hn
    apply ae_of_all
    intro z
    by_cases hz : z ∈ A n
    · simp (config := {congrConsts := false}) [F,bound,hz,hn hz]
    · simp (config := {congrConsts := false}) [F,hz]
  have hf : ∫⁻ z, bound z ∂pairVolume P ≠ ∞ := by
    dsimp only [bound]
    rw [lintegral_indicator_const (hC.prod hC), one_mul, pairVolume, Measure.prod_prod]
    exact ENNReal.mul_ne_top hCfin.ne hCfin.ne
  have hae : ∀ᵐ z ∂pairVolume P, z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa (config := {congrConsts := false}) only [not_not, nativeDiagonal] using nativeDiagonal_null P
  have hl : ∀ᵐ z ∂pairVolume P, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [hae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [sameCell_eventually_not P z.1 z.2 hz] with n hn
    have hna : z ∉ A n := fun h => hn (hsub n h)
    simp (config := {congrConsts := false}) [F,hna]
  have ht := tendsto_lintegral_filter_of_dominated_convergence bound hm hb hf hl
  simpa (config := {congrConsts := false}) only [F, lintegral_indicator_const (hA _), one_mul, lintegral_zero] using ht

def sameCellIn (C : Set (Attached P)) (n : ℕ) : Set (Attached P × Attached P) :=
  sameCell P n ∩ (C ×ˢ C)

/-- In particular, every FIXED compact native stage has vanishing ORIGINAL
same-cell pair mass. Compactness earns finite mass from the accepted volume. -/
theorem sameCellIn_compact_measure_tendsto_zero (C : Set (Attached P)) (hC : IsCompact C) :
    Tendsto (fun n => pairVolume P (sameCellIn P C n)) atTop (𝓝 0) := by
  apply collision_subsets_measure_tendsto_zero P (sameCellIn P C)
    (fun n => (sameCell_measurable P n).inter (hC.measurableSet.prod hC.measurableSet))
    (fun _ => inter_subset_left) C hC.measurableSet (nativeVolume_compact_finite P hC)
  exact Eventually.of_forall (fun _ => inter_subset_right)

/-- FULL original cells, selected solely by original physical-site membership.
No intersection with R is taken inside either cell factor. -/
def selectedCollision (n : ℕ) (R : Set (Attached P)) : Set (Attached P × Attached P) :=
  ⋃ i : Sample P n, if site P n i ∈ R then nativeCell P n i ×ˢ nativeCell P n i else ∅

theorem mem_selectedCollision (n : ℕ) (R : Set (Attached P)) (z : Attached P × Attached P) :
    z ∈ selectedCollision P n R ↔
      ∃ i : Sample P n, site P n i ∈ R ∧ z.1 ∈ nativeCell P n i ∧ z.2 ∈ nativeCell P n i := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases hs : site P n i ∈ R
    · exact ⟨i,hs,by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩
    · simp (config := {congrConsts := false}) only [if_neg hs, notMem_empty] at hi
  · rintro ⟨i,hi,hx,hy⟩
    exact mem_iUnion.mpr ⟨i,by simpa (config := {congrConsts := false}) only [if_pos hi] using And.intro hx hy⟩

theorem selectedCollision_measurable (n : ℕ) (R : Set (Attached P)) :
    MeasurableSet (selectedCollision P n R) := by
  apply MeasurableSet.iUnion
  intro i
  split_ifs
  · exact (nativeCell_measurable P n i).prod (nativeCell_measurable P n i)
  · exact MeasurableSet.empty

theorem selectedCollision_subset_sameCell (n : ℕ) (R : Set (Attached P)) :
    selectedCollision P n R ⊆ sameCell P n := by
  intro z hz
  obtain ⟨i,_,hx,hy⟩ := (mem_selectedCollision P n R z).mp hz
  exact mem_iUnion.mpr ⟨i,hx,hy⟩

/-- Exact disjoint-product mass identity for original untrimmed cell weights. -/
theorem selectedCollision_mass (n : ℕ) (R : Set (Attached P)) :
    pairVolume P (selectedCollision P n R) =
      ∑ i : Sample P n, if site P n i ∈ R then (weight P n i)^2 else 0 := by
  have hd : Pairwise (Disjoint on (fun i : Sample P n =>
      if site P n i ∈ R then nativeCell P n i ×ˢ nativeCell P n i else ∅)) := by
    intro i j hij
    change Disjoint
      (if site P n i ∈ R then nativeCell P n i ×ˢ nativeCell P n i else ∅)
      (if site P n j ∈ R then nativeCell P n j ×ˢ nativeCell P n j else ∅)
    by_cases hi : site P n i ∈ R <;> by_cases hj : site P n j ∈ R
    · rw [if_pos hi,if_pos hj]
      apply Set.disjoint_left.mpr
      intro z hz hjz
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hij) hz.1 hjz.1
    · rw [if_pos hi,if_neg hj]
      exact disjoint_empty _
    · rw [if_neg hi,if_pos hj]
      exact empty_disjoint _
    · rw [if_neg hi,if_neg hj]
      exact empty_disjoint _
  have hm (i : Sample P n) : MeasurableSet
      (if site P n i ∈ R then nativeCell P n i ×ˢ nativeCell P n i else ∅) := by
    split_ifs
    · exact (nativeCell_measurable P n i).prod (nativeCell_measurable P n i)
    · exact MeasurableSet.empty
  rw [selectedCollision, measure_iUnion hd hm, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : site P n i ∈ R <;>
    simp (config := {congrConsts := false}) [hi,pairVolume,Measure.prod_prod,nativeCell_mass,pow_two]

/-- The accepted precompact-region theorem supplies ONE fixed compact native
stage containing all ENTIRE selected cells, not merely their intersections R. -/
theorem selectedCollision_measure_tendsto_zero (R : Set (Attached P))
    (hR : IsCompact (closure R)) :
    Tendsto (fun n => pairVolume P (selectedCollision P n R)) atTop (𝓝 0) := by
  obtain ⟨N,_,hN⟩ := selectedCells_eventually_subset_stage P R hR
  apply collision_subsets_measure_tendsto_zero P (fun n => selectedCollision P n R)
    (fun n => selectedCollision_measurable P n R)
    (fun n => selectedCollision_subset_sameCell P n R)
    (targetStage P N) (targetStage_measurable P N) (stage_mass_lt_top P N)
  filter_upwards [hN] with n hn
  intro z hz
  obtain ⟨i,hi,hx,hy⟩ := (mem_selectedCollision P n R z).mp hz
  exact ⟨hn ((mem_selectedCells P n R z.1).mpr ⟨i,hi,hx⟩),
    hn ((mem_selectedCells P n R z.2).mpr ⟨i,hi,hy⟩)⟩

def selectedSquaredMass (n : ℕ) (R : Set (Attached P)) : ℝ :=
  ∑ i : Sample P n, if site P n i ∈ R then (weight P n i).toReal^2 else 0

theorem selectedSquaredMass_actual (n : ℕ) (R : Set (Attached P)) :
    selectedSquaredMass P n R = (pairVolume P (selectedCollision P n R)).toReal := by
  unfold selectedSquaredMass
  rw [selectedCollision_mass, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : site P n i ∈ R <;> simp (config := {congrConsts := false}) [hi]
  · intro i _
    by_cases hi : site P n i ∈ R
    · simpa (config := {congrConsts := false}) only [if_pos hi] using ENNReal.pow_ne_top (weight_lt_top P n i).ne (n := 2)
    · simp (config := {congrConsts := false}) [hi]

/-- Main actual-domain return: EVERY precompact observation set, along the
original all-label quantizer, has vanishing sum of squared FULL cell volumes.
No measurability/frontier-nullity premise on R, max-cell bound, normalization,
positive-label trimming, native properness or global finite mass is assumed. -/
theorem selected_original_weight_square_tendsto_zero (R : Set (Attached P))
    (hR : IsCompact (closure R)) :
    Tendsto (fun n => ∑ i : Sample P n,
      if site P n i ∈ R then (weight P n i).toReal^2 else 0) atTop (𝓝 (0 : ℝ)) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (selectedCollision_measure_tendsto_zero P R hR)
  simpa (config := {congrConsts := false}) only [Function.comp_def, ← selectedSquaredMass_actual, selectedSquaredMass, ENNReal.toReal_zero] using h

end SixBirdsQGGR.Continuum.C2KerrNativeQuantizerCollision
end
