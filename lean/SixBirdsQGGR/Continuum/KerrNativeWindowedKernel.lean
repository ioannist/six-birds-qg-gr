import SixBirdsQGGR.Continuum.KerrNativeCausalBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening

/-!
P5935 / original V2.C2.CONSUMPTION / SOURCE ONLY.
ROOT owns compiler, integration, provider and axiom qualification. The pending
P5925 dependency is source-only at the pinned hash, not a checked theorem yet.

Actual original whole cells are selected by their sites; no cell is trimmed
to a window. This packet earns a fixed compact dominator INSIDE the original
base patch, global selected-window a.e./L1 return, and an exact all-label
finite pair-weight/integral identity. No diagonal correction, chosen-path
stability for arbitrary U, capacity/profile limit or original139 promotion.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Classical Topology BigOperators ENNReal NNReal symmDiff

namespace SixBirdsQGGR.Continuum.C2KerrNativeWindowedKernel
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeMeasurementLimit C2KerrNativeRegionMass
open C2KerrNativeCausalBoundary

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

abbrev PairCarrier := Attached P × Attached P
def pairVolume : Measure (PairCarrier P) := (nativeVolume P).prod (nativeVolume P)

/-- Compactness comes from the accepted FIXED native stage; closed thickening
only restricts that stage. No auxiliary-metric properness is used. -/
theorem selectedCells_compact_inside_patch (R : Region P)
    (hR : IsCompact (closure R.val)) (hRp : closure R.val ⊆ patch P a p u0) :
    ∃ K : Set (Attached P), IsCompact K ∧ K ⊆ patch P a p u0 ∧ R.val ⊆ K ∧
      ∀ᶠ n in atTop, selectedCells P n R.val ⊆ K := by
  obtain ⟨N,hRN,hN⟩ := selectedCells_eventually_subset_stage P R.val hR
  obtain ⟨δ,hδ,hthick⟩ := hR.exists_cthickening_subset_open (patch_open P a p u0) hRp
  let K := targetStage P N ∩ cthickening δ (closure R.val)
  have hK : IsCompact K := (targetStage_compact P N).inter_right isClosed_cthickening
  have hRK : R.val ⊆ K := fun x hx =>
    ⟨hRN hx,self_subset_cthickening _ (subset_closure hx)⟩
  refine ⟨K,hK,(fun x hx => hthick hx.2),hRK,?_⟩
  have hm : ∀ᶠ n in atTop, mesh P n / 2 < δ := by
    have ht := (mesh_tendsto_zero P).div_const (2 : ℝ)
    exact (show Tendsto (fun n => mesh P n / 2) atTop (𝓝 (0 : ℝ)) by
      simpa (config := {congrConsts := false}) only [zero_div] using ht).eventually (gt_mem_nhds hδ)
  filter_upwards [hN,hm] with n hn hmesh
  intro x hx
  obtain ⟨i,his,hxi⟩ := (mem_selectedCells P n R.val x).mp hx
  exact ⟨hn hx,mem_cthickening_of_dist_le x (site P n i) δ (closure R.val)
    (subset_closure his) ((nativeCell_site_distance P n i hxi).trans hmesh).le⟩

/-- Original all-label product alphabet. Distinctness is deliberately absent:
P5934 owns the separate original-Channel diagonal correction. -/
abbrev PairIndex (n : ℕ) := Sample P n × Sample P n

def pairCell (n : ℕ) (e : PairIndex P n) : Set (PairCarrier P) :=
  nativeCell P n e.1 ×ˢ nativeCell P n e.2

def selectedPair (n : ℕ) (R T : Set (Attached P)) (e : PairIndex P n) : Prop :=
  site P n e.1 ∈ R ∧ site P n e.2 ∈ T ∧
    (site P n e.1,site P n e.2) ∈ nativeJoint P a p u0

/-- Full original product cells, with the source/target masks evaluated at
their actual sites. Zero-mass cells and all original labels remain. -/
def wholeCellSet (n : ℕ) (R T : Set (Attached P)) : Set (PairCarrier P) :=
  ⋃ e : PairIndex P n, if selectedPair P a p u0 n R T e then pairCell P n e else ∅

theorem pairCell_measurable (n : ℕ) (e : PairIndex P n) : MeasurableSet (pairCell P n e) :=
  (nativeCell_measurable P n e.1).prod (nativeCell_measurable P n e.2)

theorem pairCell_disjoint (n : ℕ) : Pairwise (Disjoint on (pairCell P n)) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  intro z he hf
  have h1 : e.1 = f.1 := by
    by_contra hn
    exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) he.1 hf.1
  have h2 : e.2 = f.2 := by
    by_contra hn
    exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) he.2 hf.2
  exact hef (Prod.ext h1 h2)

theorem wholeCellSet_measurable (n : ℕ) (R T : Set (Attached P)) :
    MeasurableSet (wholeCellSet P a p u0 n R T) := by
  apply MeasurableSet.iUnion
  intro e
  split_ifs
  · exact pairCell_measurable P n e
  · exact MeasurableSet.empty

theorem mem_wholeCellSet (n : ℕ) (R T : Set (Attached P)) (z : PairCarrier P) :
    z ∈ wholeCellSet P a p u0 n R T ↔ ∃ e : PairIndex P n,
      selectedPair P a p u0 n R T e ∧ z ∈ pairCell P n e := by
  simp (config := {congrConsts := false}) only [wholeCellSet,mem_iUnion]
  constructor
  · rintro ⟨e,he⟩
    by_cases h : selectedPair P a p u0 n R T e
    · exact ⟨e,h,by simpa (config := {congrConsts := false}) only [if_pos h] using he⟩
    · simp (config := {congrConsts := false}) only [if_neg h,notMem_empty] at he
  · rintro ⟨e,h,he⟩
    exact ⟨e,by simpa (config := {congrConsts := false}) only [if_pos h] using he⟩

/-- Exact return to P5925's unchanged raw-fiber incidence and the original
selectedCells masks; representative containment never trims a whole cell. -/
theorem wholeCellSet_eq_windowedJoint (n : ℕ) (R T : Set (Attached P)) :
    wholeCellSet P a p u0 n R T = windowedJoint P a p u0 n R T := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,h,hz⟩ := (mem_wholeCellSet P a p u0 n R T z).mp hz
    refine ⟨(mem_sampledJoint P a p u0 n z).mpr ⟨e.1,e.2,h.2.2,hz.1,hz.2⟩,?_,?_⟩
    · exact (mem_selectedCells P n R z.1).mpr ⟨e.1,h.1,hz.1⟩
    · exact (mem_selectedCells P n T z.2).mpr ⟨e.2,h.2.1,hz.2⟩
  · intro hz
    obtain ⟨i,j,hJ,hi,hj⟩ := (mem_sampledJoint P a p u0 n z).mp hz.1
    exact (mem_wholeCellSet P a p u0 n R T z).mpr
      ⟨(i,j),⟨(selectedCells_on_cell P n R i hi).mp hz.2.1,
        (selectedCells_on_cell P n T j hj).mp hz.2.2,hJ⟩,hi,hj⟩

theorem wholeCellSet_subset_stage (n : ℕ) (R T : Set (Attached P)) :
    wholeCellSet P a p u0 n R T ⊆ targetStage P n ×ˢ targetStage P n := by
  rw [wholeCellSet_eq_windowedJoint]
  exact fun z hz => ⟨selectedCells_subset_stage P n R hz.2.1,
    selectedCells_subset_stage P n T hz.2.2⟩

theorem wholeCellSet_mass_lt_top (n : ℕ) (R T : Set (Attached P)) :
    pairVolume P (wholeCellSet P a p u0 n R T) < ∞ := by
  apply (measure_mono (wholeCellSet_subset_stage P a p u0 n R T)).trans_lt
  rw [pairVolume,Measure.prod_prod]
  exact ENNReal.mul_lt_top (stage_mass_lt_top P n) (stage_mass_lt_top P n)

/-- EXACT finite selected-pair mass, with original whole-cell products and
every original label, including all labels whose weight is zero. -/
theorem wholeCellSet_mass (n : ℕ) (R T : Set (Attached P)) :
    pairVolume P (wholeCellSet P a p u0 n R T) =
      ∑ e : PairIndex P n, if selectedPair P a p u0 n R T e then
        weight P n e.1 * weight P n e.2 else 0 := by
  have hd : Pairwise (Disjoint on (fun e : PairIndex P n =>
      if selectedPair P a p u0 n R T e then pairCell P n e else ∅)) := by
    intro e f hef
    change Disjoint
      (if selectedPair P a p u0 n R T e then pairCell P n e else ∅)
      (if selectedPair P a p u0 n R T f then pairCell P n f else ∅)
    by_cases he : selectedPair P a p u0 n R T e <;>
      by_cases hf : selectedPair P a p u0 n R T f
    · rw [if_pos he,if_pos hf]
      exact pairCell_disjoint P n hef
    · rw [if_pos he,if_neg hf]
      exact disjoint_empty _
    · rw [if_neg he,if_pos hf]
      exact empty_disjoint _
    · rw [if_neg he,if_neg hf]
      exact empty_disjoint _
  have hm (e : PairIndex P n) : MeasurableSet
      (if selectedPair P a p u0 n R T e then pairCell P n e else ∅) := by
    split_ifs
    · exact pairCell_measurable P n e
    · exact MeasurableSet.empty
  rw [wholeCellSet,measure_iUnion hd hm,tsum_fintype]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : selectedPair P a p u0 n R T e
  · simp (config := {congrConsts := false}) only [if_pos h,pairVolume,pairCell,Measure.prod_prod,nativeCell_mass]
  · simp (config := {congrConsts := false}) only [if_neg h,measure_empty]

def sampleKernel (n : ℕ) (R T : Set (Attached P)) : PairCarrier P → ℝ :=
  (wholeCellSet P a p u0 n R T).indicator (fun _ => 1)

def targetSet (R T : Set (Attached P)) : Set (PairCarrier P) :=
  (R ×ˢ T) ∩ nativeJoint P a p u0

def targetKernel (R T : Set (Attached P)) : PairCarrier P → ℝ :=
  (targetSet P a p u0 R T).indicator (fun _ => 1)

/-- The open causal representative is measurable. It agrees a.e. with the
original target on these windows by DERIVED compact joint frontier nullity. -/
def representativeSet (R T : Set (Attached P)) : Set (PairCarrier P) :=
  (R ×ˢ T) ∩ interior (nativeJoint P a p u0)

def representativeKernel (R T : Set (Attached P)) : PairCarrier P → ℝ :=
  (representativeSet P a p u0 R T).indicator (fun _ => 1)

theorem representativeSet_measurable (R T : Region P) :
    MeasurableSet (representativeSet P a p u0 R.val T.val) :=
  (R.property.1.prod T.property.1).inter isOpen_interior.measurableSet

theorem sampleKernel_factorization (n : ℕ) (R T : Set (Attached P)) (z : PairCarrier P) :
    sampleKernel P a p u0 n R T z =
      (selectedCells P n R).indicator (fun _ => (1 : ℝ)) z.1 *
      (selectedCells P n T).indicator (fun _ => (1 : ℝ)) z.2 *
      (sampledJoint P a p u0 n).indicator (fun _ => (1 : ℝ)) z := by
  rw [sampleKernel,wholeCellSet_eq_windowedJoint]
  change (sampledJoint P a p u0 n ∩ (selectedCells P n R ×ˢ selectedCells P n T)).indicator
      (fun _ => (1 : ℝ)) z =
    (selectedCells P n R).indicator (fun _ => (1 : ℝ)) z.1 *
      (selectedCells P n T).indicator (fun _ => (1 : ℝ)) z.2 *
      (sampledJoint P a p u0 n).indicator (fun _ => (1 : ℝ)) z
  by_cases hR : z.1 ∈ selectedCells P n R <;>
    by_cases hT : z.2 ∈ selectedCells P n T <;>
    by_cases hJ : z ∈ sampledJoint P a p u0 n <;>
    simp (config := {congrConsts := false}) [hR,hT,hJ]

theorem targetKernel_factorization (R T : Set (Attached P)) (z : PairCarrier P) :
    targetKernel P a p u0 R T z =
      R.indicator (fun _ => (1 : ℝ)) z.1 * T.indicator (fun _ => (1 : ℝ)) z.2 *
      (nativeJoint P a p u0).indicator (fun _ => (1 : ℝ)) z := by
  by_cases hR : z.1 ∈ R <;> by_cases hT : z.2 ∈ T <;>
    by_cases hJ : z ∈ nativeJoint P a p u0 <;>
    simp (config := {congrConsts := false}) [targetKernel,targetSet,hR,hT,hJ]

/-- Genuine real integral = full original finite selected-pair sum.
The weights are native whole-cell volumes, never volumes of cell ∩ R/T. -/
theorem sampleKernel_integral (n : ℕ) (R T : Set (Attached P)) :
    (∫ z, sampleKernel P a p u0 n R T z ∂pairVolume P) =
      ∑ e : PairIndex P n, if selectedPair P a p u0 n R T e then
        (weight P n e.1).toReal * (weight P n e.2).toReal else 0 := by
  rw [sampleKernel,integral_indicator_const _ (wholeCellSet_measurable P a p u0 n R T)]
  simp (config := {congrConsts := false}) only [smul_eq_mul,mul_one,measureReal_def,wholeCellSet_mass]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro e he
    by_cases h : selectedPair P a p u0 n R T e <;>
      simp (config := {congrConsts := false}) only [h,↓reduceIte,ENNReal.toReal_mul,ENNReal.toReal_zero]
  · intro e he
    by_cases h : selectedPair P a p u0 n R T e
    · simpa (config := {congrConsts := false}) only [if_pos h] using
        (ENNReal.mul_lt_top (weight_lt_top P n e.1) (weight_lt_top P n e.2)).ne
    · rw [if_neg h]
      exact ENNReal.zero_ne_top

theorem sampleKernel_integrable (n : ℕ) (R T : Set (Attached P)) :
    Integrable (sampleKernel P a p u0 n R T) (pairVolume P) :=
  (integrableOn_const (wholeCellSet_mass_lt_top P a p u0 n R T).ne).integrable_indicator
    (wholeCellSet_measurable P a p u0 n R T)

theorem representativeKernel_integrable (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val)) :
    Integrable (representativeKernel P a p u0 R.val T.val) (pairVolume P) := by
  have hsub : representativeSet P a p u0 R.val T.val ⊆ closure R.val ×ˢ closure T.val :=
    fun z hz => ⟨subset_closure hz.1.1,subset_closure hz.1.2⟩
  have hm : pairVolume P (representativeSet P a p u0 R.val T.val) < ∞ := by
    apply (measure_mono hsub).trans_lt
    rw [pairVolume,Measure.prod_prod]
    exact ENNReal.mul_lt_top (nativeVolume_compact_finite P hR) (nativeVolume_compact_finite P hT)
  exact (integrableOn_const hm.ne).integrable_indicator
    (representativeSet_measurable P a p u0 R T)

/-- Both windows earn one compact product dominator contained in the SAME
base patch, before DCT. The entire original selected cells are dominated. -/
theorem wholeCellSet_compact_domination (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    ∃ K L : Set (Attached P), IsCompact K ∧ IsCompact L ∧
      K ⊆ patch P a p u0 ∧ L ⊆ patch P a p u0 ∧ R.val ⊆ K ∧ T.val ⊆ L ∧
      ∀ᶠ n in atTop, wholeCellSet P a p u0 n R.val T.val ⊆ K ×ˢ L := by
  obtain ⟨K,hK,hKp,hRK,hKn⟩ := selectedCells_compact_inside_patch P a p u0 R hR hRp
  obtain ⟨L,hL,hLp,hTL,hLn⟩ := selectedCells_compact_inside_patch P a p u0 T hT hTp
  refine ⟨K,L,hK,hL,hKp,hLp,hRK,hTL,?_⟩
  filter_upwards [hKn,hLn] with n hn hm
  rw [wholeCellSet_eq_windowedJoint]
  exact fun z hz => ⟨hn hz.2.1,hm hz.2.2⟩

/-- Original target vs measurable representative: the ONLY causal exception
is the earned JOINT frontier on the fixed compact closure product. -/
theorem targetKernel_ae_representative (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    targetKernel P a p u0 R.val T.val =ᵐ[pairVolume P]
      representativeKernel P a p u0 R.val T.val := by
  have hb := native_joint_frontier_compact_null P a p u0
    (closure R.val) (closure T.val) hR hT hRp hTp
  have hae : ∀ᵐ z ∂pairVolume P,
      z ∉ frontier (nativeJoint P a p u0) ∩ (closure R.val ×ˢ closure T.val) := by
    simpa (config := {congrConsts := false}) only [pairVolume,ae_iff,not_not,Set.setOf_mem_eq] using hb
  filter_upwards [hae] with z hz
  by_cases hwin : z ∈ R.val ×ˢ T.val
  · have hfront : z ∉ frontier (nativeJoint P a p u0) :=
      fun h => hz ⟨h,subset_closure hwin.1,subset_closure hwin.2⟩
    have heq : z ∈ nativeJoint P a p u0 ↔ z ∈ interior (nativeJoint P a p u0) := by
      constructor
      · intro h
        rw [← self_diff_frontier]
        exact ⟨h,hfront⟩
      · intro h
        exact interior_subset h
    by_cases hJ : z ∈ nativeJoint P a p u0 <;>
      simp (config := {congrConsts := false}) [targetKernel,targetSet,representativeKernel,representativeSet,hwin,hJ,← heq]
  · simp (config := {congrConsts := false}) [targetKernel,targetSet,representativeKernel,representativeSet,hwin]

/-- The original causal target is integrable, through its derived measurable
representative, despite no assumption that LocalReach is Borel or open. -/
theorem targetKernel_integrable (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    Integrable (targetKernel P a p u0 R.val T.val) (pairVolume P) :=
  (representativeKernel_integrable P a p u0 R T hR hT).congr
    (targetKernel_ae_representative P a p u0 R T hR hT hRp hTp).symm

theorem kernel_error_integrable (n : ℕ) (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    Integrable (fun z => |sampleKernel P a p u0 n R.val T.val z -
      targetKernel P a p u0 R.val T.val z|) (pairVolume P) :=
  ((sampleKernel_integrable P a p u0 n R.val T.val).sub
    (targetKernel_integrable P a p u0 R T hR hT hRp hTp)).abs

/-- Fixed-region null-frontier masks and the EARNED joint exceptional set
give eventual exact WHOLE-CELL kernel values for native-product a.e. pair. -/
theorem sampleKernel_eventually_ae (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    ∀ᵐ z ∂pairVolume P, ∀ᶠ n in atTop,
      sampleKernel P a p u0 n R.val T.val z = targetKernel P a p u0 R.val T.val z := by
  have hmaskR : ∀ᵐ z ∂pairVolume P, ∀ᶠ n in atTop,
      (z.1 ∈ selectedCells P n R.val ↔ z.1 ∈ R.val) :=
    (Measure.quasiMeasurePreserving_fst (μ := nativeVolume P) (ν := nativeVolume P)).ae
      (selectedCells_eventually_ae P R.val R.property.2)
  have hmaskT : ∀ᵐ z ∂pairVolume P, ∀ᶠ n in atTop,
      (z.2 ∈ selectedCells P n T.val ↔ z.2 ∈ T.val) :=
    (Measure.quasiMeasurePreserving_snd (μ := nativeVolume P) (ν := nativeVolume P)).ae
      (selectedCells_eventually_ae P T.val T.property.2)
  have hb := native_joint_frontier_compact_null P a p u0
    (closure R.val) (closure T.val) hR hT hRp hTp
  have hgood : ∀ᵐ z ∂pairVolume P,
      z ∉ frontier (nativeJoint P a p u0) ∩ (closure R.val ×ˢ closure T.val) := by
    simpa (config := {congrConsts := false}) only [pairVolume,ae_iff,not_not,Set.setOf_mem_eq] using hb
  filter_upwards [hmaskR,hmaskT,hgood] with z hzR hzT hz
  by_cases hwin : z ∈ R.val ×ˢ T.val
  · have hfront : z ∉ frontier (nativeJoint P a p u0) :=
      fun h => hz ⟨h,subset_closure hwin.1,subset_closure hwin.2⟩
    filter_upwards [hzR,hzT,sampledJoint_eventually P a p u0 z hfront] with n hnR hnT hnJ
    have heq : z ∈ wholeCellSet P a p u0 n R.val T.val ↔ z ∈ targetSet P a p u0 R.val T.val := by
      rw [wholeCellSet_eq_windowedJoint]
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) 
      rw [hnR,hnT,hnJ]
      exact ⟨fun h => ⟨⟨h.2.1,h.2.2⟩,h.1⟩,
        fun h => ⟨h.2,h.1.1,h.1.2⟩⟩
    by_cases h : z ∈ wholeCellSet P a p u0 n R.val T.val <;>
      simp (config := {congrConsts := false}) [sampleKernel,targetKernel,h,← heq]
  · filter_upwards [hzR,hzT] with n hnR hnT
    have hnot : z ∉ wholeCellSet P a p u0 n R.val T.val := by
      rw [wholeCellSet_eq_windowedJoint]
      intro h
      exact hwin ⟨hnR.mp h.2.1,hnT.mp h.2.2⟩
    simp (config := {congrConsts := false}) [sampleKernel,targetKernel,targetSet,hnot,hwin]

/-- MAIN RETURN: genuine global real L1 convergence for the SAME original
whole-cell/site-selected windows and original LocalReach endpoint relation.
R,T are actual Region P values. Compact closures and their explicit inclusion
in the original base patch are primitive region hypotheses; no L1/null-causal
estimate, properness or modified quantizer/measure is an input. -/
theorem windowed_kernel_L1 (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    Tendsto (fun n => ∫ z,
      |sampleKernel P a p u0 n R.val T.val z - targetKernel P a p u0 R.val T.val z|
      ∂pairVolume P) atTop (𝓝 0) := by
  obtain ⟨K,L,hK,hL,hKp,hLp,hRK,hTL,hdom⟩ :=
    wholeCellSet_compact_domination P a p u0 R T hR hT hRp hTp
  let B : Set (PairCarrier P) := K ×ˢ L
  let bound : PairCarrier P → ℝ := B.indicator (fun _ => 1)
  let F : ℕ → PairCarrier P → ℝ := fun n z =>
    |sampleKernel P a p u0 n R.val T.val z - representativeKernel P a p u0 R.val T.val z|
  have hB : MeasurableSet B := hK.measurableSet.prod hL.measurableSet
  have hmass : pairVolume P B < ∞ := by
    rw [pairVolume,Measure.prod_prod]
    exact ENNReal.mul_lt_top (nativeVolume_compact_finite P hK) (nativeVolume_compact_finite P hL)
  have hboundInt : Integrable bound (pairVolume P) :=
    (integrableOn_const hmass.ne).integrable_indicator hB
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (pairVolume P) := by
    exact (((measurable_const.indicator (wholeCellSet_measurable P a p u0 n R.val T.val)).sub
      (measurable_const.indicator (representativeSet_measurable P a p u0 R T))).abs).aestronglyMeasurable
  have htar : representativeSet P a p u0 R.val T.val ⊆ B :=
    fun z hz => ⟨hRK hz.1.1,hTL hz.1.2⟩
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂pairVolume P, ‖F n z‖ ≤ bound z := by
    filter_upwards [hdom] with n hn
    apply ae_of_all
    intro z
    by_cases hz : z ∈ B
    · by_cases hs : z ∈ wholeCellSet P a p u0 n R.val T.val <;>
        by_cases ht : z ∈ representativeSet P a p u0 R.val T.val <;>
        simp (config := {congrConsts := false}) [F,sampleKernel,representativeKernel,bound,hz,hs,ht]
    · have hs : z ∉ wholeCellSet P a p u0 n R.val T.val := fun h => hz (hn h)
      have ht : z ∉ representativeSet P a p u0 R.val T.val := fun h => hz (htar h)
      simp (config := {congrConsts := false}) [F,sampleKernel,representativeKernel,bound,hz,hs,ht]
  have hrep := targetKernel_ae_representative P a p u0 R T hR hT hRp hTp
  have hlim : ∀ᵐ z ∂pairVolume P, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [sampleKernel_eventually_ae P a p u0 R T hR hT hRp hTp,hrep]
      with z hz hzr
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    simp (config := {congrConsts := false}) [F,hn,hzr]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF) hbound hboundInt hlim
  have hreturn : ∀ n, (∫ z, F n z ∂pairVolume P) =
      ∫ z, |sampleKernel P a p u0 n R.val T.val z - targetKernel P a p u0 R.val T.val z|
        ∂pairVolume P := by
    intro n
    apply integral_congr_ae
    filter_upwards [hrep] with z hz
    simp (config := {congrConsts := false}) only [F,hz]
  simpa (config := {congrConsts := false}) only [integral_zero,hreturn] using hdct

/-- The same main return expanded into the literal two source-site masks,
original sampled LocalReach incidence, and original continuum masks/incidence.
This is an equality rewrite of the proved L1 theorem, not an extra premise. -/
theorem windowed_kernel_L1_factored (R T : Region P)
    (hR : IsCompact (closure R.val)) (hT : IsCompact (closure T.val))
    (hRp : closure R.val ⊆ patch P a p u0) (hTp : closure T.val ⊆ patch P a p u0) :
    Tendsto (fun n => ∫ z : PairCarrier P,
      |(selectedCells P n R.val).indicator (fun _ => (1 : ℝ)) z.1 *
        (selectedCells P n T.val).indicator (fun _ => (1 : ℝ)) z.2 *
        (sampledJoint P a p u0 n).indicator (fun _ => (1 : ℝ)) z -
        R.val.indicator (fun _ => (1 : ℝ)) z.1 *
        T.val.indicator (fun _ => (1 : ℝ)) z.2 *
        (nativeJoint P a p u0).indicator (fun _ => (1 : ℝ)) z|
      ∂pairVolume P) atTop (𝓝 0) := by
  simpa (config := {congrConsts := false}) only [sampleKernel_factorization,targetKernel_factorization] using
    windowed_kernel_L1 P a p u0 R T hR hT hRp hTp

end SixBirdsQGGR.Continuum.C2KerrNativeWindowedKernel
end
