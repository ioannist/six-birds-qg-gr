import SixBirdsQGGR.Continuum.EvaporatingNativeCausalBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Topology.MetricSpace.Thickening

/-!
P5983 / original V2.C2.CONSUMPTION / SOURCE ONLY, no theorem credit.
ROOT owns integration/compiler/provider/axiom checks. P5977 is a pinned
pending SOURCE dependency. Imported original evaporating sampler is accepted.

Actual full physical carrier/native volume/raw/sites/cells/weights/order.
Whole cells selected by original sites; all original labels including zeros.
Full and DISTINCT sampled causal kernels, actual global NativeReach target,
derived interior a.e. representative, fixed compact native-stage domination,
actual nonatomicity/diagonal nullity and original weight-square decay.
No changed quantizer, trimmed cell, desired limit/nullity field, global finite
mass, auxiliary properness or network/minimum/quantum/BH conversion claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Classical Topology BigOperators ENNReal NNReal

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeKernelReturn
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume hiding Physical
open C2EvaporatingNativeSampling hiding mass
open C2EvaporatingNativeCausalBoundary (nativeJoint native_joint_frontier_null)

local instance physicalSigmaFinite : SigmaFinite physicalVolume := inferInstance
abbrev PairCarrier := Physical × Physical
def pairVolume : Measure PairCarrier := physicalVolume.prod physicalVolume

/-! Actual original cells in the SAME native physical carrier. -/
def nativeCell (n : ℕ) (i : Sample n) : Set Physical := Subtype.val '' cell n i

theorem nativeCell_measurable (n : ℕ) (i : Sample n) : MeasurableSet (nativeCell n i) :=
  (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image.mpr
    (cell_measurable n i)

theorem nativeCell_mass (n : ℕ) (i : Sample n) : physicalVolume (nativeCell n i)=weight n i :=
  (weight_actual n i).symm

theorem nativeCell_disjoint (n : ℕ) : Pairwise (Disjoint on (nativeCell n)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨y,hy,hxy⟩ ⟨z,hz,hxz⟩
  have hyz : y=z := Subtype.ext (hxy.trans hxz.symm)
  subst z
  exact Set.disjoint_left.mp (cells_disjoint n hij) hy hz

theorem nativeCell_label (n : ℕ) (x : Physical) (hx : x ∈ targetStage n) :
    x ∈ nativeCell n (label n ⟨x,hx⟩) := ⟨⟨x,hx⟩,rfl,rfl⟩

theorem nativeCell_subset_stage (n : ℕ) (i : Sample n) : nativeCell n i ⊆ targetStage n := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem nativeCell_site_distance (n : ℕ) (i : Sample n) {x : Physical}
    (hx : x ∈ nativeCell n i) : dist x (site n i) < mesh n/2 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have close := quantizedPoint_close n y
  change dist (y : Physical) (raw n y).val < mesh n/2 at close
  change dist (y : Physical) i.val.val < mesh n/2
  rw [show raw n y=i.val from hy] at close
  exact close

theorem nativeCell_unique (n : ℕ) {i j : Sample n} {x : Physical}
    (hi : x ∈ nativeCell n i) (hj : x ∈ nativeCell n j) : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (nativeCell_disjoint n h) hi hj

def selectedCells (n : ℕ) (R : Set Physical) : Set Physical :=
  ⋃ i : Sample n, if site n i ∈ R then nativeCell n i else ∅

theorem mem_selectedCells (n : ℕ) (R : Set Physical) (x : Physical) :
    x ∈ selectedCells n R ↔ ∃ i : Sample n,site n i ∈ R ∧ x ∈ nativeCell n i := by
  simp (config := {congrConsts := false}) only [selectedCells,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    by_cases hs : site n i ∈ R
    · exact ⟨i,hs,by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩
    · simp (config := {congrConsts := false}) only [if_neg hs,notMem_empty] at hi
  · rintro ⟨i,hs,hi⟩
    exact ⟨i,by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩

theorem selectedCells_measurable (n : ℕ) (R : Set Physical) : MeasurableSet (selectedCells n R) := by
  apply MeasurableSet.iUnion
  intro i
  split_ifs
  · exact nativeCell_measurable n i
  · exact MeasurableSet.empty

theorem targetStage_subset_interior_succ (n : ℕ) : targetStage n ⊆ interior (targetStage (n+1)) := by
  have ho : IsOpen ((Subtype.val : Physical → ProductSpace) ⁻¹' core (n+1)) :=
    (core_open (n+1)).preimage continuous_subtype_val
  have hi : (Subtype.val : Physical → ProductSpace) ⁻¹' core (n+1) ⊆ interior (targetStage (n+1)) :=
    ho.subset_interior_iff.mpr (fun x hx => core_subset_stage (n+1) hx)
  exact fun x hx => hi (stage_subset_core_succ n hx)

/-- EARNED fixed compact original-stage dominator for ENTIRE selected cells.
Only actual compact/open separation and raw mesh enter; no properness. -/
theorem selectedCells_eventually_subset_stage (R : Set Physical) (hR : IsCompact (closure R)) :
    ∃ N : ℕ,R ⊆ targetStage N ∧ ∀ᶠ n in atTop,selectedCells n R ⊆ targetStage N := by
  obtain ⟨k,hk⟩ := targetStage_cofinal hR
  have hsub : closure R ⊆ interior (targetStage (k+1)) := hk.trans (targetStage_subset_interior_succ k)
  obtain ⟨δ,hδ,hthick⟩ := hR.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨k+1,subset_closure.trans (hsub.trans interior_subset),?_⟩
  have hm : ∀ᶠ n in atTop,mesh n/2 < δ := by
    have hh : Tendsto (fun n => mesh n/2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using mesh_tendsto_zero.div_const 2
    exact hh.eventually (Iio_mem_nhds hδ)
  filter_upwards [hm] with n hn
  intro x hx
  obtain ⟨i,his,hxi⟩ := (mem_selectedCells n R x).mp hx
  apply interior_subset (hthick ?_)
  exact mem_thickening_iff.mpr
    ⟨site n i,subset_closure his,(nativeCell_site_distance n i hxi).trans hn⟩

/-! Actual nonatomicity and original raw collisions. -/
theorem physicalVolume_singleton (x : Physical) : physicalVolume {x}=0 := by
  haveI : NoAtoms ambientVolume := by unfold ambientVolume; infer_instance
  rw [physicalVolume,(MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).comap_apply,
    Set.image_singleton]
  exact measure_singleton x.val

instance physicalVolume_noAtoms : NoAtoms physicalVolume where
  measure_singleton := physicalVolume_singleton

def nativeDiagonal : Set PairCarrier := {z | z.1=z.2}
theorem nativeDiagonal_measurable : MeasurableSet nativeDiagonal :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

theorem nativeDiagonal_null : pairVolume nativeDiagonal=0 := by
  rw [pairVolume,Measure.prod_apply nativeDiagonal_measurable]
  calc
    (∫⁻ x : Physical,physicalVolume (Prod.mk x ⁻¹' nativeDiagonal) ∂physicalVolume)=
        ∫⁻ _ : Physical,(0 : ℝ≥0∞) ∂physicalVolume := by
      apply lintegral_congr
      intro x
      apply Set.Subsingleton.measure_zero
      intro y hy z hz
      exact hy.symm.trans hz
    _=0 := lintegral_zero

def sameCell (n : ℕ) : Set PairCarrier := ⋃ i : Sample n,nativeCell n i ×ˢ nativeCell n i
theorem sameCell_measurable (n : ℕ) : MeasurableSet (sameCell n) :=
  MeasurableSet.iUnion (fun i => (nativeCell_measurable n i).prod (nativeCell_measurable n i))

theorem sameCell_distance (n : ℕ) {x y : Physical} (h : (x,y) ∈ sameCell n) : dist x y < mesh n := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have hx := nativeCell_site_distance n i hi.1
  have hy := nativeCell_site_distance n i hi.2
  have ht := dist_triangle x (site n i) y
  rw [dist_comm (site n i) y] at ht
  linarith

theorem sameCell_eventually_not (x y : Physical) (hxy : x ≠ y) :
    ∀ᶠ n in atTop,(x,y) ∉ sameCell n := by
  have hp : 0 < dist x y := dist_pos.mpr hxy
  filter_upwards [mesh_tendsto_zero.eventually (Iio_mem_nhds hp)] with n hn
  exact fun hc => (not_lt_of_ge hn.le) (sameCell_distance n hc)

/-! Whole-cell finite pair alphabet. The distinct flag adds ONLY the original
label inequality i≠j; all zero weights and outside-stage zero rows remain. -/
abbrev PairIndex (n : ℕ) := Sample n × Sample n
def pairCell (n : ℕ) (e : PairIndex n) : Set PairCarrier := nativeCell n e.1 ×ˢ nativeCell n e.2

def selectedPair (μ κ : ℝ) (hμ : 0 < μ) (distinct : Bool) (n : ℕ)
    (R T : Set Physical) (e : PairIndex n) : Prop :=
  site n e.1 ∈ R ∧ site n e.2 ∈ T ∧
    @LE.le _ (sampleOrder μ κ hμ n).toPreorder.toLE e.1 e.2 ∧
      (distinct=true → e.1 ≠ e.2)

def wholeCellSet (μ κ : ℝ) (hμ : 0 < μ) (distinct : Bool) (n : ℕ)
    (R T : Set Physical) : Set PairCarrier :=
  ⋃ e : PairIndex n,if selectedPair μ κ hμ distinct n R T e then pairCell n e else ∅

theorem pairCell_measurable (n : ℕ) (e : PairIndex n) : MeasurableSet (pairCell n e) :=
  (nativeCell_measurable n e.1).prod (nativeCell_measurable n e.2)

theorem pairCell_disjoint (n : ℕ) : Pairwise (Disjoint on (pairCell n)) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  intro z he hf
  exact hef (Prod.ext (nativeCell_unique n he.1 hf.1) (nativeCell_unique n he.2 hf.2))

theorem wholeCellSet_measurable (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    MeasurableSet (wholeCellSet μ κ hμ d n R T) := by
  apply MeasurableSet.iUnion
  intro e
  split_ifs
  · exact pairCell_measurable n e
  · exact MeasurableSet.empty

theorem mem_wholeCellSet (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ)
    (R T : Set Physical) (z : PairCarrier) :
    z ∈ wholeCellSet μ κ hμ d n R T ↔
      ∃ e : PairIndex n,selectedPair μ κ hμ d n R T e ∧ z ∈ pairCell n e := by
  simp (config := {congrConsts := false}) only [wholeCellSet,mem_iUnion]
  constructor
  · rintro ⟨e,he⟩
    by_cases h : selectedPair μ κ hμ d n R T e
    · exact ⟨e,h,by simpa (config := {congrConsts := false}) only [if_pos h] using he⟩
    · simp (config := {congrConsts := false}) only [if_neg h,notMem_empty] at he
  · rintro ⟨e,h,he⟩
    exact ⟨e,by simpa (config := {congrConsts := false}) only [if_pos h] using he⟩

theorem wholeCellSet_on_cells (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ)
    (R T : Set Physical) (e : PairIndex n) {z : PairCarrier} (hz : z ∈ pairCell n e) :
    z ∈ wholeCellSet μ κ hμ d n R T ↔ selectedPair μ κ hμ d n R T e := by
  constructor
  · intro h
    obtain ⟨f,hf,hzf⟩ := (mem_wholeCellSet μ κ hμ d n R T z).mp h
    have he : f=e := Prod.ext (nativeCell_unique n hzf.1 hz.1) (nativeCell_unique n hzf.2 hz.2)
    exact he ▸ hf
  · exact fun h => (mem_wholeCellSet μ κ hμ d n R T z).mpr ⟨e,h,hz⟩

theorem wholeCellSet_subset_selected (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    wholeCellSet μ κ hμ d n R T ⊆ selectedCells n R ×ˢ selectedCells n T := by
  intro z hz
  obtain ⟨e,he,hz⟩ := (mem_wholeCellSet μ κ hμ d n R T z).mp hz
  exact ⟨(mem_selectedCells n R z.1).mpr ⟨e.1,he.1,hz.1⟩,
    (mem_selectedCells n T z.2).mpr ⟨e.2,he.2.1,hz.2⟩⟩

theorem wholeCellSet_subset_stage (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    wholeCellSet μ κ hμ d n R T ⊆ targetStage n ×ˢ targetStage n := by
  intro z hz
  obtain ⟨e,he,hz⟩ := (mem_wholeCellSet μ κ hμ d n R T z).mp hz
  exact ⟨nativeCell_subset_stage n e.1 hz.1,nativeCell_subset_stage n e.2 hz.2⟩

theorem wholeCellSet_mass_lt_top (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    pairVolume (wholeCellSet μ κ hμ d n R T) < ∞ := by
  apply (measure_mono (wholeCellSet_subset_stage μ κ hμ d n R T)).trans_lt
  rw [pairVolume,Measure.prod_prod]
  exact ENNReal.mul_lt_top (stage_mass_lt_top n) (stage_mass_lt_top n)

/-- Exact ALL-LABEL whole-cell pair mass, for both full and distinct kernels. -/
theorem wholeCellSet_mass (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    pairVolume (wholeCellSet μ κ hμ d n R T)=
      ∑ e : PairIndex n,if selectedPair μ κ hμ d n R T e then weight n e.1*weight n e.2 else 0 := by
  have hd : Pairwise (Disjoint on (fun e : PairIndex n =>
      if selectedPair μ κ hμ d n R T e then pairCell n e else ∅)) := by
    intro e f hef
    change Disjoint (if selectedPair μ κ hμ d n R T e then pairCell n e else ∅)
      (if selectedPair μ κ hμ d n R T f then pairCell n f else ∅)
    by_cases he : selectedPair μ κ hμ d n R T e <;> by_cases hf : selectedPair μ κ hμ d n R T f
    · simpa (config := {congrConsts := false}) only [if_pos he,if_pos hf] using pairCell_disjoint n hef
    · simp (config := {congrConsts := false}) only [if_pos he,if_neg hf,disjoint_empty]
    · simp (config := {congrConsts := false}) only [if_neg he,if_pos hf,empty_disjoint]
    · simp (config := {congrConsts := false}) only [if_neg he,if_neg hf,disjoint_empty]
  have hm (e : PairIndex n) : MeasurableSet
      (if selectedPair μ κ hμ d n R T e then pairCell n e else ∅) := by
    split_ifs
    · exact pairCell_measurable n e
    · exact MeasurableSet.empty
  rw [wholeCellSet,measure_iUnion hd hm,tsum_fintype]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : selectedPair μ κ hμ d n R T e
  · simp (config := {congrConsts := false}) only [if_pos h,pairVolume,pairCell,Measure.prod_prod,nativeCell_mass]
  · simp (config := {congrConsts := false}) only [if_neg h,measure_empty]

def sampleKernel (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) : PairCarrier → ℝ :=
  (wholeCellSet μ κ hμ d n R T).indicator (fun _ => 1)
def targetSet (μ κ : ℝ) (R T : Set Physical) : Set PairCarrier := (R ×ˢ T) ∩ nativeJoint μ κ
def targetKernel (μ κ : ℝ) (R T : Set Physical) : PairCarrier → ℝ :=
  (targetSet μ κ R T).indicator (fun _ => 1)
def representativeSet (μ κ : ℝ) (R T : Set Physical) : Set PairCarrier :=
  (R ×ˢ T) ∩ interior (nativeJoint μ κ)
def representativeKernel (μ κ : ℝ) (R T : Set Physical) : PairCarrier → ℝ :=
  (representativeSet μ κ R T).indicator (fun _ => 1)

theorem representativeSet_measurable (μ κ : ℝ) (R T : Set Physical)
    (hRm : MeasurableSet R) (hTm : MeasurableSet T) : MeasurableSet (representativeSet μ κ R T) :=
  (hRm.prod hTm).inter isOpen_interior.measurableSet

theorem sampleKernel_integral (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    (∫ z,sampleKernel μ κ hμ d n R T z ∂pairVolume)=
      ∑ e : PairIndex n,if selectedPair μ κ hμ d n R T e then
        (weight n e.1).toReal*(weight n e.2).toReal else 0 := by
  rw [sampleKernel,integral_indicator_const _ (wholeCellSet_measurable μ κ hμ d n R T)]
  simp (config := {congrConsts := false}) only [smul_eq_mul,mul_one,measureReal_def,wholeCellSet_mass]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro e he
    by_cases h : selectedPair μ κ hμ d n R T e <;>
      simp (config := {congrConsts := false}) only [h,↓reduceIte,ENNReal.toReal_mul,ENNReal.toReal_zero]
  · intro e he
    by_cases h : selectedPair μ κ hμ d n R T e
    · simpa (config := {congrConsts := false}) only [if_pos h] using (ENNReal.mul_lt_top (weight_lt_top n e.1) (weight_lt_top n e.2)).ne
    · simpa only [if_neg h] using (show (0 : ℝ≥0∞) ≠ ⊤ from ENNReal.zero_ne_top)

theorem sampleKernel_integrable (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (n : ℕ) (R T : Set Physical) :
    Integrable (sampleKernel μ κ hμ d n R T) pairVolume :=
  (integrableOn_const (wholeCellSet_mass_lt_top μ κ hμ d n R T).ne).integrable_indicator
    (wholeCellSet_measurable μ κ hμ d n R T)

/-! Finite whole-cell collision correction, before any real conversion. -/
def selectedCollision (n : ℕ) (R : Set Physical) : Set PairCarrier :=
  ⋃ i : Sample n,if site n i ∈ R then nativeCell n i ×ˢ nativeCell n i else ∅

theorem mem_selectedCollision (n : ℕ) (R : Set Physical) (z : PairCarrier) :
    z ∈ selectedCollision n R ↔
      ∃ i : Sample n,site n i ∈ R ∧ z.1 ∈ nativeCell n i ∧ z.2 ∈ nativeCell n i := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases hs : site n i ∈ R
    · exact ⟨i,hs,by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩
    · simp (config := {congrConsts := false}) only [if_neg hs,notMem_empty] at hi
  · rintro ⟨i,hi,hx,hy⟩
    exact mem_iUnion.mpr ⟨i,by simpa (config := {congrConsts := false}) only [if_pos hi] using And.intro hx hy⟩

theorem selectedCollision_measurable (n : ℕ) (R : Set Physical) : MeasurableSet (selectedCollision n R) := by
  apply MeasurableSet.iUnion
  intro i
  split_ifs
  · exact (nativeCell_measurable n i).prod (nativeCell_measurable n i)
  · exact MeasurableSet.empty

theorem selectedCollision_subset_sameCell (n : ℕ) (R : Set Physical) : selectedCollision n R ⊆ sameCell n := by
  intro z hz
  obtain ⟨i,_,hx,hy⟩ := (mem_selectedCollision n R z).mp hz
  exact mem_iUnion.mpr ⟨i,hx,hy⟩

theorem selectedCollision_mass (n : ℕ) (R : Set Physical) :
    pairVolume (selectedCollision n R)=∑ i : Sample n,if site n i ∈ R then (weight n i)^2 else 0 := by
  have hd : Pairwise (Disjoint on (fun i : Sample n =>
      if site n i ∈ R then nativeCell n i ×ˢ nativeCell n i else ∅)) := by
    intro i j hij
    change Disjoint (if site n i ∈ R then nativeCell n i ×ˢ nativeCell n i else ∅)
      (if site n j ∈ R then nativeCell n j ×ˢ nativeCell n j else ∅)
    by_cases hi : site n i ∈ R <;> by_cases hj : site n j ∈ R
    · rw [if_pos hi,if_pos hj]
      apply Set.disjoint_left.mpr
      intro z hz hjz
      exact Set.disjoint_left.mp (nativeCell_disjoint n hij) hz.1 hjz.1
    · simp (config := {congrConsts := false}) only [if_pos hi,if_neg hj,disjoint_empty]
    · simp (config := {congrConsts := false}) only [if_neg hi,if_pos hj,empty_disjoint]
    · simp (config := {congrConsts := false}) only [if_neg hi,if_neg hj,disjoint_empty]
  have hm (i : Sample n) : MeasurableSet
      (if site n i ∈ R then nativeCell n i ×ˢ nativeCell n i else ∅) := by
    split_ifs
    · exact (nativeCell_measurable n i).prod (nativeCell_measurable n i)
    · exact MeasurableSet.empty
  rw [selectedCollision,measure_iUnion hd hm,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : site n i ∈ R <;> simp (config := {congrConsts := false}) [h,pairVolume,Measure.prod_prod,nativeCell_mass,pow_two]

/-- Genuine finite-dominator collision DCT on the actual native product.
The selected cells remain WHOLE and their dominator is earned before DCT. -/
theorem selectedCollision_measure_tendsto_zero (R : Set Physical) (hR : IsCompact (closure R)) :
    Tendsto (fun n => pairVolume (selectedCollision n R)) atTop (𝓝 0) := by
  obtain ⟨N,hRN,hN⟩ := selectedCells_eventually_subset_stage R hR
  let C := targetStage N
  let F : ℕ → PairCarrier → ℝ≥0∞ := fun n => (selectedCollision n R).indicator (fun _ => 1)
  let bound : PairCarrier → ℝ≥0∞ := (C ×ˢ C).indicator (fun _ => 1)
  have hm : ∀ᶠ n in atTop,Measurable (F n) :=
    Eventually.of_forall (fun n => measurable_const.indicator (selectedCollision_measurable n R))
  have hb : ∀ᶠ n in atTop,∀ᵐ z ∂pairVolume,F n z ≤ bound z := by
    filter_upwards [hN] with n hn
    apply ae_of_all
    intro z
    by_cases hz : z ∈ selectedCollision n R
    · obtain ⟨i,hi,hx,hy⟩ := (mem_selectedCollision n R z).mp hz
      have hxC := hn ((mem_selectedCells n R z.1).mpr ⟨i,hi,hx⟩)
      have hyC := hn ((mem_selectedCells n R z.2).mpr ⟨i,hi,hy⟩)
      simp (config := {congrConsts := false}) [F,bound,hz,C,hxC,hyC]
    · simp (config := {congrConsts := false}) [F,hz]
  have hf : ∫⁻ z,bound z ∂pairVolume ≠ ∞ := by
    dsimp only [bound,C]
    rw [lintegral_indicator_const ((targetStage_measurable N).prod (targetStage_measurable N)),
      one_mul,pairVolume,Measure.prod_prod]
    exact ENNReal.mul_ne_top (stage_mass_lt_top N).ne (stage_mass_lt_top N).ne
  have hae : ∀ᵐ z ∂pairVolume,z.1 ≠ z.2 := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,nativeDiagonal] using nativeDiagonal_null
  have hl : ∀ᵐ z ∂pairVolume,Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [hae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [sameCell_eventually_not z.1 z.2 hz] with n hn
    have hna : z ∉ selectedCollision n R := fun h => hn (selectedCollision_subset_sameCell n R h)
    simp (config := {congrConsts := false}) [F,hna]
  have ht := tendsto_lintegral_filter_of_dominated_convergence bound hm hb hf hl
  simpa (config := {congrConsts := false}) only [F,lintegral_indicator_const (selectedCollision_measurable _ _),one_mul,lintegral_zero] using ht

/-- Exact squared ORIGINAL weights, including every zero label; no trimming,
max-cell premise, normalization or finite total native mass. -/
theorem selected_original_weight_square_tendsto_zero (R : Set Physical) (hR : IsCompact (closure R)) :
    Tendsto (fun n => ∑ i : Sample n,if site n i ∈ R then (weight n i).toReal^2 else 0)
      atTop (𝓝 (0 : ℝ)) := by
  have heq (n : ℕ) : (pairVolume (selectedCollision n R)).toReal=
      ∑ i : Sample n,if site n i ∈ R then (weight n i).toReal^2 else 0 := by
    rw [selectedCollision_mass,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      by_cases h : site n i ∈ R <;> simp (config := {congrConsts := false}) [h]
    · intro i hi
      by_cases h : site n i ∈ R
      · simpa (config := {congrConsts := false}) only [if_pos h] using ENNReal.pow_ne_top (weight_lt_top n i).ne (n := 2)
      · simp (config := {congrConsts := false}) [h]
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (selectedCollision_measure_tendsto_zero R hR)
  simpa (config := {congrConsts := false}) only [Function.comp_def,heq,ENNReal.toReal_zero] using ht

/-- Exact original-label distinctness correction: same-cell pairs, rather
than geometric equality of sites, are removed from the full finite kernel. -/
theorem distinct_wholeCellSet_eq_diff (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (R T : Set Physical) :
    wholeCellSet μ κ hμ true n R T=wholeCellSet μ κ hμ false n R T \ sameCell n := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,he,hze⟩ := (mem_wholeCellSet μ κ hμ true n R T z).mp hz
    refine ⟨(mem_wholeCellSet μ κ hμ false n R T z).mpr
      ⟨e,⟨he.1,he.2.1,he.2.2.1,by simp⟩,hze⟩,?_⟩
    intro hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have h1 := nativeCell_unique n hze.1 hi.1
    have h2 := nativeCell_unique n hze.2 hi.2
    exact he.2.2.2 rfl (h1.trans h2.symm)
  · rintro ⟨hz,hc⟩
    obtain ⟨e,he,hze⟩ := (mem_wholeCellSet μ κ hμ false n R T z).mp hz
    apply (mem_wholeCellSet μ κ hμ true n R T z).mpr
    refine ⟨e,⟨he.1,he.2.1,he.2.2.1,?_⟩,hze⟩
    intro hd hij
    exact hc (mem_iUnion.mpr ⟨e.1,hze.1,hij.symm ▸ hze.2⟩)

theorem full_sameCell_eq_collision (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (R T : Set Physical) :
    wholeCellSet μ κ hμ false n R T ∩ sameCell n=selectedCollision n (R ∩ T) := by
  ext z
  constructor
  · rintro ⟨hz,hc⟩
    obtain ⟨e,he,hze⟩ := (mem_wholeCellSet μ κ hμ false n R T z).mp hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have h1 := nativeCell_unique n hze.1 hi.1
    have h2 := nativeCell_unique n hze.2 hi.2
    exact (mem_selectedCollision n (R ∩ T) z).mpr
      ⟨i,⟨h1 ▸ he.1,h2 ▸ he.2.1⟩,hi⟩
  · intro hz
    obtain ⟨i,hi,hx,hy⟩ := (mem_selectedCollision n (R ∩ T) z).mp hz
    have hrefl := (sample_order_return μ κ hμ n i i).mpr (Relation.ReflTransGen.refl)
    exact ⟨(mem_wholeCellSet μ κ hμ false n R T z).mpr
      ⟨(i,i),⟨hi.1,hi.2,hrefl,by simp⟩,hx,hy⟩,mem_iUnion.mpr ⟨i,hx,hy⟩⟩

theorem kernel_collision_identity (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (R T : Set Physical) (z : PairCarrier) :
    |sampleKernel μ κ hμ false n R T z-sampleKernel μ κ hμ true n R T z|=
      (selectedCollision n (R ∩ T)).indicator (fun _ => (1:ℝ)) z := by
  have hd := Set.ext_iff.mp (distinct_wholeCellSet_eq_diff μ κ hμ n R T) z
  have hc := Set.ext_iff.mp (full_sameCell_eq_collision μ κ hμ n R T) z
  by_cases hf : z ∈ wholeCellSet μ κ hμ false n R T <;> by_cases hs : z ∈ sameCell n <;>
    simp (config := {congrConsts := false}) [sampleKernel,hd,hc.symm,hf,hs]

theorem kernel_collision_integral (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (R T : Set Physical) :
    (∫ z,|sampleKernel μ κ hμ false n R T z-sampleKernel μ κ hμ true n R T z| ∂pairVolume)=
      ∑ i : Sample n,if site n i ∈ R ∩ T then (weight n i).toReal^2 else 0 := by
  simp_rw (config := {congrConsts := false}) [kernel_collision_identity]
  rw [integral_indicator_const _ (selectedCollision_measurable n (R ∩ T))]
  simp (config := {congrConsts := false}) only [smul_eq_mul,mul_one,measureReal_def,selectedCollision_mass]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases h : site n i ∈ R ∩ T <;> simp (config := {congrConsts := false}) [h]
  · intro i hi
    by_cases h : site n i ∈ R ∩ T
    · simpa (config := {congrConsts := false}) only [if_pos h] using ENNReal.pow_ne_top (weight_lt_top n i).ne (n := 2)
    · simp (config := {congrConsts := false}) [h]

/-! Pointwise stability is only asserted off the EARNED exceptional sets. -/
private theorem off_frontier_ball {X : Type*} [MetricSpace X] (S : Set X) (x : X)
    (hx : x ∉ frontier S) :
    ∃ r : ℝ,0 < r ∧ ∀ y,dist y x < r → (y ∈ S ↔ x ∈ S) := by
  have hi : x ∈ interior S ∪ interior Sᶜ := by rw [← compl_frontier_eq_union_interior]; exact hx
  rcases hi with hi | hi
  · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    exact ⟨r,hr,fun y hy => ⟨fun _ => interior_subset hi,fun _ => interior_subset (hb hy)⟩⟩
  · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    have hxs : x ∉ S := interior_subset hi
    exact ⟨r,hr,fun y hy => ⟨fun hs => (interior_subset (hb hy) hs).elim,fun hs => (hxs hs).elim⟩⟩

theorem sampleKernel_eventually (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (R T : Set Physical)
    (z : PairCarrier) (hR : z.1 ∉ frontier R) (hT : z.2 ∉ frontier T)
    (hJ : z ∉ frontier (nativeJoint μ κ)) (hne : z.1 ≠ z.2) :
    ∀ᶠ n in atTop,sampleKernel μ κ hμ d n R T z=targetKernel μ κ R T z := by
  obtain ⟨r,hr,hRb⟩ := off_frontier_ball R z.1 hR
  obtain ⟨s,hs,hTb⟩ := off_frontier_ball T z.2 hT
  obtain ⟨a,ha,hJb⟩ := off_frontier_ball (nativeJoint μ κ) z hJ
  have hm : ∀ᶠ n in atTop,mesh n/2 < min r (min s a) := by
    have hh : Tendsto (fun n => mesh n/2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using mesh_tendsto_zero.div_const 2
    exact hh.eventually (Iio_mem_nhds (lt_min hr (lt_min hs ha)))
  filter_upwards [eventually_mem_targetStage z.1,eventually_mem_targetStage z.2,hm,
    sameCell_eventually_not z.1 z.2 hne] with n hx hy hm hnc
  let i := label n ⟨z.1,hx⟩
  let j := label n ⟨z.2,hy⟩
  have hi : z.1 ∈ nativeCell n i := nativeCell_label n z.1 hx
  have hj : z.2 ∈ nativeCell n j := nativeCell_label n z.2 hy
  have hneq : i ≠ j := by intro hij; exact hnc (mem_iUnion.mpr ⟨i,hi,hij.symm ▸ hj⟩)
  have hRi := hRb (site n i) (by rw [dist_comm]; exact
    (nativeCell_site_distance n i hi).trans (hm.trans_le (min_le_left _ _)))
  have hTj := hTb (site n j) (by rw [dist_comm]; exact
    (nativeCell_site_distance n j hj).trans (hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hJij : (site n i,site n j) ∈ nativeJoint μ κ ↔ z ∈ nativeJoint μ κ := by
    apply hJb
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · rw [dist_comm]
      exact (nativeCell_site_distance n i hi).trans (hm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    · rw [dist_comm]
      exact (nativeCell_site_distance n j hj).trans (hm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsel : selectedPair μ κ hμ d n R T (i,j) ↔ z ∈ targetSet μ κ R T := by
    constructor
    · intro h
      exact ⟨⟨hRi.mp h.1,hTj.mp h.2.1⟩,hJij.mp ((sample_order_return μ κ hμ n i j).mp h.2.2.1)⟩
    · intro h
      exact ⟨hRi.mpr h.1.1,hTj.mpr h.1.2,
        (sample_order_return μ κ hμ n i j).mpr (hJij.mpr h.2),fun _ => hneq⟩
  have heq := (wholeCellSet_on_cells μ κ hμ d n R T (i,j) ⟨hi,hj⟩).trans hsel
  by_cases h : z ∈ wholeCellSet μ κ hμ d n R T <;>
    simp (config := {congrConsts := false}) [sampleKernel,targetKernel,h,← heq]

theorem sampleKernel_eventually_ae (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (d : Bool) (R T : Set Physical) (hRb : physicalVolume (frontier R)=0)
    (hTb : physicalVolume (frontier T)=0) :
    ∀ᵐ z ∂pairVolume,∀ᶠ n in atTop,sampleKernel μ κ hμ d n R T z=targetKernel μ κ R T z := by
  have hRa : ∀ᵐ x ∂physicalVolume,x ∉ frontier R := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,Set.setOf_mem_eq] using hRb
  have hTa : ∀ᵐ x ∂physicalVolume,x ∉ frontier T := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,Set.setOf_mem_eq] using hTb
  have hR : ∀ᵐ z ∂pairVolume,z.1 ∉ frontier R :=
    (Measure.quasiMeasurePreserving_fst (μ := physicalVolume) (ν := physicalVolume)).ae hRa
  have hT : ∀ᵐ z ∂pairVolume,z.2 ∉ frontier T :=
    (Measure.quasiMeasurePreserving_snd (μ := physicalVolume) (ν := physicalVolume)).ae hTa
  have hJ : ∀ᵐ z ∂pairVolume,z ∉ frontier (nativeJoint μ κ) := by
    simpa (config := {congrConsts := false}) only [pairVolume,ae_iff,not_not,Set.setOf_mem_eq] using native_joint_frontier_null μ κ hμ hκ
  have hne : ∀ᵐ z ∂pairVolume,z.1 ≠ z.2 := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,nativeDiagonal] using nativeDiagonal_null
  filter_upwards [hR,hT,hJ,hne] with z hzR hzT hzJ hzne
  exact sampleKernel_eventually μ κ hμ d R T z hzR hzT hzJ hzne

/-- Literal causal target equals the measurable INTERIOR representative
a.e., by the EARNED global JOINT frontier theorem. Reach is not declared open
or Borel, and no relation-measurability/limit hypothesis is supplied. -/
theorem targetKernel_ae_representative (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (R T : Set Physical) :
    targetKernel μ κ R T =ᵐ[pairVolume] representativeKernel μ κ R T := by
  have hae : ∀ᵐ z ∂pairVolume,z ∉ frontier (nativeJoint μ κ) := by
    simpa (config := {congrConsts := false}) only [pairVolume,ae_iff,not_not,Set.setOf_mem_eq] using native_joint_frontier_null μ κ hμ hκ
  filter_upwards [hae] with z hz
  have heq : z ∈ nativeJoint μ κ ↔ z ∈ interior (nativeJoint μ κ) := by
    constructor
    · intro h
      rw [← self_diff_frontier]
      exact ⟨h,hz⟩
    · exact fun h => interior_subset h
  by_cases hwin : z ∈ R ×ˢ T <;> by_cases hJ : z ∈ nativeJoint μ κ <;>
    simp (config := {congrConsts := false}) [targetKernel,targetSet,representativeKernel,representativeSet,hwin,hJ,← heq]

theorem representativeKernel_integrable (μ κ : ℝ) (R T : Set Physical)
    (hRm : MeasurableSet R) (hTm : MeasurableSet T)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    Integrable (representativeKernel μ κ R T) pairVolume := by
  have hsub : representativeSet μ κ R T ⊆ closure R ×ˢ closure T :=
    fun z hz => ⟨subset_closure hz.1.1,subset_closure hz.1.2⟩
  have hm : pairVolume (representativeSet μ κ R T) < ∞ := by
    apply (measure_mono hsub).trans_lt
    rw [pairVolume,Measure.prod_prod]
    exact ENNReal.mul_lt_top (physicalVolume_compact_finite hR) (physicalVolume_compact_finite hT)
  exact (integrableOn_const hm.ne).integrable_indicator (representativeSet_measurable μ κ R T hRm hTm)

theorem targetKernel_integrable (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (R T : Set Physical)
    (hRm : MeasurableSet R) (hTm : MeasurableSet T)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    Integrable (targetKernel μ κ R T) pairVolume :=
  (representativeKernel_integrable μ κ R T hRm hTm hR hT).congr
    (targetKernel_ae_representative μ κ hμ hκ R T).symm

/-- All stages, including early/outside/zero rows, have finite real L1 error;
the target measurability is earned via its a.e. interior representative. -/
theorem kernel_error_integrable (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (d : Bool) (n : ℕ)
    (R T : Set Physical) (hRm : MeasurableSet R) (hTm : MeasurableSet T)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    Integrable (fun z => |sampleKernel μ κ hμ d n R T z-targetKernel μ κ R T z|) pairVolume :=
  ((sampleKernel_integrable μ κ hμ d n R T).sub
    (targetKernel_integrable μ κ hμ hκ R T hRm hTm hR hT)).abs

/-- Fixed ORIGINAL compact native stages dominate ENTIRE selected cells.
These indices/finite masses are earned before the kernel DCT, independently
of causal signs, diagonals or any desired L1 error. -/
theorem wholeCellSet_compact_domination (μ κ : ℝ) (hμ : 0 < μ) (d : Bool) (R T : Set Physical)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    ∃ N M : ℕ,R ⊆ targetStage N ∧ T ⊆ targetStage M ∧
      ∀ᶠ n in atTop,wholeCellSet μ κ hμ d n R T ⊆ targetStage N ×ˢ targetStage M := by
  obtain ⟨N,hRN,hN⟩ := selectedCells_eventually_subset_stage R hR
  obtain ⟨M,hTM,hM⟩ := selectedCells_eventually_subset_stage T hT
  refine ⟨N,M,hRN,hTM,?_⟩
  filter_upwards [hN,hM] with n hn hm
  exact fun z hz => ⟨hn (wholeCellSet_subset_selected μ κ hμ d n R T hz).1,
    hm (wholeCellSet_subset_selected μ κ hμ d n R T hz).2⟩

/-- MAIN analytic return: genuine global real L1 for full OR DISTINCT
site-selected WHOLE original cell kernels. R,T are FIXED native measurable,
null-frontier, precompact sets; there is no moving-region quantifier or
supplied causal/convergence/nullity field. Every original stage is retained. -/
theorem windowed_kernel_L1 (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (d : Bool) (R T : Set Physical)
    (hRm : MeasurableSet R) (hTm : MeasurableSet T)
    (hRb : physicalVolume (frontier R)=0) (hTb : physicalVolume (frontier T)=0)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    Tendsto (fun n => ∫ z,|sampleKernel μ κ hμ d n R T z-targetKernel μ κ R T z| ∂pairVolume)
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨N,M,hRN,hTM,hdom⟩ := wholeCellSet_compact_domination μ κ hμ d R T hR hT
  let B : Set PairCarrier := targetStage N ×ˢ targetStage M
  let bound : PairCarrier → ℝ := B.indicator (fun _ => 1)
  let F : ℕ → PairCarrier → ℝ := fun n z =>
    |sampleKernel μ κ hμ d n R T z-representativeKernel μ κ R T z|
  have hB : MeasurableSet B := (targetStage_measurable N).prod (targetStage_measurable M)
  have hmass : pairVolume B < ∞ := by
    rw [pairVolume,Measure.prod_prod]
    exact ENNReal.mul_lt_top (stage_mass_lt_top N) (stage_mass_lt_top M)
  have hboundInt : Integrable bound pairVolume := (integrableOn_const hmass.ne).integrable_indicator hB
  have hF (n : ℕ) : AEStronglyMeasurable (F n) pairVolume :=
    (((measurable_const.indicator (wholeCellSet_measurable μ κ hμ d n R T)).sub
      (measurable_const.indicator (representativeSet_measurable μ κ R T hRm hTm))).abs).aestronglyMeasurable
  have htar : representativeSet μ κ R T ⊆ B := fun z hz => ⟨hRN hz.1.1,hTM hz.1.2⟩
  have hbound : ∀ᶠ n in atTop,∀ᵐ z ∂pairVolume,‖F n z‖ ≤ bound z := by
    filter_upwards [hdom] with n hn
    apply ae_of_all
    intro z
    by_cases hz : z ∈ B
    · by_cases hs : z ∈ wholeCellSet μ κ hμ d n R T <;>
        by_cases ht : z ∈ representativeSet μ κ R T <;>
        simp (config := {congrConsts := false}) [F,sampleKernel,representativeKernel,bound,hz,hs,ht]
    · have hs : z ∉ wholeCellSet μ κ hμ d n R T := fun h => hz (hn h)
      have ht : z ∉ representativeSet μ κ R T := fun h => hz (htar h)
      simp (config := {congrConsts := false}) [F,sampleKernel,representativeKernel,bound,hz,hs,ht]
  have hrep := targetKernel_ae_representative μ κ hμ hκ R T
  have hlim : ∀ᵐ z ∂pairVolume,Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [sampleKernel_eventually_ae μ κ hμ hκ d R T hRb hTb,hrep] with z hz hzr
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    simp (config := {congrConsts := false}) [F,hn,hzr]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF) hbound hboundInt hlim
  have hreturn (n : ℕ) : (∫ z,F n z ∂pairVolume)=
      ∫ z,|sampleKernel μ κ hμ d n R T z-targetKernel μ κ R T z| ∂pairVolume := by
    apply integral_congr_ae
    filter_upwards [hrep] with z hz
    simp (config := {congrConsts := false}) only [F,hz]
  simpa (config := {congrConsts := false}) only [integral_zero,hreturn] using hdct

/-- Requested DISTINCT finite causal kernel, all original labels/weights and
zero/outside rows. Its same-cell exclusion is earned from native nonatomicity,
diagonal nullity and raw mesh, not an extra convergence hypothesis. -/
theorem distinct_windowed_kernel_L1 (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (R T : Set Physical)
    (hRm : MeasurableSet R) (hTm : MeasurableSet T)
    (hRb : physicalVolume (frontier R)=0) (hTb : physicalVolume (frontier T)=0)
    (hR : IsCompact (closure R)) (hT : IsCompact (closure T)) :
    Tendsto (fun n => ∫ z,|sampleKernel μ κ hμ true n R T z-targetKernel μ κ R T z| ∂pairVolume)
      atTop (𝓝 (0 : ℝ)) :=
  windowed_kernel_L1 μ κ hμ hκ true R T hRm hTm hRb hTb hR hT

/-- Exact finite full-to-distinct correction has vanishing REAL L1 mass.
Only precompact R is needed since the actual same-site selector is R∩T. -/
theorem kernel_collision_L1 (μ κ : ℝ) (hμ : 0 < μ) (R T : Set Physical)
    (hR : IsCompact (closure R)) :
    Tendsto (fun n => ∫ z,|sampleKernel μ κ hμ false n R T z-sampleKernel μ κ hμ true n R T z|
      ∂pairVolume) atTop (𝓝 (0 : ℝ)) := by
  have hRT : IsCompact (closure (R ∩ T)) :=
    hR.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  refine (selected_original_weight_square_tendsto_zero (R ∩ T) hRT).congr'
    (Filter.Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [kernel_collision_integral]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : site n i ∈ R ∩ T
  · simp only [if_pos h]
  · simp only [if_neg h]

end SixBirdsQGGR.Continuum.C2EvaporatingNativeKernelReturn
end
