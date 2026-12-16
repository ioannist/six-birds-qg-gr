import SixBirdsQGGR.Continuum.EvaporatingNativeOrder
import SixBirdsQGGR.Continuum.EvaporatingNativeVolume
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
P5631, original V2.C2.FAMILY. SOURCE ONLY / ZERO CHECKED CREDIT.
Growing finite samples of the SAME all-real-v, positive-r, whole-sphere native
nonstationary spacetime. Density is the actual r² times full-sphere volume;
order is the accepted full native closed-path reachability, including paths
outside a compact stage. The family is independent of the chosen test and of
mass/decay parameters; its induced order applies to every μ>0 and every real κ.
No global finite-mass normalization, causal-order limit, metric reconstruction,
all-C_c density, quantum/joint convergence or Hawking assertion is made.
Finite quantization/integration proofs adapt the INSPECTED actual source of
C2GlobalNativeSampling (SHA pinned in SOURCE_PINS.json), including its PRIVATE
exists_simpleFunc_close proof. That stationary owner is not imported.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeSampling
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

/-- Definitionally identical to BOTH the accepted order and actual volume carrier. -/
abbrev Physical := C2EvaporatingNativeOrder.Physical

def bound (n : ℕ) : ℝ := (n : ℝ)+1

theorem bound_pos (n : ℕ) : 0< bound n := by unfold bound; positivity

theorem bound_monotone : Monotone bound := by
  intro m n hmn
  unfold bound
  exact_mod_cast Nat.add_le_add_right hmn 1

def vrBox (n : ℕ) : Set E2 := {z | ∀ i : Fin 2, |z i|≤ bound n}
def vrStage (n : ℕ) : Set E2 := vrBox n ∩ {z | 1/bound n≤ z 1}
def stage (n : ℕ) : Set ProductSpace := vrStage n ×ˢ (univ : Set Sphere)
abbrev Stage (n : ℕ) := ↥(stage n)

theorem mem_stage_iff (n : ℕ) (x : ProductSpace) :
    x∈stage n ↔ (∀ i : Fin 2, |x.1 i|≤ bound n) ∧ 1/bound n≤ x.1 1 := by
  simp (config := {congrConsts := false}) only [stage, vrStage, vrBox, mem_prod, mem_inter_iff, mem_setOf_eq,
    mem_univ, and_true]

theorem stage_physical (n : ℕ) {x : ProductSpace} (hx : x∈stage n) :
    x∈physicalDomain :=
  lt_of_lt_of_le (one_div_pos.mpr (bound_pos n)) ((mem_stage_iff n x).mp hx).2

theorem stage_monotone : Monotone stage := by
  intro m n hmn x hx
  obtain ⟨hbox, hr⟩ := (mem_stage_iff m x).mp hx
  exact (mem_stage_iff n x).mpr ⟨fun i => (hbox i).trans (bound_monotone hmn),
    (one_div_le_one_div_of_le (bound_pos m) (bound_monotone hmn)).trans hr⟩

theorem vrBox_compact (n : ℕ) : IsCompact (vrBox n) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have he : vrBox n = e.symm '' pi univ (fun _ : Fin 2 => Icc (-bound n) (bound n)) := by
    ext z
    constructor
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      intro i hi
      exact abs_le.mp (hz i)
    · rintro ⟨w, hw, rfl⟩ i
      exact abs_le.mpr (hw i (mem_univ i))
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc)).image e.symm.continuous

theorem vrStage_compact (n : ℕ) : IsCompact (vrStage n) :=
  (vrBox_compact n).inter_right
    (isClosed_le continuous_const (angleProj 1).continuous)

theorem stage_compact (n : ℕ) : IsCompact (stage n) :=
  (vrStage_compact n).prod isCompact_univ

theorem stage_measurable (n : ℕ) : MeasurableSet (stage n) :=
  (stage_compact n).measurableSet

instance stage_compactSpace (n : ℕ) : CompactSpace (Stage n) :=
  isCompact_iff_compactSpace.mp (stage_compact n)

/-- Every actual sphere point, including both poles, occurs at every stage. -/
def angularAnchor (n : ℕ) (p : Sphere) : Stage n := ⟨(angles 0 1,p), by
  apply (mem_stage_iff n _).mpr
  have hb : (1:ℝ)≤ bound n := by
    unfold bound
    linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro i
    fin_cases i
    · simpa (config := {congrConsts := false}) [angles] using (bound_pos n).le
    · simpa (config := {congrConsts := false}) [angles] using hb
  · change 1/bound n≤1
    simpa (config := {congrConsts := false}) using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hb⟩

instance stage_nonempty (n : ℕ) : Nonempty (Stage n) := ⟨angularAnchor n north⟩

theorem angularAnchor_angle (n : ℕ) (p : Sphere) : (angularAnchor n p).val.2=p := rfl

def core (n : ℕ) : Set ProductSpace :=
  {x | |x.1 0|< bound n ∧ |x.1 1|< bound n ∧ 1/bound n< x.1 1}

theorem core_open (n : ℕ) : IsOpen (core n) := by
  have hv : Continuous (fun x : ProductSpace => x.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  have hr : Continuous (fun x : ProductSpace => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  exact (isOpen_lt hv.abs continuous_const).inter
    ((isOpen_lt hr.abs continuous_const).inter (isOpen_lt continuous_const hr))

theorem core_subset_stage (n : ℕ) : core n⊆stage n := by
  intro x hx
  apply (mem_stage_iff n x).mpr
  refine ⟨?_,hx.2.2.le⟩
  intro i
  fin_cases i
  · exact hx.1.le
  · exact hx.2.1.le

theorem stage_subset_core_succ (n : ℕ) : stage n⊆core (n+1) := by
  intro x hx
  obtain ⟨hb,hr⟩ := (mem_stage_iff n x).mp hx
  have hsucc : bound n< bound (n+1) := by simp (config := {congrConsts := false}) only [bound, Nat.cast_add, Nat.cast_one]; linarith
  exact ⟨(hb 0).trans_lt hsucc,(hb 1).trans_lt hsucc,
    (one_div_lt_one_div_of_lt (bound_pos n) hsucc).trans_le hr⟩

theorem stage_subset_interior_succ (n : ℕ) : stage n⊆interior (stage (n+1)) :=
  (stage_subset_core_succ n).trans
    ((core_open (n+1)).subset_interior_iff.mpr (core_subset_stage (n+1)))

/-- Actual positive radius, rather than a surrogate or an excluded end point. -/
theorem exists_mem_core {x : ProductSpace} (hx : x∈physicalDomain) :
    ∃ n : ℕ, x∈core n := by
  have hr : 0< x.1 1 := hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max |x.1 0| |x.1 1|) (1/x.1 1))
  have hv : |x.1 0|<(n:ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
  have hrb : |x.1 1|<(n:ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hinv : 1/x.1 1< bound n := by
    have := lt_of_le_of_lt (le_max_right _ _) hn
    unfold bound
    linarith
  exact ⟨n,by
    change |x.1 0|< bound n ∧ |x.1 1|< bound n ∧ 1/bound n< x.1 1
    refine ⟨?_,?_,(one_div_lt (bound_pos n) hr).mpr hinv⟩
    · unfold bound; linarith
    · unfold bound; linarith⟩

theorem iUnion_stage : (⋃ n : ℕ,stage n)=physicalDomain := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact stage_physical n hn
  · intro x hx
    obtain ⟨n,hn⟩ := exists_mem_core hx
    exact mem_iUnion.mpr ⟨n,core_subset_stage n hn⟩

theorem eventually_mem_stage {x : ProductSpace} (hx : x∈physicalDomain) :
    ∀ᶠ n in atTop,x∈stage n := by
  obtain ⟨n,hn⟩ := exists_mem_core hx
  exact eventually_atTop.mpr ⟨n,fun m hnm => stage_monotone hnm (core_subset_stage n hn)⟩

/-- Strong compact cofinality on the actual open physical domain. -/
theorem compact_cofinal {K : Set ProductSpace} (hK : IsCompact K)
    (hphysical : K⊆physicalDomain) : ∃ n : ℕ,K⊆stage n := by
  have hcover : K⊆⋃ n : ℕ,core n := by
    intro x hx
    obtain ⟨n,hn⟩ := exists_mem_core (hphysical hx)
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover core core_open hcover
  refine ⟨t.sup id,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hnt,hxn⟩ := mem_iUnion.mp hn
  exact stage_monotone (Finset.le_sup (f := id) hnt) (core_subset_stage n hxn)

def stageTarget (n : ℕ) (x : Stage n) : Physical := ⟨x.val,stage_physical n x.property⟩

theorem stageTarget_continuous (n : ℕ) : Continuous (stageTarget n) :=
  continuous_subtype_val.subtype_mk (fun x => stage_physical n x.property)

def targetStage (n : ℕ) : Set Physical := Subtype.val ⁻¹' stage n

theorem stageTarget_range (n : ℕ) : range (stageTarget n)=targetStage n := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩

theorem targetStage_compact (n : ℕ) : IsCompact (targetStage n) := by
  rw [←stageTarget_range]
  exact isCompact_range (stageTarget_continuous n)

theorem targetStage_measurable (n : ℕ) : MeasurableSet (targetStage n) :=
  (stage_measurable n).preimage continuous_subtype_val.measurable

theorem targetStage_monotone : Monotone targetStage := by
  intro m n hmn x hx
  exact stage_monotone hmn hx

theorem iUnion_targetStage : (⋃ n : ℕ,targetStage n)=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,hn⟩ := exists_mem_core x.property
  exact mem_iUnion.mpr ⟨n,core_subset_stage n hn⟩

theorem eventually_mem_targetStage (x : Physical) :
    ∀ᶠ n in atTop,x∈targetStage n := eventually_mem_stage x.property

theorem targetStage_cofinal {K : Set Physical} (hK : IsCompact K) :
    ∃ n : ℕ,K⊆targetStage n := by
  obtain ⟨n,hn⟩ := compact_cofinal (hK.image continuous_subtype_val)
    (by rintro x ⟨y,hy,rfl⟩; exact y.property)
  exact ⟨n,fun x hx => hn ⟨x,hx,rfl⟩⟩

theorem stage_mass_lt_top (n : ℕ) : physicalVolume (targetStage n)<∞ :=
  physicalVolume_compact_finite (targetStage_compact n)

theorem compact_test_integrable (f : C_c(Physical, ℝ)) :
    Integrable f physicalVolume :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- A native subtype of K_n; its distance is exactly the inherited target
distance. This avoids changing the full sphere or the ambient native order. -/
abbrev Carrier (n : ℕ) := ↥(targetStage n)

instance carrier_compactSpace (n : ℕ) : CompactSpace (Carrier n) :=
  isCompact_iff_compactSpace.mp (targetStage_compact n)

instance carrier_nonempty (n : ℕ) : Nonempty (Carrier n) :=
  ⟨⟨stageTarget n (angularAnchor n north), (angularAnchor n north).property⟩⟩

def localMeasure (n : ℕ) : Measure (Carrier n) :=
  physicalVolume.comap Subtype.val

theorem localMeasure_univ (n : ℕ) :
    localMeasure n univ = physicalVolume (targetStage n) := by
  rw [localMeasure, comap_subtype_coe_apply (targetStage_measurable n)]
  simp (config := {congrConsts := false})

instance localMeasure_finite (n : ℕ) :
    IsFiniteMeasure (localMeasure n) where
  measure_univ_lt_top := by rw [localMeasure_univ]; exact stage_mass_lt_top n

theorem localMeasure_target_return (n : ℕ) :
    (localMeasure n).map Subtype.val =
      physicalVolume.restrict (targetStage n) :=
  map_comap_subtype_coe (targetStage_measurable n) _

/-- ACTUAL finite stage mass, converted to real only after localMeasure_finite. -/
def mass (n : ℕ) : ℝ := (localMeasure n).real univ

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  ENNReal.toReal_nonneg

theorem mass_actual (n : ℕ) :
    mass n = (physicalVolume (targetStage n)).toReal := by
  rw [mass, measureReal_def, localMeasure_univ]

def mesh (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (1 + mass n))

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  have hT := mass_nonneg n
  unfold mesh
  positivity

theorem mesh_le (n : ℕ) :
    mesh n ≤ 1 / ((n : ℝ) + 1) := by
  have hT := mass_nonneg n
  have hN : 0 < (n : ℝ) + 1 := by positivity
  apply one_div_le_one_div_of_le hN
  have hprod := mul_nonneg hN.le hT
  nlinarith only [hprod]

theorem mesh_tendsto_zero :
    Tendsto mesh atTop (𝓝 0) :=
  squeeze_zero (fun n => (mesh_pos n).le) mesh_le
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- This bound pays for the growing ACTUAL stage mass in the quadrature error. -/
theorem mesh_mass_le (n : ℕ) :
    mesh n * mass n ≤ 1 / ((n : ℝ) + 1) := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hT := mass_nonneg n
  have hm := (mesh_pos n).le
  have hcancel : mesh n * (((n : ℝ) + 1) * (1 + mass n)) = 1 :=
    div_mul_cancel₀ 1 (by positivity : ((n : ℝ) + 1) * (1 + mass n) ≠ 0)
  apply (le_div_iff₀ hN).mpr
  have hprod := mul_nonneg hm hN.le
  nlinarith only [hcancel, hprod]

theorem mesh_mass_tendsto_zero :
    Tendsto (fun n : ℕ => mesh n*mass n) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (mesh_pos n).le (mass_nonneg n)) mesh_mass_le
    tendsto_one_div_add_atTop_nhds_zero_nat

/- A finite measurable map is constructed from an actual finite ball cover.
No partition, site coverage, or quadrature endpoint is a supplied record field. -/
private theorem exists_simpleFunc_close
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] (ε : ℝ) (hε : 0 < ε) :
    ∃ q : X →ₛ X, ∀ x, dist x (q x) < ε := by
  classical
  let x0 : X := Classical.choice inferInstance
  have aux : ∀ s : Finset X, ∃ q : X →ₛ X,
      ∀ x, (∃ c ∈ s, dist x c < ε) → dist x (q x) < ε := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨SimpleFunc.const X x0, ?_⟩
      intro x hx
      exact False.elim (by simpa (config := {congrConsts := false}) using hx)
    | @insert a s ha ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨SimpleFunc.piecewise (ball a ε) isOpen_ball.measurableSet
        (SimpleFunc.const X a) q, ?_⟩
      intro x hx
      by_cases hxa : x ∈ ball a ε
      · have hdist : dist x a < ε := hxa
        simpa (config := {congrConsts := false}) [SimpleFunc.piecewise_apply, hxa] using hdist
      · have hxs : ∃ c ∈ s, dist x c < ε := by
          obtain ⟨c, hc, hdist⟩ := hx
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact (hxa hdist).elim
          · exact ⟨c, hc, hdist⟩
        simpa (config := {congrConsts := false}) [SimpleFunc.piecewise_apply, hxa] using hq x hxs
  obtain ⟨s, hs, hfinite, hcover⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls hε
  obtain ⟨q, hq⟩ := aux hfinite.toFinset
  refine ⟨q, fun x => hq x ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  exact ⟨c, hfinite.mem_toFinset.mpr hc, hxc⟩

def raw (n : ℕ) : Carrier n →ₛ Carrier n :=
  Classical.choose (exists_simpleFunc_close (mesh n / 2) (by
    exact div_pos (mesh_pos n) (by norm_num)))

theorem raw_close (n : ℕ) (x : Carrier n) :
    dist x (raw n x) < mesh n / 2 :=
  Classical.choose_spec (exists_simpleFunc_close (mesh n / 2) (by
    exact div_pos (mesh_pos n) (by norm_num))) x

abbrev Sample (n : ℕ) := ↥(raw n).range

def label (n : ℕ) (x : Carrier n) : Sample n :=
  ⟨raw n x, (raw n).mem_range_self x⟩

theorem label_measurable (n : ℕ) : Measurable (label n) :=
  (raw n).measurable.subtype_mk

instance sample_nonempty (n : ℕ) : Nonempty (Sample n) :=
  ⟨label n (Classical.choice inferInstance)⟩

def cell (n : ℕ) (i : Sample n) : Set (Carrier n) :=
  (raw n) ⁻¹' {i.val}

theorem cell_measurable (n : ℕ) (i : Sample n) :
    MeasurableSet (cell n i) := (raw n).measurableSet_fiber i.val

theorem cell_nonempty (n : ℕ) (i : Sample n) :
    (cell n i).Nonempty := by
  obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp i.property
  exact ⟨x, hx⟩

theorem cells_disjoint (n : ℕ) :
    Pairwise (fun i j : Sample n => Disjoint (cell n i) (cell n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext (hi.symm.trans hj))

theorem cells_cover (n : ℕ) :
    (⋃ i : Sample n, cell n i) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨label n x, rfl⟩

theorem cell_diameter_bound (n : ℕ)
    (i : Sample n) {x y : Carrier n}
    (hx : x ∈ cell n i) (hy : y ∈ cell n i) :
    dist x y < mesh n := by
  change raw n x = i.val at hx
  change raw n y = i.val at hy
  have hxi : dist x i.val < mesh n / 2 := by simpa (config := {congrConsts := false}) only [hx] using raw_close n x
  have hyi : dist y i.val < mesh n / 2 := by simpa (config := {congrConsts := false}) only [hy] using raw_close n y
  calc
    dist x y ≤ dist x i.val + dist i.val y := dist_triangle _ _ _
    _ < mesh n := by rw [dist_comm i.val y]; linarith

/-- A distinct actual site for every member of the finite simple-function range.
Sites need not be the chosen centers of their OWN fibers; the proved raw-close
bound compares each cell point to its assigned actual site directly. -/
def site (n : ℕ) (i : Sample n) : Physical := i.val.val

theorem site_injective (n : ℕ) : Injective (site n) := by
  intro i j hij
  exact Subtype.ext (Subtype.ext hij)

theorem site_in_stage (n : ℕ) (i : Sample n) :
    (site n i).val ∈ stage n := i.val.property

theorem site_measurable (n : ℕ) : Measurable (site n) :=
  measurable_of_countable _

def quantizedPoint (n : ℕ) (x : Carrier n) : Physical :=
  (raw n x).val

theorem quantizedPoint_measurable (n : ℕ) :
    Measurable (quantizedPoint n) := (raw n).measurable.subtype_val

theorem quantizedPoint_close (n : ℕ) (x : Carrier n) :
    dist x.val (quantizedPoint n x) < mesh n / 2 := raw_close n x

theorem samples_cover_stage (n : ℕ) (x : Carrier n) :
    ∃ i : Sample n, dist x.val (site n i) < mesh n / 2 :=
  ⟨label n x, quantizedPoint_close n x⟩

theorem every_target_eventually_sampled (x : Physical) :
    ∀ᶠ n in atTop, ∃ i : Sample n, dist x (site n i) < mesh n / 2 := by
  filter_upwards [eventually_mem_targetStage x] with n hn
  exact samples_cover_stage n ⟨x, hn⟩

/-- Every actual compact subset is uniformly covered by this SAME growing
family, at its own mass-adapted mesh, once its stage has been reached. -/
theorem compact_eventually_sample_covered {K : Set Physical} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x∈K, ∃ i : Sample n, dist x (site n i)< mesh n/2 := by
  obtain ⟨N,hN⟩ := targetStage_cofinal hK
  refine eventually_atTop.mpr ⟨N,fun n hn x hx => ?_⟩
  exact samples_cover_stage n ⟨x,targetStage_monotone hn (hN hx)⟩

/-- Point coverage also returns on the whole native domain, at every sphere
angle. This is metric density of sites, not a claimed causal-order limit. -/
theorem every_target_sample_distance_tendsto_zero
    (x : Physical) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i : Sample n, dist x (site n i) < ε := by
  filter_upwards [every_target_eventually_sampled x,
    mesh_tendsto_zero.eventually (Iio_mem_nhds hε)] with n hn hmesh
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, hi.trans (by linarith [mesh_pos n])⟩

/-- EXACT accepted order on the same physical sites, not reachability in a
sample-vertex graph or a compact-stage-restricted path class. -/
def sampleOrder (μ κ : ℝ) (hμ : 0< μ) (n : ℕ) : PartialOrder (Sample n) :=
  C2EvaporatingNativeOrder.sampleOrder μ κ hμ (site n) (site_injective n)

def sampleOrderEmbedding (μ κ : ℝ) (hμ : 0< μ) (n : ℕ) :
    @OrderEmbedding (Sample n) Physical (sampleOrder μ κ hμ n).toPreorder.toLE
      (C2EvaporatingNativeOrder.physicalOrder μ κ hμ).toPreorder.toLE :=
  C2EvaporatingNativeOrder.sampleEmbedding μ κ hμ (site n) (site_injective n)

theorem sample_order_return (μ κ : ℝ) (hμ : 0< μ) (n : ℕ) (i j : Sample n) :
    @LE.le (Sample n) (sampleOrder μ κ hμ n).toPreorder.toLE i j ↔
      C2EvaporatingNativeTrapping.NativeReach μ κ (site n i).val (site n j).val :=
  Iff.rfl

theorem sample_embedding_apply (μ κ : ℝ) (hμ : 0< μ) (n : ℕ) (i : Sample n) :
    sampleOrderEmbedding μ κ hμ n i=site n i := rfl

/-- Explicit Fin enumeration of the actual finite site range. -/
def finSite (n : ℕ) : Fin (Fintype.card (Sample n)) → Physical :=
  site n ∘ (Fintype.equivFin (Sample n)).symm

theorem finSite_injective (n : ℕ) : Injective (finSite n) :=
  (site_injective n).comp (Fintype.equivFin (Sample n)).symm.injective

/-- This is precisely the accepted finite-induced embedding theorem applied
 to CONSTRUCTED sites, retaining the original full closed-native-path alphabet. -/
theorem finite_native_induced_embedding (μ κ : ℝ) (hμ : 0< μ) (n : ℕ) :
    ∃ P : PartialOrder (Fin (Fintype.card (Sample n))),
      ∃ e : @OrderEmbedding (Fin (Fintype.card (Sample n))) Physical P.toPreorder.toLE
        (C2EvaporatingNativeOrder.physicalOrder μ κ hμ).toPreorder.toLE,
        (∀ i,e i=finSite n i) ∧
          ∀ i j,@LE.le _ P.toPreorder.toLE i j ↔
            C2EvaporatingNativeTrapping.NativeReach μ κ (finSite n i).val (finSite n j).val :=
  C2EvaporatingNativeOrder.finite_induced_embedding μ κ hμ _ (finSite n) (finSite_injective n)

/-- Nonnegative actual cell volume, not counting or rational surrogate weights. -/
def weight (n : ℕ) (i : Sample n) : ℝ≥0∞ :=
  localMeasure n (cell n i)

theorem weight_actual (n : ℕ) (i : Sample n) :
    weight n i = physicalVolume (Subtype.val '' cell n i : Set Physical) := by
  rw [weight, localMeasure, comap_subtype_coe_apply (targetStage_measurable n)]

theorem ambient_cell_measurable (n : ℕ) (i : Sample n) :
    MeasurableSet ((fun x : Carrier n => x.val.val) '' cell n i) := by
  have hnative : MeasurableSet (Subtype.val '' cell n i : Set Physical) :=
    (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image.mpr
      (cell_measurable n i)
  have hambient :=
    (MeasurableEmbedding.subtype_coe physicalDomain_open.measurableSet).measurableSet_image.mpr hnative
  simpa (config := {congrConsts := false}) only [image_image, Function.comp_def] using hambient

/-- Literal actual metric-volume cell weight, with both subtype inclusions. -/
theorem weight_metric_volume (n : ℕ) (i : Sample n) :
    weight n i = ∫⁻ x in ((fun x : Carrier n => x.val.val) '' cell n i),
      ENNReal.ofReal ((x.1 1)^2) ∂((volume : Measure E2).prod surface) := by
  have hcell : MeasurableSet (Subtype.val '' cell n i : Set Physical) :=
    (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image.mpr
      (cell_measurable n i)
  rw [weight_actual, physicalVolume_apply hcell]
  simp (config := {congrConsts := false}) only [image_image, Function.comp_def]

theorem weight_lt_top (n : ℕ) (i : Sample n) :
    weight n i < ∞ := measure_lt_top _ _

theorem weight_real_nonneg (n : ℕ) (i : Sample n) :
    0 ≤ (weight n i).toReal := ENNReal.toReal_nonneg

def sourceMeasure (n : ℕ) : Measure (Sample n) :=
  (localMeasure n).map (label n)

instance sourceMeasure_finite (n : ℕ) :
    IsFiniteMeasure (sourceMeasure n) := Measure.isFiniteMeasure_map _ _

theorem sourceMeasure_atom (n : ℕ) (i : Sample n) :
    sourceMeasure n {i} = weight n i := by
  rw [sourceMeasure, Measure.map_apply (label_measurable n) (measurableSet_singleton i)]
  congr 1
  ext x
  exact Subtype.ext_iff

theorem sourceMeasure_atomic (n : ℕ) :
    sourceMeasure n =
      Measure.sum (fun i => weight n i • Measure.dirac i) := by
  rw [← Measure.sum_smul_dirac (sourceMeasure n)]
  congr 1
  funext i
  rw [sourceMeasure_atom]

theorem sourceMeasure_mass (n : ℕ) :
    sourceMeasure n univ = physicalVolume (targetStage n) := by
  rw [sourceMeasure, Measure.map_apply (label_measurable n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ n

theorem weights_total (n : ℕ) :
    (∑ i : Sample n, weight n i) = physicalVolume (targetStage n) := by
  have h := congrArg (fun ν : Measure (Sample n) => ν univ)
    (sourceMeasure_atomic n)
  simpa (config := {congrConsts := false}) [Measure.sum_apply, Measure.smul_apply, sourceMeasure_mass] using h.symm

theorem weights_total_real (n : ℕ) :
    (∑ i : Sample n, (weight n i).toReal) = mass n := by
  rw [mass_actual]
  have h := congrArg ENNReal.toReal (weights_total n)
  rw [ENNReal.toReal_sum (fun i _ => (weight_lt_top n i).ne)] at h
  exact h

def nativeSamples (n : ℕ) : Measure Physical :=
  (localMeasure n).map (quantizedPoint n)

instance nativeSamples_finite (n : ℕ) :
    IsFiniteMeasure (nativeSamples n) := Measure.isFiniteMeasure_map _ _

theorem nativeSamples_source_pushforward (n : ℕ) :
    nativeSamples n = (sourceMeasure n).map (site n) := by
  rw [sourceMeasure, Measure.map_map (site_measurable n) (label_measurable n)]
  rfl

theorem nativeSamples_atomic (n : ℕ) :
    nativeSamples n = Measure.sum (fun i : Sample n =>
      weight n i • Measure.dirac (site n i)) := by
  rw [nativeSamples_source_pushforward, sourceMeasure_atomic,
    Measure.map_sum (site_measurable n).aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul, Measure.map_dirac (site_measurable n)]

theorem nativeSamples_mass (n : ℕ) :
    nativeSamples n univ = physicalVolume (targetStage n) := by
  rw [nativeSamples, Measure.map_apply (quantizedPoint_measurable n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ n

theorem source_integral_formula (n : ℕ) (f : Physical →ᵇ ℝ) :
    (∫ i, f (site n i) ∂sourceMeasure n) =
      ∑ i : Sample n, (weight n i).toReal * f (site n i) := by
  have hi : Integrable (fun i => f (site n i)) (sourceMeasure n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (site_measurable n)).aestronglyMeasurable
      (ae_of_all _ (fun i => f.norm_coe_le_norm (site n i)))
  rw [integral_fintype _ hi]
  simp (config := {congrConsts := false}) only [measureReal_def, sourceMeasure_atom, smul_eq_mul]

theorem nativeSamples_quadrature (n : ℕ) (f : Physical →ᵇ ℝ) :
    (∫ x, f x ∂nativeSamples n) =
      ∑ i : Sample n, (weight n i).toReal * f (site n i) := by
  rw [nativeSamples_source_pushforward,
    integral_map (site_measurable n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  exact source_integral_formula n f

theorem local_integral_return (n : ℕ) (f : Physical →ᵇ ℝ) :
    (∫ x : Carrier n, f x.val ∂localMeasure n) =
      ∫ x in targetStage n, f x ∂physicalVolume := by
  rw [← localMeasure_target_return]
  exact (integral_map continuous_subtype_val.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

/-- Uniform quantitative return for every bounded Lipschitz test. No compact
support or bound on global target mass is used in the local error estimate. -/
theorem nativeSamples_error (n : ℕ)
    (f : Physical →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    ‖(∫ x, f x ∂nativeSamples n) -
        ∫ x in targetStage n, f x ∂physicalVolume‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) := by
  have hi : Integrable (fun x => f (quantizedPoint n x)) (localMeasure n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (quantizedPoint_measurable n)).aestronglyMeasurable
      (ae_of_all _ (fun x => f.norm_coe_le_norm (quantizedPoint n x)))
  have hj : Integrable (fun x : Carrier n => f x.val) (localMeasure n) :=
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
  have htest : ∀ x : Carrier n,
      ‖f (quantizedPoint n x) - f x.val‖ ≤ (L : ℝ) * mesh n := by
    intro x
    have hd : dist (quantizedPoint n x) x.val ≤ mesh n := by
      rw [dist_comm]
      exact (quantizedPoint_close n x).le.trans (by linarith [mesh_pos n])
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hf.dist_le_mul_of_le hd
  rw [nativeSamples, integral_map (quantizedPoint_measurable n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable, ← local_integral_return,
    ← integral_sub hi hj]
  calc
    ‖∫ x : Carrier n, f (quantizedPoint n x) - f x.val ∂localMeasure n‖ ≤
        ((L : ℝ) * mesh n) * mass n :=
      norm_integral_le_of_norm_le_const (ae_of_all _ htest)
    _ = (L : ℝ) * (mesh n * mass n) := by ring
    _ ≤ (L : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (mesh_mass_le n) L.coe_nonneg

/-- Compact cofinality earns eventual exact equality of the restricted and
full native integrals. All compact-support integrability was proved above. -/
theorem eventually_restricted_integral_eq
    (f : C_c(Physical, ℝ)) :
    ∀ᶠ n in atTop, (∫ x in targetStage n, f x ∂physicalVolume) =
      ∫ x, f x ∂physicalVolume := by
  obtain ⟨N, hN⟩ := targetStage_cofinal f.hasCompactSupport
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  exact hx (targetStage_monotone hn (hN (subset_tsupport f hfx)))

/-- One growing actual native finite-event family returns the full target
integral for EVERY compactly supported Lipschitz real test. The SAME physical sites
carry the exact native order for every μ>0 and every real κ.
The same family/mesh works for all tests and all Lipschitz constants at once. -/
theorem nativeSamples_compact_lipschitz_tendsto
    (f : C_c(Physical, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂nativeSamples n) atTop
      (𝓝 (∫ x, f x ∂physicalVolume)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_restricted_integral_eq f)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hbound := nativeSamples_error n f.toBoundedContinuousFunction L hf
  change ‖(∫ x, f x ∂nativeSamples n) -
    ∫ x in targetStage n, f x ∂physicalVolume‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) at hbound
  rw [hN₁ n ((le_max_right _ _).trans hn)] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt (hN₀ n ((le_max_left _ _).trans hn))

theorem weighted_events_compact_lipschitz_tendsto
    (f : C_c(Physical, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∑ i : Sample n,
      (weight n i).toReal * f (site n i)) atTop
      (𝓝 (∫ x, f x ∂physicalVolume)) := by
  have heq : (fun n : ℕ => ∑ i : Sample n,
      (weight n i).toReal * f (site n i)) =
      (fun n : ℕ => ∫ x, f x ∂nativeSamples n) := by
    funext n
    exact (nativeSamples_quadrature n f.toBoundedContinuousFunction).symm
  rw [heq]
  exact nativeSamples_compact_lipschitz_tendsto f L hf

/-- Unbundled ALL-test form: continuity/integrability are earned from the
Lipschitz and actual compact-support hypotheses, not endpoint record fields. -/
theorem every_compactly_supported_lipschitz_test
    (f : Physical → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (hcs : HasCompactSupport f) :
    Integrable f physicalVolume ∧
      Tendsto (fun n : ℕ => ∑ i : Sample n,
        (weight n i).toReal * f (site n i)) atTop
        (𝓝 (∫ x, f x ∂physicalVolume)) := by
  let F : C_c(Physical, ℝ) :=
    { toFun := f, continuous_toFun := hf.continuous, hasCompactSupport' := hcs }
  exact ⟨compact_test_integrable F,
    weighted_events_compact_lipschitz_tendsto F L hf⟩

end SixBirdsQGGR.Continuum.C2EvaporatingNativeSampling
end
