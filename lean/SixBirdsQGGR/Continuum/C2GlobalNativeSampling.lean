import SixBirdsQGGR.Continuum.C2KruskalExhaustion
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
P4890 SOURCE ONLY; no compiler/checker/axiom acceptance is claimed.
Original V2.C2.FAMILY: one mass-adapted growing finite native-event family.
The proposed exhaustion import is P4876, itself still SOURCE ONLY.

For every real M>0, stage n samples the actual compact K_n in UV<1 × ENTIRE S².
Cells and weights use the actual Kruskal spacetime measure. The metric mesh is
1/((n+1)*(1+mass(K_n))), where mass is the proved-finite actual real volume.
Native order is induced by accepted finite-arc reachability in FullTarget.
The proved return is for EVERY compactly supported Lipschitz real test on the
full native target. There is no global finite-mass/probability normalization,
all-C_c density claim, causal-order limit, Kerr, evaporation, quantum/joint,
standard-horizon recognition, or metric reconstruction claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace SixBirdsQGGR.Continuum.C2GlobalNativeSampling
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

/-- The actual full-domain native measure, with no finite-total-mass axiom. -/
def nativeMeasure (M : ℝ) (hM : 0 < M) : Measure FullTarget :=
  (spacetimeMeasure M hM).comap (Subtype.val : FullTarget → ProductSpace)

theorem nativeMeasure_apply (M : ℝ) (hM : 0 < M) (s : Set FullTarget) :
    nativeMeasure M hM s = spacetimeMeasure M hM (Subtype.val '' s) :=
  comap_subtype_coe_apply productDomain_open.measurableSet _ _

theorem nativeMeasure_ambient_return (M : ℝ) (hM : 0 < M) :
    (nativeMeasure M hM).map Subtype.val =
      (spacetimeMeasure M hM).restrict productDomain :=
  map_comap_subtype_coe productDomain_open.measurableSet _

theorem nativeMeasure_stage (M : ℝ) (hM : 0 < M) (n : ℕ) :
    nativeMeasure M hM (targetStage n) = spacetimeMeasure M hM (stage n) := by
  rw [nativeMeasure_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, stage_native n hx⟩, hx, rfl⟩

/-- Local finiteness on every compact native subset is earned using cofinality
and the actual compact-stage density proof, not assumed for the full target. -/
instance nativeMeasure_finiteOnCompacts (M : ℝ) (hM : 0 < M) :
    IsFiniteMeasureOnCompacts (nativeMeasure M hM) where
  lt_top_of_isCompact := by
    intro K hK
    obtain ⟨n, hn⟩ := targetStage_cofinal hK
    exact (measure_mono hn).trans_lt (by
      rw [nativeMeasure_stage]
      exact stage_mass_lt_top M hM n)

theorem compact_test_integrable (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℝ)) :
    Integrable f (nativeMeasure M hM) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- A native subtype of K_n; its distance is exactly the inherited target
distance. This avoids changing the full sphere or the ambient native order. -/
abbrev Carrier (n : ℕ) := ↥(targetStage n)

instance carrier_compactSpace (n : ℕ) : CompactSpace (Carrier n) :=
  isCompact_iff_compactSpace.mp (targetStage_compact n)

instance carrier_nonempty (n : ℕ) : Nonempty (Carrier n) :=
  ⟨⟨stageTarget n (angularAnchor n north), (angularAnchor n north).property⟩⟩

def localMeasure (M : ℝ) (hM : 0 < M) (n : ℕ) : Measure (Carrier n) :=
  (nativeMeasure M hM).comap Subtype.val

theorem localMeasure_univ (M : ℝ) (hM : 0 < M) (n : ℕ) :
    localMeasure M hM n univ = spacetimeMeasure M hM (stage n) := by
  rw [localMeasure, comap_subtype_coe_apply (targetStage_measurable n)]
  simpa (config := {congrConsts := false}) using nativeMeasure_stage M hM n

instance localMeasure_finite (M : ℝ) (hM : 0 < M) (n : ℕ) :
    IsFiniteMeasure (localMeasure M hM n) where
  measure_univ_lt_top := by rw [localMeasure_univ]; exact stage_mass_lt_top M hM n

theorem localMeasure_target_return (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (localMeasure M hM n).map Subtype.val =
      (nativeMeasure M hM).restrict (targetStage n) :=
  map_comap_subtype_coe (targetStage_measurable n) _

/-- ACTUAL finite stage mass, converted to real only after localMeasure_finite. -/
def mass (M : ℝ) (hM : 0 < M) (n : ℕ) : ℝ := (localMeasure M hM n).real univ

theorem mass_nonneg (M : ℝ) (hM : 0 < M) (n : ℕ) : 0 ≤ mass M hM n :=
  ENNReal.toReal_nonneg

theorem mass_actual (M : ℝ) (hM : 0 < M) (n : ℕ) :
    mass M hM n = (spacetimeMeasure M hM (stage n)).toReal := by
  rw [mass, measureReal_def, localMeasure_univ]

def mesh (M : ℝ) (hM : 0 < M) (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (1 + mass M hM n))

theorem mesh_pos (M : ℝ) (hM : 0 < M) (n : ℕ) : 0 < mesh M hM n := by
  have hT := mass_nonneg M hM n
  unfold mesh
  positivity

theorem mesh_le (M : ℝ) (hM : 0 < M) (n : ℕ) :
    mesh M hM n ≤ 1 / ((n : ℝ) + 1) := by
  have hT := mass_nonneg M hM n
  have hN : 0 < (n : ℝ) + 1 := by positivity
  apply one_div_le_one_div_of_le hN
  have hprod := mul_nonneg hN.le hT
  nlinarith only [hprod]

theorem mesh_tendsto_zero (M : ℝ) (hM : 0 < M) :
    Tendsto (mesh M hM) atTop (𝓝 0) :=
  squeeze_zero (fun n => (mesh_pos M hM n).le) (mesh_le M hM)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- This bound pays for the growing ACTUAL stage mass in the quadrature error. -/
theorem mesh_mass_le (M : ℝ) (hM : 0 < M) (n : ℕ) :
    mesh M hM n * mass M hM n ≤ 1 / ((n : ℝ) + 1) := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hT := mass_nonneg M hM n
  have hm := (mesh_pos M hM n).le
  have hcancel : mesh M hM n * (((n : ℝ) + 1) * (1 + mass M hM n)) = 1 :=
    div_mul_cancel₀ 1 (by positivity : ((n : ℝ) + 1) * (1 + mass M hM n) ≠ 0)
  apply (le_div_iff₀ hN).mpr
  have hprod := mul_nonneg hm hN.le
  nlinarith only [hcancel, hprod]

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

def raw (M : ℝ) (hM : 0 < M) (n : ℕ) : Carrier n →ₛ Carrier n :=
  Classical.choose (exists_simpleFunc_close (mesh M hM n / 2) (by
    exact div_pos (mesh_pos M hM n) (by norm_num)))

theorem raw_close (M : ℝ) (hM : 0 < M) (n : ℕ) (x : Carrier n) :
    dist x (raw M hM n x) < mesh M hM n / 2 :=
  Classical.choose_spec (exists_simpleFunc_close (mesh M hM n / 2) (by
    exact div_pos (mesh_pos M hM n) (by norm_num))) x

abbrev Sample (M : ℝ) (hM : 0 < M) (n : ℕ) := ↥(raw M hM n).range

def label (M : ℝ) (hM : 0 < M) (n : ℕ) (x : Carrier n) : Sample M hM n :=
  ⟨raw M hM n x, (raw M hM n).mem_range_self x⟩

theorem label_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) : Measurable (label M hM n) :=
  (raw M hM n).measurable.subtype_mk

instance sample_nonempty (M : ℝ) (hM : 0 < M) (n : ℕ) : Nonempty (Sample M hM n) :=
  ⟨label M hM n (Classical.choice inferInstance)⟩

def cell (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : Set (Carrier n) :=
  (raw M hM n) ⁻¹' {i.val}

theorem cell_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    MeasurableSet (cell M hM n i) := (raw M hM n).measurableSet_fiber i.val

theorem cell_nonempty (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    (cell M hM n i).Nonempty := by
  obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp i.property
  exact ⟨x, hx⟩

theorem cells_disjoint (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Pairwise (fun i j : Sample M hM n => Disjoint (cell M hM n i) (cell M hM n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext (hi.symm.trans hj))

theorem cells_cover (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (⋃ i : Sample M hM n, cell M hM n i) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨label M hM n x, rfl⟩

theorem cell_diameter_bound (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) {x y : Carrier n}
    (hx : x ∈ cell M hM n i) (hy : y ∈ cell M hM n i) :
    dist x y < mesh M hM n := by
  change raw M hM n x = i.val at hx
  change raw M hM n y = i.val at hy
  have hxi : dist x i.val < mesh M hM n / 2 := by simpa (config := {congrConsts := false}) only [hx] using raw_close M hM n x
  have hyi : dist y i.val < mesh M hM n / 2 := by simpa (config := {congrConsts := false}) only [hy] using raw_close M hM n y
  calc
    dist x y ≤ dist x i.val + dist i.val y := dist_triangle _ _ _
    _ < mesh M hM n := by rw [dist_comm i.val y]; linarith

/-- A distinct actual site for every member of the finite simple-function range.
Sites need not be the chosen centers of their OWN fibers; the proved raw-close
bound compares each cell point to its assigned actual site directly. -/
def site (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : FullTarget := i.val.val

theorem site_injective (M : ℝ) (hM : 0 < M) (n : ℕ) : Injective (site M hM n) := by
  intro i j hij
  exact Subtype.ext (Subtype.ext hij)

theorem site_in_stage (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    (site M hM n i).val ∈ stage n := i.val.property

theorem site_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) : Measurable (site M hM n) :=
  measurable_of_countable _

def quantizedPoint (M : ℝ) (hM : 0 < M) (n : ℕ) (x : Carrier n) : FullTarget :=
  (raw M hM n x).val

theorem quantizedPoint_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Measurable (quantizedPoint M hM n) := (raw M hM n).measurable.subtype_val

theorem quantizedPoint_close (M : ℝ) (hM : 0 < M) (n : ℕ) (x : Carrier n) :
    dist x.val (quantizedPoint M hM n x) < mesh M hM n / 2 := raw_close M hM n x

theorem samples_cover_stage (M : ℝ) (hM : 0 < M) (n : ℕ) (x : Carrier n) :
    ∃ i : Sample M hM n, dist x.val (site M hM n i) < mesh M hM n / 2 :=
  ⟨label M hM n x, quantizedPoint_close M hM n x⟩

theorem every_target_eventually_sampled (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    ∀ᶠ n in atTop, ∃ i : Sample M hM n, dist x (site M hM n i) < mesh M hM n / 2 := by
  filter_upwards [eventually_mem_targetStage x] with n hn
  exact samples_cover_stage M hM n ⟨x, hn⟩

/-- Point coverage also returns on the whole native domain, at every sphere
angle. This is metric density of sites, not a claimed causal-order limit. -/
theorem every_target_sample_distance_tendsto_zero (M : ℝ) (hM : 0 < M)
    (x : FullTarget) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i : Sample M hM n, dist x (site M hM n i) < ε := by
  filter_upwards [every_target_eventually_sampled M hM x,
    (mesh_tendsto_zero M hM).eventually (Iio_mem_nhds hε)] with n hn hmesh
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, hi.trans (by linarith [mesh_pos M hM n])⟩

/-- Actual native finite-arc order, reflected and preserved by the sites. -/
def sampleOrder (M : ℝ) (hM : 0 < M) (n : ℕ) : PartialOrder (Sample M hM n) where
  le := fun i j => NativeCausal M hM (site M hM n i) (site M hM n j)
  lt := fun i j => NativeCausal M hM (site M hM n i) (site M hM n j) ∧
    ¬NativeCausal M hM (site M hM n j) (site M hM n i)
  le_refl := fun i => nativeCausal_refl M hM (site M hM n i)
  le_trans := fun _ _ _ hij hjk => nativeCausal_trans hij hjk
  le_antisymm := fun i j hij hji => site_injective M hM n
    (nativeCausal_antisymmetric M hM _ _ hij hji)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def sampleOrderEmbedding (M : ℝ) (hM : 0 < M) (n : ℕ) :
    @OrderEmbedding (Sample M hM n) FullTarget (sampleOrder M hM n).toPreorder.toLE
      (nativeCausalOrder M hM).toPreorder.toLE where
  toFun := site M hM n
  inj' := site_injective M hM n
  map_rel_iff' := fun {i j} => Iff.rfl

/-- Nonnegative actual cell volume, not counting or rational surrogate weights. -/
def weight (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : ℝ≥0∞ :=
  localMeasure M hM n (cell M hM n i)

theorem weight_actual (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    weight M hM n i = spacetimeMeasure M hM
      ((fun x : Carrier n => x.val.val) '' cell M hM n i) := by
  rw [weight, localMeasure, comap_subtype_coe_apply (targetStage_measurable n),
    nativeMeasure_apply]
  simp (config := {congrConsts := false}) only [image_image, Function.comp_def]

theorem ambient_cell_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    MeasurableSet ((fun x : Carrier n => x.val.val) '' cell M hM n i) := by
  have hnative : MeasurableSet (Subtype.val '' cell M hM n i : Set FullTarget) :=
    (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image.mpr
      (cell_measurable M hM n i)
  have hambient :=
    (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet).measurableSet_image.mpr hnative
  simpa (config := {congrConsts := false}) only [image_image, Function.comp_def] using hambient

theorem weight_lt_top (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    weight M hM n i < ∞ := measure_lt_top _ _

theorem weight_real_nonneg (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    0 ≤ (weight M hM n i).toReal := ENNReal.toReal_nonneg

def sourceMeasure (M : ℝ) (hM : 0 < M) (n : ℕ) : Measure (Sample M hM n) :=
  (localMeasure M hM n).map (label M hM n)

instance sourceMeasure_finite (M : ℝ) (hM : 0 < M) (n : ℕ) :
    IsFiniteMeasure (sourceMeasure M hM n) := Measure.isFiniteMeasure_map _ _

theorem sourceMeasure_atom (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    sourceMeasure M hM n {i} = weight M hM n i := by
  rw [sourceMeasure, Measure.map_apply (label_measurable M hM n) (measurableSet_singleton i)]
  congr 1
  ext x
  exact Subtype.ext_iff

theorem sourceMeasure_atomic (M : ℝ) (hM : 0 < M) (n : ℕ) :
    sourceMeasure M hM n =
      Measure.sum (fun i => weight M hM n i • Measure.dirac i) := by
  rw [← Measure.sum_smul_dirac (sourceMeasure M hM n)]
  congr 1
  funext i
  rw [sourceMeasure_atom]

theorem sourceMeasure_mass (M : ℝ) (hM : 0 < M) (n : ℕ) :
    sourceMeasure M hM n univ = spacetimeMeasure M hM (stage n) := by
  rw [sourceMeasure, Measure.map_apply (label_measurable M hM n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ M hM n

theorem weights_total (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (∑ i : Sample M hM n, weight M hM n i) = spacetimeMeasure M hM (stage n) := by
  have h := congrArg (fun ν : Measure (Sample M hM n) => ν univ)
    (sourceMeasure_atomic M hM n)
  simpa (config := {congrConsts := false}) [Measure.sum_apply, Measure.smul_apply, sourceMeasure_mass] using h.symm

theorem weights_total_real (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (∑ i : Sample M hM n, (weight M hM n i).toReal) = mass M hM n := by
  rw [mass_actual]
  have h := congrArg ENNReal.toReal (weights_total M hM n)
  rw [ENNReal.toReal_sum (fun i _ => (weight_lt_top M hM n i).ne)] at h
  exact h

def nativeSamples (M : ℝ) (hM : 0 < M) (n : ℕ) : Measure FullTarget :=
  (localMeasure M hM n).map (quantizedPoint M hM n)

instance nativeSamples_finite (M : ℝ) (hM : 0 < M) (n : ℕ) :
    IsFiniteMeasure (nativeSamples M hM n) := Measure.isFiniteMeasure_map _ _

theorem nativeSamples_source_pushforward (M : ℝ) (hM : 0 < M) (n : ℕ) :
    nativeSamples M hM n = (sourceMeasure M hM n).map (site M hM n) := by
  rw [sourceMeasure, Measure.map_map (site_measurable M hM n) (label_measurable M hM n)]
  rfl

theorem nativeSamples_atomic (M : ℝ) (hM : 0 < M) (n : ℕ) :
    nativeSamples M hM n = Measure.sum (fun i : Sample M hM n =>
      weight M hM n i • Measure.dirac (site M hM n i)) := by
  rw [nativeSamples_source_pushforward, sourceMeasure_atomic,
    Measure.map_sum (site_measurable M hM n).aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul, Measure.map_dirac (site_measurable M hM n)]

theorem nativeSamples_mass (M : ℝ) (hM : 0 < M) (n : ℕ) :
    nativeSamples M hM n univ = spacetimeMeasure M hM (stage n) := by
  rw [nativeSamples, Measure.map_apply (quantizedPoint_measurable M hM n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ M hM n

theorem source_integral_formula (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget →ᵇ ℝ) :
    (∫ i, f (site M hM n i) ∂sourceMeasure M hM n) =
      ∑ i : Sample M hM n, (weight M hM n i).toReal * f (site M hM n i) := by
  have hi : Integrable (fun i => f (site M hM n i)) (sourceMeasure M hM n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (site_measurable M hM n)).aestronglyMeasurable
      (ae_of_all _ (fun i => f.norm_coe_le_norm (site M hM n i)))
  rw [integral_fintype _ hi]
  simp (config := {congrConsts := false}) only [measureReal_def, sourceMeasure_atom, smul_eq_mul]

theorem nativeSamples_quadrature (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget →ᵇ ℝ) :
    (∫ x, f x ∂nativeSamples M hM n) =
      ∑ i : Sample M hM n, (weight M hM n i).toReal * f (site M hM n i) := by
  rw [nativeSamples_source_pushforward,
    integral_map (site_measurable M hM n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  exact source_integral_formula M hM n f

theorem local_integral_return (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget →ᵇ ℝ) :
    (∫ x : Carrier n, f x.val ∂localMeasure M hM n) =
      ∫ x in targetStage n, f x ∂nativeMeasure M hM := by
  rw [← localMeasure_target_return]
  exact (integral_map continuous_subtype_val.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

/-- Uniform quantitative return for every bounded Lipschitz test. No compact
support or bound on global target mass is used in the local error estimate. -/
theorem nativeSamples_error (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : FullTarget →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    ‖(∫ x, f x ∂nativeSamples M hM n) -
        ∫ x in targetStage n, f x ∂nativeMeasure M hM‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) := by
  have hi : Integrable (fun x => f (quantizedPoint M hM n x)) (localMeasure M hM n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (quantizedPoint_measurable M hM n)).aestronglyMeasurable
      (ae_of_all _ (fun x => f.norm_coe_le_norm (quantizedPoint M hM n x)))
  have hj : Integrable (fun x : Carrier n => f x.val) (localMeasure M hM n) :=
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
  have htest : ∀ x : Carrier n,
      ‖f (quantizedPoint M hM n x) - f x.val‖ ≤ (L : ℝ) * mesh M hM n := by
    intro x
    have hd : dist (quantizedPoint M hM n x) x.val ≤ mesh M hM n := by
      rw [dist_comm]
      exact (quantizedPoint_close M hM n x).le.trans (by linarith [mesh_pos M hM n])
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hf.dist_le_mul_of_le hd
  rw [nativeSamples, integral_map (quantizedPoint_measurable M hM n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable, ← local_integral_return,
    ← integral_sub hi hj]
  calc
    ‖∫ x : Carrier n, f (quantizedPoint M hM n x) - f x.val ∂localMeasure M hM n‖ ≤
        ((L : ℝ) * mesh M hM n) * mass M hM n :=
      norm_integral_le_of_norm_le_const (ae_of_all _ htest)
    _ = (L : ℝ) * (mesh M hM n * mass M hM n) := by ring
    _ ≤ (L : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (mesh_mass_le M hM n) L.coe_nonneg

/-- Compact cofinality earns eventual exact equality of the restricted and
full native integrals. All compact-support integrability was proved above. -/
theorem eventually_restricted_integral_eq (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) :
    ∀ᶠ n in atTop, (∫ x in targetStage n, f x ∂nativeMeasure M hM) =
      ∫ x, f x ∂nativeMeasure M hM := by
  obtain ⟨N, hN⟩ := targetStage_cofinal f.hasCompactSupport
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  exact hx (targetStage_monotone hn (hN (subset_tsupport f hfx)))

/-- One growing actual native finite-event family returns the full target
integral for EVERY compactly supported Lipschitz real test and every M>0.
The same family/mesh works for all tests and all Lipschitz constants at once. -/
theorem nativeSamples_compact_lipschitz_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂nativeSamples M hM n) atTop
      (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_restricted_integral_eq M hM f)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hbound := nativeSamples_error M hM n f.toBoundedContinuousFunction L hf
  change ‖(∫ x, f x ∂nativeSamples M hM n) -
    ∫ x in targetStage n, f x ∂nativeMeasure M hM‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) at hbound
  rw [hN₁ n ((le_max_right _ _).trans hn)] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt (hN₀ n ((le_max_left _ _).trans hn))

theorem weighted_events_compact_lipschitz_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∑ i : Sample M hM n,
      (weight M hM n i).toReal * f (site M hM n i)) atTop
      (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  have heq : (fun n : ℕ => ∑ i : Sample M hM n,
      (weight M hM n i).toReal * f (site M hM n i)) =
      (fun n : ℕ => ∫ x, f x ∂nativeSamples M hM n) := by
    funext n
    exact (nativeSamples_quadrature M hM n f.toBoundedContinuousFunction).symm
  rw [heq]
  exact nativeSamples_compact_lipschitz_tendsto M hM f L hf

/-- Unbundled ALL-test form: continuity/integrability are earned from the
Lipschitz and actual compact-support hypotheses, not endpoint record fields. -/
theorem every_compactly_supported_lipschitz_test (M : ℝ) (hM : 0 < M)
    (f : FullTarget → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (hcs : HasCompactSupport f) :
    Integrable f (nativeMeasure M hM) ∧
      Tendsto (fun n : ℕ => ∑ i : Sample M hM n,
        (weight M hM n i).toReal * f (site M hM n i)) atTop
        (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  let F : C_c(FullTarget, ℝ) :=
    { toFun := f, continuous_toFun := hf.continuous, hasCompactSupport' := hcs }
  exact ⟨compact_test_integrable M hM F,
    weighted_events_compact_lipschitz_tendsto M hM F L hf⟩

end SixBirdsQGGR.Continuum.C2GlobalNativeSampling
end
