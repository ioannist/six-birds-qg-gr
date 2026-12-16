import Mathlib
import SixBirdsQGGR.Continuum.C2NativeExteriorReservoir
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn

/-!
ORIGINAL V2.C2.JOINT, SOURCE ONLY. This consumes the NEW SOURCE-ONLY moving-region
and P4957 constructions at proposed true module names, not checked objects.
Actual original D3 events are geometrically placed in TWO native exteriors.
Region masses and an actual sampled antichain section are constructed.
The separate C2D3AnchorSiteControl source contains only sparse stagewise site
controls; those are NOT the distributed quantum spatial-return bridge. No full
TrustedLab dynamics/protocol admission or continuum causal/metric return follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal Matrix ComplexOrder InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2D3MovingNativeRegions
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling
open C2ContinuousTestReturn C2NativeExteriorReservoir

/-- These remain ORIGINAL GEOMETRIC event labels, with separate region mass
and actual native antichain placement; they are not new internal matter labels. -/
def eventRegion (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : Set FullTarget :=
  if i = 0 then movingRegion M hM false z.1 ⟨hz.1, hz.2.1.trans (by norm_num)⟩
  else movingRegion M hM true (2*z.2) ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

theorem eventRegion_mass (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    nativeMeasure M hM (eventRegion M hM z hz i) = ENNReal.ofReal (D3CountingMatter.atomMass z i) := by
  fin_cases i <;> simp (config := {congrConsts := false}) [eventRegion, D3CountingMatter.atomMass, movingRegion_mass]

theorem eventRegion_compact (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : IsCompact (eventRegion M hM z hz i) := by
  unfold eventRegion
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact movingRegion_compact M hM _ _ _
  · rw [if_neg hi]
    exact movingRegion_compact M hM _ _ _

theorem eventRegion_frontier_zero (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    nativeMeasure M hM (frontier (eventRegion M hM z hz i)) = 0 := by
  unfold eventRegion
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact movingRegion_frontier_zero M hM _ _ _
  · rw [if_neg hi]
    exact movingRegion_frontier_zero M hM _ _ _

theorem eventRegion_exterior (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    eventRegion M hM z hz i ⊆ exterior (decide (i ≠ 0)) := by
  fin_cases i
  · change movingRegion M hM false z.1 _ ⊆ exterior false
    exact movingRegion_exterior M hM false z.1 _
  · change movingRegion M hM true (2*z.2) _ ⊆ exterior true
    exact movingRegion_exterior M hM true (2*z.2) _

theorem regions_incomparable (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) {x y : FullTarget}
    (hx : x ∈ eventRegion M hM z hz 0) (hy : y ∈ eventRegion M hM z hz 1) :
    ¬ NativeCausal M hM x y ∧ ¬ NativeCausal M hM y x := by
  apply exteriors_incomparable M hM
  · exact eventRegion_exterior M hM z hz 0 hx
  · exact eventRegion_exterior M hM z hz 1 hy

theorem regions_disjoint (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : Disjoint (eventRegion M hM z hz 0) (eventRegion M hM z hz 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (regions_incomparable M hM z hz hx hy).1 (nativeCausal_refl M hM x)

/-- Nonempty interiors are EARNED from positive actual mass and null frontier. -/
theorem eventRegion_interior_nonempty (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : (interior (eventRegion M hM z hz i)).Nonempty := by
  by_contra h
  have he : interior (eventRegion M hM z hz i) = ∅ := not_nonempty_iff_eq_empty.mp h
  have hfront : frontier (eventRegion M hM z hz i) = eventRegion M hM z hz i := by
    rw [frontier, he, diff_empty, (eventRegion_compact M hM z hz i).isClosed.closure_eq]
  have hzero := eventRegion_frontier_zero M hM z hz i
  rw [hfront, eventRegion_mass] at hzero
  exact (ENNReal.ofReal_pos.mpr (D3CountingMatter.atomMass_positive hz i)).ne' hzero

def anchor (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : FullTarget :=
  Classical.choose (eventRegion_interior_nonempty M hM z hz i)

theorem anchor_interior (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    anchor M hM z hz i ∈ interior (eventRegion M hM z hz i) :=
  Classical.choose_spec (eventRegion_interior_nonempty M hM z hz i)

/-- Only a lawful early-stage fallback. On the earned cofinal tail this is the
accepted label of the actual anchor under the unchanged sampler/quantizer. -/
def anchorLabel (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) : Sample M hM n := by
  classical
  exact if hx : anchor M hM z hz i ∈ targetStage n then label M hM n ⟨anchor M hM z hz i, hx⟩
    else Classical.choice (sample_nonempty M hM n)

theorem anchorLabel_site_tendsto (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    Tendsto (fun n => site M hM n (anchorLabel M hM z hz n i)) atTop (𝓝 (anchor M hM z hz i)) := by
  apply Tendsto.congr' (f₁ := fun n => extendedQuantizer M hM n (anchor M hM z hz i))
  · filter_upwards [eventually_mem_targetStage (anchor M hM z hz i)] with n hn
    classical
    rw [anchorLabel, dif_pos hn, extendedQuantizer_of_mem M hM n _ hn]
    rfl
  · exact extendedQuantizer_tendsto M hM _

theorem anchorLabel_eventually_in_region (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    ∀ᶠ n in atTop, site M hM n (anchorLabel M hM z hz n i) ∈ eventRegion M hM z hz i :=
  ((anchorLabel_site_tendsto M hM z hz i).eventually
    (isOpen_interior.mem_nhds (anchor_interior M hM z hz i))).mono
      (fun _ hn => interior_subset hn)

def anchorsGood (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : Prop :=
  anchorLabel M hM z hz n 0 ≠ anchorLabel M hM z hz n 1 ∧
    ¬ (sampleOrder M hM n).le (anchorLabel M hM z hz n 0) (anchorLabel M hM z hz n 1) ∧
    ¬ (sampleOrder M hM n).le (anchorLabel M hM z hz n 1) (anchorLabel M hM z hz n 0)

theorem anchors_eventually_good (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : ∀ᶠ n in atTop, anchorsGood M hM z hz n := by
  filter_upwards [anchorLabel_eventually_in_region M hM z hz 0,
    anchorLabel_eventually_in_region M hM z hz 1] with n hn0 hn1
  have hinc := regions_incomparable M hM z hz hn0 hn1
  refine ⟨?_, hinc.1, hinc.2⟩
  intro he
  apply hinc.1
  rw [he]
  exact nativeCausal_refl M hM _

/-- Actual geometric section of the ORIGINAL two-event equality order. -/
def originalOrderEmbedding (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : anchorsGood M hM z hz n) :
    @OrderEmbedding (Fin 2) (Sample M hM n) D3CountingMatter.causalOrder.toPreorder.toLE
      (sampleOrder M hM n).toPreorder.toLE where
  toFun := anchorLabel M hM z hz n
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hg.1 hij) | exact False.elim (hg.1 hij.symm)
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact iff_of_true ((sampleOrder M hM n).le_refl _) rfl
    · exact iff_of_false hg.2.1 (by
        change ¬ ((0 : Fin 2) = 1)
        intro h
        have hval := congrArg Fin.val h
        norm_num at hval)
    · exact iff_of_false hg.2.2 (by
        change ¬ ((1 : Fin 2) = 0)
        intro h
        have hval := congrArg Fin.val h
        norm_num at hval)
    · exact iff_of_true ((sampleOrder M hM n).le_refl _) rfl

/-- A genuine BOTH-PARAMETER geometric readout from actual moving-region raw
native volumes. It preserves p and q independently on the full original chart. -/
def recoveredParameter (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : D3CountingMatter.Parameter :=
  ((nativeMeasure M hM (eventRegion M hM z hz 0)).toReal,
    (nativeMeasure M hM (eventRegion M hM z hz 1)).toReal / 2)

theorem recoveredParameter_return (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : recoveredParameter M hM z hz = z := by
  apply Prod.ext
  · simp (config := {congrConsts := false}) [recoveredParameter, eventRegion_mass, D3CountingMatter.atomMass,
      ENNReal.toReal_ofReal hz.1.le]
  · have hq : 0 ≤ z.2 := hz.2.2.1.le
    simp (config := {congrConsts := false}) [recoveredParameter, eventRegion_mass, D3CountingMatter.atomMass,
      ENNReal.toReal_ofReal hq]

/-- Exact ORIGINAL NETWORK matrices reconstructed from the geometric parameter
readout. This is an algebraic network decoder; a native geometric area/metric
interpretation of its capacities is not asserted. -/
theorem original_network_matrix_return (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (e : Fin 2) :
    D3CountingMatter.Geometry.originalBond (recoveredParameter M hM z hz).1 e =
      D3CountingMatter.Geometry.originalBond z.1 e := by rw [recoveredParameter_return]

theorem original_network_contraction_return (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) :
    D3CountingMatter.Geometry.originalBond (recoveredParameter M hM z hz).1 0 *
      D3CountingMatter.Geometry.internalTensor *
      D3CountingMatter.Geometry.originalBond (recoveredParameter M hM z hz).1 1 =
        D3CountingMatter.bond z.1 := by
  rw [recoveredParameter_return]
  exact D3CountingMatter.Geometry.original_network_contraction z.1

theorem original_capacity_return (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) :
    D3CountingMatter.Geometry.capacity (recoveredParameter M hM z hz).1 =
      D3CountingMatter.Geometry.capacity z.1 := by rw [recoveredParameter_return]



end SixBirdsQGGR.Continuum.C2D3MovingNativeRegions
end
