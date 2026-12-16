import SixBirdsQGGR.Continuum.NativeCutKernelStability
import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import SixBirdsQGGR.Continuum.KerrNativeWindowedKernel
import SixBirdsQGGR.Continuum.KerrNativeQuantizerCollision
import SixBirdsQGGR.Continuum.KerrNativeCausalWindows
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
P5942 / original V2.C2.CONSUMPTION. SOURCE ONLY; root owns first checking.
Literal real kernel cut infima over ALL measurable cuts, independent L1 and
boundary-repair laws, and finite disjoint-cell continuum descent. No continuum
minimizer, target convergence, nonatomic divisibility, or desired mincut identity
is supplied as a record field. Native applicability status is in HANDOFF.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2NativeContinuumMinimum
open C2NativeCutKernelStability

section Infimum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Primitive measurable boundary data only. -/
structure BoundaryData where
  sources : Set X
  sinks : Set X
  sources_measurable : MeasurableSet sources
  sinks_measurable : MeasurableSet sinks
  separated : Disjoint sources sinks

def MeasurableCut (b : BoundaryData (X := X)) :=
  {A : Set X // MeasurableSet A ∧ b.sources ⊆ A ∧ Disjoint A b.sinks}

def sourceCut (b : BoundaryData (X := X)) : MeasurableCut b :=
  ⟨b.sources,b.sources_measurable,Subset.rfl,b.separated⟩

instance measurableCut_nonempty (b : BoundaryData (X := X)) : Nonempty (MeasurableCut b) :=
  ⟨sourceCut b⟩

def cutIntegrand (K : X × X → ℝ) (A : Set X) : X × X → ℝ :=
  (A ×ˢ Aᶜ).indicator K

def cutCost (K : X × X → ℝ) (A : Set X) : ℝ :=
  ∫ z, cutIntegrand K A z ∂μ.prod μ

def continuumMinimum (K : X × X → ℝ) (b : BoundaryData (X := X)) : ℝ :=
  sInf (Set.range (fun A : MeasurableCut b => cutCost μ K A.val))

theorem cutIntegrand_integrable {K : X × X → ℝ} (hK : Integrable K (μ.prod μ))
    {A : Set X} (hA : MeasurableSet A) :
    Integrable (cutIntegrand K A) (μ.prod μ) :=
  hK.indicator (hA.prod hA.compl)

theorem integral_error_bound (F G H : X × X → ℝ)
    (hF : Integrable F (μ.prod μ)) (hG : Integrable G (μ.prod μ))
    (hH : Integrable H (μ.prod μ)) (h : ∀ z, |F z-G z| ≤ H z) :
    |(∫ z, F z ∂μ.prod μ)-(∫ z, G z ∂μ.prod μ)| ≤ ∫ z, H z ∂μ.prod μ := by
  rw [← integral_sub hF hG]
  exact abs_integral_le_integral_abs.trans (integral_mono (hF.sub hG).abs hH h)

/-- Uniform over EVERY measurable cut, prior to taking an infimum. -/
theorem cutCost_L1_bound {K L : X × X → ℝ}
    (hK : Integrable K (μ.prod μ)) (hL : Integrable L (μ.prod μ))
    {A : Set X} (hA : MeasurableSet A) :
    |cutCost μ K A-cutCost μ L A| ≤ ∫ z, |K z-L z| ∂μ.prod μ := by
  apply integral_error_bound μ _ _ _ (cutIntegrand_integrable μ hK hA)
    (cutIntegrand_integrable μ hL hA) (hK.sub hL).abs
  intro z
  by_cases hz : z ∈ A ×ˢ Aᶜ <;> simp (config := {congrConsts := false}) [cutIntegrand,hz]

theorem cutCost_abs_bound {K : X × X → ℝ} (hK : Integrable K (μ.prod μ))
    {A : Set X} (hA : MeasurableSet A) :
    |cutCost μ K A| ≤ ∫ z, |K z| ∂μ.prod μ := by
  simpa (config := {congrConsts := false}) [cutCost,cutIntegrand] using
    cutCost_L1_bound μ hK (integrable_zero (X × X) ℝ (μ.prod μ)) hA

theorem costRange_bddBelow {K : X × X → ℝ} (hK : Integrable K (μ.prod μ))
    (b : BoundaryData (X := X)) :
    BddBelow (Set.range (fun A : MeasurableCut b => cutCost μ K A.val)) := by
  refine ⟨-(∫ z, |K z| ∂μ.prod μ),?_⟩
  rintro r ⟨A,rfl⟩
  exact (abs_le.mp (cutCost_abs_bound μ hK A.property.1)).1

theorem continuumMinimum_le {K : X × X → ℝ} (hK : Integrable K (μ.prod μ))
    (b : BoundaryData (X := X)) (A : MeasurableCut b) :
    continuumMinimum μ K b ≤ cutCost μ K A.val :=
  csInf_le (costRange_bddBelow μ hK b) ⟨A,rfl⟩

theorem le_continuumMinimum {K : X × X → ℝ} (b : BoundaryData (X := X))
    (r : ℝ) (h : ∀ A : MeasurableCut b, r ≤ cutCost μ K A.val) :
    r ≤ continuumMinimum μ K b := by
  change r ≤ sInf (Set.range (fun A : MeasurableCut b => cutCost μ K A.val))
  apply le_csInf (s := Set.range (fun A : MeasurableCut b => cutCost μ K A.val))
    (show (Set.range (fun A : MeasurableCut b => cutCost μ K A.val)).Nonempty from
      ⟨cutCost μ K (sourceCut b).val,⟨sourceCut b,rfl⟩⟩)
  rintro y ⟨A,rfl⟩
  exact h A

/-- Two independently earned candidate transports suffice; no continuum
minimum-attainment or target-value field appears. -/
theorem continuumMinimum_abs_sub_le_of_transports
    {K L : X × X → ℝ} (hK : Integrable K (μ.prod μ)) (hL : Integrable L (μ.prod μ))
    (b d : BoundaryData (X := X)) (ε : ℝ)
    (hbd : ∀ A : MeasurableCut b, ∃ B : MeasurableCut d,
      cutCost μ L B.val ≤ cutCost μ K A.val+ε)
    (hdb : ∀ B : MeasurableCut d, ∃ A : MeasurableCut b,
      cutCost μ K A.val ≤ cutCost μ L B.val+ε) :
    |continuumMinimum μ K b-continuumMinimum μ L d| ≤ ε := by
  apply abs_le.mpr
  constructor
  · have hh : continuumMinimum μ L d-ε ≤ continuumMinimum μ K b := by
      apply le_continuumMinimum μ b
      intro A
      obtain ⟨B,hB⟩ := hbd A
      have hm := continuumMinimum_le μ hL d B
      linarith
    linarith
  · have hh : continuumMinimum μ K b-ε ≤ continuumMinimum μ L d := by
      apply le_continuumMinimum μ d
      intro B
      obtain ⟨A,hA⟩ := hdb B
      have hm := continuumMinimum_le μ hK b A
      linarith
    linarith

theorem continuumMinimum_L1_bound {K L : X × X → ℝ}
    (hK : Integrable K (μ.prod μ)) (hL : Integrable L (μ.prod μ))
    (b : BoundaryData (X := X)) :
    |continuumMinimum μ K b-continuumMinimum μ L b| ≤ ∫ z, |K z-L z| ∂μ.prod μ := by
  apply continuumMinimum_abs_sub_le_of_transports μ hK hL b b
  · intro A
    refine ⟨A,?_⟩
    have hh := (abs_le.mp (cutCost_L1_bound μ hL hK A.property.1)).2
    simpa (config := {congrConsts := false}) only [abs_sub_comm] using (show cutCost μ L A.val ≤ cutCost μ K A.val+
      (∫ z, |K z-L z| ∂μ.prod μ) by
        have he : (∫ z, |L z-K z| ∂μ.prod μ) = ∫ z, |K z-L z| ∂μ.prod μ :=
          integral_congr_ae (ae_of_all _ (fun _ => abs_sub_comm _ _))
        rw [he] at hh
        linarith)
  · intro A
    refine ⟨A,?_⟩
    have hh := (abs_le.mp (cutCost_L1_bound μ hK hL A.property.1)).2
    linarith

def boundaryDifference (b d : BoundaryData (X := X)) : Set X :=
  ((b.sources \ d.sources) ∪ (d.sources \ b.sources)) ∪
    ((b.sinks \ d.sinks) ∪ (d.sinks \ b.sinks))

def endpointStrip (D : Set X) : Set (X × X) := (D ×ˢ univ) ∪ (univ ×ˢ D)

theorem boundaryDifference_measurable (b d : BoundaryData (X := X)) :
    MeasurableSet (boundaryDifference b d) :=
  ((b.sources_measurable.diff d.sources_measurable).union
    (d.sources_measurable.diff b.sources_measurable)).union
      ((b.sinks_measurable.diff d.sinks_measurable).union
        (d.sinks_measurable.diff b.sinks_measurable))

theorem endpointStrip_measurable {D : Set X} (hD : MeasurableSet D) :
    MeasurableSet (endpointStrip D) :=
  (hD.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hD)

def repairCut (b d : BoundaryData (X := X)) (A : MeasurableCut b) : MeasurableCut d := by
  refine ⟨(A.val ∪ d.sources) \ d.sinks,
    (A.property.1.union d.sources_measurable).diff d.sinks_measurable,?_,?_⟩
  · intro x hx
    exact ⟨Or.inr hx,fun ht => Set.disjoint_left.mp d.separated hx ht⟩
  · apply Set.disjoint_left.mpr
    intro x hx ht
    exact hx.2 ht

theorem repair_mem_iff (b d : BoundaryData (X := X)) (A : MeasurableCut b)
    (x : X) (hx : x ∉ boundaryDifference b d) :
    x ∈ (repairCut b d A).val ↔ x ∈ A.val := by
  have hs : x ∈ b.sources ↔ x ∈ d.sources := by
    change ¬ (((x ∈ b.sources ∧ x ∉ d.sources) ∨ (x ∈ d.sources ∧ x ∉ b.sources)) ∨
      ((x ∈ b.sinks ∧ x ∉ d.sinks) ∨ (x ∈ d.sinks ∧ x ∉ b.sinks))) at hx
    tauto
  have ht : x ∈ b.sinks ↔ x ∈ d.sinks := by
    change ¬ (((x ∈ b.sources ∧ x ∉ d.sources) ∨ (x ∈ d.sources ∧ x ∉ b.sources)) ∨
      ((x ∈ b.sinks ∧ x ∉ d.sinks) ∨ (x ∈ d.sinks ∧ x ∉ b.sinks))) at hx
    tauto
  have has : x ∈ b.sources → x ∈ A.val := fun hx => A.property.2.1 hx
  have hat : x ∈ A.val → x ∉ b.sinks :=
    fun ha hb => Set.disjoint_left.mp A.property.2.2 ha hb
  change (x ∈ A.val ∨ x ∈ d.sources) ∧ x ∉ d.sinks ↔ x ∈ A.val
  tauto

def boundaryError (K : X × X → ℝ) (b d : BoundaryData (X := X)) : ℝ :=
  ∫ z, (endpointStrip (boundaryDifference b d)).indicator (fun z => |K z|) z ∂μ.prod μ

theorem boundaryError_symm (K : X × X → ℝ) (b d : BoundaryData (X := X)) :
    boundaryError μ K b d = boundaryError μ K d b := by
  have he : boundaryDifference b d = boundaryDifference d b := by
    ext x; simp (config := {congrConsts := false}) only [boundaryDifference,mem_union,mem_diff]; tauto
  rw [boundaryError,boundaryError,he]

/-- Constructive full-cut repair error, uniformly over ALL legal cuts. -/
theorem repair_cutCost_bound {K : X × X → ℝ} (hK : Integrable K (μ.prod μ))
    (b d : BoundaryData (X := X)) (A : MeasurableCut b) :
    |cutCost μ K (repairCut b d A).val-cutCost μ K A.val| ≤ boundaryError μ K b d := by
  apply integral_error_bound μ _ _ _
    (cutIntegrand_integrable μ hK (repairCut b d A).property.1)
    (cutIntegrand_integrable μ hK A.property.1)
    (hK.abs.indicator (endpointStrip_measurable (boundaryDifference_measurable b d)))
  intro z
  by_cases hz : z ∈ endpointStrip (boundaryDifference b d)
  · by_cases hA : z ∈ A.val ×ˢ A.valᶜ <;>
      by_cases hB : z ∈ (repairCut b d A).val ×ˢ (repairCut b d A).valᶜ <;>
        simp (config := {congrConsts := false}) [cutIntegrand,hz,hA,hB]
  · have hx : z.1 ∉ boundaryDifference b d := fun h => hz (Or.inl ⟨h,mem_univ _⟩)
    have hy : z.2 ∉ boundaryDifference b d := fun h => hz (Or.inr ⟨mem_univ _,h⟩)
    have he : z ∈ (repairCut b d A).val ×ˢ (repairCut b d A).valᶜ ↔
        z ∈ A.val ×ˢ A.valᶜ := by
      simp (config := {congrConsts := false}) only [mem_prod,mem_compl_iff,repair_mem_iff b d A z.1 hx,repair_mem_iff b d A z.2 hy]
    by_cases ha : z ∈ A.val ×ˢ A.valᶜ <;> simp (config := {congrConsts := false}) [cutIntegrand,hz,he,ha]

theorem continuumMinimum_boundary_bound {K : X × X → ℝ}
    (hK : Integrable K (μ.prod μ)) (b d : BoundaryData (X := X)) :
    |continuumMinimum μ K b-continuumMinimum μ K d| ≤ boundaryError μ K b d := by
  apply continuumMinimum_abs_sub_le_of_transports μ hK hK b d
  · intro A
    refine ⟨repairCut b d A,?_⟩
    have hh := (abs_le.mp (repair_cutCost_bound μ hK b d A)).2
    linarith
  · intro A
    refine ⟨repairCut d b A,?_⟩
    have hh := (abs_le.mp (repair_cutCost_bound μ hK d b A)).2
    rw [boundaryError_symm μ K d b] at hh
    linarith

theorem continuumMinimum_combined_bound {K L : X × X → ℝ}
    (hK : Integrable K (μ.prod μ)) (hL : Integrable L (μ.prod μ))
    (b d : BoundaryData (X := X)) :
    |continuumMinimum μ K b-continuumMinimum μ L d| ≤
      (∫ z, |K z-L z| ∂μ.prod μ)+boundaryError μ L b d := by
  exact (abs_sub_le _ _ _).trans (add_le_add (continuumMinimum_L1_bound μ hK hL b)
    (continuumMinimum_boundary_bound μ hL b d))

end Infimum

section BoundaryLimit
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

/-- Primitive a.e. source/sink selector agreement pays the full boundary
repair error for ANY fixed integrable kernel, without finite total volume. -/
theorem boundaryError_tendsto_zero (K : X × X → ℝ) (hK : Integrable K (μ.prod μ))
    (b : ℕ → BoundaryData (X := X)) (d : BoundaryData (X := X))
    (hsel : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (x ∈ (b n).sources ↔ x ∈ d.sources) ∧ (x ∈ (b n).sinks ↔ x ∈ d.sinks)) :
    Tendsto (fun n => boundaryError μ K (b n) d) atTop (𝓝 0) := by
  let F : ℕ → X × X → ℝ := fun n =>
    (endpointStrip (boundaryDifference (b n) d)).indicator (fun z => |K z|)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (μ.prod μ) :=
    (hK.abs.indicator (endpointStrip_measurable (boundaryDifference_measurable (b n) d))).aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ z ∂μ.prod μ, ‖F n z‖ ≤ |K z| := by
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro z
    by_cases hz : z ∈ endpointStrip (boundaryDifference (b n) d) <;> simp (config := {congrConsts := false}) [F,hz]
  have hx : ∀ᵐ z ∂μ.prod μ, ∀ᶠ n in atTop,
      (z.1 ∈ (b n).sources ↔ z.1 ∈ d.sources) ∧ (z.1 ∈ (b n).sinks ↔ z.1 ∈ d.sinks) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hsel
  have hy : ∀ᵐ z ∂μ.prod μ, ∀ᶠ n in atTop,
      (z.2 ∈ (b n).sources ↔ z.2 ∈ d.sources) ∧ (z.2 ∈ (b n).sinks ↔ z.2 ∈ d.sinks) :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hsel
  have hl : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hx,hy] with z hzx hzy
    apply tendsto_const_nhds.congr'
    filter_upwards [hzx,hzy] with n hnx hny
    have hnot : z ∉ endpointStrip (boundaryDifference (b n) d) := by
      simp (config := {congrConsts := false}) only [endpointStrip,boundaryDifference,mem_union,mem_prod,mem_univ,and_true,true_and,mem_diff]
      tauto
    simp (config := {congrConsts := false}) [F,hnot]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z => |K z|)
    (Eventually.of_forall hF) hb hK.abs hl
  simpa (config := {congrConsts := false}) only [F,boundaryError,integral_zero] using ht

theorem continuumMinimum_tendsto_of_L1_and_selectors
    (K : ℕ → X × X → ℝ) (L : X × X → ℝ)
    (hK : ∀ n, Integrable (K n) (μ.prod μ)) (hL : Integrable L (μ.prod μ))
    (b : ℕ → BoundaryData (X := X)) (d : BoundaryData (X := X))
    (hker : Tendsto (fun n => ∫ z, |K n z-L z| ∂μ.prod μ) atTop (𝓝 0))
    (hsel : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (x ∈ (b n).sources ↔ x ∈ d.sources) ∧ (x ∈ (b n).sinks ↔ x ∈ d.sinks)) :
    Tendsto (fun n => continuumMinimum μ (K n) (b n)) atTop
      (𝓝 (continuumMinimum μ L d)) := by
  have hb := boundaryError_tendsto_zero μ L hL b d hsel
  have ht : Tendsto (fun n => (∫ z, |K n z-L z| ∂μ.prod μ)+boundaryError μ L (b n) d)
      atTop (𝓝 0) := by simpa (config := {congrConsts := false}) only [zero_add] using hker.add hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (continuumMinimum_combined_bound μ (hK n) hL (b n) d).trans_lt hn
end BoundaryLimit

section FiniteCells
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [DecidableEq B]
variable (μ : Measure X) [SFinite μ] (cell : B → Set X)
variable (hm : ∀ i, MeasurableSet (cell i)) (hf : ∀ i, μ (cell i) < ∞)
variable (hd : Pairwise (Disjoint on cell))

def stepKernel (K : B → B → ℝ) (z : X × X) : ℝ :=
  ∑ i, ∑ j, (cell i ×ˢ cell j).indicator (fun _ => K i j) z

include hm hf in
theorem rectangle_const_integrable (i j : B) (r : ℝ) :
    Integrable ((cell i ×ˢ cell j).indicator (fun _ => r)) (μ.prod μ) := by
  apply (integrableOn_const ?_).integrable_indicator ((hm i).prod (hm j))
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (hf i).ne (hf j).ne

include hm hf in
theorem stepKernel_integrable (K : B → B → ℝ) :
    Integrable (stepKernel cell K) (μ.prod μ) := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact rectangle_const_integrable μ cell hm hf i j (K i j)

include hm hf in
/-- Exact full-space step-kernel cut integral. No cell-cover or positive-mass
condition: all outside-cell contributions are identically zero. -/
theorem stepKernel_cutCost (K : B → B → ℝ) {A : Set X} (hA : MeasurableSet A) :
    cutCost μ (stepKernel cell K) A =
      ∑ i, ∑ j, K i j * μ.real (cell i ∩ A) * μ.real (cell j \ A) := by
  have he : cutIntegrand (stepKernel cell K) A = fun z =>
      ∑ i, ∑ j, ((cell i ∩ A) ×ˢ (cell j \ A)).indicator (fun _ => K i j) z := by
    funext z
    by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ A <;>
      simp (config := {congrConsts := false}) [cutIntegrand,stepKernel,Set.indicator,mem_prod,hx,hy]
  have hterm (i j : B) : Integrable
      (((cell i ∩ A) ×ˢ (cell j \ A)).indicator (fun _ => K i j)) (μ.prod μ) := by
    apply (integrableOn_const ?_).integrable_indicator (((hm i).inter hA).prod ((hm j).diff hA))
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top
      ((measure_mono inter_subset_left).trans_lt (hf i)).ne
      ((measure_mono diff_subset).trans_lt (hf j)).ne
  unfold cutCost
  rw [he,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hterm i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hterm i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (((hm i).inter hA).prod ((hm j).diff hA))]
  simp (config := {congrConsts := false}) only [smul_eq_mul,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  ring

def cellBoundary (b : BlockBoundary (B := B)) : BoundaryData (X := X) where
  sources := ⋃ i ∈ b.sources, cell i
  sinks := ⋃ i ∈ b.sinks, cell i
  sources_measurable := MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
  sinks_measurable := MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
  separated := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hy
    by_cases hij : i = j
    · subst j
      exact Finset.disjoint_left.mp b.separated hi hj
    · exact Set.disjoint_left.mp (hd hij) hxi hxj

def finiteCellValue (b : BlockBoundary (B := B)) (K : B → B → ℝ) : ℝ :=
  minimum (fun q : BlockCut b =>
    energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val))

def splitWeight (A : Set X) (i : B) (v : Bool) : ℝ :=
  if v = true then μ.real (cell i ∩ A) else μ.real (cell i \ A)

def splitCut (b : BlockBoundary (B := B)) (A : MeasurableCut (cellBoundary cell hm hd b)) :
    AtomCut (fun _ : B => Bool) b := by
  refine ⟨fun z => if z.1 ∈ b.sources then true else if z.1 ∈ b.sinks then false else z.2,?_,?_⟩
  · intro i hi v; simp (config := {congrConsts := false}) [hi]
  · intro i hi v
    have hn : i ∉ b.sources := fun hs => Finset.disjoint_left.mp b.separated hs hi
    simp (config := {congrConsts := false}) [hi,hn]

theorem splitWeight_nonneg (A : Set X) : ∀ i v, 0 ≤ splitWeight μ cell A i v := by
  intro i v
  unfold splitWeight
  split_ifs <;> exact ENNReal.toReal_nonneg

include hf in
theorem splitWeight_total (A : Set X) (hA : MeasurableSet A) (i : B) :
    totalMass (fun _ : B => Bool) (splitWeight μ cell A) i = μ.real (cell i) := by
  have hh := measureReal_inter_add_diff (μ := μ) (s := cell i) hA (hf i).ne
  simpa (config := {congrConsts := false}) [totalMass,splitWeight,Fintype.sum_bool,add_comm] using hh

theorem splitCut_mass (b : BlockBoundary (B := B))
    (A : MeasurableCut (cellBoundary cell hm hd b)) (i : B) :
    cutMass (fun _ : B => Bool) (splitWeight μ cell A.val) (splitCut cell hm hd b A).val i =
      μ.real (cell i ∩ A.val) := by
  by_cases hi : i ∈ b.sources
  · have hsub : cell i ⊆ A.val := by
      intro x hx
      exact A.property.2.1 (mem_iUnion₂.mpr ⟨i,hi,hx⟩)
    have hdiff : cell i \ A.val = ∅ := Set.diff_eq_empty.mpr hsub
    simp (config := {congrConsts := false}) [cutMass,splitWeight,splitCut,hi,hdiff,Fintype.sum_bool]
  · by_cases ht : i ∈ b.sinks
    · have he : cell i ∩ A.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact Set.disjoint_left.mp A.property.2.2 hx.2 (mem_iUnion₂.mpr ⟨i,ht,hx.1⟩)
      simp (config := {congrConsts := false}) [cutMass,splitWeight,splitCut,hi,ht,he,Fintype.sum_bool]
    · simp (config := {congrConsts := false}) [cutMass,splitWeight,splitCut,hi,ht,Fintype.sum_bool]

include hf in
/-- Two genuine measure pieces per original cell are used only as finite
weights. No nonatomic divisibility is assumed, and forced zero-mass atoms are
assigned the lawful boundary side before invoking accepted block rounding. -/
theorem finiteCellValue_le_cutCost (b : BlockBoundary (B := B))
    (K : B → B → ℝ) (hdiag : ∀ i, K i i = 0)
    (A : MeasurableCut (cellBoundary cell hm hd b)) :
    finiteCellValue μ cell b K ≤ cutCost μ (stepKernel cell K) A.val := by
  let V : B → Type := fun _ => Bool
  let w := splitWeight μ cell A.val
  let c := splitCut cell hm hd b A
  obtain ⟨q,hq⟩ := block_rounding V b w (splitWeight_nonneg μ cell A.val) K hdiag c
  have htotal : ∀ i, totalMass V w i = μ.real (cell i) :=
    splitWeight_total μ cell hf A.val A.property.1
  have hcost : atomCost V w K c.val = cutCost μ (stepKernel cell K) A.val := by
    rw [atom_cost_mass_formula,stepKernel_cutCost μ cell hm hf K A.property.1]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [splitCut_mass μ cell hm hd b A i,splitCut_mass μ cell hm hd b A j,htotal j]
    have hj := measureReal_inter_add_diff (μ := μ) (s := cell j) A.property.1 (hf j).ne
    rw [←hj]
    ring
  have hqcost : blockCost V w K q.val =
      energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val) := by
    change energy (scaledKernel V w K) (bit q.val) =
      energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val)
    congr 1
    funext i j
    change totalMass V w i * totalMass V w j * K i j =
      μ.real (cell i) * μ.real (cell j) * K i j
    rw [htotal i,htotal j]
  rw [hcost,hqcost] at hq
  exact (minimum_le _ q).trans hq

def liftCellSet (q : B → Bool) : Set X := ⋃ i, if q i = true then cell i else ∅

include hm in
theorem liftCellSet_measurable (q : B → Bool) : MeasurableSet (liftCellSet cell q) := by
  apply MeasurableSet.iUnion
  intro i
  split_ifs
  · exact hm i
  · exact MeasurableSet.empty

include hd in
theorem liftCellSet_on_cell (q : B → Bool) (i : B) {x : X} (hx : x ∈ cell i) :
    x ∈ liftCellSet cell q ↔ q i = true := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hq : q j = true
    · have hxj : x ∈ cell j := by simpa (config := {congrConsts := false}) only [if_pos hq] using hj
      have he : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hd hn) hx hxj
      simpa (config := {congrConsts := false}) only [he] using hq
    · simp (config := {congrConsts := false}) only [if_neg hq,notMem_empty] at hj
  · intro hq
    exact mem_iUnion.mpr ⟨i,by simpa (config := {congrConsts := false}) only [if_pos hq] using hx⟩

def liftCellCut (b : BlockBoundary (B := B)) (q : BlockCut b) :
    MeasurableCut (cellBoundary cell hm hd b) := by
  refine ⟨liftCellSet cell q.val,liftCellSet_measurable cell hm q.val,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact (liftCellSet_on_cell cell hd q.val i hxi).mpr (q.property.1 i hi)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hy
    have ht := (liftCellSet_on_cell cell hd q.val i hxi).mp hx
    rw [q.property.2 i hi] at ht
    cases ht

include hf in
theorem liftCellCut_cost (b : BlockBoundary (B := B)) (K : B → B → ℝ) (q : BlockCut b) :
    cutCost μ (stepKernel cell K) (liftCellCut cell hm hd b q).val =
      energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val) := by
  rw [stepKernel_cutCost μ cell hm hf K (liftCellCut cell hm hd b q).property.1]
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsets (k : B) :
      cell k ∩ (liftCellCut cell hm hd b q).val = (if q.val k = true then cell k else ∅) ∧
      cell k \ (liftCellCut cell hm hd b q).val = (if q.val k = true then ∅ else cell k) := by
    constructor
    · ext x
      by_cases hx : x ∈ cell k
      · have he : x ∈ (liftCellCut cell hm hd b q).val ↔ q.val k = true :=
          liftCellSet_on_cell cell hd q.val k hx
        by_cases hq : q.val k = true <;> simp (config := {congrConsts := false}) [hx,hq,he]
      · by_cases hq : q.val k = true <;> simp (config := {congrConsts := false}) [hx,hq]
    · ext x
      by_cases hx : x ∈ cell k
      · have he : x ∈ (liftCellCut cell hm hd b q).val ↔ q.val k = true :=
          liftCellSet_on_cell cell hd q.val k hx
        by_cases hq : q.val k = true <;> simp (config := {congrConsts := false}) [hx,hq,he]
      · by_cases hq : q.val k = true <;> simp (config := {congrConsts := false}) [hx,hq]
  rw [(hsets i).1,(hsets j).2]
  cases hi : q.val i <;> cases hj : q.val j <;> simp (config := {congrConsts := false}) [bit,hi,hj] <;> ring

include hf in
/-- EXACT continuum infimum over ALL measurable cuts = full finite weighted
minimum. No cell-cover, divisibility, continuum optimizer or certificate input. -/
theorem stepKernel_continuumMinimum_eq (b : BlockBoundary (B := B))
    (K : B → B → ℝ) (hdiag : ∀ i, K i i = 0) :
    continuumMinimum μ (stepKernel cell K) (cellBoundary cell hm hd b) =
      finiteCellValue μ cell b K := by
  apply le_antisymm
  · let q := argmin (fun q : BlockCut b =>
      energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val))
    have hh := continuumMinimum_le μ (stepKernel_integrable μ cell hm hf K)
      (cellBoundary cell hm hd b) (liftCellCut cell hm hd b q)
    rw [liftCellCut_cost μ cell hm hf hd b K q] at hh
    change continuumMinimum μ (stepKernel cell K) (cellBoundary cell hm hd b) ≤
      energy (fun i j => μ.real (cell i)*μ.real (cell j)*K i j) (bit q.val)
    exact hh
  · apply le_continuumMinimum
    intro A
    exact finiteCellValue_le_cutCost μ cell hm hf hd b K hdiag A
end FiniteCells

section NativeSelector
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeMeasurementLimit C2KerrNativeRegionMass
open C2KerrNativeWindowedKernel C2KerrNativeQuantizerCollision

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

def nativeBoundaryData (S T : Region P) (hST : Disjoint S.val T.val) :
    BoundaryData (X := Attached P) :=
  ⟨S.val,T.val,S.property.1,T.property.1,hST⟩

theorem selectedCells_disjoint (n : ℕ) (S T : Set (Attached P))
    (hST : Disjoint S T) : Disjoint (selectedCells P n S) (selectedCells P n T) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hxi⟩ := (mem_selectedCells P n S x).mp hx
  have ht : site P n i ∈ T := (selectedCells_on_cell P n T i hxi).mp hy
  exact Set.disjoint_left.mp hST hi ht

def selectedBoundaryData (n : ℕ) (S T : Region P) (hST : Disjoint S.val T.val) :
    BoundaryData (X := Attached P) :=
  ⟨selectedCells P n S.val,selectedCells P n T.val,
    selectedCells_measurable P n S.val,selectedCells_measurable P n T.val,
    selectedCells_disjoint P n S.val T.val hST⟩

/-- Actual original selector boundaries have vanishing repair error at EVERY
fixed integrable native pair kernel. No set-mass-limit field is supplied. -/
theorem native_selector_boundary_error_tendsto_zero
    (S T : Region P) (hST : Disjoint S.val T.val)
    (K : Attached P × Attached P → ℝ)
    (hK : Integrable K ((nativeVolume P).prod (nativeVolume P))) :
    Tendsto (fun n => boundaryError (nativeVolume P) K
      (selectedBoundaryData P n S T hST) (nativeBoundaryData P S T hST)) atTop (𝓝 0) := by
  apply boundaryError_tendsto_zero (nativeVolume P) K hK
  filter_upwards [selectedCells_eventually_ae P S.val S.property.2,
    selectedCells_eventually_ae P T.val T.property.2] with x hx hy
  filter_upwards [hx,hy] with n hn hm
  exact ⟨hn,hm⟩

/-- Actual native windowed step-kernel CONTINUUM infimum convergence. This is
already on the original full-cell masks, literal nativeJoint kernel and exact
source/sink selector boundaries. The exact finite-cell adapter to original
minimumValue is proved later in this same module. -/
theorem native_windowed_continuum_infimum_tendsto
    (U S T : Region P) (hU : IsCompact (closure U.val))
    (hUp : closure U.val ⊆ patch P a p u0) (hST : Disjoint S.val T.val) :
    Tendsto (fun n => continuumMinimum (nativeVolume P)
      (sampleKernel P a p u0 n U.val U.val) (selectedBoundaryData P n S T hST)) atTop
      (𝓝 (continuumMinimum (nativeVolume P) (targetKernel P a p u0 U.val U.val)
        (nativeBoundaryData P S T hST))) := by
  apply continuumMinimum_tendsto_of_L1_and_selectors (nativeVolume P)
    (fun n => sampleKernel P a p u0 n U.val U.val)
    (targetKernel P a p u0 U.val U.val)
    (fun n => sampleKernel_integrable P a p u0 n U.val U.val)
    (targetKernel_integrable P a p u0 U U hU hU hUp hUp)
    (fun n => selectedBoundaryData P n S T hST) (nativeBoundaryData P S T hST)
    (windowed_kernel_L1 P a p u0 U U hU hU hUp hUp)
  filter_upwards [selectedCells_eventually_ae P S.val S.property.2,
    selectedCells_eventually_ae P T.val T.property.2] with x hx hy
  filter_upwards [hx,hy] with n hn hm
  exact ⟨hn,hm⟩
def distinctSampleKernel (n : ℕ) (U : Set (Attached P)) : Attached P × Attached P → ℝ :=
  (sameCell P n)ᶜ.indicator (sampleKernel P a p u0 n U U)

theorem distinctSampleKernel_integrable (n : ℕ) (U : Set (Attached P)) :
    Integrable (distinctSampleKernel P a p u0 n U) ((nativeVolume P).prod (nativeVolume P)) :=
  (sampleKernel_integrable P a p u0 n U U).indicator (sameCell_measurable P n).compl

theorem selectedCollision_finite (n : ℕ) (U : Set (Attached P)) :
    (nativeVolume P).prod (nativeVolume P) (selectedCollision P n U) < ∞ := by
  have hsub : selectedCollision P n U ⊆ targetStage P n ×ˢ targetStage P n := by
    intro z hz
    obtain ⟨i,hi,hx,hy⟩ := (mem_selectedCollision P n U z).mp hz
    exact ⟨selectedCells_subset_stage P n U ((mem_selectedCells P n U z.1).mpr ⟨i,hi,hx⟩),
      selectedCells_subset_stage P n U ((mem_selectedCells P n U z.2).mpr ⟨i,hi,hy⟩)⟩
  apply (measure_mono hsub).trans_lt
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (stage_mass_lt_top P n) (stage_mass_lt_top P n)

/-- Explicit ORIGINAL equal-label error: it is charged by the squared FULL
cell weights, before optimization. No cut or continuum optimum is an input. -/
theorem distinctSampleKernel_collision_L1_bound (n : ℕ) (U : Set (Attached P)) :
    (∫ z, |distinctSampleKernel P a p u0 n U z-sampleKernel P a p u0 n U U z|
      ∂(nativeVolume P).prod (nativeVolume P)) ≤ selectedSquaredMass P n U := by
  let B : Attached P × Attached P → ℝ := (selectedCollision P n U).indicator (fun _ => 1)
  have hB : Integrable B ((nativeVolume P).prod (nativeVolume P)) :=
    (integrableOn_const (selectedCollision_finite P n U).ne).integrable_indicator
      (selectedCollision_measurable P n U)
  have hi := ((distinctSampleKernel_integrable P a p u0 n U).sub
    (sampleKernel_integrable P a p u0 n U U)).abs
  have hp : ∀ z, |distinctSampleKernel P a p u0 n U z-sampleKernel P a p u0 n U U z| ≤ B z := by
    intro z
    by_cases hs : z ∈ sameCell P n <;>
      by_cases hk : z ∈ wholeCellSet P a p u0 n U U
    · obtain ⟨i,hxi,hyi⟩ := mem_iUnion.mp hs
      have hsel : z.1 ∈ selectedCells P n U := by
        rw [wholeCellSet_eq_windowedJoint] at hk
        exact hk.2.1
      have his : site P n i ∈ U := (selectedCells_on_cell P n U i hxi).mp hsel
      have hc : z ∈ selectedCollision P n U :=
        (mem_selectedCollision P n U z).mpr ⟨i,his,hxi,hyi⟩
      simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,B,hs,hk,hc]
    · by_cases hc : z ∈ selectedCollision P n U <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,B,hs,hk,hc]
    · by_cases hc : z ∈ selectedCollision P n U <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,B,hs,hk,hc]
    · by_cases hc : z ∈ selectedCollision P n U <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,B,hs,hk,hc]
  have hm := integral_mono hi hB hp
  have he : (∫ z, B z ∂(nativeVolume P).prod (nativeVolume P)) = selectedSquaredMass P n U := by
    rw [integral_indicator_const _ (selectedCollision_measurable P n U)]
    simp (config := {congrConsts := false}) only [smul_eq_mul,mul_one,measureReal_def]
    exact (selectedSquaredMass_actual P n U).symm
  rwa [he] at hm

theorem distinctSampleKernel_target_L1_bound (n : ℕ) (U : Region P)
    (hU : IsCompact (closure U.val)) (hUp : closure U.val ⊆ patch P a p u0) :
    (∫ z, |distinctSampleKernel P a p u0 n U.val z-targetKernel P a p u0 U.val U.val z|
      ∂(nativeVolume P).prod (nativeVolume P)) ≤ selectedSquaredMass P n U.val+
      (∫ z, |sampleKernel P a p u0 n U.val U.val z-targetKernel P a p u0 U.val U.val z|
        ∂(nativeVolume P).prod (nativeVolume P)) := by
  have hD := distinctSampleKernel_integrable P a p u0 n U.val
  have hK := sampleKernel_integrable P a p u0 n U.val U.val
  have hL := targetKernel_integrable P a p u0 U U hU hU hUp hUp
  have ht := integral_mono (hD.sub hL).abs (((hD.sub hK).abs).add (hK.sub hL).abs)
    (fun z => abs_sub_le (distinctSampleKernel P a p u0 n U.val z)
      (sampleKernel P a p u0 n U.val U.val z) (targetKernel P a p u0 U.val U.val z))
  calc
    _ ≤ (∫ z, |distinctSampleKernel P a p u0 n U.val z-sampleKernel P a p u0 n U.val U.val z| +
        |sampleKernel P a p u0 n U.val U.val z-targetKernel P a p u0 U.val U.val z|
          ∂(nativeVolume P).prod (nativeVolume P)) := ht
    _ = (∫ z, |distinctSampleKernel P a p u0 n U.val z-sampleKernel P a p u0 n U.val U.val z|
          ∂(nativeVolume P).prod (nativeVolume P)) +
        (∫ z, |sampleKernel P a p u0 n U.val U.val z-targetKernel P a p u0 U.val U.val z|
          ∂(nativeVolume P).prod (nativeVolume P)) :=
      integral_add (hD.sub hK).abs (hK.sub hL).abs
    _ ≤ _ := add_le_add (distinctSampleKernel_collision_L1_bound P a p u0 n U.val) le_rfl

theorem distinctSampleKernel_L1 (U : Region P) (hU : IsCompact (closure U.val))
    (hUp : closure U.val ⊆ patch P a p u0) :
    Tendsto (fun n => ∫ z,
      |distinctSampleKernel P a p u0 n U.val z-targetKernel P a p u0 U.val U.val z|
      ∂(nativeVolume P).prod (nativeVolume P)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => selectedSquaredMass P n U.val) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [selectedSquaredMass] using selected_original_weight_square_tendsto_zero P U.val hU
  have hk := windowed_kernel_L1 P a p u0 U U hU hU hUp hUp
  have ht : Tendsto (fun n => selectedSquaredMass P n U.val+
      (∫ z, |sampleKernel P a p u0 n U.val U.val z-targetKernel P a p u0 U.val U.val z|
        ∂(nativeVolume P).prod (nativeVolume P))) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [zero_add] using hs.add hk
  exact squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _))
    (fun n => distinctSampleKernel_target_L1_bound P a p u0 n U hU hUp) ht

/-- Actual all-original-cell DISTINCT-kernel continuum infimum converges to
the literal native causal cut infimum, with earned source/sink repair. The
exact finite-network adapter is proved below before the final native return. -/
theorem native_distinct_continuum_infimum_tendsto
    (U S T : Region P) (hU : IsCompact (closure U.val))
    (hUp : closure U.val ⊆ patch P a p u0) (hST : Disjoint S.val T.val) :
    Tendsto (fun n => continuumMinimum (nativeVolume P)
      (distinctSampleKernel P a p u0 n U.val) (selectedBoundaryData P n S T hST)) atTop
      (𝓝 (continuumMinimum (nativeVolume P) (targetKernel P a p u0 U.val U.val)
        (nativeBoundaryData P S T hST))) := by
  apply continuumMinimum_tendsto_of_L1_and_selectors (nativeVolume P)
    (fun n => distinctSampleKernel P a p u0 n U.val)
    (targetKernel P a p u0 U.val U.val)
    (fun n => distinctSampleKernel_integrable P a p u0 n U.val)
    (targetKernel_integrable P a p u0 U U hU hU hUp hUp)
    (fun n => selectedBoundaryData P n S T hST) (nativeBoundaryData P S T hST)
    (distinctSampleKernel_L1 P a p u0 U hU hUp)
  filter_upwards [selectedCells_eventually_ae P S.val S.property.2,
    selectedCells_eventually_ae P T.val T.property.2] with x hx hy
  filter_upwards [hx,hy] with n hn hm
  exact ⟨hn,hm⟩
end NativeSelector

section OriginalFiniteNetwork
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativePathCapacity
variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord) (n : ℕ)
local instance networkMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance networkBorel : BorelSpace (Attached P) := ⟨rfl⟩

def networkCell (i : SiteIndex P a p u0 n) : Set (Attached P) := nativeCell P n i.val

theorem networkCell_measurable (i : SiteIndex P a p u0 n) :
    MeasurableSet (networkCell P a p u0 n i) := nativeCell_measurable P n i.val

theorem networkCell_finite (i : SiteIndex P a p u0 n) :
    nativeVolume P (networkCell P a p u0 n i) < ∞ := nativeCell_lt_top P n i.val

theorem networkCell_disjoint : Pairwise (Disjoint on (networkCell P a p u0 n)) := by
  intro i j hij
  exact nativeCell_disjoint P n (fun he => hij (Subtype.ext he))

theorem networkCell_real (i : SiteIndex P a p u0 n) :
    (nativeVolume P).real (networkCell P a p u0 n i) = vertexWeight P a p u0 n i := by
  change ((nativeVolume P) (nativeCell P n i.val)).toReal = vertexWeight P a p u0 n i
  rw [nativeCell_mass]
  rfl

def networkBlockBoundary {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    BlockBoundary (B := SiteIndex P a p u0 n) := ⟨b.sources,b.sinks,b.separated⟩

theorem originalKernel_zero_outside {U : Set (Attached P)} (i j : SiteIndex P a p u0 n)
    (h : i ∉ retainedSites P a p u0 n U ∨ j ∉ retainedSites P a p u0 n U) :
    originalKernel P a p u0 n (U := U) i j = 0 := by
  unfold originalKernel extendChannel
  by_cases hp : nativePair P a p u0 n (i,j)
  · simp (config := {congrConsts := false}) only [dif_pos hp]
    have hn : (⟨(i,j),hp⟩ : Channel P a p u0 n) ∉ retainedChannels P a p u0 n U := by
      intro hr
      have he := retained_channel_endpoints P a p u0 n U ⟨(i,j),hp⟩ hr
      rcases h with h | h
      · exact h he.1
      · exact h he.2
    simp (config := {congrConsts := false}) only [if_neg hn]
  · simp (config := {congrConsts := false}) only [dif_neg hp]

def stripBlockCut {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (q : BlockCut (networkBlockBoundary P a p u0 n b)) : Cut P a p u0 n b := by
  refine ⟨Finset.univ.filter (fun i => i ∈ retainedSites P a p u0 n U ∧ q.val i = true),?_,?_,?_⟩
  · intro i hi; exact (Finset.mem_filter.mp hi).2.1
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.sources_retained hi,q.property.1 i hi⟩
  · apply Finset.disjoint_left.mpr
    intro i hi ht
    have hh := (Finset.mem_filter.mp hi).2.2
    rw [q.property.2 i ht] at hh
    cases hh

def blockCutOfOriginal {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (c : Cut P a p u0 n b) : BlockCut (networkBlockBoundary P a p u0 n b) := by
  refine ⟨fun i => decide (i ∈ c.val),?_,?_⟩
  · intro i hi; simp (config := {congrConsts := false}) [c.property.2.1 hi]
  · intro i hi
    have hn : i ∉ c.val := fun hc => Finset.disjoint_left.mp c.property.2.2 hc hi
    simp (config := {congrConsts := false}) [hn]

theorem stripBlockCut_profile {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (q : BlockCut (networkBlockBoundary P a p u0 n b)) :
    cutProfile P a p u0 n b (stripBlockCut P a p u0 n b q) =
      energy (fun i j => vertexWeight P a p u0 n i*vertexWeight P a p u0 n j*
        originalKernel P a p u0 n (U := U) i j) (bit q.val) := by
  rw [← original_kernel_profile]
  unfold vertexProfile energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  by_cases hi : i ∈ retainedSites P a p u0 n U <;>
    by_cases hj : j ∈ retainedSites P a p u0 n U
  · simp (config := {congrConsts := false}) [cutVector,stripBlockCut,bit,hi,hj]
  · rw [originalKernel_zero_outside P a p u0 n i j (Or.inr hj)]
    ring
  · rw [originalKernel_zero_outside P a p u0 n i j (Or.inl hi)]
    ring
  · rw [originalKernel_zero_outside P a p u0 n i j (Or.inl hi)]
    ring

theorem blockCutOfOriginal_profile {U : Set (Attached P)} (b : Boundary P a p u0 n U)
    (c : Cut P a p u0 n b) :
    energy (fun i j => vertexWeight P a p u0 n i*vertexWeight P a p u0 n j*
      originalKernel P a p u0 n (U := U) i j) (bit (blockCutOfOriginal P a p u0 n b c).val) =
        cutProfile P a p u0 n b c := by
  rw [← original_kernel_profile]
  unfold vertexProfile
  congr 1
  funext i
  simp (config := {congrConsts := false}) [bit,blockCutOfOriginal,cutVector]

theorem network_finiteCellValue_eq {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    finiteCellValue (nativeVolume P) (networkCell P a p u0 n)
      (networkBlockBoundary P a p u0 n b) (originalKernel P a p u0 n (U := U)) =
        minimumValue P a p u0 n b := by
  unfold finiteCellValue
  simp (config := {congrConsts := false}) only [networkCell_real]
  apply le_antisymm
  · have hh := minimum_le
      (fun q : BlockCut (networkBlockBoundary P a p u0 n b) =>
        energy (fun i j => vertexWeight P a p u0 n i*vertexWeight P a p u0 n j*
          originalKernel P a p u0 n (U := U) i j) (bit q.val))
      (blockCutOfOriginal P a p u0 n b (minimumCut P a p u0 n b))
    rw [blockCutOfOriginal_profile] at hh
    change minimum (fun q : BlockCut (networkBlockBoundary P a p u0 n b) =>
      energy (fun i j => vertexWeight P a p u0 n i*vertexWeight P a p u0 n j*
        originalKernel P a p u0 n (U := U) i j) (bit q.val)) ≤
      cutProfile P a p u0 n b (minimumCut P a p u0 n b)
    exact hh
  · apply le_minimum
    intro q
    rw [← stripBlockCut_profile P a p u0 n b q]
    exact minimum_lower_bound P a p u0 n b (stripBlockCut P a p u0 n b q)

/-- ACTUAL original full finite minimum equals a literal continuum step-kernel
infimum on whole original cells. Labels outside U are isolated and stripped
by proof; labels outside all cells contribute zero. No optimizer is assumed. -/
theorem original_network_step_infimum_eq {U : Set (Attached P)} (b : Boundary P a p u0 n U) :
    continuumMinimum (nativeVolume P)
      (stepKernel (networkCell P a p u0 n) (originalKernel P a p u0 n (U := U)))
      (cellBoundary (networkCell P a p u0 n) (networkCell_measurable P a p u0 n)
        (networkCell_disjoint P a p u0 n) (networkBlockBoundary P a p u0 n b)) =
      minimumValue P a p u0 n b := by
  rw [stepKernel_continuumMinimum_eq (nativeVolume P) (networkCell P a p u0 n)
    (networkCell_measurable P a p u0 n) (networkCell_finite P a p u0 n)
    (networkCell_disjoint P a p u0 n) (networkBlockBoundary P a p u0 n b)
    (originalKernel P a p u0 n (U := U)) (original_kernel_diagonal P a p u0 n)]
  exact network_finiteCellValue_eq P a p u0 n b
end OriginalFiniteNetwork

section StepEvaluation
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [DecidableEq B]
variable (cell : B → Set X) (hd : Pairwise (Disjoint on cell))

include hd in
theorem stepKernel_on_cells (K : B → B → ℝ) (i j : B) (z : X × X)
    (hx : z.1 ∈ cell i) (hy : z.2 ∈ cell j) : stepKernel cell K z = K i j := by
  unfold stepKernel
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp (config := {congrConsts := false}) [hx,hy]
    · intro k _ hkj
      have hn : z.2 ∉ cell k := fun hk => Set.disjoint_left.mp (hd hkj) hk hy
      simp (config := {congrConsts := false}) [hn]
    · simp (config := {congrConsts := false})
  · intro k _ hki
    have hn : z.1 ∉ cell k := fun hk => Set.disjoint_left.mp (hd hki) hk hx
    simp (config := {congrConsts := false}) [hn]
  · simp (config := {congrConsts := false})

theorem stepKernel_zero_of_no_first (K : B → B → ℝ) (z : X × X)
    (hx : ∀ i, z.1 ∉ cell i) : stepKernel cell K z = 0 := by
  simp (config := {congrConsts := false}) [stepKernel,hx]

theorem stepKernel_zero_of_no_second (K : B → B → ℝ) (z : X × X)
    (hy : ∀ i, z.2 ∉ cell i) : stepKernel cell K z = 0 := by
  simp (config := {congrConsts := false}) [stepKernel,hy]
end StepEvaluation

section NativeWindowAdapter
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativePathCapacity C2KerrNativeMeasurementLimit
open C2KerrNativeCausalBoundary C2KerrNativeWindowedKernel C2KerrNativeQuantizerCollision
variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord) (n : ℕ)
local instance windowMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance windowBorel : BorelSpace (Attached P) := ⟨rfl⟩

theorem nativeCell_subset_stage (i : Sample P n) : nativeCell P n i ⊆ targetStage P n := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem nativeJoint_iff_patch_reach (i j : SiteIndex P a p u0 n) :
    (site P n i.val,site P n j.val) ∈ nativeJoint P a p u0 ↔
      LocalReach P a p u0 (patchSite P a p u0 n i) (patchSite P a p u0 n j) := by
  constructor
  · rintro ⟨hx,hy,h⟩
    exact h
  · intro h
    exact ⟨i.property,j.property,h⟩

theorem originalKernel_endpoint_formula (U : Set (Attached P))
    (hret : ∀ e : Channel P a p u0 n,
      e ∈ retainedChannels P a p u0 n U ↔ site P n e.val.1.val ∈ U ∧ site P n e.val.2.val ∈ U)
    (i j : SiteIndex P a p u0 n) :
    originalKernel P a p u0 n (U := U) i j =
      if i ≠ j ∧ site P n i.val ∈ U ∧ site P n j.val ∈ U ∧
        (site P n i.val,site P n j.val) ∈ nativeJoint P a p u0 then 1 else 0 := by
  unfold originalKernel extendChannel
  by_cases h : nativePair P a p u0 n (i,j)
  · simp (config := {congrConsts := false}) only [dif_pos h]
    simp (config := {congrConsts := false}) only [hret ⟨(i,j),h⟩]
    have hj := (nativeJoint_iff_patch_reach P a p u0 n i j).mpr h.2
    simp (config := {congrConsts := false}) [h.1,hj,and_assoc]
  · simp (config := {congrConsts := false}) only [dif_neg h]
    by_cases hij : i ≠ j
    · have hj : (site P n i.val,site P n j.val) ∉ nativeJoint P a p u0 := by
        intro hj
        exact h ⟨hij,(nativeJoint_iff_patch_reach P a p u0 n i j).mp hj⟩
      simp (config := {congrConsts := false}) [hij,hj]
    · simp (config := {congrConsts := false}) [hij]

theorem sampleKernel_on_raw_cells (U : Set (Attached P)) (i j : Sample P n)
    (z : Attached P × Attached P) (hx : z.1 ∈ nativeCell P n i) (hy : z.2 ∈ nativeCell P n j) :
    sampleKernel P a p u0 n U U z =
      if site P n i ∈ U ∧ site P n j ∈ U ∧
        (site P n i,site P n j) ∈ nativeJoint P a p u0 then 1 else 0 := by
  have he : z ∈ wholeCellSet P a p u0 n U U ↔
      site P n i ∈ U ∧ site P n j ∈ U ∧
        (site P n i,site P n j) ∈ nativeJoint P a p u0 := by
    rw [wholeCellSet_eq_windowedJoint]
    change (z ∈ sampledJoint P a p u0 n ∧ z.1 ∈ selectedCells P n U ∧
      z.2 ∈ selectedCells P n U) ↔ _
    rw [sampledJoint_on_cells P a p u0 n i j z hx hy,
      selectedCells_on_cell P n U i hx,selectedCells_on_cell P n U j hy]
    tauto
  by_cases h : site P n i ∈ U ∧ site P n j ∈ U ∧
      (site P n i,site P n j) ∈ nativeJoint P a p u0 <;> simp (config := {congrConsts := false}) [sampleKernel,he,h]

theorem sameCell_on_raw_cells (i j : Sample P n) (z : Attached P × Attached P)
    (hx : z.1 ∈ nativeCell P n i) (hy : z.2 ∈ nativeCell P n j) :
    z ∈ sameCell P n ↔ i = j := by
  constructor
  · intro hz
    obtain ⟨k,hkx,hky⟩ := mem_iUnion.mp hz
    have hi : k = i := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hkx hx
    have hj : k = j := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hky hy
    exact hi.symm.trans hj
  · intro h; subst j
    exact mem_iUnion.mpr ⟨i,hx,hy⟩

theorem networkStep_on_raw_cells (U : Set (Attached P)) (i j : Sample P n)
    (z : Attached P × Attached P) (hx : z.1 ∈ nativeCell P n i) (hy : z.2 ∈ nativeCell P n j) :
    stepKernel (networkCell P a p u0 n) (originalKernel P a p u0 n (U := U)) z =
      if hi : site P n i ∈ patch P a p u0 then
        if hj : site P n j ∈ patch P a p u0 then
          originalKernel P a p u0 n (U := U) ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0 := by
  by_cases hi : site P n i ∈ patch P a p u0 <;>
    by_cases hj : site P n j ∈ patch P a p u0
  · simp (config := {congrConsts := false}) only [dif_pos hi,dif_pos hj]
    exact stepKernel_on_cells (networkCell P a p u0 n) (networkCell_disjoint P a p u0 n)
      (originalKernel P a p u0 n (U := U)) ⟨i,hi⟩ ⟨j,hj⟩ z hx hy
  · simp (config := {congrConsts := false}) only [dif_pos hi,dif_neg hj]
    apply stepKernel_zero_of_no_second
    intro k hk
    have he : k.val = j := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hk hy
    exact hj (he ▸ k.property)
  · simp (config := {congrConsts := false}) only [dif_neg hi]
    apply stepKernel_zero_of_no_first
    intro k hk
    have he : k.val = i := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hk hx
    exact hi (he ▸ k.property)
  · simp (config := {congrConsts := false}) only [dif_neg hi]
    apply stepKernel_zero_of_no_first
    intro k hk
    have he : k.val = i := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hk hx
    exact hi (he ▸ k.property)

/-- Exact kernel identification on the SAME whole original cells. The only
extra hypothesis is the geometric retention identity EARNED by P5936. -/
theorem networkStep_eq_distinctSampleKernel (U : Set (Attached P))
    (hUp : U ⊆ patch P a p u0)
    (hret : ∀ e : Channel P a p u0 n,
      e ∈ retainedChannels P a p u0 n U ↔ site P n e.val.1.val ∈ U ∧ site P n e.val.2.val ∈ U) :
    stepKernel (networkCell P a p u0 n) (originalKernel P a p u0 n (U := U)) =
      distinctSampleKernel P a p u0 n U := by
  funext z
  by_cases hx : z.1 ∈ targetStage P n <;> by_cases hy : z.2 ∈ targetStage P n
  · let i := label P n ⟨z.1,hx⟩
    let j := label P n ⟨z.2,hy⟩
    have hix : z.1 ∈ nativeCell P n i := ⟨⟨z.1,hx⟩,rfl,rfl⟩
    have hjy : z.2 ∈ nativeCell P n j := ⟨⟨z.2,hy⟩,rfl,rfl⟩
    rw [networkStep_on_raw_cells P a p u0 n U i j z hix hjy]
    have hs := sampleKernel_on_raw_cells P a p u0 n U i j z hix hjy
    have hc := sameCell_on_raw_cells P n i j z hix hjy
    by_cases hi : site P n i ∈ patch P a p u0 <;>
      by_cases hj : site P n j ∈ patch P a p u0
    · simp (config := {congrConsts := false}) only [dif_pos hi,dif_pos hj]
      rw [originalKernel_endpoint_formula P a p u0 n U hret]
      have he : ((⟨i,hi⟩ : SiteIndex P a p u0 n) ≠ ⟨j,hj⟩) ↔ i ≠ j :=
        not_congr (Subtype.ext_iff)
      by_cases hij : i = j <;> by_cases hUi : site P n i ∈ U <;>
        by_cases hUj : site P n j ∈ U <;>
          by_cases hJ : (site P n i,site P n j) ∈ nativeJoint P a p u0 <;>
            simp (config := {congrConsts := false}) [distinctSampleKernel,Set.indicator,hs,hc,he,hij,hUi,hUj,hJ]
    · have hn : site P n j ∉ U := fun h => hj (hUp h)
      by_cases hsc : z ∈ sameCell P n <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,Set.indicator,hs,hi,hj,hn,hsc]
    · have hn : site P n i ∉ U := fun h => hi (hUp h)
      by_cases hsc : z ∈ sameCell P n <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,Set.indicator,hs,hi,hj,hn,hsc]
    · have hn : site P n i ∉ U := fun h => hi (hUp h)
      by_cases hsc : z ∈ sameCell P n <;>
        simp (config := {congrConsts := false}) [distinctSampleKernel,Set.indicator,hs,hi,hj,hn,hsc]
  · have hs : z ∉ wholeCellSet P a p u0 n U U :=
      fun h => hy (wholeCellSet_subset_stage P a p u0 n U U h).2
    rw [stepKernel_zero_of_no_second (networkCell P a p u0 n)
      (originalKernel P a p u0 n (U := U)) z
      (fun i h => hy (nativeCell_subset_stage P n i.val h))]
    by_cases hsc : z ∈ sameCell P n <;>
      simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,Set.indicator,hs,hsc]
  · have hs : z ∉ wholeCellSet P a p u0 n U U :=
      fun h => hx (wholeCellSet_subset_stage P a p u0 n U U h).1
    rw [stepKernel_zero_of_no_first (networkCell P a p u0 n)
      (originalKernel P a p u0 n (U := U)) z
      (fun i h => hx (nativeCell_subset_stage P n i.val h))]
    by_cases hsc : z ∈ sameCell P n <;>
      simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,Set.indicator,hs,hsc]
  · have hs : z ∉ wholeCellSet P a p u0 n U U :=
      fun h => hx (wholeCellSet_subset_stage P a p u0 n U U h).1
    rw [stepKernel_zero_of_no_first (networkCell P a p u0 n)
      (originalKernel P a p u0 n (U := U)) z
      (fun i h => hx (nativeCell_subset_stage P n i.val h))]
    by_cases hsc : z ∈ sameCell P n <;>
      simp (config := {congrConsts := false}) [distinctSampleKernel,sampleKernel,Set.indicator,hs,hsc]
def windowBoundary (U : Set (Attached P)) (S T : Region P)
    (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val) :
    Boundary P a p u0 n U where
  sources := retainedSites P a p u0 n S.val
  sinks := retainedSites P a p u0 n T.val
  sources_retained := by
    intro i hi
    exact (mem_retained_site P a p u0 n U i).mpr
      (hSU ((mem_retained_site P a p u0 n S.val i).mp hi))
  sinks_retained := by
    intro i hi
    exact (mem_retained_site P a p u0 n U i).mpr
      (hTU ((mem_retained_site P a p u0 n T.val i).mp hi))
  separated := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact Set.disjoint_left.mp hST ((mem_retained_site P a p u0 n S.val i).mp hi)
      ((mem_retained_site P a p u0 n T.val i).mp ht)

theorem network_selected_cell_union (R : Set (Attached P)) (hRp : R ⊆ patch P a p u0) :
    (⋃ i ∈ retainedSites P a p u0 n R, networkCell P a p u0 n i) = selectedCells P n R := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact (mem_selectedCells P n R x).mpr
      ⟨i.val,(mem_retained_site P a p u0 n R i).mp hi,hxi⟩
  · intro hx
    obtain ⟨i,hi,hxi⟩ := (mem_selectedCells P n R x).mp hx
    let I : SiteIndex P a p u0 n := ⟨i,hRp hi⟩
    exact mem_iUnion₂.mpr ⟨I,(mem_retained_site P a p u0 n R I).mpr hi,hxi⟩

theorem BoundaryData.ext_sets {Y : Type*} [MeasurableSpace Y] {b d : BoundaryData (X := Y)}
    (hs : b.sources = d.sources) (ht : b.sinks = d.sinks) : b = d := by
  cases b
  cases d
  dsimp at hs ht
  cases hs
  cases ht
  rfl

theorem window_cellBoundary_eq (U : Set (Attached P)) (hUp : U ⊆ patch P a p u0)
    (S T : Region P) (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val) :
    cellBoundary (networkCell P a p u0 n) (networkCell_measurable P a p u0 n)
      (networkCell_disjoint P a p u0 n)
      (networkBlockBoundary P a p u0 n (windowBoundary P a p u0 n U S T hSU hTU hST)) =
        selectedBoundaryData P n S T hST := by
  apply BoundaryData.ext_sets
  · exact network_selected_cell_union P a p u0 n S.val (hSU.trans hUp)
  · exact network_selected_cell_union P a p u0 n T.val (hTU.trans hUp)

/-- Final finite adapter: literal ORIGINAL full minimumValue, exact original
boundary and whole cells = literal DISTINCT step-kernel continuum infimum.
Neither side of this identity is supplied as a certificate field. -/
theorem original_minimum_eq_distinct_continuum (U : Set (Attached P))
    (hUp : U ⊆ patch P a p u0) (S T : Region P)
    (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val)
    (hret : ∀ e : Channel P a p u0 n,
      e ∈ retainedChannels P a p u0 n U ↔ site P n e.val.1.val ∈ U ∧ site P n e.val.2.val ∈ U) :
    minimumValue P a p u0 n (windowBoundary P a p u0 n U S T hSU hTU hST) =
      continuumMinimum (nativeVolume P) (distinctSampleKernel P a p u0 n U)
        (selectedBoundaryData P n S T hST) := by
  rw [← original_network_step_infimum_eq P a p u0 n
    (windowBoundary P a p u0 n U S T hSU hTU hST)]
  rw [networkStep_eq_distinctSampleKernel P a p u0 n U hUp hret,
    window_cellBoundary_eq P a p u0 n U hUp S T hSU hTU hST]
end NativeWindowAdapter

section FullNativeReturn
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativePathCapacity C2KerrNativeMeasurementLimit C2KerrNativeWindowedKernel
open C2KerrNativeCausalWindows
variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)
local instance returnMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance returnBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- Full ORIGINAL native quantitative error, with separately earned kernel,
whole-cell collision and source/sink repair terms. -/
theorem original_full_minimum_error_bound
    (U S T : Region P) (hU : IsCompact (closure U.val))
    (hUp : closure U.val ⊆ patch P a p u0)
    (hSU : S.val ⊆ U.val) (hTU : T.val ⊆ U.val) (hST : Disjoint S.val T.val)
    (n : ℕ)
    (hret : ∀ e : Channel P a p u0 n,
      e ∈ retainedChannels P a p u0 n U.val ↔
        site P n e.val.1.val ∈ U.val ∧ site P n e.val.2.val ∈ U.val) :
    |minimumValue P a p u0 n (windowBoundary P a p u0 n U.val S T hSU hTU hST)-
      continuumMinimum (nativeVolume P) (targetKernel P a p u0 U.val U.val)
        (nativeBoundaryData P S T hST)| ≤
      C2KerrNativeQuantizerCollision.selectedSquaredMass P n U.val+
      (∫ z, |sampleKernel P a p u0 n U.val U.val z-targetKernel P a p u0 U.val U.val z|
        ∂(nativeVolume P).prod (nativeVolume P))+
      boundaryError (nativeVolume P) (targetKernel P a p u0 U.val U.val)
        (selectedBoundaryData P n S T hST) (nativeBoundaryData P S T hST) := by
  rw [original_minimum_eq_distinct_continuum P a p u0 n U.val
    (subset_closure.trans hUp) S T hSU hTU hST hret]
  have hh := continuumMinimum_combined_bound (nativeVolume P)
    (distinctSampleKernel_integrable P a p u0 n U.val)
    (targetKernel_integrable P a p u0 U U hU hU hUp hUp)
    (selectedBoundaryData P n S T hST) (nativeBoundaryData P S T hST)
  exact hh.trans (add_le_add (distinctSampleKernel_target_L1_bound P a p u0 n U hU hUp) le_rfl)

/-- Full ORIGINAL finite minimum convergence. Its only window protocol
premise is an independently earned geometric endpoint-retention law; the
next theorem constructs that premise from primitive native point/open data. -/
theorem original_full_minimum_tendsto_for_window
    (U S T : Region P) (hU : IsCompact (closure U.val))
    (hUp : closure U.val ⊆ patch P a p u0)
    (hSU : S.val ⊆ U.val) (hTU : T.val ⊆ U.val) (hST : Disjoint S.val T.val)
    (hret : ∀ n : ℕ, ∀ e : Channel P a p u0 n,
      e ∈ retainedChannels P a p u0 n U.val ↔
        site P n e.val.1.val ∈ U.val ∧ site P n e.val.2.val ∈ U.val) :
    Tendsto (fun n => minimumValue P a p u0 n
      (windowBoundary P a p u0 n U.val S T hSU hTU hST)) atTop
      (𝓝 (continuumMinimum (nativeVolume P) (targetKernel P a p u0 U.val U.val)
        (nativeBoundaryData P S T hST))) := by
  have h := native_distinct_continuum_infimum_tendsto P a p u0 U S T hU hUp hST
  apply h.congr'
  exact Eventually.of_forall (fun n =>
    (original_minimum_eq_distinct_continuum P a p u0 n U.val
      (subset_closure.trans hUp) S T hSU hTU hST (hret n)).symm)

/-- MAIN SOURCE ENDPOINT: construct the actual causal-window family BEFORE
stages, then return convergence of the FULL ORIGINAL minimum to the infimum
of the literal native causal kernel integral over ALL measurable lawful cuts.
Sources/sinks are actual disjoint Region P values inside the earned window;
their precompactness follows from its compact closure. No target-limit field,
continuum optimizer, new network, renormalized weight or area unit is assumed. -/
theorem original_full_continuum_minimum_basis (x : LocalCarrier P a p u0)
    (O : Set (Attached P)) (hO : IsOpen O) (hxO : x.val ∈ O) :
    ∃ U : Region P, IsOpen U.val ∧ x.val ∈ U.val ∧ IsCompact (closure U.val) ∧
      closure U.val ⊆ patch P a p u0 ∩ O ∧
      ∀ S T : Region P, ∀ hSU : S.val ⊆ U.val, ∀ hTU : T.val ⊆ U.val,
        ∀ hST : Disjoint S.val T.val,
        Tendsto (fun n => minimumValue P a p u0 n
          (windowBoundary P a p u0 n U.val S T hSU hTU hST)) atTop
          (𝓝 (continuumMinimum (nativeVolume P) (targetKernel P a p u0 U.val U.val)
            (nativeBoundaryData P S T hST))) := by
  obtain ⟨U,hUo,hx,hUc,hsub,_,hret⟩ := native_causal_region_basis P a p u0 x O hO hxO
  refine ⟨U,hUo,hx,hUc,hsub,?_⟩
  intro S T hSU hTU hST
  exact original_full_minimum_tendsto_for_window P a p u0 U S T hUc
    (fun q hq => (hsub hq).1) hSU hTU hST hret
end FullNativeReturn

end SixBirdsQGGR.Continuum.C2NativeContinuumMinimum
end


