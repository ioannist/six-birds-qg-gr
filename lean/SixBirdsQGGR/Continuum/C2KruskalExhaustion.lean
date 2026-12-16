import SixBirdsQGGR.Continuum.KruskalCausalBridges
import SixBirdsQGGR.Continuum.GlobalSphereVolume

/-!
P4876 SOURCE ONLY: no compiler, checker, or axiom acceptance is claimed.
Original V2.C2.FAMILY, bounded stationary native Kruskal component.

K_n = {|U|,|V| ≤ n+1, UV ≤ 1-1/(n+2)} × the ENTIRE actual sphere.
The family is compact, increasing, and cofinal among compact subsets of
UV<1 × S². Actual spacetime mass is finite on each member for every real M>0.
The order on each member is the restriction of native finite-arc reachability
in FullTarget; arcs need not stay inside that member. No intrinsic-patch
causal completeness, discrete sampling, weak convergence, global finite mass,
standard event-horizon recognition, Kerr, evaporation, or joint return is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2KruskalExhaustion
open C2GlobalSphere C2GlobalSphereVolume

def cutoff (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem cutoff_lt_one (n : ℕ) : cutoff n < 1 := by
  have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
  dsimp [cutoff]
  linarith

theorem cutoff_nonneg (n : ℕ) : 0 ≤ cutoff n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)
  norm_num at h
  simpa (config := {congrConsts := false}) only [cutoff, one_div] using (sub_nonneg.mpr h)

theorem cutoff_monotone : Monotone cutoff := by
  intro m n hmn
  have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h := one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < (m : ℝ) + 2)
    (show (m : ℝ) + 2 ≤ (n : ℝ) + 2 by linarith)
  dsimp [cutoff]
  linarith

theorem cutoff_strictMono : StrictMono cutoff := by
  intro m n hmn
  have hc : (m : ℝ) < n := by exact_mod_cast hmn
  have h := one_div_lt_one_div_of_lt
    (by positivity : (0 : ℝ) < (m : ℝ) + 2)
    (show (m : ℝ) + 2 < (n : ℝ) + 2 by linarith)
  dsimp [cutoff]
  linarith

def uvBox (n : ℕ) : Set E2 := {u | ∀ i : Fin 2, |u i| ≤ (n : ℝ) + 1}
def uvStage (n : ℕ) : Set E2 := uvBox n ∩ {u | u 0 * u 1 ≤ cutoff n}
def stage (n : ℕ) : Set ProductSpace := uvStage n ×ˢ (univ : Set Sphere)
abbrev Stage (n : ℕ) := ↥(stage n)

theorem mem_stage_iff (n : ℕ) (x : ProductSpace) :
    x ∈ stage n ↔
      (∀ i : Fin 2, |x.1 i| ≤ (n : ℝ) + 1) ∧ x.1 0 * x.1 1 ≤ cutoff n := by
  simp (config := {congrConsts := false}) only [stage, uvStage, uvBox, mem_prod, mem_inter_iff, mem_setOf_eq,
    mem_univ, and_true]

theorem stage_native (n : ℕ) {x : ProductSpace} (hx : x ∈ stage n) :
    x ∈ productDomain :=
  ((mem_stage_iff n x).mp hx).2.trans_lt (cutoff_lt_one n)

theorem stage_monotone : Monotone stage := by
  intro m n hmn x hx
  obtain ⟨hbox, hprod⟩ := (mem_stage_iff m x).mp hx
  have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
  apply (mem_stage_iff n x).mpr
  exact ⟨fun i => (hbox i).trans (by linarith), hprod.trans (cutoff_monotone hmn)⟩

theorem uvBox_compact (n : ℕ) : IsCompact (uvBox n) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have he : uvBox n =
      e.symm '' pi univ (fun _ : Fin 2 => Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    ext u
    constructor
    · intro hu
      refine ⟨e u, ?_, e.symm_apply_apply u⟩
      intro i hi
      exact abs_le.mp (hu i)
    · rintro ⟨v, hv, rfl⟩ i
      exact abs_le.mpr (hv i (mem_univ i))
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc)).image e.symm.continuous

theorem uvStage_compact (n : ℕ) : IsCompact (uvStage n) :=
  (uvBox_compact n).inter_right
    (isClosed_le ((angleProj 0).continuous.mul (angleProj 1).continuous) continuous_const)

theorem stage_compact (n : ℕ) : IsCompact (stage n) :=
  (uvStage_compact n).prod isCompact_univ

theorem stage_measurable (n : ℕ) : MeasurableSet (stage n) :=
  (stage_compact n).measurableSet

instance stage_compactSpace (n : ℕ) : CompactSpace (Stage n) :=
  isCompact_iff_compactSpace.mp (stage_compact n)

/-- All actual sphere angles, including both poles, occur at every stage. -/
def angularAnchor (n : ℕ) (p : Sphere) : Stage n := ⟨(angles 0 0, p), by
  apply (mem_stage_iff n _).mpr
  constructor
  · intro i
    fin_cases i <;> norm_num [angles] <;> positivity
  · simpa (config := {congrConsts := false}) [angles] using cutoff_nonneg n⟩

instance stage_nonempty (n : ℕ) : Nonempty (Stage n) := ⟨angularAnchor n north⟩

theorem stage_nonempty_set (n : ℕ) : (stage n).Nonempty :=
  ⟨(angularAnchor n north).val, (angularAnchor n north).property⟩

theorem angularAnchor_angle (n : ℕ) (p : Sphere) : (angularAnchor n p).val.2 = p := rfl

/-- An explicit ambient open subset of K_n, used to earn compact cofinality. -/
def core (n : ℕ) : Set ProductSpace :=
  {x | |x.1 0| < (n : ℝ) + 1 ∧ |x.1 1| < (n : ℝ) + 1 ∧
    x.1 0 * x.1 1 < cutoff n}

theorem core_open (n : ℕ) : IsOpen (core n) := by
  have hU : Continuous (fun x : ProductSpace => x.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  have hV : Continuous (fun x : ProductSpace => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  exact (isOpen_lt hU.abs continuous_const).inter
    ((isOpen_lt hV.abs continuous_const).inter
      (isOpen_lt (hU.mul hV) continuous_const))

theorem core_subset_stage (n : ℕ) : core n ⊆ stage n := by
  intro x hx
  apply (mem_stage_iff n x).mpr
  refine ⟨?_, hx.2.2.le⟩
  intro i
  fin_cases i
  · exact hx.1.le
  · exact hx.2.1.le

theorem stage_subset_core_succ (n : ℕ) : stage n ⊆ core (n + 1) := by
  intro x hx
  obtain ⟨hbox, hprod⟩ := (mem_stage_iff n x).mp hx
  change |x.1 0| < ((n + 1 : ℕ) : ℝ) + 1 ∧
    |x.1 1| < ((n + 1 : ℕ) : ℝ) + 1 ∧ x.1 0 * x.1 1 < cutoff (n + 1)
  refine ⟨?_, ?_, hprod.trans_lt (cutoff_strictMono (Nat.lt_succ_self n))⟩
  · have h := hbox 0
    push_cast
    linarith
  · have h := hbox 1
    push_cast
    linarith

/-- The usual stronger compact-exhaustion nesting property. -/
theorem stage_subset_interior_succ (n : ℕ) : stage n ⊆ interior (stage (n + 1)) :=
  (stage_subset_core_succ n).trans
    ((core_open (n + 1)).subset_interior_iff.mpr (core_subset_stage (n + 1)))

/-- Strict cutoffs eventually contain each actual UV<1 point, at every angle.
The inverse gap is used solely to choose a sufficiently large natural stage. -/
theorem exists_mem_core {x : ProductSpace} (hx : x ∈ productDomain) :
    ∃ n : ℕ, x ∈ core n := by
  have hgap : 0 < 1 - x.1 0 * x.1 1 := sub_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (max |x.1 0| |x.1 1|) (1 / (1 - x.1 0 * x.1 1)))
  have hU : |x.1 0| < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
  have hV : |x.1 1| < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hgapInv : 1 / (1 - x.1 0 * x.1 1) < (n : ℝ) + 2 :=
    (lt_of_le_of_lt (le_max_right _ _) hn).trans (by linarith)
  have hsmall : 1 / ((n : ℝ) + 2) < 1 - x.1 0 * x.1 1 :=
    (one_div_lt (by positivity : (0 : ℝ) < (n : ℝ) + 2) hgap).mpr hgapInv
  refine ⟨n, ?_⟩
  change |x.1 0| < (n : ℝ) + 1 ∧ |x.1 1| < (n : ℝ) + 1 ∧
    x.1 0 * x.1 1 < 1 - 1 / ((n : ℝ) + 2)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem iUnion_stage : (⋃ n : ℕ, stage n) = productDomain := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact stage_native n hn
  · intro x hx
    obtain ⟨n, hn⟩ := exists_mem_core hx
    exact mem_iUnion.mpr ⟨n, core_subset_stage n hn⟩

theorem eventually_mem_stage {x : ProductSpace} (hx : x ∈ productDomain) :
    ∀ᶠ n in atTop, x ∈ stage n := by
  obtain ⟨n, hn⟩ := exists_mem_core hx
  exact eventually_atTop.mpr ⟨n, fun m hnm => stage_monotone hnm (core_subset_stage n hn)⟩

/-- Strong cofinality, not merely pointwise union: every compact subset of
the actual native domain is contained in a single stage. -/
theorem compact_cofinal {s : Set ProductSpace} (hs : IsCompact s)
    (hnative : s ⊆ productDomain) : ∃ n : ℕ, s ⊆ stage n := by
  have hcover : s ⊆ ⋃ n : ℕ, core n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_mem_core (hnative hx)
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover core core_open hcover
  refine ⟨t.sup id, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hnt, hxn⟩ := mem_iUnion.mp hn
  exact stage_monotone (Finset.le_sup (f := id) hnt) (core_subset_stage n hxn)

def stageTarget (n : ℕ) (x : Stage n) : FullTarget :=
  ⟨x.val, stage_native n x.property⟩

theorem stageTarget_injective (n : ℕ) : Injective (stageTarget n) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : FullTarget => z.val) h)

theorem stageTarget_continuous (n : ℕ) : Continuous (stageTarget n) :=
  continuous_subtype_val.subtype_mk (fun x => stage_native n x.property)

def targetStage (n : ℕ) : Set FullTarget := Subtype.val ⁻¹' stage n

theorem stageTarget_range (n : ℕ) : range (stageTarget n) = targetStage n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

theorem targetStage_compact (n : ℕ) : IsCompact (targetStage n) := by
  rw [← stageTarget_range]
  exact isCompact_range (stageTarget_continuous n)

theorem targetStage_measurable (n : ℕ) : MeasurableSet (targetStage n) :=
  (stage_measurable n).preimage continuous_subtype_val.measurable

theorem iUnion_targetStage : (⋃ n : ℕ, targetStage n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_mem_core x.property
  exact mem_iUnion.mpr ⟨n, core_subset_stage n hn⟩

theorem targetStage_monotone : Monotone targetStage := by
  intro m n hmn x hx
  exact stage_monotone hmn hx

theorem eventually_mem_targetStage (x : FullTarget) :
    ∀ᶠ n in atTop, x ∈ targetStage n := eventually_mem_stage x.property

theorem targetStage_cofinal {s : Set FullTarget} (hs : IsCompact s) :
    ∃ n : ℕ, s ⊆ targetStage n := by
  obtain ⟨n, hn⟩ := compact_cofinal (hs.image continuous_subtype_val)
    (by rintro x ⟨y, hy, rfl⟩; exact y.property)
  exact ⟨n, fun x hx => hn ⟨x, hx, rfl⟩⟩

/-- The stage order is induced by the accepted ambient native arc protocol. -/
def stageOrder (M : ℝ) (hM : 0 < M) (n : ℕ) : PartialOrder (Stage n) where
  le := fun x y => NativeCausal M hM (stageTarget n x) (stageTarget n y)
  lt := fun x y => NativeCausal M hM (stageTarget n x) (stageTarget n y) ∧
    ¬NativeCausal M hM (stageTarget n y) (stageTarget n x)
  le_refl := fun x => nativeCausal_refl M hM (stageTarget n x)
  le_trans := fun _ _ _ hxy hyz => nativeCausal_trans hxy hyz
  le_antisymm := fun x y hxy hyx => stageTarget_injective n
    (nativeCausal_antisymmetric M hM _ _ hxy hyx)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def stageOrderEmbedding (M : ℝ) (hM : 0 < M) (n : ℕ) :
    @OrderEmbedding (Stage n) FullTarget (stageOrder M hM n).toPreorder.toLE
      (nativeCausalOrder M hM).toPreorder.toLE where
  toFun := stageTarget n
  inj' := stageTarget_injective n
  map_rel_iff' := fun {x y} => Iff.rfl

/-- Actual interstage inclusion, with the ambient target unchanged. -/
def transition {m n : ℕ} (hmn : m ≤ n) (x : Stage m) : Stage n :=
  ⟨x.val, stage_monotone hmn x.property⟩

theorem transition_continuous {m n : ℕ} (hmn : m ≤ n) : Continuous (transition hmn) :=
  continuous_subtype_val.subtype_mk (fun x => stage_monotone hmn x.property)

theorem transition_target {m n : ℕ} (hmn : m ≤ n) (x : Stage m) :
    stageTarget n (transition hmn x) = stageTarget m x := rfl

def transitionOrderEmbedding (M : ℝ) (hM : 0 < M) {m n : ℕ} (hmn : m ≤ n) :
    @OrderEmbedding (Stage m) (Stage n) (stageOrder M hM m).toPreorder.toLE
      (stageOrder M hM n).toPreorder.toLE where
  toFun := transition hmn
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : Stage n => z.val) h)
  map_rel_iff' := fun {x y} => Iff.rfl

/-- ACTUAL metric-volume density, with real radial inverse and every real M>0. -/
def density (M : ℝ) (hM : 0 < M) (x : ProductSpace) : ℝ :=
  cUV M hM x.1 * (radiusUV M hM x.1)^2

theorem density_continuousOn_stage (M : ℝ) (hM : 0 < M) (n : ℕ) :
    ContinuousOn (density M hM) (stage n) := by
  have hr : ContinuousOn (fun x : ProductSpace => radiusUV M hM x.1) (stage n) :=
    (radiusUV_continuousOn M hM).comp continuous_fst.continuousOn
      (fun x hx => stage_native n hx)
  have hc : ContinuousOn (fun x : ProductSpace => cUV M hM x.1) (stage n) :=
    (cUV_continuousOn M hM).comp continuous_fst.continuousOn
      (fun x hx => stage_native n hx)
  exact hc.mul (hr.pow 2)

/-- Finiteness is earned from compactness and the continuous actual density;
it is not an input field, bound on a rational surrogate, or global assertion. -/
theorem stage_mass_lt_top (M : ℝ) (hM : 0 < M) (n : ℕ) :
    spacetimeMeasure M hM (stage n) < ∞ := by
  obtain ⟨B, hB⟩ := (stage_compact n).bddAbove_image (density_continuousOn_stage M hM n)
  let base : Measure ProductSpace := (volume : Measure E2).prod surface
  have hbase : base (stage n) < ∞ := (stage_compact n).measure_lt_top
  rw [spacetimeMeasure, withDensity_apply _ (stage_measurable n)]
  calc
    (∫⁻ x in stage n, bulkWeight M hM x.1 ∂base) ≤
        ∫⁻ _ in stage n, ENNReal.ofReal B ∂base := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem (stage_measurable n) (fun x hx => by
        rw [bulkWeight, if_pos (show x.1 ∈ uvDomain from stage_native n hx)]
        exact ENNReal.ofReal_le_ofReal (hB ⟨x, hx, rfl⟩))
    _ = ENNReal.ofReal B * base (stage n) := by simp (config := {congrConsts := false})
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase

def stageMeasure (M : ℝ) (hM : 0 < M) (n : ℕ) : Measure (Stage n) :=
  (spacetimeMeasure M hM).comap Subtype.val

theorem stageMeasure_univ (M : ℝ) (hM : 0 < M) (n : ℕ) :
    stageMeasure M hM n univ = spacetimeMeasure M hM (stage n) := by
  rw [stageMeasure, comap_subtype_coe_apply (stage_measurable n)]
  simp (config := {congrConsts := false})

instance stageMeasure_finite (M : ℝ) (hM : 0 < M) (n : ℕ) :
    IsFiniteMeasure (stageMeasure M hM n) where
  measure_univ_lt_top := by rw [stageMeasure_univ]; exact stage_mass_lt_top M hM n

theorem stageMeasure_ambient_return (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (stageMeasure M hM n).map Subtype.val = (spacetimeMeasure M hM).restrict (stage n) :=
  map_comap_subtype_coe (stage_measurable n) _

def nativeStageMeasure (M : ℝ) (hM : 0 < M) (n : ℕ) : Measure FullTarget :=
  (stageMeasure M hM n).map (stageTarget n)

instance nativeStageMeasure_finite (M : ℝ) (hM : 0 < M) (n : ℕ) :
    IsFiniteMeasure (nativeStageMeasure M hM n) := Measure.isFiniteMeasure_map _ _

theorem nativeStageMeasure_mass (M : ℝ) (hM : 0 < M) (n : ℕ) :
    nativeStageMeasure M hM n univ = spacetimeMeasure M hM (stage n) := by
  rw [nativeStageMeasure, Measure.map_apply (stageTarget_continuous n).measurable
    MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using stageMeasure_univ M hM n

theorem nativeStageMeasure_ambient_return (M : ℝ) (hM : 0 < M) (n : ℕ) :
    (nativeStageMeasure M hM n).map Subtype.val =
      (spacetimeMeasure M hM).restrict (stage n) := by
  rw [nativeStageMeasure, Measure.map_map continuous_subtype_val.measurable
    (stageTarget_continuous n).measurable]
  exact stageMeasure_ambient_return M hM n

/-- Continuity from below in ENNReal, allowing infinite global mass. -/
theorem stage_mass_iSup (M : ℝ) (hM : 0 < M) :
    (⨆ n : ℕ, spacetimeMeasure M hM (stage n)) =
      spacetimeMeasure M hM productDomain := by
  rw [← stage_monotone.measure_iUnion, iUnion_stage]

theorem stage_mass_tendsto (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => spacetimeMeasure M hM (stage n)) atTop
      (𝓝 (spacetimeMeasure M hM productDomain)) := by
  simpa (config := {congrConsts := false}) only [Function.comp_def, iUnion_stage] using
    (tendsto_measure_iUnion_atTop (μ := spacetimeMeasure M hM) stage_monotone)

/-- The same actual measure return holds on every comparison set; this is
setwise monotone exhaustion, not a probability/finite-measure weak limit. -/
theorem stage_inter_mass_tendsto (M : ℝ) (hM : 0 < M) (s : Set ProductSpace) :
    Tendsto (fun n : ℕ => spacetimeMeasure M hM (s ∩ stage n)) atTop
      (𝓝 (spacetimeMeasure M hM (s ∩ productDomain))) := by
  have hm : Monotone (fun n : ℕ => s ∩ stage n) := monotone_const.inter stage_monotone
  simpa (config := {congrConsts := false}) only [Function.comp_def, ← inter_iUnion, iUnion_stage] using
    (tendsto_measure_iUnion_atTop (μ := spacetimeMeasure M hM) hm)

end SixBirdsQGGR.Continuum.C2KruskalExhaustion
end
