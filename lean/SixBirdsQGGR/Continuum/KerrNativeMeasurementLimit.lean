import SixBirdsQGGR.Continuum.KerrNativeTripleInstrument
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered

/-!
P5701, ORIGINAL V2.C2.JOINT / V2.C2.CONSUMPTION. SOURCE ONLY.
The native sampler and full-H/full-K instrument parents are accepted.
No dependency on the pending KerrNativeMixedContinuum packet is used.
The new endpoint is a ZERO-BOUNDARY-REGION primitive, not full C2 closure.
All original labels remain; a zero-weight label is rejected physically.
Root owns compilation, axiom census, repairs, integration and acceptance.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal InnerProductSpace
open scoped TensorProduct Matrix ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2KerrNativeMeasurementLimit
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeTripleInstrument

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

/-- Literal site membership, on the unchanged finite range of the raw quantizer.
No positive-weight restriction is imposed in constructing this measurable set. -/
def selectedCells (n : ℕ) (s : Set (Attached P)) : Set (Attached P) :=
  ⋃ i : Sample P n, if site P n i ∈ s then nativeCell P n i else ∅

theorem mem_selectedCells (n : ℕ) (s : Set (Attached P)) (x : Attached P) :
    x ∈ selectedCells P n s ↔
      ∃ i : Sample P n, site P n i ∈ s ∧ x ∈ nativeCell P n i := by
  simp (config := {congrConsts := false}) only [selectedCells, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hs : site P n i ∈ s
    · exact ⟨i, hs, by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩
    · simp (config := {congrConsts := false}) only [if_neg hs, notMem_empty] at hi
  · rintro ⟨i, hs, hi⟩
    exact ⟨i, by simpa (config := {congrConsts := false}) only [if_pos hs] using hi⟩

theorem selectedCells_measurable (n : ℕ) (s : Set (Attached P)) :
    MeasurableSet (selectedCells P n s) := by
  apply MeasurableSet.iUnion
  intro i
  split_ifs
  · exact nativeCell_measurable P n i
  · exact MeasurableSet.empty

theorem selectedCells_subset_stage (n : ℕ) (s : Set (Attached P)) :
    selectedCells P n s ⊆ targetStage P n := by
  intro x hx
  obtain ⟨i, _, hi⟩ := (mem_selectedCells P n s x).mp hx
  rw [← nativeCell_cover P n]
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Membership is constant on each actual raw fiber, including null fibers. -/
theorem selectedCells_on_cell (n : ℕ) (s : Set (Attached P))
    (j : Sample P n) {x : Attached P} (hx : x ∈ nativeCell P n j) :
    x ∈ selectedCells P n s ↔ site P n j ∈ s := by
  constructor
  · intro h
    obtain ⟨i, hi, hxi⟩ := (mem_selectedCells P n s x).mp h
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hxi hx
    simpa (config := {congrConsts := false}) only [hij] using hi
  · intro hs
    exact (mem_selectedCells P n s x).mpr ⟨j, hs, hx⟩

theorem selectedCells_quantized (n : ℕ) (s : Set (Attached P))
    (x : Attached P) (hx : x ∈ targetStage P n) :
    x ∈ selectedCells P n s ↔ quantizedPoint P n ⟨x,hx⟩ ∈ s := by
  have hc : x ∈ nativeCell P n (label P n ⟨x,hx⟩) :=
    ⟨⟨x,hx⟩, rfl, rfl⟩
  exact selectedCells_on_cell P n s _ hc

/-- The sole topological stability requirement is off-frontier membership.
Neither a metric distance to the whole boundary nor properness is needed. -/
theorem off_frontier_ball (s : Set (Attached P)) (x : Attached P)
    (hx : x ∉ frontier s) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → (y ∈ s ↔ x ∈ s) := by
  have hi : x ∈ interior s ∪ interior sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact hx
  rcases hi with hi | hi
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    exact ⟨r,hr,fun y hy => ⟨fun _ => interior_subset hi,
      fun _ => interior_subset (hb hy)⟩⟩
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    have hxs : x ∉ s := interior_subset hi
    exact ⟨r,hr,fun y hy => ⟨fun hs => (interior_subset (hb hy) hs).elim,
      fun hs => (hxs hs).elim⟩⟩

/-- Earned eventual sharp membership: the stage exhaustion and actual mesh
bound are paid here, rather than supplied as an approximation premise. -/
theorem selectedCells_eventually (s : Set (Attached P)) (x : Attached P)
    (hx : x ∉ frontier s) :
    ∀ᶠ n in atTop, (x ∈ selectedCells P n s ↔ x ∈ s) := by
  obtain ⟨r,hr,hball⟩ := off_frontier_ball P s x hx
  have hm : ∀ᶠ n in atTop, mesh P n / 2 < r := by
    have ht := (mesh_tendsto_zero P).div_const (2 : ℝ)
    exact (show Tendsto (fun n => mesh P n / 2) atTop (𝓝 (0 : ℝ)) by
      simpa (config := {congrConsts := false}) only [zero_div] using ht).eventually (gt_mem_nhds hr)
  filter_upwards [eventually_mem_targetStage P x, hm] with n hstage hmesh
  rw [selectedCells_quantized P n s x hstage]
  apply hball
  rw [dist_comm]
  exact (quantizedPoint_close P n ⟨x,hstage⟩).trans hmesh

theorem selectedCells_eventually_ae (s : Set (Attached P))
    (hboundary : nativeVolume P (frontier s) = 0) :
    ∀ᵐ x ∂nativeVolume P, ∀ᶠ n in atTop,
      (x ∈ selectedCells P n s ↔ x ∈ s) := by
  have hb : ∀ᵐ x ∂nativeVolume P, x ∉ frontier s := by
    simpa (config := {congrConsts := false}) only [ae_iff, not_not, Set.setOf_mem_eq] using hboundary
  exact hb.mono (fun x hx => selectedCells_eventually P s x hx)

/-- Actual native L2 dominated convergence. The dominating density is
the squared norm of THIS arbitrary L2 vector; global volume may be infinite. -/
theorem bulk_region_tendsto (s : Set (Attached P)) (hs : MeasurableSet s)
    (hboundary : nativeVolume P (frontier s) = 0) (u : Bulk P) :
    Tendsto (fun n => bulkCut P (selectedCells P n s)
      (selectedCells_measurable P n s) u) atTop (𝓝 (bulkCut P s hs u)) := by
  let d : ℕ → Attached P → ℂ := fun n x =>
    (selectedCells P n s).indicator u x - s.indicator u x
  have hd : ∀ n, AEStronglyMeasurable (d n) (nativeVolume P) := fun n =>
    ((Lp.aestronglyMeasurable u).indicator (selectedCells_measurable P n s)).sub
      ((Lp.aestronglyMeasurable u).indicator hs)
  have hfin : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂nativeVolume P) ≠ ∞ := by
    simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (Lp.memLp u).2).ne
  have hbound (n : ℕ) :
      (fun x => ‖d n x‖ₑ ^ (2 : ℝ)) ≤ᵐ[nativeVolume P]
        (fun x => ‖u x‖ₑ ^ (2 : ℝ)) := by
    apply ae_of_all
    intro x
    by_cases hn : x ∈ selectedCells P n s <;> by_cases hx : x ∈ s <;>
      simp (config := {congrConsts := false}) [d, hn, hx]
  have hlim : ∀ᵐ x ∂nativeVolume P,
      Tendsto (fun n => ‖d n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [selectedCells_eventually_ae P s hboundary] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    by_cases hxs : x ∈ s <;> simp (config := {congrConsts := false}) [d, hxs, hn]
  have hi : Tendsto (fun n => ∫⁻ x, ‖d n x‖ₑ ^ (2 : ℝ) ∂nativeVolume P)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa (config := {congrConsts := false}) only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' (fun x => ‖u x‖ₑ ^ (2 : ℝ))
        (fun n => (hd n).enorm.pow_const _) hbound hfin hlim
  have he : Tendsto (fun n => eLpNorm (d n) 2 (nativeVolume P)) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ENNReal.toReal_ofNat, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      using hi.ennrpow_const (1/2 : ℝ)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  convert he using 1
  funext n
  apply eLpNorm_congr_ae
  exact (bulkCut_ae P _ (selectedCells_measurable P n s) u).sub
    (bulkCut_ae P s hs u)

def regionCut (n : ℕ) (s : Set (Attached P)) : H P →L[ℂ] H P :=
  nativeCut P (selectedCells P n s) (selectedCells_measurable P n s)

/-- Strong on the FULL H. Both sides kill every auxiliary vector, rather
than asserting identity convergence on the full common Hilbert space. -/
theorem native_region_tendsto (s : Set (Attached P)) (hs : MeasurableSet s)
    (hboundary : nativeVolume P (frontier s) = 0) (u : H P) :
    Tendsto (fun n => regionCut P n s u) atTop (𝓝 (nativeCut P s hs u)) :=
  (bulkEmbedding P).continuous.tendsto _ |>.comp
    (bulk_region_tendsto P s hs hboundary (WithLp.ofLp u).1)

theorem native_region_auxiliary (n : ℕ) (s : Set (Attached P)) (a : Aux P) :
    regionCut P n s (WithLp.toLp 2 (0,a)) = 0 :=
  nativeCut_auxiliary P _ _ a

theorem bulk_selected_cellVector (n : ℕ) (s : Set (Attached P)) (j : Sample P n) :
    bulkCut P (selectedCells P n s) (selectedCells_measurable P n s)
      (cellVector P n j) = if site P n j ∈ s then cellVector P n j else 0 := by
  by_cases hsite : site P n j ∈ s <;> simp (config := {congrConsts := false}) only [hsite, ↓reduceIte]
  all_goals
    apply Lp.ext
    filter_upwards [bulkCut_ae P _ (selectedCells_measurable P n s) (cellVector P n j),
      cellVector_ae P n j, Lp.coeFn_zero ℂ 2 (nativeVolume P)] with x hcut hj hz
    by_cases hx : x ∈ nativeCell P n j
    · have hsx := selectedCells_on_cell P n s j hx
      by_cases hsel : x ∈ selectedCells P n s <;> simp_all (config := {congrConsts := false})
    · by_cases hsel : x ∈ selectedCells P n s <;> simp_all (config := {congrConsts := false})

/-- The mask is physical: a null-volume original label remains in the source
space and has selected amplitude zero, even when its literal site lies in s. -/
theorem regionCut_basis (n : ℕ) (s : Set (Attached P)) (j : Sample P n) :
    regionCut P n s (basis P n j) =
      if site P n j ∈ s ∧ 0 < (weight P n j).toReal then basis P n j else 0 := by
  by_cases hj : 0 < (weight P n j).toReal
  · rw [basis, if_pos hj]
    change bulkEmbedding P (bulkCut P (selectedCells P n s) (selectedCells_measurable P n s)
      (((Real.sqrt (weight P n j).toReal : ℂ)⁻¹) • cellVector P n j)) = _
    rw [map_smul, bulk_selected_cellVector]
    by_cases hs : site P n j ∈ s <;> simp (config := {congrConsts := false}) [hs, hj, basis]
  · rw [basis, if_neg hj]
    simp (config := {congrConsts := false}) [regionCut, auxiliary, nativeCut_auxiliary, hj]

def finiteMask (n : ℕ) (s : Set (Attached P)) :
    EuclideanSpace ℂ (Sample P n) →L[ℂ] EuclideanSpace ℂ (Sample P n) :=
  FiniteOperator.matrixOperator (Matrix.diagonal (fun i =>
    if site P n i ∈ s ∧ 0 < (weight P n i).toReal then (1 : ℂ) else 0))

theorem finite_mask_intertwines (n : ℕ) (s : Set (Attached P)) :
    (regionCut P n s).comp (stageIsometry P n).toContinuousLinearMap =
      (stageIsometry P n).toContinuousLinearMap.comp (finiteMask P n s) := by
  apply ContinuousLinearMap.ext
  intro c
  change regionCut P n s (stageIsometry P n c) = stageIsometry P n (finiteMask P n s c)
  rw [stageIsometry_apply,map_sum]
  simp_rw (config := {congrConsts := false}) [map_smul, regionCut_basis]
  change _ = ∑ i : Sample P n, (finiteMask P n s c) i • basis P n i
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : site P n i ∈ s ∧ 0 < (weight P n i).toReal <;>
    simp (config := {congrConsts := false}) [finiteMask, FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply,
      Matrix.mulVec_diagonal, hs]

/-- Only an encoded-subspace identity. The left side is true native reject,
which also acts on every non-code bulk fluctuation and every auxiliary tag. -/
theorem finite_reject_intertwines (n : ℕ) (s : Set (Attached P)) :
    (1-regionCut P n s).comp (stageIsometry P n).toContinuousLinearMap =
      (stageIsometry P n).toContinuousLinearMap.comp (1-finiteMask P n s) := by
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, finite_mask_intertwines]

/-! All THREE spatial factors, the same completed K, both ordered materials.
The only general helper below is the standard projection contraction estimate,
used immediately for these actual native factor cuts. -/
private theorem projection_lipschitz {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (T : F →L[ℂ] F)
    (hsa : T.adjoint = T) (hid : T.comp T = T) : LipschitzWith 1 T := by
  have hc (u : F) : ‖T u‖ ≤ ‖u‖ := by
    have he := T.apply_norm_sq_eq_inner_adjoint_left u
    rw [hsa, hid] at he
    have hcs := re_inner_le_norm (𝕜 := ℂ) (T u) u
    rw [← he] at hcs
    nlinarith [norm_nonneg (T u), norm_nonneg u]
  apply LipschitzWith.mk_one
  intro u v
  simpa (config := {congrConsts := false}) only [dist_eq_norm, ← map_sub] using hc (u-v)

variable (Mat : Type) [Fintype Mat] [DecidableEq Mat]

def fieldCut (k : Fin 3) (s : Set (Attached P)) (hs : MeasurableSet s) : Operator P Mat :=
  factorCut P Mat k (nativeCut P s hs)
    (nativeCut_adjoint P s hs) (nativeCut_self P s hs)

def fieldRegionCut (n : ℕ) (k : Fin 3) (s : Set (Attached P)) : Operator P Mat :=
  fieldCut P Mat k (selectedCells P n s) (selectedCells_measurable P n s)

theorem fieldCut_lipschitz (k : Fin 3) (s : Set (Attached P)) (hs : MeasurableSet s) :
    LipschitzWith 1 (fieldCut P Mat k s hs) :=
  projection_lipschitz _ (factorCut_adjoint P Mat k _ _ _) (factorCut_square P Mat k _ _ _)

theorem field_region_pure_tendsto (k : Fin 3) (s : Set (Attached P))
    (hs : MeasurableSet s) (hboundary : nativeVolume P (frontier s) = 0)
    (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    Tendsto (fun n => fieldRegionCut P Mat n k s (C2CompletedHilbertTensor.pure a u v w))
      atTop (𝓝 (fieldCut P Mat k s hs (C2CompletedHilbertTensor.pure a u v w))) := by
  have hu := native_region_tendsto P s hs hboundary u
  have hv := native_region_tendsto P s hs hboundary v
  have hw := native_region_tendsto P s hs hboundary w
  fin_cases k <;>
    simp (config := {congrConsts := false}) only [fieldRegionCut, fieldCut, factorCut_pure, Fin.isValue,
      ↓reduceIte, regionCut] at *
  · exact C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds hu
      tendsto_const_nhds tendsto_const_nhds
  · exact C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds tendsto_const_nhds
      hv tendsto_const_nhds
  · exact C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds hw

/-- Dense algebraic tensor return is extended using UNIFORM projection
contraction. Every completed vector is covered, not only pure tensors. -/
theorem field_region_tendsto (k : Fin 3) (s : Set (Attached P))
    (hs : MeasurableSet s) (hboundary : nativeVolume P (frontier s) = 0)
    (x : Field P Mat) :
    Tendsto (fun n => fieldRegionCut P Mat n k s x) atTop
      (𝓝 (fieldCut P Mat k s hs x)) := by
  have halg (y : C2CompletedHilbertTensor.Algebraic
      (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P)) :
      Tendsto (fun n => fieldRegionCut P Mat n k s (y : Field P Mat)) atTop
        (𝓝 (fieldCut P Mat k s hs (y : Field P Mat))) := by
    induction y using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
    | tmul ab w =>
      induction ab using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
      | tmul av v =>
        induction av using TensorProduct.induction_on with
        | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
        | tmul a u => exact field_region_pure_tendsto P Mat k s hs hboundary a u v w
        | add av bv ha hb =>
          simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add]
            using ha.add hb
      | add ab bb ha hb =>
        simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add]
          using ha.add hb
    | add y z hy hz =>
      simpa (config := {congrConsts := false}) only [UniformSpace.Completion.coe_add, map_add] using hy.add hz
  have closed_zero {F G : Type}
      [NormedAddCommGroup F] [NormedSpace ℂ F]
      [NormedAddCommGroup G] [NormedSpace ℂ G]
      (T : ℕ → F →L[ℂ] G) (hb : ∀ n y, ‖T n y‖ ≤ 2*‖y‖) :
      IsClosed {y | Tendsto (fun n => T n y) atTop (𝓝 0)} := by
    apply isClosed_of_closure_subset
    intro y hy
    change Tendsto (fun n => T n y) atTop (𝓝 (0 : G))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨z,hz,hyz⟩ := Metric.mem_closure_iff.mp hy (ε/4) (by positivity)
    have hz' := Metric.tendsto_nhds.mp hz (ε/2) (by positivity)
    filter_upwards [hz'] with n hn
    rw [dist_zero_right] at hn ⊢
    have he : T n y = T n (y-z)+T n z := by rw [map_sub]; abel
    rw [he]
    have hyz' : ‖y-z‖ < ε/4 := by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hyz
    exact (norm_add_le _ _).trans_lt (by linarith [hb n (y-z)])
  have contract {F G : Type}
      [NormedAddCommGroup F] [NormedSpace ℂ F]
      [NormedAddCommGroup G] [NormedSpace ℂ G]
      (T : F →L[ℂ] G) (hT : LipschitzWith 1 T) (y : F) : ‖T y‖ ≤ ‖y‖ := by
    simpa (config := {congrConsts := false}) only [map_zero,dist_zero_right,NNReal.coe_one,one_mul] using hT.dist_le_mul y 0
  have hc : IsClosed {y : Field P Mat | Tendsto
      (fun n => fieldRegionCut P Mat n k s y-fieldCut P Mat k s hs y) atTop (𝓝 0)} :=
    closed_zero (F := Field P Mat) (G := Field P Mat)
      (fun n => fieldRegionCut P Mat n k s-fieldCut P Mat k s hs) (by
      intro n y
      change ‖fieldRegionCut P Mat n k s y-fieldCut P Mat k s hs y‖ ≤ 2*‖y‖
      calc
        _ ≤ ‖fieldRegionCut P Mat n k s y‖+‖fieldCut P Mat k s hs y‖ := norm_sub_le _ _
        _ ≤ ‖y‖+‖y‖ := add_le_add
          (contract _ (fieldCut_lipschitz P Mat k (selectedCells P n s)
            (selectedCells_measurable P n s)) y)
          (contract _ (fieldCut_lipschitz P Mat k s hs) y)
        _ = _ := by ring)
  have hr : Tendsto (fun n => fieldRegionCut P Mat n k s x-fieldCut P Mat k s hs x)
      atTop (𝓝 0) := by
    refine UniformSpace.Completion.induction_on x hc ?_
    intro y
    simpa (config := {congrConsts := false}) only [sub_self] using (halg y).sub
      (tendsto_const_nhds (x := fieldCut P Mat k s hs (y : Field P Mat)))
  exact tendsto_sub_nhds_zero_iff.mp hr

/-- Exactly the announced family: measurable Borel native spatial regions
whose actual native-volume frontier vanishes. No target convergence field. -/
abbrev Region := {s : Set (Attached P) // MeasurableSet s ∧ nativeVolume P (frontier s) = 0}

/-- `true` selects the physical region; `false` is its true FULL-K reject.
The reject keeps all other spatial factors and all auxiliary sectors. -/
abbrev Letter := Fin 3 × (Region P × Bool)

def stageLetter (n : ℕ) (l : Letter P) : Operator P Mat :=
  if l.2.2 then fieldRegionCut P Mat n l.1 l.2.1.val
  else 1 - fieldRegionCut P Mat n l.1 l.2.1.val

def limitLetter (l : Letter P) : Operator P Mat :=
  if l.2.2 then fieldCut P Mat l.1 l.2.1.val l.2.1.property.1
  else 1 - fieldCut P Mat l.1 l.2.1.val l.2.1.property.1

theorem letter_tendsto (l : Letter P) (x : Field P Mat) :
    Tendsto (fun n => stageLetter P Mat n l x) atTop (𝓝 (limitLetter P Mat l x)) := by
  have h := field_region_tendsto P Mat l.1 l.2.1.val
    l.2.1.property.1 l.2.1.property.2 x
  cases hb : l.2.2 <;>
    simp (config := {congrConsts := false}) only [stageLetter, limitLetter, hb, Bool.false_eq_true, ↓reduceIte,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  · exact tendsto_const_nhds.sub h
  · exact h

theorem stageLetter_lipschitz (n : ℕ) (l : Letter P) :
    LipschitzWith 1 (stageLetter P Mat n l) := by
  let T := fieldRegionCut P Mat n l.1 l.2.1.val
  have hsa : T.adjoint = T := factorCut_adjoint P Mat _ _ _ _
  have hid : T.comp T = T := factorCut_square P Mat _ _ _ _
  cases hb : l.2.2
  · simp (config := {congrConsts := false}) only [stageLetter, hb, Bool.false_eq_true, ↓reduceIte]
    change LipschitzWith 1 (((1 : Operator P Mat)-T) : Field P Mat → Field P Mat)
    refine projection_lipschitz ((1 : Operator P Mat)-T) ?_ ?_
    · simp (config := {congrConsts := false}) [map_sub, ContinuousLinearMap.one_def, hsa]
    · change (1-T).comp (1-T) = 1-T
      simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id, hid]
      abel
  · simp (config := {congrConsts := false}) only [stageLetter, hb, ↓reduceIte]
    exact fieldCut_lipschitz P Mat _ _ _

/-- List order is temporal: the head acts first. No word length grows with n. -/
def stageWord (n : ℕ) (w : List (Letter P)) : Operator P Mat :=
  w.foldl (fun A l => (stageLetter P Mat n l).comp A) 1

def limitWord (w : List (Letter P)) : Operator P Mat :=
  w.foldl (fun A l => (limitLetter P Mat l).comp A) 1

theorem coarse_word_tendsto (w : List (Letter P)) (x : Field P Mat) :
    Tendsto (fun n => stageWord P Mat n w x) atTop (𝓝 (limitWord P Mat w x)) := by
  have fold_step {A B : Type} (f : A → B → A) (a : A) (v : List B) (b : B) :
      (v++[b]).foldl f a = f (v.foldl f a) b := by
    rw [List.foldl_append]
    rfl
  induction w using List.reverseRecOn with
  | nil => exact tendsto_const_nhds
  | @append_singleton w l ih =>
    have h := letter_tendsto P Mat l (limitWord P Mat w x)
    have he : Tendsto (fun n => dist
        (stageLetter P Mat n l (stageWord P Mat n w x))
        (stageLetter P Mat n l (limitWord P Mat w x))) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg)
        (fun n => ((stageLetter_lipschitz P Mat n l).dist_le_mul _ _).trans_eq (one_mul _))
      exact (tendsto_iff_dist_tendsto_zero.mp ih)
    have ht : Tendsto (fun n => stageLetter P Mat n l (stageWord P Mat n w x)) atTop
        (𝓝 (limitLetter P Mat l (limitWord P Mat w x))) :=
      h.congr_dist (f₂ := fun n => stageLetter P Mat n l (stageWord P Mat n w x))
        (he.congr (fun n => dist_comm
          (stageLetter P Mat n l (stageWord P Mat n w x))
          (stageLetter P Mat n l (limitWord P Mat w x))))
    have hs (n : ℕ) : stageWord P Mat n (w++[l]) =
        (stageLetter P Mat n l).comp (stageWord P Mat n w) := fold_step _ _ w l
    have hl : limitWord P Mat (w++[l]) =
        (limitLetter P Mat l).comp (limitWord P Mat w) := fold_step _ _ w l
    have hsx (n : ℕ) : stageWord P Mat n (w++[l]) x =
        stageLetter P Mat n l (stageWord P Mat n w x) :=
      congrArg (fun A : Operator P Mat => A x) (hs n)
    have hlx : limitWord P Mat (w++[l]) x =
        limitLetter P Mat l (limitWord P Mat w x) :=
      congrArg (fun A : Operator P Mat => A x) hl
    rw [hlx]
    exact ht.congr (fun n => (hsx n).symm)

/-- Original all-label source mask in each of the THREE spatial positions. -/
def positionAt (k : Fin 3) (n : ℕ) (r : Source P Mat n) : Sample P n :=
  if k=0 then r.2.1 else if k=1 then r.2.2.1 else r.2.2.2

def sourceSelected (n : ℕ) (k : Fin 3) (s : Set (Attached P)) (r : Source P Mat n) : Prop :=
  site P n (positionAt P Mat k n r) ∈ s ∧
    0 < (weight P n (positionAt P Mat k n r)).toReal

theorem field_region_column (n : ℕ) (k : Fin 3) (s : Set (Attached P))
    (r : Source P Mat n) :
    fieldRegionCut P Mat n k s (fieldColumn P Mat n r) =
      if sourceSelected P Mat n k s r then fieldColumn P Mat n r else 0 := by
  have pure_zeros {A B C D : Type}
      [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      [NormedAddCommGroup C] [InnerProductSpace ℂ C]
      [NormedAddCommGroup D] [InnerProductSpace ℂ D]
      (a : A) (b : B) (c : C) (d : D) :
      C2CompletedHilbertTensor.pure a (0 : B) c d = 0 ∧
      C2CompletedHilbertTensor.pure a b (0 : C) d = 0 ∧
      C2CompletedHilbertTensor.pure a b c (0 : D) = 0 := by
    constructor
    · simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero]
    constructor
    · simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero]
    · simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero]
  have hz := pure_zeros (EuclideanSpace.single r.1 (1 : ℂ))
    (basis P n r.2.1) (basis P n r.2.2.1) (basis P n r.2.2.2)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp (config := {congrConsts := false}) only [fieldColumn_actual]
  fin_cases k <;>
    simp (config := {congrConsts := false}) only [fieldRegionCut,fieldCut,factorCut_pure,h10,h20,h21,if_true,if_false]
  all_goals
    change C2CompletedHilbertTensor.pure _ _ _ _ = _
    rw [show nativeCut P (selectedCells P n s) (selectedCells_measurable P n s) =
      regionCut P n s from rfl,regionCut_basis]
    unfold sourceSelected positionAt
    split_ifs <;> first | contradiction | rfl | exact hz.1 | exact hz.2.1 | exact hz.2.2

def sourceLetter (n : ℕ) (l : Letter P) :
    EuclideanSpace ℂ (Source P Mat n) →L[ℂ] EuclideanSpace ℂ (Source P Mat n) :=
  FiniteOperator.matrixOperator (Matrix.diagonal (fun r =>
    if (sourceSelected P Mat n l.1 l.2.1.val r ↔ l.2.2 = true) then (1 : ℂ) else 0))

theorem original_letter_intertwines (n : ℕ) (l : Letter P) :
    (stageLetter P Mat n l).comp (fieldIsometry P Mat n).toContinuousLinearMap =
      (fieldIsometry P Mat n).toContinuousLinearMap.comp (sourceLetter P Mat n l) := by
  have hcol (r : Source P Mat n) :
      stageLetter P Mat n l (fieldColumn P Mat n r) =
        if (sourceSelected P Mat n l.1 l.2.1.val r ↔ l.2.2 = true)
          then fieldColumn P Mat n r else 0 := by
    cases hb : l.2.2 <;> by_cases hs : sourceSelected P Mat n l.1 l.2.1.val r <;>
      simp (config := {congrConsts := false}) [stageLetter, hb, field_region_column, hs]
  apply ContinuousLinearMap.ext
  intro c
  change stageLetter P Mat n l (∑ r : Source P Mat n, c r • fieldColumn P Mat n r) = _
  rw [map_sum]
  simp_rw (config := {congrConsts := false}) [map_smul, hcol]
  change _ = ∑ r : Source P Mat n, (sourceLetter P Mat n l c) r • fieldColumn P Mat n r
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hs : sourceSelected P Mat n l.1 l.2.1.val r ↔ l.2.2 = true <;>
    simp (config := {congrConsts := false}) [sourceLetter, FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply,
      Matrix.mulVec_diagonal, hs]

def sourceWord (n : ℕ) (w : List (Letter P)) :
    EuclideanSpace ℂ (Source P Mat n) →L[ℂ] EuclideanSpace ℂ (Source P Mat n) :=
  w.foldl (fun A l => (sourceLetter P Mat n l).comp A) 1

theorem original_word_intertwines (n : ℕ) (w : List (Letter P)) :
    (stageWord P Mat n w).comp (fieldIsometry P Mat n).toContinuousLinearMap =
      (fieldIsometry P Mat n).toContinuousLinearMap.comp (sourceWord P Mat n w) := by
  have fold_step {A B : Type} (f : A → B → A) (a : A) (v : List B) (b : B) :
      (v++[b]).foldl f a = f (v.foldl f a) b := by
    rw [List.foldl_append]
    rfl
  induction w using List.reverseRecOn with
  | nil => simp (config := {congrConsts := false}) [stageWord, sourceWord, ContinuousLinearMap.one_def]
  | @append_singleton w l ih =>
    have hs : stageWord P Mat n (w++[l]) =
        (stageLetter P Mat n l).comp (stageWord P Mat n w) := fold_step _ _ w l
    have ht : sourceWord P Mat n (w++[l]) =
        (sourceLetter P Mat n l).comp (sourceWord P Mat n w) := fold_step _ _ w l
    rw [hs,ht,ContinuousLinearMap.comp_assoc,ih,←ContinuousLinearMap.comp_assoc,
      original_letter_intertwines,ContinuousLinearMap.comp_assoc]

/-- Every fixed finite coarse word returns its actual amplitude and Born
norm readout. This includes zero-probability leaves without normalization. -/
theorem coarse_word_born_tendsto (w : List (Letter P)) (x : Field P Mat) :
    Tendsto (fun n => ‖stageWord P Mat n w x‖ ^ 2) atTop
      (𝓝 (‖limitWord P Mat w x‖ ^ 2)) :=
  ((coarse_word_tendsto P Mat w x).norm).pow 2

theorem coarse_word_readout_tendsto (w : List (Letter P)) (x : Field P Mat)
    (A : Operator P Mat) :
    Tendsto (fun n => inner ℂ (stageWord P Mat n w x) (A (stageWord P Mat n w x)))
      atTop (𝓝 (inner ℂ (limitWord P Mat w x) (A (limitWord P Mat w x)))) := by
  have h := coarse_word_tendsto P Mat w x
  exact h.inner (A.continuous.tendsto _ |>.comp h)

/-- A rectangular three-position accept is a fixed three-letter word. Its
single reject is the complement of the WHOLE accept, keeping all auxiliary
axes and off-region configurations, as in the full native triple instrument. -/
def rectangleWord (s : Fin 3 → Region P) : List (Letter P) :=
  [(0,s 0,true), (1,s 1,true), (2,s 2,true)]

def rectangleStage (n : ℕ) (s : Fin 3 → Region P) : Operator P Mat :=
  stageWord P Mat n (rectangleWord P s)

def rectangleLimit (s : Fin 3 → Region P) : Operator P Mat :=
  limitWord P Mat (rectangleWord P s)

theorem rectangle_tendsto (s : Fin 3 → Region P) (x : Field P Mat) :
    Tendsto (fun n => rectangleStage P Mat n s x) atTop (𝓝 (rectangleLimit P Mat s x)) :=
  coarse_word_tendsto P Mat (rectangleWord P s) x

theorem rectangle_reject_tendsto (s : Fin 3 → Region P) (x : Field P Mat) :
    Tendsto (fun n => (1-rectangleStage P Mat n s) x) atTop
      (𝓝 ((1-rectangleLimit P Mat s) x)) :=
  tendsto_const_nhds.sub (rectangle_tendsto P Mat s x)

/-- Exact comparison with the accepted ORIGINAL triple-report classifier:
coarsen its `some q` outcomes by all three literal site predicates. -/
theorem original_rectangle_classifier (n : ℕ) (s : Fin 3 → Region P)
    (r : Source P Mat n) :
    (sourceSelected P Mat n 0 (s 0).val r ∧
      sourceSelected P Mat n 1 (s 1).val r ∧
      sourceSelected P Mat n 2 (s 2).val r) ↔
    ∃ q : Position P n, bulkSourceLabel P Mat n r = some q ∧
      site P n q.1 ∈ (s 0).val ∧ site P n q.2.1 ∈ (s 1).val ∧
      site P n q.2.2 ∈ (s 2).val := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp (config := {congrConsts := false}) only [sourceSelected,positionAt,h10,h20,h21,if_true,if_false]
  constructor
  · rintro ⟨⟨h0,p0⟩,⟨h1,p1⟩,⟨h2,p2⟩⟩
    refine ⟨r.2, ?_, h0, h1, h2⟩
    simp (config := {congrConsts := false}) [bulkSourceLabel, p0, p1, p2]
  · rintro ⟨q,hq,h0,h1,h2⟩
    unfold bulkSourceLabel at hq
    split_ifs at hq with hp
    · have hqr : r.2 = q := Option.some.inj hq
      subst q
      exact ⟨⟨h0,hp.1⟩,⟨h1,hp.2.1⟩,⟨h2,hp.2.2⟩⟩

theorem original_rectangle_mask (n : ℕ) (s : Fin 3 → Region P)
    (r : Source P Mat n) :
    rectangleStage P Mat n s (fieldColumn P Mat n r) =
      if (sourceSelected P Mat n 0 (s 0).val r ∧
          sourceSelected P Mat n 1 (s 1).val r ∧
          sourceSelected P Mat n 2 (s 2).val r)
      then fieldColumn P Mat n r else 0 := by
  by_cases h0 : sourceSelected P Mat n 0 (s 0).val r <;>
    by_cases h1 : sourceSelected P Mat n 1 (s 1).val r <;>
    by_cases h2 : sourceSelected P Mat n 2 (s 2).val r <;>
    simp (config := {congrConsts := false}) [rectangleStage, rectangleWord, stageWord, stageLetter,
      ContinuousLinearMap.one_def, field_region_column, h0, h1, h2]

/-- A concrete control: arbitrarily close approximants approach a frontier
point from outside a closed region and NEVER have its sharp membership.
This is an example on ℝ, not a universal impossibility claim about Kerr grids. -/
theorem sharp_boundary_control :
    Tendsto (fun n : ℕ => -(1 / ((n : ℝ)+1))) atTop (𝓝 (0 : ℝ)) ∧
      (0 : ℝ) ∈ frontier (Ici 0) ∧
      ∀ n : ℕ, -(1 / ((n : ℝ)+1)) ∉ Ici (0 : ℝ) ∧ (0 : ℝ) ∈ Ici 0 := by
  refine ⟨?_, by simp (config := {congrConsts := false}) [frontier_Ici], ?_⟩
  · simpa (config := {congrConsts := false}) only [neg_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  · intro n
    have hp : 0 < (1 : ℝ) / ((n : ℝ)+1) := by positivity
    constructor
    · change ¬ (0 : ℝ) ≤ -(1 / ((n : ℝ)+1))
      exact not_le.mpr (neg_neg_of_pos hp)
    · change (0 : ℝ) ≤ 0
      exact le_rfl

end SixBirdsQGGR.Continuum.C2KerrNativeMeasurementLimit
end
