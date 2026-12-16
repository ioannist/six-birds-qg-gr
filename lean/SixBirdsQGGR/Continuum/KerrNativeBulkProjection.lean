import SixBirdsQGGR.Continuum.KerrNativeCellQuantum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.Thickening

/-!
P5686, original V2.C2.JOINT / V2.C2.CONSUMPTION. SOURCE HANDOFF ONLY.
One particle, the unchanged full native carrier and all original sigma-stage
auxiliary axes. The strong limit is the BULK projection. No physical instrument
admission, tensor/trace-class limit, dynamics or original C2 completion is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal CompactlySupported
open scoped InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2KerrNativeBulkProjection
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

/-- The hypotheses come from the native atlas/volume construction, not a
properness or global finite-mass assumption. -/
instance nativeVolume_regular : (nativeVolume P).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (nativeVolume P)

/-- A distance cutoff with genuinely compact support in an arbitrary prescribed
open neighborhood. Compactness is supplied by local compactness, not by metric
closed balls being compact. -/
theorem compact_lipschitz_cutoff {K U : Set (Attached P)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (b : Attached P → ℝ) (L : ℝ≥0), LipschitzWith L b ∧
      HasCompactSupport b ∧ (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      (∀ x ∈ K, b x = 1) ∧ Function.support b ⊆ U := by
  by_cases hne : K.Nonempty
  · obtain ⟨C,hC,hKC⟩ := exists_compact_superset hK
    obtain ⟨r,hr,hs⟩ := hK.exists_cthickening_subset_open
      (hU.inter isOpen_interior) (subset_inter hKU hKC)
    let a : Attached P → ℝ := fun x => 1 - infDist x K / r
    have ha : LipschitzWith (Real.toNNReal r⁻¹) a := by
      apply LipschitzWith.of_dist_le'
      intro x y
      have hd := (lipschitz_infDist_pt K).dist_le_mul x y
      rw [NNReal.coe_one,one_mul,Real.dist_eq] at hd
      rw [Real.dist_eq]
      change |(1-infDist x K/r)-(1-infDist y K/r)| ≤ r⁻¹ * dist x y
      rw [show (1-infDist x K/r)-(1-infDist y K/r) =
        -(infDist x K-infDist y K)/r by ring,abs_div,abs_neg,abs_of_pos hr]
      simpa (config := {congrConsts := false}) only [div_eq_mul_inv,mul_comm] using
        div_le_div_of_nonneg_right hd hr.le
    let b : Attached P → ℝ := fun x => max 0 (a x)
    have hb : LipschitzWith (Real.toNNReal r⁻¹) b := ha.const_max 0
    have hbU : Function.support b ⊆ U ∩ interior C := by
      intro x hx
      have hp : 0 < 1-infDist x K/r := by
        have hz : max 0 (1-infDist x K/r) ≠ 0 := hx
        exact lt_of_not_ge (fun h => hz (max_eq_left h))
      have hd : infDist x K < r := by
        have : infDist x K/r < 1 := by linarith
        exact (div_lt_one hr).mp this
      exact hs (thickening_subset_cthickening r K
        ((mem_thickening_iff_infDist_lt hne).mpr hd))
    refine ⟨b,Real.toNNReal r⁻¹,hb,?_,?_,?_,hbU.trans inter_subset_left⟩
    · apply HasCompactSupport.intro hC
      intro x hx
      by_contra hn
      exact hx (interior_subset (hbU hn).2)
    · intro x
      refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
      dsimp [a]
      have : 0 ≤ infDist x K/r := div_nonneg infDist_nonneg hr.le
      linarith
    · intro x hx
      simp (config := {congrConsts := false}) only [b,a,infDist_zero_of_mem hx,zero_div,sub_zero,max_eq_right zero_le_one]
  · refine ⟨0,0,LipschitzWith.const 0,?_,?_,?_,?_⟩
    · exact HasCompactSupport.zero
    · intro x; simp (config := {congrConsts := false})
    · intro x hx; exact (hne ⟨x,hx⟩).elim
    · simp (config := {congrConsts := false})

theorem real_profile_mul_lipschitz {b : Attached P → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) (c : ℂ) :
    LipschitzWith (L * ‖c‖₊) (fun x => b x • c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← sub_smul,norm_smul,NNReal.coe_mul,coe_nnnorm]
  have hd := hb.dist_le_mul x y
  rw [Real.dist_eq] at hd
  simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right hd (norm_nonneg c)

/-- The characteristic-function step of density. Inner compact and outer open
regularity are used at their actual finite-measure hypotheses. -/
theorem exists_lipschitz_indicator (c : ℂ) {t : Set (Attached P)}
    (ht : MeasurableSet t) (hmt : nativeVolume P t < ∞)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Attached P → ℂ, eLpNorm (g-t.indicator (fun _ => c)) 2 (nativeVolume P) ≤ ε ∧
      HasCompactSupport g ∧ (∃ L : ℝ≥0,LipschitzWith L g) ∧ MemLp g 2 (nativeVolume P) := by
  obtain ⟨δ,hδpos,hδ⟩ := exists_Lp_half ℂ (nativeVolume P) 2 hε
  obtain ⟨η,hηpos,hη⟩ : ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set (Attached P),
      nativeVolume P s ≤ η →
        eLpNorm (s.indicator (fun _ => c)) 2 (nativeVolume P) ≤ δ :=
    exists_eLpNorm_indicator_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) c hδpos.ne'
  have hηpos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hηpos
  obtain ⟨K,hKt,hK,hKclosed,hsmall⟩ :=
    ht.exists_isCompact_isClosed_diff_lt hmt.ne hηpos'.ne'
  have hmK : nativeVolume P K < ∞ := (measure_mono hKt).trans_lt hmt
  obtain ⟨V,hKV,hV,hmV,hVK⟩ :=
    hKclosed.measurableSet.exists_isOpen_diff_lt hmK.ne hηpos'.ne'
  obtain ⟨b,L,hb,hbcs,hbrange,hbK,hbV⟩ := compact_lipschitz_cutoff P hK hV hKV
  let g : Attached P → ℂ := fun x => b x • c
  have hg : LipschitzWith (L*‖c‖₊) g := real_profile_mul_lipschitz P hb c
  have hgcs : HasCompactSupport g := hbcs.smul_right
  let G : C_c(Attached P,ℂ) := ⟨⟨g,hg.continuous⟩,hgcs⟩
  have hgmem : MemLp g 2 (nativeVolume P) := profile_memLp P G
  have hbound : ∀ x, ‖g x-K.indicator (fun _ => c) x‖ ≤
      ‖(V\K).indicator (fun _ => c) x‖ := by
    intro x
    by_cases hxK : x ∈ K
    · simp (config := {congrConsts := false}) [g,hxK,hbK x hxK]
    · by_cases hxV : x ∈ V
      · simp (config := {congrConsts := false}) only [hxK,not_false_eq_true,indicator_of_notMem,sub_zero,
          mem_diff,hxV,and_true,indicator_of_mem,g,norm_smul,
          Real.norm_eq_abs,abs_of_nonneg (hbrange x).1]
        exact mul_le_of_le_one_left (norm_nonneg c) (hbrange x).2
      · have hbzero : b x = 0 := by
          by_contra hn
          exact hxV (hbV hn)
        simp (config := {congrConsts := false}) [g,hxK,hxV,hbzero]
  have I2 : eLpNorm (g-K.indicator (fun _ => c)) 2 (nativeVolume P) ≤ δ :=
    (eLpNorm_mono hbound).trans (hη _ hVK.le)
  have I1 : eLpNorm (K.indicator (fun _ => c)-t.indicator (fun _ => c))
      2 (nativeVolume P) ≤ δ := by
    rw [← eLpNorm_neg,neg_sub,← indicator_diff hKt]
    exact hη _ hsmall.le
  refine ⟨g,?_,hgcs,⟨_,hg⟩,hgmem⟩
  convert (hδ _ _
    (hgmem.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hKclosed.measurableSet))
    ((aestronglyMeasurable_const.indicator hKclosed.measurableSet).sub
      (aestronglyMeasurable_const.indicator ht)) I2 I1).le using 2
  simp (config := {congrConsts := false}) only [sub_add_sub_cancel]

/-- Genuine arbitrary native complex L2 approximation by globally Lipschitz,
compactly supported profiles. There is no arbitrary-vector site evaluation. -/
theorem native_lipschitz_eLpNorm_dense {f : Attached P → ℂ}
    (hf : MemLp f 2 (nativeVolume P)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Attached P → ℂ, eLpNorm (f-g) 2 (nativeVolume P) ≤ ε ∧
      HasCompactSupport g ∧ (∃ L : ℝ≥0,LipschitzWith L g) ∧ MemLp g 2 (nativeVolume P) := by
  apply hf.induction_dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun g => HasCompactSupport g ∧ (∃ L : ℝ≥0,LipschitzWith L g) ∧
      MemLp g 2 (nativeVolume P)) _ _ _ hε
  · intro c t ht hmt ε hε
    exact exists_lipschitz_indicator P c ht hmt hε
  · rintro f g ⟨hfcs,⟨L,hfL⟩,hfmem⟩ ⟨hgcs,⟨M,hgM⟩,hgmem⟩
    exact ⟨hfcs.add hgcs,⟨L+M,hfL.add hgM⟩,hfmem.add hgmem⟩
  · rintro f ⟨_,_,hfmem⟩
    exact hfmem.aestronglyMeasurable

def profileSet : Set (Bulk P) :=
  {u | ∃ (f : C_c(Attached P,ℂ)) (L : ℝ≥0), LipschitzWith L f ∧ targetVector P f=u}

theorem native_lipschitz_norm_approx (u : Bulk P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C_c(Attached P,ℂ)) (L : ℝ≥0), LipschitzWith L f ∧
      ‖u-targetVector P f‖ < ε := by
  obtain ⟨g,hg,hgcs,⟨L,hgL⟩,_⟩ := native_lipschitz_eLpNorm_dense P
    (Lp.memLp u) (ε := ENNReal.ofReal (ε/2)) (by positivity)
  let G : C_c(Attached P,ℂ) := ⟨⟨g,hgL.continuous⟩,hgcs⟩
  refine ⟨G,L,hgL,?_⟩
  have he : eLpNorm (u-targetVector P G) 2 (nativeVolume P) =
      eLpNorm ((u : Attached P → ℂ)-g) 2 (nativeVolume P) := by
    apply eLpNorm_congr_ae
    exact (Lp.coeFn_sub u (targetVector P G)).trans
      ((targetVector_ae P G).mono (fun x hx => by
        change (u : Attached P → ℂ) x-(targetVector P G : Attached P → ℂ) x =
          (u : Attached P → ℂ) x-g x
        rw [hx]
        rfl))
  rw [Lp.norm_def,he]
  exact (ENNReal.toReal_mono (by simp) hg).trans_lt (by
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/2)]
    linarith)

theorem native_lipschitz_dense : Dense (profileSet P) := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨f,L,hf,he⟩ := native_lipschitz_norm_approx P u hε
  refine ⟨targetVector P f,?_,⟨f,L,hf,rfl⟩⟩
  simpa (config := {congrConsts := false}) only [mem_ball,dist_eq_norm,norm_sub_rev] using he

/-- The literal source-code projector, not multiplication by the union of cells. -/
def Q (n : ℕ) : H P →L[ℂ] H P := FiniteOperator.code (stageIsometry P n)

theorem Q_is_J_adjoint (n : ℕ) : Q P n =
    (stageIsometry P n).toContinuousLinearMap.comp
      (stageIsometry P n).toContinuousLinearMap.adjoint := by
  ext u
  simp (config := {congrConsts := false}) [Q,FiniteOperator.code,FiniteOperator.lift,FiniteOperator.matrixOperator]

theorem Q_selfadjoint (n : ℕ) : (Q P n).adjoint=Q P n :=
  FiniteOperator.code_adjoint _

theorem Q_idempotent (n : ℕ) : (Q P n).comp (Q P n)=Q P n :=
  FiniteOperator.code_square _

theorem Q_fixed_code (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    Q P n (stageIsometry P n c)=stageIsometry P n c :=
  FiniteOperator.code_intertwines _ _

theorem Q_contractive (n : ℕ) (u : H P) : ‖Q P n u‖ ≤ ‖u‖ := by
  have he := (Q P n).apply_norm_sq_eq_inner_adjoint_left u
  rw [Q_selfadjoint,Q_idempotent] at he
  have hcs := re_inner_le_norm (𝕜 := ℂ) (Q P n u) u
  rw [←he] at hcs
  nlinarith [norm_nonneg (Q P n u),norm_nonneg u]

theorem Q_lipschitz (n : ℕ) : LipschitzWith 1 (Q P n) := by
  apply LipschitzWith.mk_one
  intro u v
  simpa (config := {congrConsts := false}) only [dist_eq_norm,← map_sub] using Q_contractive P n (u-v)

theorem adjoint_coefficient (n : ℕ) (u : H P) (i : Sample P n) :
    ((stageIsometry P n).toContinuousLinearMap.adjoint u) i =
      inner ℂ (basis P n i) u := by
  have he := ContinuousLinearMap.adjoint_inner_right
    (stageIsometry P n).toContinuousLinearMap (EuclideanSpace.single i 1) u
  simpa (config := {congrConsts := false}) only [LinearIsometry.coe_toContinuousLinearMap,stageIsometry_single,
    EuclideanSpace.inner_single_left,map_one,one_mul] using he

theorem Q_expansion (n : ℕ) (u : H P) :
    Q P n u=∑ i : Sample P n,inner ℂ (basis P n i) u • basis P n i := by
  rw [Q_is_J_adjoint]
  change stageIsometry P n ((stageIsometry P n).toContinuousLinearMap.adjoint u)=_
  rw [stageIsometry_apply]
  simp (config := {congrConsts := false}) only [adjoint_coefficient]

theorem Q_profile_error (n : ℕ) (f : C_c(Attached P,ℂ)) :
    ‖Q P n (bulkEmbedding P (targetVector P f))-bulkEmbedding P (targetVector P f)‖ ≤
      2*‖sampleVector P n f-targetVector P f‖ := by
  let x := bulkEmbedding P (targetVector P f)
  let y := bulkEmbedding P (sampleVector P n f)
  have hy : Q P n y=y := by
    change Q P n (bulkEmbedding P (sampleVector P n f)) = bulkEmbedding P (sampleVector P n f)
    rw [←finite_event_return]
    exact Q_fixed_code P n _
  have h := norm_add_le (Q P n (x-y)) (y-x)
  have hd := Q_contractive P n (x-y)
  have he : Q P n (x-y)+(y-x)=Q P n x-x := by rw [map_sub,hy]; abel
  rw [he] at h
  have hn : ‖x-y‖=‖sampleVector P n f-targetVector P f‖ := by
    dsimp [x,y]
    rw [←map_sub,(bulkEmbedding P).norm_map,norm_sub_rev]
  rw [norm_sub_rev y x,hn] at h
  rw [hn] at hd
  change ‖Q P n x-x‖ ≤ 2*‖sampleVector P n f-targetVector P f‖
  linarith

theorem Q_profile_tendsto (f : C_c(Attached P,ℂ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) :
    Tendsto (fun n => Q P n (bulkEmbedding P (targetVector P f))) atTop
      (𝓝 (bulkEmbedding P (targetVector P f))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => Q_profile_error P n f)
  have he : Tendsto (fun n => ‖sampleVector P n f-targetVector P f‖) atTop (𝓝 (0 : ℝ)) := by
    have h := (sampleVector_tendsto P f L hf).sub
      (tendsto_const_nhds (x := targetVector P f))
    simpa only [sub_self,norm_zero] using h.norm
  simpa only [mul_zero] using he.const_mul 2

/-- Every native L2 vector, with no representative evaluated at sample sites. -/
theorem Q_bulk_tendsto (u : Bulk P) :
    Tendsto (fun n => Q P n (bulkEmbedding P u)) atTop (𝓝 (bulkEmbedding P u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f,L,hf,hu⟩ := native_lipschitz_norm_approx P u (by positivity : 0 < ε/4)
  have hlim := (Metric.tendsto_nhds.mp (Q_profile_tendsto P f L hf))
    (ε/2) (by positivity)
  filter_upwards [hlim] with n hn
  let x := bulkEmbedding P u
  let y := bulkEmbedding P (targetVector P f)
  have hxy : dist x y < ε/4 := by
    simpa (config := {congrConsts := false}) only [x,y,dist_eq_norm,←map_sub,(bulkEmbedding P).norm_map] using hu
  calc
    dist (Q P n x) x ≤ dist (Q P n x) (Q P n y)+dist (Q P n y) x := dist_triangle _ _ _
    _ ≤ dist x y+(dist (Q P n y) y+dist y x) :=
      add_le_add ((Q_lipschitz P n).dist_le_mul x y |>.trans_eq (one_mul _))
        (dist_triangle _ _ _)
    _ < ε := by
      rw [dist_comm y x]
      change dist (Q P n y) y < ε/2 at hn
      linarith

def bulkAverage (n : ℕ) : Bulk P →L[ℂ] Bulk P :=
  (WithLp.fstL 2 ℂ (Bulk P) (Aux P)).comp
    ((Q P n).comp (bulkEmbedding P).toContinuousLinearMap)

theorem Q_bulk_aux_zero (n : ℕ) (u : Bulk P) :
    (WithLp.ofLp (Q P n (bulkEmbedding P u))).2=0 := by
  change (WithLp.sndL 2 ℂ (Bulk P) (Aux P)) (Q P n (bulkEmbedding P u))=0
  rw [Q_expansion,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul]
  by_cases hp : 0 < (weight P n i).toReal
  · simp (config := {congrConsts := false}) [basis,hp,bulkEmbedding]
  · rw [basis,if_neg hp,auxiliary_bulk_inner]
    exact zero_smul _ _

theorem Q_bulk_return (n : ℕ) (u : Bulk P) :
    Q P n (bulkEmbedding P u)=bulkEmbedding P (bulkAverage P n u) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · exact Q_bulk_aux_zero P n u

theorem bulkAverage_idempotent (n : ℕ) :
    (bulkAverage P n).comp (bulkAverage P n)=bulkAverage P n := by
  apply ContinuousLinearMap.ext
  intro u
  apply (bulkEmbedding P).injective
  simp only [ContinuousLinearMap.comp_apply,←Q_bulk_return]
  exact congrArg (fun T : H P →L[ℂ] H P => T (bulkEmbedding P u)) (Q_idempotent P n)

theorem bulkAverage_inner (n : ℕ) (u v : Bulk P) :
    inner ℂ (bulkAverage P n u) v=inner ℂ u (bulkAverage P n v) := by
  calc
    _ = inner ℂ (bulkEmbedding P (bulkAverage P n u)) (bulkEmbedding P v) :=
      ((bulkEmbedding P).inner_map_map _ _).symm
    _ = inner ℂ (Q P n (bulkEmbedding P u)) (bulkEmbedding P v) := by rw [Q_bulk_return]
    _ = inner ℂ (bulkEmbedding P u) (Q P n (bulkEmbedding P v)) := by
      rw [←ContinuousLinearMap.adjoint_inner_right,Q_selfadjoint]
    _ = _ := by rw [Q_bulk_return,(bulkEmbedding P).inner_map_map]

theorem bulkAverage_contractive (n : ℕ) (u : Bulk P) :
    ‖bulkAverage P n u‖ ≤ ‖u‖ := by
  have h := Q_contractive P n (bulkEmbedding P u)
  rw [Q_bulk_return] at h
  simpa only [(bulkEmbedding P).norm_map] using h

theorem bulkAverage_tendsto (u : Bulk P) :
    Tendsto (fun n => bulkAverage P n u) atTop (𝓝 u) := by
  have h := (WithLp.fstL 2 ℂ (Bulk P) (Aux P)).continuous.tendsto
    (bulkEmbedding P u) |>.comp (Q_bulk_tendsto P u)
  exact h

/-- This is an intrinsic L2 cell pairing (an integral), never point sampling of u. -/
theorem cell_pairing_integral (n : ℕ) (i : Sample P n) (u : Bulk P) :
    inner ℂ (cellVector P n i) u=∫ x in nativeCell P n i,u x ∂nativeVolume P := by
  rw [MeasureTheory.L2.inner_def,←integral_indicator (nativeCell_measurable P n i)]
  apply integral_congr_ae
  filter_upwards [cellVector_ae P n i] with x hx
  rw [hx]
  by_cases hi : x ∈ nativeCell P n i <;> simp (config := {congrConsts := false}) [hi]

/-- Zero-volume original labels are retained. Their BULK average coefficient
is zero, whereas their source-code column is the original auxiliary axis. -/
def cellMean (n : ℕ) (i : Sample P n) (u : Bulk P) : ℂ :=
  if 0 < (weight P n i).toReal then
    ((weight P n i).toReal : ℂ)⁻¹ *
      ∫ x in nativeCell P n i,u x ∂nativeVolume P
  else 0

theorem bulkAverage_cell_means (n : ℕ) (u : Bulk P) :
    bulkAverage P n u=∑ i : Sample P n,cellMean P n i u • cellVector P n i := by
  change (WithLp.fstL 2 ℂ (Bulk P) (Aux P)) (Q P n (bulkEmbedding P u))=_
  rw [Q_expansion,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  by_cases hp : 0 < (weight P n i).toReal
  · rw [basis,if_pos hp,(bulkEmbedding P).inner_map_map,inner_smul_left]
    change (conj ((Real.sqrt (weight P n i).toReal : ℂ)⁻¹) *
      inner ℂ (cellVector P n i) u) •
        (((Real.sqrt (weight P n i).toReal : ℂ)⁻¹) • cellVector P n i)=_
    rw [smul_smul,map_inv₀,Complex.conj_ofReal,cell_pairing_integral]
    have hs : (Real.sqrt (weight P n i).toReal : ℂ)^2=
        ((weight P n i).toReal : ℂ) := by
      exact_mod_cast Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (weight P n i).toReal)
    have hinv : (Real.sqrt (weight P n i).toReal : ℂ)⁻¹ *
        (Real.sqrt (weight P n i).toReal : ℂ)⁻¹ = ((weight P n i).toReal : ℂ)⁻¹ := by
      rw [←hs]
      simp (config := {congrConsts := false}) only [pow_two,mul_inv_rev]
    unfold cellMean
    rw [if_pos hp]
    congr 1
    rw [mul_right_comm,hinv]
  · rw [basis,if_neg hp,auxiliary_bulk_inner]
    simp only [zero_smul,cellMean,if_neg hp]

/-- The averaging output has the literal piecewise-constant native L2
representative, with intrinsic cell integrals of the a.e. input vector. -/
theorem bulkAverage_ae (n : ℕ) (u : Bulk P) :
    bulkAverage P n u =ᵐ[nativeVolume P] (fun x =>
      ∑ i : Sample P n,cellMean P n i u *
        (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x) := by
  rw [bulkAverage_cell_means]
  have h (s : Finset (Sample P n)) :
      (∑ i ∈ s,cellMean P n i u • cellVector P n i : Bulk P) =ᵐ[nativeVolume P]
        (fun x => ∑ i ∈ s,cellMean P n i u *
          (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x) := by
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (nativeVolume P))
    | @insert i s hi ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul _ _).trans ((cellVector_ae P n i).const_smul _)).add ih)
  exact h Finset.univ

def auxEmbedding : Aux P →ₗᵢ[ℂ] H P := by
  let L : Aux P →ₗ[ℂ] H P :=
    { toFun := fun u => WithLp.toLp 2 (0,u)
      map_add' := by
        intro u v
        change WithLp.toLp 2 ((0 : Bulk P),u+v) = WithLp.toLp 2 ((0 : Bulk P)+0,u+v)
        rw [zero_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 ((0 : Bulk P),c • u) = WithLp.toLp 2 (c • (0 : Bulk P),c • u)
        rw [smul_zero] }
  exact L.isometryOfInner (by intro u v; simp (config := {congrConsts := false}) [L,WithLp.prod_inner_apply])

def bulkProjector : H P →L[ℂ] H P :=
  (bulkEmbedding P).toContinuousLinearMap.comp (WithLp.fstL 2 ℂ (Bulk P) (Aux P))

theorem Q_aux_single_of_ne (n : ℕ) (t : Tag P) (c : ℂ) (hnt : n ≠ t.1) :
    Q P n (auxEmbedding P (lp.single 2 t c))=0 := by
  rw [Q_expansion]
  apply Finset.sum_eq_zero
  intro i hi
  have htag : (⟨n,i⟩ : Tag P) ≠ t := fun he => hnt (congrArg Sigma.fst he)
  have he : inner ℂ (basis P n i) (auxEmbedding P (lp.single 2 t c))=0 := by
    by_cases hp : 0 < (weight P n i).toReal
    · simp (config := {congrConsts := false}) [basis,hp,bulkEmbedding,auxEmbedding,WithLp.prod_inner_apply]
    · simp (config := {congrConsts := false}) [basis,hp,auxiliary,auxEmbedding,WithLp.prod_inner_apply,
        lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne htag]
  rw [he,zero_smul]

theorem Q_aux_finite_eventually_zero (s : Finset (Tag P)) (a : Aux P) :
    ∀ᶠ n in atTop, Q P n (auxEmbedding P (∑ t ∈ s,lp.single 2 t (a t)))=0 := by
  apply eventually_atTop.mpr
  refine ⟨s.sup Sigma.fst+1,?_⟩
  intro n hn
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  apply Q_aux_single_of_ne P n t (a t)
  have ht' : t.1 ≤ s.sup Sigma.fst := Finset.le_sup ht
  omega

/-- The entire auxiliary ell2, including infinitely supported vectors. -/
theorem Q_aux_tendsto (a : Aux P) :
    Tendsto (fun n => Q P n (auxEmbedding P a)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) a
  have he := (Metric.tendsto_nhds.mp hsum) (ε/2) (by positivity)
  obtain ⟨s,hs⟩ := he.exists
  have hs' : ‖a-∑ t ∈ s,lp.single 2 t (a t)‖ < ε/2 := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm,norm_sub_rev] using hs
  filter_upwards [Q_aux_finite_eventually_zero P s a] with n hn
  rw [dist_zero_right]
  calc
    ‖Q P n (auxEmbedding P a)‖ =
        ‖Q P n (auxEmbedding P (a-∑ t ∈ s,lp.single 2 t (a t)))‖ := by
      rw [map_sub,map_sub,hn,sub_zero]
    _ ≤ ‖auxEmbedding P (a-∑ t ∈ s,lp.single 2 t (a t))‖ := Q_contractive P n _
    _ = ‖a-∑ t ∈ s,lp.single 2 t (a t)‖ := (auxEmbedding P).norm_map _
    _ < ε := hs'.trans (by linarith)

theorem full_decomposition (u : H P) :
    u=bulkEmbedding P (WithLp.ofLp u).1+auxEmbedding P (WithLp.ofLp u).2 := by
  apply WithLp.ofLp_injective 2
  change WithLp.ofLp u = ((WithLp.ofLp u).1+0,0+(WithLp.ofLp u).2)
  rw [add_zero,zero_add]

/-- The TRUE full-carrier strong limit of J_n J_n*: bulk projection. -/
theorem Q_full_tendsto (u : H P) :
    Tendsto (fun n => Q P n u) atTop (𝓝 (bulkProjector P u)) := by
  have h := (Q_bulk_tendsto P (WithLp.ofLp u).1).add
    (Q_aux_tendsto P (WithLp.ofLp u).2)
  simp (config := {congrConsts := false}) only [add_zero] at h
  convert h using 1
  · funext n
    conv_lhs => rw [full_decomposition P u,map_add]

/-- An actual label, earned from nonempty native stages; no extra tag premise. -/
def actualTag : Tag P := ⟨0,Classical.choice (sample_nonempty P 0)⟩

def auxiliaryCountercontrol : H P :=
  auxEmbedding P (lp.single 2 (actualTag P) (1 : ℂ))

theorem auxiliaryCountercontrol_norm : ‖auxiliaryCountercontrol P‖=1 := by
  rw [auxiliaryCountercontrol,(auxEmbedding P).norm_map,lp.norm_single (by norm_num)]
  exact norm_one

theorem auxiliaryCountercontrol_eventually_killed :
    ∀ᶠ n in atTop,Q P n (auxiliaryCountercontrol P)=0 := by
  apply eventually_atTop.mpr
  refine ⟨1,fun n hn => Q_aux_single_of_ne P n (actualTag P) 1 ?_⟩
  change n ≠ 0
  omega

theorem auxiliaryCountercontrol_error :
    ∀ᶠ n in atTop,‖Q P n (auxiliaryCountercontrol P)-auxiliaryCountercontrol P‖=1 := by
  filter_upwards [auxiliaryCountercontrol_eventually_killed P] with n hn
  rw [hn,zero_sub,norm_neg,auxiliaryCountercontrol_norm]

theorem not_full_identity_strong_limit :
    ¬ (∀ u : H P,Tendsto (fun n => Q P n u) atTop (𝓝 u)) := by
  intro h
  have hz : Tendsto (fun n => ‖Q P n (auxiliaryCountercontrol P)-auxiliaryCountercontrol P‖)
      atTop (𝓝 (0 : ℝ)) := by
    have ht := (h (auxiliaryCountercontrol P)).sub
      (tendsto_const_nhds (x := auxiliaryCountercontrol P))
    simpa only [sub_self,norm_zero] using ht.norm
  have hone : Tendsto (fun n => ‖Q P n (auxiliaryCountercontrol P)-auxiliaryCountercontrol P‖)
      atTop (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ))).congr'
    filter_upwards [auxiliaryCountercontrol_error P] with n hn
    exact hn.symm
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique hz hone
  norm_num at he

end SixBirdsQGGR.Continuum.C2KerrNativeBulkProjection
end
