import SixBirdsQGGR.Continuum.KerrPositiveNativeCapacity
import SixBirdsQGGR.Continuum.C2D3OperationalTomography

/-!
P5675. Original V2.C2.FAMILY / V2.C2.JOINT. WRITTEN SOURCE ONLY.
The root alone owns compilation and qualification. Three proposed groups:
actual all-label native-cell isometry; compact-Lipschitz complex L2 return;
the full ordered-material/three-position finite density and protocol return.
All zero-volume original labels remain as literal orthogonal auxiliary axes.
No arbitrary-L2 projection/density theorem or continuum instrument is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal CompactlySupported
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder Kronecker

namespace SixBirdsQGGR.Continuum.C2KerrNativeCellQuantum
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

abbrev Bulk := Lp ℂ 2 (nativeVolume P)
abbrev Tag := Σ n : ℕ, Sample P n
abbrev Aux := lp (fun _ : Tag P => ℂ) 2
abbrev H := WithLp 2 (Bulk P × Aux P)

instance tag_countable : Countable (Tag P) := by infer_instance

def nativeCell (n : ℕ) (i : Sample P n) : Set (Attached P) :=
  Subtype.val '' cell P n i

theorem nativeCell_measurable (n : ℕ) (i : Sample P n) :
    MeasurableSet (nativeCell P n i) := native_cell_measurable P n i

theorem nativeCell_mass (n : ℕ) (i : Sample P n) :
    nativeVolume P (nativeCell P n i) = weight P n i :=
  (weight_actual P n i).symm

/-- Finite ENNReal volume precedes every real-weight conversion. -/
theorem nativeCell_lt_top (n : ℕ) (i : Sample P n) :
    nativeVolume P (nativeCell P n i) < ∞ := by
  rw [nativeCell_mass]
  exact weight_lt_top P n i

theorem nativeCell_disjoint (n : ℕ) :
    Pairwise (fun i j : Sample P n =>
      Disjoint (nativeCell P n i) (nativeCell P n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hxy⟩ ⟨z, hz, hxz⟩
  have hyz : y = z := Subtype.ext (hxy.trans hxz.symm)
  subst z
  exact Set.disjoint_left.mp (cells_disjoint P n hij) hy hz

theorem nativeCell_cover (n : ℕ) :
    (⋃ i : Sample P n, nativeCell P n i) = targetStage P n := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact y.property
  · intro hx
    exact mem_iUnion.mpr ⟨label P n ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl,rfl⟩⟩

theorem nativeCell_site_distance (n : ℕ) (i : Sample P n)
    {x : Attached P} (hx : x ∈ nativeCell P n i) :
    dist x (site P n i) < mesh P n / 2 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he : raw P n y = i.val := hy
  have close := quantizedPoint_close P n y
  change dist (y : Attached P) (raw P n y).val < mesh P n / 2 at close
  change dist (y : Attached P) i.val.val < mesh P n / 2
  rw [he] at close
  exact close

def cellVector (n : ℕ) (i : Sample P n) : Bulk P :=
  indicatorConstLp 2 (nativeCell_measurable P n i)
    (nativeCell_lt_top P n i).ne (1 : ℂ)

theorem cellVector_ae (n : ℕ) (i : Sample P n) :
    cellVector P n i =ᵐ[nativeVolume P]
      (nativeCell P n i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn

private theorem indicator_inner {X : Type*} (s t : Set X) (x : X) :
    inner ℂ (s.indicator (fun _ => (1 : ℂ)) x)
      (t.indicator (fun _ => (1 : ℂ)) x) =
      (s ∩ t).indicator (fun _ => (1 : ℂ)) x := by
  classical
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp (config := {congrConsts := false}) [hs,ht]

theorem cellVector_inner (n : ℕ) (i j : Sample P n) :
    inner ℂ (cellVector P n i) (cellVector P n j) =
      ((nativeVolume P).real (nativeCell P n i ∩ nativeCell P n j) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, (nativeCell P n i ∩ nativeCell P n j).indicator
        (fun _ => (1 : ℂ)) x ∂nativeVolume P := by
      apply integral_congr_ae
      filter_upwards [cellVector_ae P n i, cellVector_ae P n j] with x hi hj
      rw [hi,hj,indicator_inner]
    _ = _ := by
      rw [integral_indicator ((nativeCell_measurable P n i).inter
        (nativeCell_measurable P n j)),integral_const]
      simp (config := {congrConsts := false}) [measureReal_def]

theorem cellVector_norm_sq (n : ℕ) (i : Sample P n) :
    ‖cellVector P n i‖ ^ 2 = (weight P n i).toReal := by
  calc
    _ = (inner ℂ (cellVector P n i) (cellVector P n i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      rw [cellVector_inner,inter_self,Complex.ofReal_re]
      simp (config := {congrConsts := false}) only [measureReal_def,nativeCell_mass]

theorem cellVector_zero (n : ℕ) (i : Sample P n)
    (hi : (weight P n i).toReal = 0) : cellVector P n i = 0 := by
  apply norm_eq_zero.mp
  have he := cellVector_norm_sq P n i
  rw [hi] at he
  nlinarith [norm_nonneg (cellVector P n i)]

def bulkEmbedding : Bulk P →ₗᵢ[ℂ] H P := by
  let L : Bulk P →ₗ[ℂ] H P :=
    { toFun := fun u => WithLp.toLp 2 (u,0)
      map_add' := by
        intro u v
        change WithLp.toLp 2 (u+v,(0 : Aux P)) = WithLp.toLp 2 (u+v,(0 : Aux P)+0)
        rw [zero_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (c • u,(0 : Aux P)) = WithLp.toLp 2 (c • u,c • (0 : Aux P))
        rw [smul_zero] }
  exact L.isometryOfInner (by intro u v; simp (config := {congrConsts := false}) [L,WithLp.prod_inner_apply])

def auxiliary (n : ℕ) (i : Sample P n) : H P :=
  WithLp.toLp 2 (0,lp.single 2 ⟨n,i⟩ (1 : ℂ))

theorem auxiliary_inner (n : ℕ) (i j : Sample P n) :
    inner ℂ (auxiliary P n i) (auxiliary P n j) = if i=j then 1 else 0 := by
  classical
  by_cases h : i=j <;>
    simp (config := {congrConsts := false}) [auxiliary,WithLp.prod_inner_apply,lp.inner_single_left,lp.single_apply,
      Pi.single_apply,h]

theorem bulk_auxiliary_inner (n : ℕ) (i : Sample P n) (u : Bulk P) :
    inner ℂ (bulkEmbedding P u) (auxiliary P n i) = 0 := by
  simp (config := {congrConsts := false}) [bulkEmbedding,auxiliary,WithLp.prod_inner_apply]

theorem auxiliary_bulk_inner (n : ℕ) (i : Sample P n) (u : Bulk P) :
    inner ℂ (auxiliary P n i) (bulkEmbedding P u) = 0 := by
  simp (config := {congrConsts := false}) [bulkEmbedding,auxiliary,WithLp.prod_inner_apply]

def basis (n : ℕ) (i : Sample P n) : H P :=
  if 0 < (weight P n i).toReal then
    bulkEmbedding P (((Real.sqrt (weight P n i).toReal : ℂ)⁻¹) • cellVector P n i)
  else auxiliary P n i

theorem basis_orthonormal (n : ℕ) : Orthonormal ℂ (basis P n) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i=j
  · subst j
    by_cases hi : 0 < (weight P n i).toReal
    · have he : inner ℂ (cellVector P n i) (cellVector P n i) =
          ((weight P n i).toReal : ℂ) := by
        rw [cellVector_inner,inter_self,measureReal_def,nativeCell_mass]
      have hs := Real.sq_sqrt hi.le
      have hne : (Real.sqrt (weight P n i).toReal : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hi).ne'
      rw [basis,if_pos hi,(bulkEmbedding P).inner_map_map,
        inner_smul_left,inner_smul_right,he]
      simp (config := {congrConsts := false}) only [map_inv₀,Complex.conj_ofReal,if_pos rfl]
      rw [show ((weight P n i).toReal : ℂ) =
        (Real.sqrt (weight P n i).toReal : ℂ)^2 by exact_mod_cast hs.symm]
      field_simp [hne] <;> simp (config := {congrConsts := false}) <;> ring
    · simp (config := {congrConsts := false}) only [basis,if_neg hi,auxiliary_inner,if_pos rfl]
  · have he : inner ℂ (cellVector P n i) (cellVector P n j) = 0 := by
      rw [cellVector_inner,Set.disjoint_iff_inter_eq_empty.mp (nativeCell_disjoint P n hij)]
      simp (config := {congrConsts := false})
    by_cases hi : 0 < (weight P n i).toReal <;>
      by_cases hj : 0 < (weight P n j).toReal
    · simp (config := {congrConsts := false}) [basis,hi,hj,hij,(bulkEmbedding P).inner_map_map,inner_smul_left,
        inner_smul_right,he]
    · simp (config := {congrConsts := false}) only [basis,if_pos hi,if_neg hj,if_neg hij,bulk_auxiliary_inner]
    · simp (config := {congrConsts := false}) only [basis,if_neg hi,if_pos hj,if_neg hij,auxiliary_bulk_inner]
    · simp (config := {congrConsts := false}) only [basis,if_neg hi,if_neg hj,auxiliary_inner,if_neg hij]

/-- The domain is UNWEIGHTED finite complex ell2, with ALL original labels. -/
def stageIsometry (n : ℕ) : EuclideanSpace ℂ (Sample P n) →ₗᵢ[ℂ] H P :=
  C2CommonHilbert.synthesisIsometry (basis P n) (basis_orthonormal P n)

theorem stageIsometry_apply (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    stageIsometry P n c = ∑ i : Sample P n, c i • basis P n i := rfl

theorem stageIsometry_inner (n : ℕ) (c d : EuclideanSpace ℂ (Sample P n)) :
    inner ℂ (stageIsometry P n c) (stageIsometry P n d) = inner ℂ c d :=
  (stageIsometry P n).inner_map_map c d

theorem stageIsometry_norm (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    ‖stageIsometry P n c‖ = ‖c‖ := (stageIsometry P n).norm_map c

theorem stageIsometry_norm_sq (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    ‖stageIsometry P n c‖^2=∑ i : Sample P n,‖c i‖^2 := by
  rw [stageIsometry_norm]
  exact EuclideanSpace.norm_sq_eq c

theorem stageIsometry_coefficient (n : ℕ) (c : EuclideanSpace ℂ (Sample P n))
    (i : Sample P n) : inner ℂ (basis P n i) (stageIsometry P n c)=c i := by
  rw [stageIsometry_apply]
  simp (config := {congrConsts := false}) [inner_sum,inner_smul_right,orthonormal_iff_ite.mp (basis_orthonormal P n)]

theorem stageIsometry_aux (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    (WithLp.ofLp (stageIsometry P n c)).2=
      ∑ i : Sample P n,if 0<(weight P n i).toReal then 0
        else c i • lp.single 2 ⟨n,i⟩ (1 : ℂ) := by
  change (WithLp.sndL 2 ℂ (Bulk P) (Aux P)) (stageIsometry P n c)=_
  rw [stageIsometry_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  by_cases h : 0<(weight P n i).toReal <;> simp (config := {congrConsts := false}) [basis,h,bulkEmbedding,auxiliary]

theorem stageIsometry_bulk (n : ℕ) (c : EuclideanSpace ℂ (Sample P n)) :
    (WithLp.ofLp (stageIsometry P n c)).1=
      ∑ i : Sample P n,if 0<(weight P n i).toReal then
        (c i*(Real.sqrt (weight P n i).toReal : ℂ)⁻¹) • cellVector P n i else 0 := by
  change (WithLp.fstL 2 ℂ (Bulk P) (Aux P)) (stageIsometry P n c)=_
  rw [stageIsometry_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  by_cases h : 0<(weight P n i).toReal <;> simp (config := {congrConsts := false}) [basis,h,bulkEmbedding,auxiliary,smul_smul]

theorem stageIsometry_single (n : ℕ) (i : Sample P n) :
    stageIsometry P n (EuclideanSpace.single i (1 : ℂ)) = basis P n i := by
  simp (config := {congrConsts := false}) [stageIsometry_apply,EuclideanSpace.single_apply]

theorem basis_zero_weight (n : ℕ) (i : Sample P n) (hi : weight P n i=0) :
    basis P n i = WithLp.toLp 2 (0,lp.single 2 ⟨n,i⟩ (1 : ℂ)) := by
  simp (config := {congrConsts := false}) [basis,hi,auxiliary]

theorem basis_positive_ae (n : ℕ) (i : Sample P n) (hi : 0<(weight P n i).toReal) :
    ((WithLp.ofLp (basis P n i)).1 : Attached P → ℂ) =ᵐ[nativeVolume P]
      (fun x => (Real.sqrt (weight P n i).toReal : ℂ)⁻¹ •
        (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x) := by
  rw [basis,if_pos hi]
  exact (Lp.coeFn_smul _ _).trans ((cellVector_ae P n i).const_smul _)

theorem basis_weight_coefficient (n : ℕ) (i : Sample P n) :
    (Real.sqrt (weight P n i).toReal : ℂ) • basis P n i =
      bulkEmbedding P (cellVector P n i) := by
  by_cases hi : 0<(weight P n i).toReal
  · have hne : (Real.sqrt (weight P n i).toReal : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hi).ne'
    rw [basis,if_pos hi,← (bulkEmbedding P).map_smul,smul_smul,mul_inv_cancel₀ hne,one_smul]
  · have hz : (weight P n i).toReal=0 :=
      le_antisymm (le_of_not_gt hi) ENNReal.toReal_nonneg
    simp (config := {congrConsts := false}) [hz,cellVector_zero P n i hz]

/-! Group 2: same cells, same weighted samples, actual complex L2 return. -/

def pullback (n : ℕ) (f : Attached P → ℂ) (x : Attached P) : ℂ :=
  if hx : x∈targetStage P n then f (quantizedPoint P n ⟨x,hx⟩) else 0

theorem pullback_partition (n : ℕ) (f : Attached P → ℂ) (x : Attached P) :
    pullback P n f x = ∑ i : Sample P n,
      f (site P n i) • (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x := by
  classical
  by_cases hx : x∈targetStage P n
  · let i : Sample P n := label P n ⟨x,hx⟩
    have hxi : x∈nativeCell P n i := ⟨⟨x,hx⟩,rfl,rfl⟩
    have hs : site P n i=quantizedPoint P n ⟨x,hx⟩ := rfl
    rw [Finset.sum_eq_single i]
    · simp (config := {congrConsts := false}) [pullback,hx,hxi,hs]
    · intro j hj hji
      have hxj : x∉nativeCell P n j := fun h =>
        Set.disjoint_left.mp (nativeCell_disjoint P n hji) h hxi
      simp (config := {congrConsts := false}) [hxj]
    · simp (config := {congrConsts := false})
  · have hall (i : Sample P n) : x∉nativeCell P n i := by
      rintro ⟨y,hy,rfl⟩
      exact hx y.property
    simp (config := {congrConsts := false}) [pullback,hx,hall]

def sampleVector (n : ℕ) (f : Attached P → ℂ) : Bulk P :=
  ∑ i : Sample P n, f (site P n i) • cellVector P n i

theorem sampleVector_ae (n : ℕ) (f : Attached P → ℂ) :
    sampleVector P n f =ᵐ[nativeVolume P] pullback P n f := by
  have h (s : Finset (Sample P n)) :
      (∑ i ∈ s, f (site P n i) • cellVector P n i : Bulk P) =ᵐ[nativeVolume P]
        (fun x => ∑ i ∈ s, f (site P n i) •
          (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x) := by
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (nativeVolume P))
    | @insert i s hi ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul _ _).trans ((cellVector_ae P n i).const_smul _)).add ih)
  exact (h Finset.univ).trans (ae_of_all _ (fun x => (pullback_partition P n f x).symm))

/-- Every finite native pullback is genuinely MemLp, with no global mass bound. -/
theorem pullback_memLp (n : ℕ) (f : Attached P → ℂ) :
    MemLp (pullback P n f) 2 (nativeVolume P) :=
  (Lp.memLp (sampleVector P n f)).ae_eq (sampleVector_ae P n f)

def eventAmplitude (n : ℕ) (f : Attached P → ℂ) (i : Sample P n) : ℂ :=
  (Real.sqrt (weight P n i).toReal : ℂ) * f (site P n i)

def eventKet (n : ℕ) (f : Attached P → ℂ) : EuclideanSpace ℂ (Sample P n) :=
  WithLp.toLp 2 (eventAmplitude P n f)

theorem eventAmplitude_zero_weight (n : ℕ) (f : Attached P → ℂ)
    (i : Sample P n) (hi : weight P n i=0) : eventAmplitude P n f i=0 := by
  simp (config := {congrConsts := false}) [eventAmplitude,hi]

theorem eventKet_norm_sq (n : ℕ) (f : Attached P → ℂ) :
    ‖eventKet P n f‖^2 =
      ∑ i : Sample P n, (weight P n i).toReal * ‖f (site P n i)‖^2 := by
  rw [eventKet,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i hi
  simp (config := {congrConsts := false}) [eventAmplitude,norm_mul,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]

theorem finite_event_return (n : ℕ) (f : Attached P → ℂ) :
    stageIsometry P n (eventKet P n f) = bulkEmbedding P (sampleVector P n f) := by
  change (∑ i : Sample P n,eventAmplitude P n f i • basis P n i)=_
  simp_rw (config := {congrConsts := false}) [eventAmplitude,mul_comm _ (f _),mul_smul,basis_weight_coefficient,
    ← (bulkEmbedding P).map_smul]
  exact (map_sum (bulkEmbedding P) _ _).symm

theorem finite_event_aux_zero (n : ℕ) (f : Attached P → ℂ) :
    (WithLp.ofLp (stageIsometry P n (eventKet P n f))).2=0 := by
  rw [finite_event_return]
  rfl

def energyProfile (f : C_c(Attached P,ℂ)) : C_c(Attached P,ℝ) where
  toFun x := ‖f x‖^2
  continuous_toFun := f.continuous.norm.pow 2
  hasCompactSupport' := f.hasCompactSupport.comp_left
    (g := fun z : ℂ => ‖z‖^2) (by simp (config := {congrConsts := false}))

theorem profile_memLp (f : C_c(Attached P,ℂ)) : MemLp f 2 (nativeVolume P) := by
  apply (memLp_two_iff_integrable_sq_norm f.continuous.measurable.aestronglyMeasurable).2
  exact compact_test_integrable P (energyProfile P f)

def targetVector (f : C_c(Attached P,ℂ)) : Bulk P := (profile_memLp P f).toLp f

theorem targetVector_ae (f : C_c(Attached P,ℂ)) :
    targetVector P f =ᵐ[nativeVolume P] f := (profile_memLp P f).coeFn_toLp

theorem sampleVector_norm_sq (n : ℕ) (f : Attached P → ℂ) :
    ‖sampleVector P n f‖^2 =
      ∑ i : Sample P n, (weight P n i).toReal * ‖f (site P n i)‖^2 := by
  rw [← (bulkEmbedding P).norm_map (sampleVector P n f),← finite_event_return,
    stageIsometry_norm,eventKet_norm_sq]

theorem targetVector_norm_sq (f : C_c(Attached P,ℂ)) :
    ‖targetVector P f‖^2 = ∫ x, ‖f x‖^2 ∂nativeVolume P := by
  rw [C2NativeLocalizedQuantum.norm_sq_integral]
  apply integral_congr_ae
  exact (targetVector_ae P f).mono (fun x h => by dsimp only; rw [h])

theorem compact_support_eventually_in_stage (f : C_c(Attached P,ℂ)) :
    ∀ᶠ n in atTop, tsupport f ⊆ targetStage P n := by
  obtain ⟨N,hN⟩ := targetStage_cofinal P f.hasCompactSupport
  exact eventually_atTop.mpr ⟨N,fun n hn => hN.trans (targetStage_monotone P hn)⟩

theorem pullback_error_pointwise (n : ℕ) (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hs : tsupport f⊆targetStage P n)
    (x : Attached P) :
    ‖pullback P n f x-f x‖^2 ≤
      (targetStage P n).indicator (fun _ => ((L : ℝ)*mesh P n)^2) x := by
  by_cases hx : x∈targetStage P n
  · rw [indicator_of_mem hx,pullback,dif_pos hx]
    have hd : dist (quantizedPoint P n ⟨x,hx⟩) x ≤ mesh P n := by
      rw [dist_comm]
      exact (quantizedPoint_close P n ⟨x,hx⟩).le.trans (by linarith [mesh_pos P n])
    have h := hf.dist_le_mul_of_le hd
    rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · have hz : f x=0 := by
      by_contra h
      exact hx (hs (subset_tsupport f h))
    simp (config := {congrConsts := false}) [pullback,hx,hz]

/-- A quantitative L2 error on the SAME growing-mass cells. Only a genuine
compact-support tail is needed; no fixed compact buffer/proper metric. -/
theorem sampleVector_error_sq (n : ℕ) (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hs : tsupport f⊆targetStage P n) :
    ‖sampleVector P n f-targetVector P f‖^2 ≤
      (L : ℝ)^2 * (mesh P n * (mesh P n * mass P n)) := by
  have hm := (stage_mass_lt_top P n).ne
  have hd : Integrable ((targetStage P n).indicator
      (fun _ : Attached P => ((L : ℝ)*mesh P n)^2)) (nativeVolume P) :=
    (integrable_indicator_iff (targetStage_measurable P n)).mpr
      (integrableOn_const hm enorm_ne_top)
  have he : ‖sampleVector P n f-targetVector P f‖^2 =
      ∫ x, ‖pullback P n f x-f x‖^2 ∂nativeVolume P := by
    rw [C2NativeLocalizedQuantum.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (sampleVector P n f) (targetVector P f),
      sampleVector_ae P n f,targetVector_ae P f] with x hx hu hv
    dsimp only [Pi.sub_apply] at hx ⊢
    rw [hx,hu,hv]
  have hi : Integrable (fun x => ‖pullback P n f x-f x‖^2) (nativeVolume P) :=
    (memLp_two_iff_integrable_sq_norm
      ((pullback_memLp P n f).sub (profile_memLp P f)).aestronglyMeasurable).mp
        ((pullback_memLp P n f).sub (profile_memLp P f))
  rw [he]
  calc
    _ ≤ ∫ x, (targetStage P n).indicator
        (fun _ => ((L : ℝ)*mesh P n)^2) x ∂nativeVolume P :=
      integral_mono_ae hi hd (ae_of_all _ (pullback_error_pointwise P n f L hf hs))
    _ = (L : ℝ)^2 * (mesh P n * (mesh P n * mass P n)) := by
      rw [integral_indicator (targetStage_measurable P n),integral_const]
      simp (config := {congrConsts := false}) only [Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,
        measureReal_def,← mass_actual P]
      ring

theorem sampleVector_tendsto (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n => sampleVector P n f) atTop (𝓝 (targetVector P f)) := by
  have hbound : Tendsto (fun n => (L : ℝ)^2 *
      (mesh P n * (mesh P n * mass P n))) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) using ((mesh_tendsto_zero P).mul (mesh_mass_tendsto_zero P)).const_mul ((L : ℝ)^2)
  have hsq : Tendsto (fun n => ‖sampleVector P n f-targetVector P f‖^2)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) _ hbound
    filter_upwards [compact_support_eventually_in_stage P f] with n hn
    exact sampleVector_error_sq P n f L hf hn
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn : Tendsto (fun n => ‖sampleVector P n f-targetVector P f‖) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) [Function.comp_def,Real.sqrt_sq_eq_abs] using hroot
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hn)

/-- Unbundled EVERY globally Lipschitz complex profile with actual compact
support. The target is its genuine native L2 a.e. class. -/
theorem every_compactly_supported_complex_lipschitz
    (f : Attached P → ℂ) (L : ℝ≥0) (hf : LipschitzWith L f) (hcs : HasCompactSupport f) :
    MemLp f 2 (nativeVolume P) ∧
      Tendsto (fun n => sampleVector P n f) atTop
        (𝓝 (targetVector P
          ⟨⟨f,hf.continuous⟩,hcs⟩)) := by
  let F : C_c(Attached P,ℂ) :=
    { toFun := f,continuous_toFun := hf.continuous,hasCompactSupport' := hcs }
  exact ⟨profile_memLp P F,sampleVector_tendsto P F L hf⟩

/-- Full native open positivity earns nonzero analytic energy; no supplied
target-norm premise or positive-all-cell premise is used. -/
theorem targetVector_ne_zero (f : C_c(Attached P,ℂ)) (hf : ∃ x, f x≠0) :
    targetVector P f≠0 := by
  have hp : 0 < nativeVolume P (Function.support (fun x => ‖f x‖^2)) := by
    apply C2KerrPositiveNativeCapacity.nativeVolume_open_pos P
    · exact isOpen_ne_fun (f.continuous.norm.pow 2) continuous_const
    · obtain ⟨x,hx⟩ := hf
      exact ⟨x,by simpa (config := {congrConsts := false}) [Function.mem_support] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)⟩
  have he : 0 < ∫ x, ‖f x‖^2 ∂nativeVolume P :=
    (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg ‖f x‖)
      (compact_test_integrable P (energyProfile P f))).mpr hp
  intro hz
  rw [← targetVector_norm_sq P f,hz] at he
  simpa (config := {congrConsts := false}) using he

def normalize {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (u : K) : K :=
  ((‖u‖ : ℂ)⁻¹) • u

theorem normalize_norm {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (u : K) (hu : u≠0) : ‖normalize u‖=1 :=
  C2NativeLocalizedQuantum.normalize_norm u hu

private theorem normalize_tendsto {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {u : ℕ → K} {v : K} (hu : Tendsto u atTop (𝓝 v)) (hv : v≠0) :
    Tendsto (fun n => normalize (u n)) atTop (𝓝 (normalize v)) := by
  have hn : (‖v‖ : ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  exact (((Complex.continuous_ofReal.tendsto _).comp hu.norm).inv₀ hn).smul hu

def commonTarget (f : C_c(Attached P,ℂ)) : H P := bulkEmbedding P (normalize (targetVector P f))

theorem normalized_event_tendsto (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hne : ∃ x,f x≠0) :
    Tendsto (fun n => stageIsometry P n (normalize (eventKet P n f))) atTop
      (𝓝 (commonTarget P f)) := by
  have he (n : ℕ) : stageIsometry P n (normalize (eventKet P n f)) =
      bulkEmbedding P (normalize (sampleVector P n f)) := by
    have hn : ‖eventKet P n f‖=‖sampleVector P n f‖ := by
      rw [← (stageIsometry P n).norm_map,finite_event_return,(bulkEmbedding P).norm_map]
    simp (config := {congrConsts := false}) only [normalize,map_smul,finite_event_return,hn]
  simp_rw (config := {congrConsts := false}) [he]
  exact (bulkEmbedding P).continuous.tendsto _ |>.comp
    (normalize_tendsto (sampleVector_tendsto P f L hf) (targetVector_ne_zero P f hne))

theorem commonTarget_norm (f : C_c(Attached P,ℂ)) (hne : ∃ x,f x≠0) :
    ‖commonTarget P f‖=1 := by
  rw [commonTarget,(bulkEmbedding P).norm_map]
  exact normalize_norm _ (targetVector_ne_zero P f hne)

theorem normalized_event_eventually_unit (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hne : ∃ x,f x≠0) :
    ∀ᶠ n in atTop, ‖stageIsometry P n (normalize (eventKet P n f))‖=1 := by
  have hlim := (sampleVector_tendsto P f L hf).norm
  have hpos : 0<‖targetVector P f‖ := norm_pos_iff.mpr (targetVector_ne_zero P f hne)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hpos)] with n hn
  rw [stageIsometry_norm]
  apply normalize_norm
  intro hz
  have hn' : ‖eventKet P n f‖=‖sampleVector P n f‖ := by
    rw [← (stageIsometry P n).norm_map,finite_event_return,(bulkEmbedding P).norm_map]
  rw [hz,norm_zero] at hn'
  linarith

theorem every_bounded_operator_tendsto (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hne : ∃ x,f x≠0)
    (A : H P →L[ℂ] H P) :
    Tendsto (fun n => inner ℂ (stageIsometry P n (normalize (eventKet P n f)))
      (A (stageIsometry P n (normalize (eventKet P n f))))) atTop
      (𝓝 (inner ℂ (commonTarget P f) (A (commonTarget P f)))) :=
  (normalized_event_tendsto P f L hf hne).inner
    (A.continuous.tendsto _ |>.comp (normalized_event_tendsto P f L hf hne))

theorem every_born_readout_tendsto (f : C_c(Attached P,ℂ))
    (L : ℝ≥0) (hf : LipschitzWith L f) (hne : ∃ x,f x≠0)
    (A : H P →L[ℂ] H P) :
    Tendsto (fun n => (inner ℂ (stageIsometry P n (normalize (eventKet P n f)))
      (A (stageIsometry P n (normalize (eventKet P n f))))).re) atTop
      (𝓝 ((inner ℂ (commonTarget P f) (A (commonTarget P f))).re)) :=
  Complex.continuous_re.tendsto _ |>.comp (every_bounded_operator_tendsto P f L hf hne A)

/-! Group 3: actual same-cell tensor columns, all mixed finite-source inputs.
The generic material type is `Mat`, never the Kerr parameter object `P`.
The two material registers are ordered, and all THREE position factors retain
their full H_P (including the full auxiliary space), not a product-only state.
-/

section Field
variable (Mat : Type) [Fintype Mat] [DecidableEq Mat]

abbrev Material := Mat × Mat
abbrev Position (n : ℕ) := Sample P n × (Sample P n × Sample P n)
abbrev Source (n : ℕ) := Material Mat × Position P n
abbrev Config (n : ℕ) := C2D3DistributedField.Config (E := Sample P n) (P := Mat)
abbrev K := C2CompletedHilbertTensor.Completed
  (A := EuclideanSpace ℂ (Material Mat)) (B := H P) (C := H P) (D := H P)

def fieldColumn (n : ℕ) (r : Source P Mat n) : K P Mat :=
  C2CompletedHilbertTensor.codeBasis (stageIsometry P n) r

def fieldIsometry (n : ℕ) : EuclideanSpace ℂ (Source P Mat n) →ₗᵢ[ℂ] K P Mat :=
  C2CompletedHilbertTensor.codeIsometry (stageIsometry P n)

theorem fieldColumn_orthonormal (n : ℕ) : Orthonormal ℂ (fieldColumn P Mat n) :=
  C2CompletedHilbertTensor.codeBasis_orthonormal (stageIsometry P n)

theorem fieldColumn_actual (n : ℕ) (r : Source P Mat n) :
    fieldColumn P Mat n r = C2CompletedHilbertTensor.pure
      (EuclideanSpace.single r.1 1) (basis P n r.2.1)
      (basis P n r.2.2.1) (basis P n r.2.2.2) := by
  simp (config := {congrConsts := false}) only [fieldColumn,C2CompletedHilbertTensor.codeBasis,stageIsometry_single]

/-- In each factor, a zero original label is its actual orthogonal tag.
The other two spatial and both ordered material registers are unchanged. -/
theorem fieldColumn_zero_left (n : ℕ) (r : Source P Mat n)
    (hr : weight P n r.2.1=0) :
    fieldColumn P Mat n r = C2CompletedHilbertTensor.pure
      (EuclideanSpace.single r.1 1) (auxiliary P n r.2.1)
      (basis P n r.2.2.1) (basis P n r.2.2.2) := by
  rw [fieldColumn_actual,basis_zero_weight P n r.2.1 hr]
  rfl

theorem fieldColumn_zero_right (n : ℕ) (r : Source P Mat n)
    (hr : weight P n r.2.2.1=0) :
    fieldColumn P Mat n r = C2CompletedHilbertTensor.pure
      (EuclideanSpace.single r.1 1) (basis P n r.2.1)
      (auxiliary P n r.2.2.1) (basis P n r.2.2.2) := by
  rw [fieldColumn_actual,basis_zero_weight P n r.2.2.1 hr]
  rfl

theorem fieldColumn_zero_marker (n : ℕ) (r : Source P Mat n)
    (hr : weight P n r.2.2.2=0) :
    fieldColumn P Mat n r = C2CompletedHilbertTensor.pure
      (EuclideanSpace.single r.1 1) (basis P n r.2.1)
      (basis P n r.2.2.1) (auxiliary P n r.2.2.2) := by
  rw [fieldColumn_actual,basis_zero_weight P n r.2.2.2 hr]
  rfl

theorem field_coefficient (n : ℕ) (v : EuclideanSpace ℂ (Source P Mat n))
    (r : Source P Mat n) :
    inner ℂ (fieldColumn P Mat n r) (fieldIsometry P Mat n v) = v r :=
  C2CompletedHilbertTensor.code_coefficient (stageIsometry P n) v r

def completedStageMap (n : ℕ) :
    C2CompletedHilbertTensor.Completed (A := EuclideanSpace ℂ (Material Mat))
      (B := EuclideanSpace ℂ (Sample P n)) (C := EuclideanSpace ℂ (Sample P n))
      (D := EuclideanSpace ℂ (Sample P n)) →ₗᵢ[ℂ] K P Mat :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (stageIsometry P n) (stageIsometry P n) (stageIsometry P n)

theorem field_product_return (n : ℕ) (a : EuclideanSpace ℂ (Material Mat))
    (u v w : EuclideanSpace ℂ (Sample P n)) :
    fieldIsometry P Mat n (WithLp.toLp 2 (fun r : Source P Mat n =>
      a r.1*u r.2.1*v r.2.2.1*w r.2.2.2)) =
      C2CompletedHilbertTensor.pure a (stageIsometry P n u)
        (stageIsometry P n v) (stageIsometry P n w) :=
  C2CompletedHilbertTensor.code_product (stageIsometry P n) a u v w

/-- Same full completed tensor receives the three native test sequences.
This is strong fixed-P return, without a continuum protocol assertion. -/
theorem three_profile_field_tendsto (a : EuclideanSpace ℂ (Material Mat))
    (f g h : C_c(Attached P,ℂ)) (Lf Lg Lh : ℝ≥0)
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (hfn : ∃ x,f x≠0) (hgn : ∃ x,g x≠0) (hhn : ∃ x,h x≠0) :
    Tendsto (fun n => C2CompletedHilbertTensor.pure a
      (stageIsometry P n (normalize (eventKet P n f)))
      (stageIsometry P n (normalize (eventKet P n g)))
      (stageIsometry P n (normalize (eventKet P n h)))) atTop
      (𝓝 (C2CompletedHilbertTensor.pure a
        (commonTarget P f) (commonTarget P g) (commonTarget P h) : K P Mat)) :=
  C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds
    (normalized_event_tendsto P f Lf hf hfn)
    (normalized_event_tendsto P g Lg hg hgn)
    (normalized_event_tendsto P h Lh hh hhn)

/-- Literal accepted original D3 source ket, with its TWO ordered Physical
registers; no older M/FullTarget spatial consumer is specialized here. -/
theorem original_D3_source_entry (z : D3CountingMatter.Parameter)
    (a b : C2D3CompletedFieldReturn.Internal) :
    (D3CountingMatter.fullState z.1 z.2).matrix a b=
      C2D3CompletedFieldReturn.sourceKet z a * star (C2D3CompletedFieldReturn.sourceKet z b) :=
  C2D3CompletedFieldReturn.fullState_entry z a b

theorem original_D3_source_pure (z : D3CountingMatter.Parameter) :
    D3CountingMatter.fullState z.1 z.2=Density.pure
      (C2D3CompletedFieldReturn.sourceAmplitude z)
      (C2D3CompletedFieldReturn.sourceAmplitude_normalized z) :=
  C2D3CompletedFieldReturn.fullState_pure z

end Field

/- The finite-dimensional matrix-to-operator bridge is supplied here, so
arbitrary mixed source density does not get replaced by product source data.
It is used only with the actual completed tensor fieldIsometry above. -/
namespace FiniteOperator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def matrixOperator (X : CMatrix I I) : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  (Matrix.toEuclideanLin X).toContinuousLinearMap

theorem matrixOperator_mul (X Y : CMatrix I I) :
    matrixOperator (X*Y) = (matrixOperator X).comp (matrixOperator Y) := by
  apply ContinuousLinearMap.ext
  intro u
  change Matrix.toEuclideanLin (X*Y) u =
    Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y u)
  exact congrArg (fun f : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I => f u)
    (Matrix.toLpLin_mul_same 2 X Y)

theorem matrixOperator_adjoint (X : CMatrix I I) :
    (matrixOperator X).adjoint = matrixOperator X.conjTranspose := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (Matrix.toEuclideanLin X u) v =
    inner ℂ u (Matrix.toEuclideanLin X.conjTranspose v)
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]

def lift (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) : F →L[ℂ] F :=
  (J.toContinuousLinearMap.comp (matrixOperator X)).comp J.toContinuousLinearMap.adjoint

theorem adjoint_left_inverse (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    J.toContinuousLinearMap.adjoint.comp J.toContinuousLinearMap=1 :=
  J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map

theorem lift_mul (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X Y : CMatrix I I) :
    (lift J X).comp (lift J Y)=lift J (X*Y) := by
  unfold lift
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc J.toContinuousLinearMap.adjoint,
    adjoint_left_inverse]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,
    matrixOperator_mul,ContinuousLinearMap.comp_assoc]

theorem lift_adjoint (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) :
    (lift J X).adjoint=lift J X.conjTranspose := by
  simp (config := {congrConsts := false}) only [lift,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    matrixOperator_adjoint,ContinuousLinearMap.comp_assoc]

theorem lift_intertwines (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I)
    (v : EuclideanSpace ℂ I) : lift J X (J v)=J (matrixOperator X v) := by
  have hv := congrArg (fun T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I => T v)
    (adjoint_left_inverse J)
  change J (matrixOperator X (J.toContinuousLinearMap.adjoint (J v)))=_
  change J.toContinuousLinearMap.adjoint (J v)=v at hv
  rw [hv]

theorem lift_coefficient (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) (i j : I) :
    inner ℂ (J (EuclideanSpace.single i 1))
      (lift J X (J (EuclideanSpace.single j 1)))=X i j := by
  rw [lift_intertwines,J.inner_map_map]
  simp (config := {congrConsts := false}) [matrixOperator,Matrix.toEuclideanLin_apply,EuclideanSpace.inner_single_left,
    Matrix.mulVec,EuclideanSpace.single_apply]

theorem lift_zero (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) : lift J (0 : CMatrix I I)=0 := by
  ext u
  simp (config := {congrConsts := false}) [lift,matrixOperator]

theorem lift_add (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X Y : CMatrix I I) :
    lift J (X+Y)=lift J X+lift J Y := by
  ext u
  simp (config := {congrConsts := false}) [lift,matrixOperator,map_add]

theorem lift_sub (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X Y : CMatrix I I) :
    lift J (X-Y)=lift J X-lift J Y := by
  ext u
  simp (config := {congrConsts := false}) [lift,matrixOperator,map_sub]

theorem lift_sum {O : Type} [Fintype O] (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (X : O → CMatrix I I) : lift J (∑ o,X o)=∑ o,lift J (X o) := by
  ext u
  simp (config := {congrConsts := false}) [lift,matrixOperator,map_sum]

theorem lift_positive (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (X : CMatrix I I) (hX : X.PosSemidef) : (lift J X).IsPositive := by
  have hp : (matrixOperator X).IsPositive := by
    change (Matrix.toEuclideanLin X).IsPositive
    exact Matrix.isPositive_toEuclideanLin_iff.mpr hX
  exact hp.conj_adjoint J.toContinuousLinearMap

def code (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) : F →L[ℂ] F := lift J 1

theorem code_square (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    (code J).comp (code J)=code J := by
  rw [code,lift_mul,Matrix.one_mul]

theorem code_adjoint (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    (code J).adjoint=code J := by rw [code,lift_adjoint,Matrix.conjTranspose_one]

theorem code_intertwines (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (v : EuclideanSpace ℂ I) : code J (J v)=J v := by
  rw [code,lift_intertwines]
  congr 1
  simp (config := {congrConsts := false}) [matrixOperator]

theorem complement_zero_on_code (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (v : EuclideanSpace ℂ I) : (1-code J) (J v)=0 := by
  simp (config := {congrConsts := false}) [code_intertwines]

theorem code_lift (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) :
    (code J).comp (lift J X)=lift J X := by rw [code,lift_mul,Matrix.one_mul]

theorem lift_code (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) :
    (lift J X).comp (code J)=lift J X := by rw [code,lift_mul,Matrix.mul_one]

/-- Full ambient source-frame instrument. The third outcome is the ENTIRE
completed-Hilbert code complement, including unused auxiliary sectors. -/
def frameK (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (s : C2D3OperationalTomography.Setting I) (o : Fin 3) : F →L[ℂ] F :=
  if o=2 then 1-code J else lift J (C2D3OperationalTomography.sourceK s o)

theorem frameK_complete (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (s : C2D3OperationalTomography.Setting I) :
    (∑ o : Fin 3,(frameK J s o).adjoint.comp (frameK J s o))=1 := by
  have hg (o : Fin 3) :
      (lift J (C2D3OperationalTomography.sourceK s o)).adjoint.comp
        (lift J (C2D3OperationalTomography.sourceK s o))=
          lift J (C2D3OperationalTomography.sourceK s o) := by
    rw [lift_adjoint,(C2D3OperationalTomography.sourceK_hermitian s o).eq,
      lift_mul,C2D3OperationalTomography.sourceK_square]
  have hc : (1-code J).adjoint.comp (1-code J)=1-code J := by
    rw [map_sub]
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id,code_adjoint,
      ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,code_square]
    abel
  rw [Fin.sum_univ_three]
  simp (config := {congrConsts := false}) only [frameK,show (0 : Fin 3)≠2 by decide,show (1 : Fin 3)≠2 by decide,
    ite_false,ite_true]
  rw [hg,hg,hc]
  change lift J (C2D3OperationalTomography.frame s)+
    lift J (1-C2D3OperationalTomography.frame s)+(1-code J)=1
  rw [lift_sub]
  change lift J (C2D3OperationalTomography.frame s)+
    (code J-lift J (C2D3OperationalTomography.frame s))+(1-code J)=1
  abel

theorem frameK_intertwines (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (s : C2D3OperationalTomography.Setting I) (o : Fin 3) (v : EuclideanSpace ℂ I) :
    frameK J s o (J v)=J (matrixOperator (C2D3OperationalTomography.sourceK s o) v) := by
  by_cases ho : o=2
  · subst o
    simp (config := {congrConsts := false}) [frameK,complement_zero_on_code,C2D3OperationalTomography.sourceK,matrixOperator]
  · rw [frameK,if_neg ho,lift_intertwines]

theorem frame_update_return (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (s : C2D3OperationalTomography.Setting I) (o : Fin 3) (X : CMatrix I I) :
    ((frameK J s o).comp (lift J X)).comp (frameK J s o).adjoint=
      lift J (C2D3OperationalTomography.sourceUpdate s o X) := by
  by_cases ho : o=2
  · subst o
    have hc : (1-code J).comp (lift J X)=0 := by
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,code_lift,sub_self]
    rw [frameK,if_pos rfl,hc]
    simp (config := {congrConsts := false}) [C2D3OperationalTomography.sourceUpdate,C2D3OperationalTomography.sourceK,lift_zero]
  · rw [frameK,if_neg ho,lift_adjoint,lift_mul,lift_mul]
    rfl

/-- Readout of an arbitrary encoded mixed source. This finite source trace is
also the Born pairing with its finite-rank positive lifted density. -/
def readout (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (A : F →L[ℂ] F)
    (X : CMatrix I I) : ℂ :=
  ∑ i : I,∑ j : I,X i j * inner ℂ (J (EuclideanSpace.single j 1))
    (A (J (EuclideanSpace.single i 1)))

theorem readout_return (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (O X : CMatrix I I) : readout J (lift J O) X=Matrix.trace (O*X) := by
  simp (config := {congrConsts := false}) only [readout,lift_coefficient,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

end FiniteOperator

/-! Physical bulk cells are multiplication operators, not rank-one source
code projectors. The following construction acts on ALL native L2 vectors.
Its reject is the off-stage bulk PLUS the entire countable auxiliary space. -/

def bulkCutValue (s : Set (Attached P)) (hs : MeasurableSet s) (u : Bulk P) : Bulk P :=
  (MemLp.indicator hs (Lp.memLp u)).toLp (s.indicator u)

theorem bulkCutValue_ae (s : Set (Attached P)) (hs : MeasurableSet s) (u : Bulk P) :
    bulkCutValue P s hs u =ᵐ[nativeVolume P] s.indicator u :=
  (MemLp.indicator hs (Lp.memLp u)).coeFn_toLp

def bulkCut (s : Set (Attached P)) (hs : MeasurableSet s) : Bulk P →L[ℂ] Bulk P := by
  let T : Bulk P →ₗ[ℂ] Bulk P :=
    { toFun := bulkCutValue P s hs
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [bulkCutValue_ae P s hs (u+v),bulkCutValue_ae P s hs u,
          bulkCutValue_ae P s hs v,Lp.coeFn_add u v,
          Lp.coeFn_add (bulkCutValue P s hs u) (bulkCutValue P s hs v)]
          with x hsum hu hv huv hcuts
        by_cases hx : x∈s <;> simp_all (config := {congrConsts := false})
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [bulkCutValue_ae P s hs (c • u),bulkCutValue_ae P s hs u,
          Lp.coeFn_smul c u,Lp.coeFn_smul c (bulkCutValue P s hs u)]
          with x hsum hu hcu hcut
        by_cases hx : x∈s <;> simp_all (config := {congrConsts := false}) }
  apply T.mkContinuous 1
  intro u
  change ‖bulkCutValue P s hs u‖≤1*‖u‖
  rw [bulkCutValue,Lp.norm_toLp,one_mul,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le u)

theorem bulkCut_ae (s : Set (Attached P)) (hs : MeasurableSet s) (u : Bulk P) :
    bulkCut P s hs u =ᵐ[nativeVolume P] s.indicator u := by
  change bulkCutValue P s hs u =ᵐ[nativeVolume P] s.indicator u
  exact bulkCutValue_ae P s hs u

theorem bulkCut_inter (s t : Set (Attached P)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (u : Bulk P) : bulkCut P s hs (bulkCut P t ht u)=bulkCut P (s∩t) (hs.inter ht) u := by
  apply Lp.ext
  filter_upwards [bulkCut_ae P s hs (bulkCut P t ht u),bulkCut_ae P t ht u,
    bulkCut_ae P (s∩t) (hs.inter ht) u] with x hst ht' hi
  by_cases hxs : x∈s <;> by_cases hxt : x∈t <;> simp_all (config := {congrConsts := false})

theorem bulkCut_self (s : Set (Attached P)) (hs : MeasurableSet s) (u : Bulk P) :
    bulkCut P s hs (bulkCut P s hs u)=bulkCut P s hs u := by
  simpa (config := {congrConsts := false}) only [inter_self] using bulkCut_inter P s s hs hs u

theorem bulkCut_cellVector (n : ℕ) (i j : Sample P n) :
    bulkCut P (nativeCell P n i) (nativeCell_measurable P n i) (cellVector P n j)=
      if i=j then cellVector P n j else 0 := by
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    apply Lp.ext
    filter_upwards [bulkCut_ae P (nativeCell P n i) (nativeCell_measurable P n i)
      (cellVector P n i),cellVector_ae P n i] with x hc hi
    by_cases hx : x∈nativeCell P n i <;> simp_all (config := {congrConsts := false})
  · rw [if_neg hij]
    apply Lp.ext
    filter_upwards [bulkCut_ae P (nativeCell P n i) (nativeCell_measurable P n i)
      (cellVector P n j),cellVector_ae P n j,Lp.coeFn_zero ℂ 2 (nativeVolume P)] with x hc hj hz
    have hn : ¬(x∈nativeCell P n i ∧ x∈nativeCell P n j) := by
      rintro ⟨hi,hj⟩
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hij) hi hj
    by_cases hxi : x∈nativeCell P n i <;> by_cases hxj : x∈nativeCell P n j <;> simp_all (config := {congrConsts := false})

def nativeCut (s : Set (Attached P)) (hs : MeasurableSet s) : H P →L[ℂ] H P :=
  (bulkEmbedding P).toContinuousLinearMap.comp
    ((bulkCut P s hs).comp (WithLp.fstL 2 ℂ (Bulk P) (Aux P)))

theorem nativeCut_apply (s : Set (Attached P)) (hs : MeasurableSet s) (u : H P) :
    nativeCut P s hs u=bulkEmbedding P (bulkCut P s hs (WithLp.ofLp u).1) := rfl

theorem nativeCut_auxiliary (s : Set (Attached P)) (hs : MeasurableSet s)
    (a : Aux P) : nativeCut P s hs (WithLp.toLp 2 (0,a))=0 := by
  change bulkEmbedding P (bulkCut P s hs 0)=0
  rw [map_zero,map_zero]

theorem nativeCut_self (s : Set (Attached P)) (hs : MeasurableSet s) :
    (nativeCut P s hs).comp (nativeCut P s hs)=nativeCut P s hs := by
  ext u
  change bulkEmbedding P (bulkCut P s hs (bulkCut P s hs (WithLp.ofLp u).1))=_
  rw [bulkCut_self]
  rfl

theorem nativeCut_adjoint (s : Set (Attached P)) (hs : MeasurableSet s) :
    (nativeCut P s hs).adjoint=nativeCut P s hs := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (WithLp.toLp 2 (bulkCut P s hs (WithLp.ofLp v).1,(0 : Aux P))) u =
    inner ℂ v (WithLp.toLp 2 (bulkCut P s hs (WithLp.ofLp u).1,(0 : Aux P)))
  simp (config := {congrConsts := false}) only [WithLp.prod_inner_apply,inner_zero_left,inner_zero_right,add_zero]
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bulkCut_ae P s hs (WithLp.ofLp v).1,
    bulkCut_ae P s hs (WithLp.ofLp u).1] with x hv hu
  by_cases hx : x∈s <;> simp_all (config := {congrConsts := false})

theorem nativeCellCut_basis (n : ℕ) (i j : Sample P n) :
    nativeCut P (nativeCell P n i) (nativeCell_measurable P n i) (basis P n j)=
      if i=j ∧ 0<(weight P n j).toReal then basis P n j else 0 := by
  by_cases hj : 0<(weight P n j).toReal
  · rw [basis,if_pos hj]
    change bulkEmbedding P (bulkCut P (nativeCell P n i) (nativeCell_measurable P n i)
      (((Real.sqrt (weight P n j).toReal : ℂ)⁻¹) • cellVector P n j))=_
    rw [map_smul,bulkCut_cellVector]
    by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij,hj,basis]
  · rw [basis,if_neg hj]
    simp (config := {congrConsts := false}) [auxiliary,nativeCut_auxiliary,hj]

/-- A null-volume original cell is a zero physical multiplier, although its
source basis vector has norm one and lives in the auxiliary space. -/
theorem nativeCellCut_zero_weight (n : ℕ) (i : Sample P n) (hi : weight P n i=0) :
    nativeCut P (nativeCell P n i) (nativeCell_measurable P n i)=0 := by
  ext u
  rw [nativeCut_apply]
  have hz : bulkCut P (nativeCell P n i) (nativeCell_measurable P n i) (WithLp.ofLp u).1=0 := by
    apply Lp.ext
    have hnull : nativeVolume P (nativeCell P n i)=0 := by rw [nativeCell_mass,hi]
    have hmem : ∀ᵐ x ∂nativeVolume P,x∉nativeCell P n i := by
      simpa (config := {congrConsts := false}) only [ae_iff,not_not,Set.setOf_mem_eq] using hnull
    filter_upwards [bulkCut_ae P (nativeCell P n i) (nativeCell_measurable P n i)
      (WithLp.ofLp u).1,hmem,Lp.coeFn_zero ℂ 2 (nativeVolume P)] with x hc hx h0
    rw [hc,indicator_of_notMem hx]
    exact h0.symm
  rw [hz,map_zero]
  rfl

def nativeReject (n : ℕ) : H P →L[ℂ] H P :=
  1-nativeCut P (targetStage P n) (targetStage_measurable P n)

theorem nativeReject_auxiliary (n : ℕ) (a : Aux P) :
    nativeReject P n (WithLp.toLp 2 (0,a))=WithLp.toLp 2 (0,a) := by
  simp (config := {congrConsts := false}) [nativeReject,nativeCut_auxiliary]

theorem nativeReject_bulk_ae (n : ℕ) (u : H P) :
    ((WithLp.ofLp (nativeReject P n u)).1 : Attached P → ℂ) =ᵐ[nativeVolume P]
      (targetStage P n)ᶜ.indicator (WithLp.ofLp u).1 := by
  change ((WithLp.ofLp u).1-bulkCut P (targetStage P n) (targetStage_measurable P n)
    (WithLp.ofLp u).1 : Bulk P) =ᵐ[nativeVolume P] _
  filter_upwards [Lp.coeFn_sub (WithLp.ofLp u).1
    (bulkCut P (targetStage P n) (targetStage_measurable P n) (WithLp.ofLp u).1),
    bulkCut_ae P (targetStage P n) (targetStage_measurable P n) (WithLp.ofLp u).1]
      with x hsub hcut
  by_cases hx : x∈targetStage P n <;> simp_all (config := {congrConsts := false})

theorem nativeCellCut_sum (n : ℕ) :
    (∑ i : Sample P n,nativeCut P (nativeCell P n i) (nativeCell_measurable P n i))=
      nativeCut P (targetStage P n) (targetStage_measurable P n) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.sum_apply]
  change (∑ i : Sample P n,bulkEmbedding P
    (bulkCut P (nativeCell P n i) (nativeCell_measurable P n i) (WithLp.ofLp u).1))=_
  rw [← map_sum]
  change bulkEmbedding P
    (∑ i : Sample P n,bulkCut P (nativeCell P n i) (nativeCell_measurable P n i)
      (WithLp.ofLp u).1) =
    bulkEmbedding P (bulkCut P (targetStage P n) (targetStage_measurable P n)
      (WithLp.ofLp u).1)
  apply congrArg (fun v : Bulk P => bulkEmbedding P v)
  apply Lp.ext
  have he (s : Finset (Sample P n)) :
      (∑ i ∈ s,bulkCut P (nativeCell P n i) (nativeCell_measurable P n i)
        (WithLp.ofLp u).1 : Bulk P) =ᵐ[nativeVolume P]
      (fun x => ∑ i ∈ s,(nativeCell P n i).indicator (WithLp.ofLp u).1 x) := by
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (nativeVolume P))
    | @insert i s hi ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans ((bulkCut_ae P _ _ _).add ih)
  filter_upwards [he Finset.univ,
    bulkCut_ae P (targetStage P n) (targetStage_measurable P n) (WithLp.ofLp u).1]
      with x hsum hstage
  rw [hsum,hstage]
  have indicator_identity (i : Sample P n) :
      (nativeCell P n i).indicator (WithLp.ofLp u).1 x =
        (WithLp.ofLp u).1 x * (nativeCell P n i).indicator (fun _ => (1 : ℂ)) x := by
    by_cases hi : x∈nativeCell P n i <;> simp (config := {congrConsts := false}) [hi]
  simp_rw (config := {congrConsts := false}) [indicator_identity]
  have hp := pullback_partition P n (fun _ => (WithLp.ofLp u).1 x) x
  by_cases hx : x∈targetStage P n <;> simpa (config := {congrConsts := false}) [pullback,hx,smul_eq_mul] using hp.symm

theorem nativeReject_adjoint (n : ℕ) :
    (nativeReject P n).adjoint=nativeReject P n := by
  simp (config := {congrConsts := false}) [nativeReject,ContinuousLinearMap.one_def,map_sub,nativeCut_adjoint]

theorem nativeReject_square (n : ℕ) :
    (nativeReject P n).comp (nativeReject P n)=nativeReject P n := by
  simp (config := {congrConsts := false}) only [nativeReject,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,nativeCut_self]
  abel

def nativeOutcome (n : ℕ) (o : Option (Sample P n)) : H P →L[ℂ] H P :=
  o.elim (nativeReject P n) (fun i => nativeCut P (nativeCell P n i) (nativeCell_measurable P n i))

/-- Actual bulk multiplication plus full reject is a complete projective
instrument on the ENTIRE H_P, including every non-code and auxiliary vector. -/
theorem nativeOutcome_complete (n : ℕ) :
    (∑ o : Option (Sample P n),(nativeOutcome P n o).adjoint.comp (nativeOutcome P n o))=1 := by
  rw [Fintype.sum_option]
  simp (config := {congrConsts := false}) only [nativeOutcome,Option.elim_none,Option.elim_some,nativeCut_adjoint,
    nativeCut_self,nativeReject_adjoint,nativeReject_square,nativeCellCut_sum]
  change (1-nativeCut P (targetStage P n) (targetStage_measurable P n))+
    nativeCut P (targetStage P n) (targetStage_measurable P n)=1
  abel

theorem nativeOutcome_update_positive (n : ℕ) (o : Option (Sample P n))
    (X : H P →L[ℂ] H P) (hX : X.IsPositive) :
    ((nativeOutcome P n o).comp (X.comp (nativeOutcome P n o).adjoint)).IsPositive :=
  hX.conj_adjoint (nativeOutcome P n o)

/-- Exact equality with the source projectors is restricted to this stage's
encoded subspace. No equality on arbitrary ambient L2 vectors is inferred. -/
theorem nativeCellCut_stage_return (n : ℕ) (i : Sample P n)
    (c : EuclideanSpace ℂ (Sample P n)) :
    nativeOutcome P n (some i) (stageIsometry P n c)=
      if 0<(weight P n i).toReal then c i • basis P n i else 0 := by
  rw [stageIsometry_apply,map_sum]
  simp_rw (config := {congrConsts := false}) [map_smul]
  change (∑ j : Sample P n,c j •
    nativeCut P (nativeCell P n i) (nativeCell_measurable P n i) (basis P n j))=_
  simp_rw (config := {congrConsts := false}) [nativeCellCut_basis]
  by_cases hi : 0<(weight P n i).toReal <;> simp (config := {congrConsts := false}) [hi,smul_ite,ite_and,eq_comm]

/-! Finite protocol source-vs-bulk distinction. The full finite Config is
kept for CP and complement returns; its code is identified with the actual
native tensor columns through same_native_tensor_site_entry below. -/

section MixedField
variable (Mat : Type) [Fintype Mat] [DecidableEq Mat]

def fieldDensity (n : ℕ) (ρ : Density (Source P Mat n)) : K P Mat →L[ℂ] K P Mat :=
  FiniteOperator.lift (fieldIsometry P Mat n) ρ.matrix

def fieldFrameK (n : ℕ) (s : C2D3OperationalTomography.Setting (Source P Mat n))
    (o : Fin 3) : K P Mat →L[ℂ] K P Mat :=
  FiniteOperator.frameK (fieldIsometry P Mat n) s o

theorem fieldFrame_complete (n : ℕ)
    (s : C2D3OperationalTomography.Setting (Source P Mat n)) :
    (∑ o : Fin 3,(fieldFrameK P Mat n s o).adjoint.comp (fieldFrameK P Mat n s o))=1 :=
  FiniteOperator.frameK_complete (fieldIsometry P Mat n) s

theorem fieldFrame_update_return (n : ℕ)
    (s : C2D3OperationalTomography.Setting (Source P Mat n)) (o : Fin 3)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    ((fieldFrameK P Mat n s o).comp (FiniteOperator.lift (fieldIsometry P Mat n) X)).comp
      (fieldFrameK P Mat n s o).adjoint=
      FiniteOperator.lift (fieldIsometry P Mat n) (C2D3OperationalTomography.sourceUpdate s o X) :=
  FiniteOperator.frame_update_return (fieldIsometry P Mat n) s o X

theorem fieldDensity_positive (n : ℕ) (ρ : Density (Source P Mat n)) :
    (fieldDensity P Mat n ρ).IsPositive :=
  FiniteOperator.lift_positive _ _ ρ.positive

/-- EVERY complex entry, across both ordered materials and all three native
spatial/auxiliary indices. No product or pure-state restriction. -/
theorem fieldDensity_entry (n : ℕ) (ρ : Density (Source P Mat n))
    (r s : Source P Mat n) :
    inner ℂ (fieldColumn P Mat n r) (fieldDensity P Mat n ρ (fieldColumn P Mat n s))=
      ρ.matrix r s := by
  have hr : fieldIsometry P Mat n (EuclideanSpace.single r 1)=fieldColumn P Mat n r := by
    change (∑ t : Source P Mat n,(EuclideanSpace.single r (1 : ℂ)) t •
      fieldColumn P Mat n t)=_
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply]
  have hs : fieldIsometry P Mat n (EuclideanSpace.single s 1)=fieldColumn P Mat n s := by
    change (∑ t : Source P Mat n,(EuclideanSpace.single s (1 : ℂ)) t •
      fieldColumn P Mat n t)=_
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply]
  rw [← hr,← hs]
  exact FiniteOperator.lift_coefficient _ _ r s

def siteDensity (n : ℕ) (ρ : Density (Source P Mat n)) : Density (Config P Mat n) :=
  ρ.encode (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) C2D3DistributedField.siteEncoder_isometry

/-- General encoding extension of the accepted product-input field theorem. -/
theorem mixed_sourceDensityKernel_return (n : ℕ) (ρ : Density (Source P Mat n)) :
    C2D3DistributedField.sourceDensityKernel (siteDensity P Mat n ρ).matrix=ρ.matrix := by
  change ((Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) *
    ((C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) * ρ.matrix * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))))) *
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))=_
  simp (config := {congrConsts := false}) only [← Matrix.mul_assoc]
  rw [C2D3DistributedField.siteEncoder_isometry,Matrix.one_mul]
  rw [Matrix.mul_assoc,C2D3DistributedField.siteEncoder_isometry,Matrix.mul_one]

theorem same_native_tensor_site_entry (n : ℕ) (ρ : Density (Source P Mat n))
    (r s : Source P Mat n) :
    C2D3DistributedField.sourceDensityKernel (siteDensity P Mat n ρ).matrix r s=
      inner ℂ (fieldColumn P Mat n r) (fieldDensity P Mat n ρ (fieldColumn P Mat n s)) := by
  rw [mixed_sourceDensityKernel_return,fieldDensity_entry]

theorem mixed_full_material_return (n : ℕ) (ρ : Density (Source P Mat n)) :
    C2D3DistributedField.materialKernel (siteDensity P Mat n ρ).matrix=ρ.marginalRight.matrix := by
  rw [C2D3DistributedField.materialKernel,mixed_sourceDensityKernel_return]
  rfl

def materialOperator (n : ℕ) (O : CMatrix (Material Mat) (Material Mat)) :
    K P Mat →L[ℂ] K P Mat :=
  FiniteOperator.lift (fieldIsometry P Mat n)
    (O ⊗ₖ (1 : CMatrix (Position P n) (Position P n)))

theorem mixed_material_readout_return (n : ℕ) (ρ : Density (Source P Mat n))
    (O : CMatrix (Material Mat) (Material Mat)) :
    FiniteOperator.readout (fieldIsometry P Mat n) (materialOperator P Mat n O) ρ.matrix=
      Matrix.trace (O*ρ.marginalRight.matrix) := by
  have trace_return {A B : Type} [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B] (V : CMatrix A A)
      (R : CMatrix (A×B) (A×B)) :
      Matrix.trace ((V ⊗ₖ (1 : CMatrix B B))*R)=
        Matrix.trace (V*partialTraceRight R) := by
    simp (config := {congrConsts := false}) only [Matrix.trace,Matrix.diag_apply,
      Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
      Matrix.one_apply,partialTraceRight]
    simp (config := {congrConsts := false}) only [mul_ite,mul_one,mul_zero,
      ite_mul,one_mul,zero_mul]
    simp (config := {congrConsts := false}) only [Finset.sum_ite_eq,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp_rw (config := {congrConsts := false}) [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [materialOperator,FiniteOperator.readout_return]
  change Matrix.trace ((O ⊗ₖ (1 : CMatrix (Position P n) (Position P n)))*ρ.matrix)=
    Matrix.trace (O*partialTraceRight ρ.matrix)
  exact trace_return O ρ.matrix

/- The retained finite source frame reports its original labels, including
all auxiliary labels. These reports are NOT native volume outcomes. -/
theorem source_frame_complete (n : ℕ) :
    (∑ o : C2D3FiniteNativeProtocol.Report (E := Sample P n) (P := Mat),
      (C2D3FiniteNativeProtocol.nativeK o).conjTranspose *
        C2D3FiniteNativeProtocol.nativeK o)=
      (1 : CMatrix (Config P Mat n) (Config P Mat n)) :=
  C2D3FiniteNativeProtocol.nativeK_complete

theorem source_frame_all_words (n : ℕ) (ρ : Density (Source P Mat n))
    (w : List (C2D3FiniteNativeProtocol.Report (E := Sample P n) (P := Mat))) :
    C2D3FiniteNativeProtocol.wordUpdate C2D3FiniteNativeProtocol.nativeLabel
      (siteDensity P Mat n ρ).matrix w=
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
      C2D3FiniteNativeProtocol.wordUpdate C2D3FiniteNativeProtocol.sourceLabel ρ.matrix w *
        (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) :=
  C2D3FiniteNativeProtocol.all_word_updates_return w ρ.matrix

theorem source_frame_all_leaves (n : ℕ) (ρ : Density (Source P Mat n))
    (T : C2D3FiniteNativeProtocol.ReadTree
      (C2D3FiniteNativeProtocol.Report (E := Sample P n) (P := Mat)))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T) :
    C2D3FiniteNativeProtocol.leafUpdate C2D3FiniteNativeProtocol.nativeLabel T l
      (siteDensity P Mat n ρ).matrix=
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
      C2D3FiniteNativeProtocol.leafUpdate C2D3FiniteNativeProtocol.sourceLabel T l ρ.matrix *
        (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) :=
  C2D3FiniteNativeProtocol.all_tree_leaf_updates_return T l ρ.matrix

theorem source_frame_all_leaf_probabilities (n : ℕ) (ρ : Density (Source P Mat n))
    (T : C2D3FiniteNativeProtocol.ReadTree
      (C2D3FiniteNativeProtocol.Report (E := Sample P n) (P := Mat)))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T) :
    Matrix.trace (C2D3FiniteNativeProtocol.leafUpdate C2D3FiniteNativeProtocol.nativeLabel T l
      (siteDensity P Mat n ρ).matrix)=
      Matrix.trace (C2D3FiniteNativeProtocol.leafUpdate C2D3FiniteNativeProtocol.sourceLabel T l ρ.matrix) :=
  C2D3FiniteNativeProtocol.all_tree_leaf_probabilities_return T l ρ.matrix

def tomographyData (n : ℕ) (ρ : Density (Source P Mat n)) :
    C2D3OperationalTomography.Setting (Source P Mat n) → ℝ := fun s =>
  (Matrix.trace (C2D3OperationalTomography.nativeUpdate
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) s 0 (siteDensity P Mat n ρ).matrix)).re

/-- Existing basis/real/imaginary frame inversion is consumed unchanged.
Its full Config reject includes every Config complement basis vector. -/
theorem tomography_reconstruction (n : ℕ) (ρ : Density (Source P Mat n)) :
    C2D3OperationalTomography.reconstruct (tomographyData P Mat n ρ)=ρ.matrix :=
  C2D3OperationalTomography.encoded_real_data_reconstruction
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) C2D3DistributedField.siteEncoder_isometry ρ.matrix ρ.positive

theorem same_native_tensor_tomography_readout (n : ℕ) (ρ : Density (Source P Mat n))
    (s : C2D3OperationalTomography.Setting (Source P Mat n)) :
    (FiniteOperator.readout (fieldIsometry P Mat n)
      (FiniteOperator.lift (fieldIsometry P Mat n) (C2D3OperationalTomography.frame s)) ρ.matrix).re=
      tomographyData P Mat n ρ s := by
  rw [FiniteOperator.readout_return]
  exact congrArg Complex.re (C2D3OperationalTomography.native_selected_mass
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) C2D3DistributedField.siteEncoder_isometry s ρ.matrix).symm

theorem tomography_complete (n : ℕ) (s : C2D3OperationalTomography.Setting (Source P Mat n)) :
    (∑ o : Fin 3,(C2D3OperationalTomography.nativeK (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) s o).conjTranspose *
      C2D3OperationalTomography.nativeK (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) s o)=
      (1 : CMatrix (Config P Mat n) (Config P Mat n)) :=
  C2D3OperationalTomography.native_complete (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))
    C2D3DistributedField.siteEncoder_isometry s

theorem tomography_completely_positive (n : ℕ)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (s : C2D3OperationalTomography.Setting (Source P Mat n)) (o : Fin 3)
    (X : CMatrix (Config P Mat n × Anc) (Config P Mat n × Anc)) (hX : X.PosSemidef) :
    (matrixAmplification (C2D3OperationalTomography.nativeUpdate
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) s o) X).PosSemidef :=
  C2D3OperationalTomography.native_update_completely_positive
    (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) s o X hX

theorem tomography_all_leaves (n : ℕ) (ρ : Density (Source P Mat n))
    (T : C2D3OperationalTomography.Protocol (Source P Mat n))
    (l : C2D3OperationalTomography.Leaves T) :
    C2D3OperationalTomography.nativeLeaf (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) T l
      (siteDensity P Mat n ρ).matrix=
      C2D3OperationalTomography.lift (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))
        (C2D3OperationalTomography.sourceLeaf T l ρ.matrix) :=
  C2D3OperationalTomography.all_leaf_updates_return (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))
    C2D3DistributedField.siteEncoder_isometry T l ρ.matrix

theorem tomography_all_leaf_probabilities (n : ℕ) (ρ : Density (Source P Mat n))
    (T : C2D3OperationalTomography.Protocol (Source P Mat n))
    (l : C2D3OperationalTomography.Leaves T) :
    Matrix.trace (C2D3OperationalTomography.nativeLeaf (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) T l
      (siteDensity P Mat n ρ).matrix)=
      Matrix.trace (C2D3OperationalTomography.sourceLeaf T l ρ.matrix) :=
  C2D3OperationalTomography.all_leaf_probabilities_return (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))
    C2D3DistributedField.siteEncoder_isometry T l ρ.matrix

/-- A distinct physical finite readout: report ALL three native cells only
when all three original weights are positive. Every ghost spatial sector is
reject; both ordered material registers remain in each selected density. -/
def bulkSourceLabel (n : ℕ) (r : Source P Mat n) : Option (Position P n) :=
  if 0<(weight P n r.2.1).toReal ∧ 0<(weight P n r.2.2.1).toReal ∧
      0<(weight P n r.2.2.2).toReal then some r.2 else none

def bulkConfigLabel (n : ℕ) (c : Config P Mat n) : Option (Position P n) :=
  if h : ∃ r : Source P Mat n,C2D3DistributedField.placement r=c then
    bulkSourceLabel P Mat n (Classical.choose h) else none

theorem bulkConfigLabel_placement (n : ℕ) (r : Source P Mat n) :
    bulkConfigLabel P Mat n (C2D3DistributedField.placement r)=bulkSourceLabel P Mat n r := by
  have hex : ∃ s : Source P Mat n,C2D3DistributedField.placement s=
      C2D3DistributedField.placement r := ⟨r,rfl⟩
  have he : Classical.choose hex=r :=
    C2D3DistributedField.placement_injective (Classical.choose_spec hex)
  simp (config := {congrConsts := false}) [bulkConfigLabel,hex,he]

theorem bulkSourceLabel_zero_reject (n : ℕ) (r : Source P Mat n)
    (hz : weight P n r.2.1=0 ∨ weight P n r.2.2.1=0 ∨ weight P n r.2.2.2=0) :
    bulkSourceLabel P Mat n r=none := by
  rcases hz with h|h|h <;> simp (config := {congrConsts := false}) [bulkSourceLabel,h]

theorem bulkConfigLabel_off_code_reject (n : ℕ) (c : Config P Mat n)
    (hc : c∉Set.range (C2D3DistributedField.placement (E := Sample P n) (P := Mat))) :
    bulkConfigLabel P Mat n c=none := by
  have he : ¬∃ r : Source P Mat n,C2D3DistributedField.placement r=c := hc
  simp (config := {congrConsts := false}) only [bulkConfigLabel,dif_neg he]

theorem bulk_finite_complete (n : ℕ) :
    (∑ o : Option (Position P n),
      (C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o).conjTranspose *
        C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o)=1 :=
  C2D3FiniteNativeProtocol.projector_complete _

theorem bulk_finite_intertwines (n : ℕ) (o : Option (Position P n)) :
    C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o *
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))=
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
        C2D3FiniteNativeProtocol.projector (bulkSourceLabel P Mat n) o := by
  ext c r
  delta C2D3DistributedField.siteEncoder
  rw [mul_basisEncoding]
  simp (config := {congrConsts := false}) only [C2D3FiniteNativeProtocol.projector,Matrix.mul_diagonal]
  by_cases hc : c=C2D3DistributedField.placement r
  · subst c
    simp (config := {congrConsts := false}) [basisEncoding,bulkConfigLabel_placement]
  · simp (config := {congrConsts := false}) [Matrix.diagonal_apply,basisEncoding,hc]

theorem bulk_finite_update_return (n : ℕ) (o : Option (Position P n))
    (ρ : Density (Source P Mat n)) :
    C2D3FiniteNativeProtocol.update (bulkConfigLabel P Mat n) o
      (siteDensity P Mat n ρ).matrix=
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
        C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o ρ.matrix *
          (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) := by
  have hadj := congrArg Matrix.conjTranspose (bulk_finite_intertwines P Mat n o)
  simp (config := {congrConsts := false}) only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hadj
  unfold C2D3FiniteNativeProtocol.update
  change _ * ((C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) * ρ.matrix *
    (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)))) * _=_
  calc
    _ = (C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o *
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) * ρ.matrix *
      ((Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) *
        (C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o).conjTranspose) := by
      simp (config := {congrConsts := false}) only [Matrix.mul_assoc]
    _ = _ := by rw [bulk_finite_intertwines,hadj]; simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

theorem bulk_finite_completely_positive (n : ℕ) (o : Option (Position P n))
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (X : CMatrix (Config P Mat n × Anc) (Config P Mat n × Anc)) (hX : X.PosSemidef) :
    (matrixAmplification (C2D3FiniteNativeProtocol.update (bulkConfigLabel P Mat n) o) X).PosSemidef := by
  have he : C2D3FiniteNativeProtocol.update (bulkConfigLabel P Mat n) o=
      krausMap (fun _ : Fin 1 => C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o) := by
    funext Y
    simp (config := {congrConsts := false}) only [C2D3FiniteNativeProtocol.update,krausMap,Fintype.sum_unique]
  rw [he]
  exact matrixAmplification_kraus_positive _ X hX

end MixedField

end SixBirdsQGGR.Continuum.C2KerrNativeCellQuantum
end
