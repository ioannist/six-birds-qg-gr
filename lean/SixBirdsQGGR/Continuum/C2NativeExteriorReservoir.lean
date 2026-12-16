import Mathlib
import SixBirdsQGGR.Continuum.C2ContinuousTestReturn
import SixBirdsQGGR.Continuum.KruskalMassRecovery

/-!
ORIGINAL V2.C2.JOINT: source-only constructive exterior reservoirs on the SAME
actual native carrier/measure. No uncompiled P4948 theorem is imported. Its
explicit boost-box method is reproduced and strengthened to BOTH exteriors.
No global payload/protocol completion is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal

namespace SixBirdsQGGR.Continuum.C2NativeExteriorReservoir
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling

/-- false = U>0,V<0; true = U<0,V>0. Full actual sphere is retained. -/
def exterior (side : Bool) : Set FullTarget := if side then
  {x | x.val.1 0 < 0 ∧ 0 < x.val.1 1} else {x | 0 < x.val.1 0 ∧ x.val.1 1 < 0}

theorem exteriors_incomparable (M : ℝ) (hM : 0 < M) {x y : FullTarget}
    (hx : x ∈ exterior false) (hy : y ∈ exterior true) :
    ¬ NativeCausal M hM x y ∧ ¬ NativeCausal M hM y x := by
  change 0 < x.val.1 0 ∧ x.val.1 1 < 0 at hx
  change y.val.1 0 < 0 ∧ 0 < y.val.1 1 at hy
  constructor
  · intro h
    have hb := (nativeCausal_invariant h).1
    linarith [hx.1, hy.1]
  · intro h
    have hb := (nativeCausal_invariant h).2.1
    linarith [hx.2, hy.2]

def uvCoordinates : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

def uvHomeomorph : E2 ≃ₜ ℝ × ℝ :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    (Homeomorph.piFinTwo (fun _ : Fin 2 => ℝ))

theorem uvCoordinates_apply (u : E2) : uvCoordinates u = (u 0, u 1) := rfl

theorem uvCoordinates_preserving : MeasurePreserving uvCoordinates
    (volume : Measure E2) ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

def boxScale (n : ℕ) : ℝ := 4 ^ n

theorem boxScale_pos (n : ℕ) : 0 < boxScale n := pow_pos (by norm_num) n

def coordinateBox (side : Bool) (n : ℕ) : Set (ℝ × ℝ) :=
  if side then
    Icc (-(1 / boxScale n)) (-(1 / (2 * boxScale n))) ×ˢ Icc (boxScale n) (2 * boxScale n)
  else
    Icc (boxScale n) (2 * boxScale n) ×ˢ Icc (-(1 / boxScale n)) (-(1 / (2 * boxScale n)))

def uvBox (side : Bool) (n : ℕ) : Set E2 := uvCoordinates ⁻¹' coordinateBox side n
def box (side : Bool) (n : ℕ) : Set ProductSpace := uvBox side n ×ˢ (univ : Set Sphere)

theorem coordinateBox_compact (side : Bool) (n : ℕ) : IsCompact (coordinateBox side n) := by
  cases side <;> exact isCompact_Icc.prod isCompact_Icc

theorem box_compact (side : Bool) (n : ℕ) : IsCompact (box side n) := by
  change IsCompact ((uvHomeomorph ⁻¹' coordinateBox side n) ×ˢ (univ : Set Sphere))
  exact ((uvHomeomorph.isCompact_preimage).mpr (coordinateBox_compact side n)).prod isCompact_univ

theorem box_measurable (side : Bool) (n : ℕ) : MeasurableSet (box side n) :=
  (box_compact side n).measurableSet

private theorem product_bounds {a u v : ℝ} (ha : 0 < a)
    (hu : u ∈ Icc a (2 * a)) (hv : v ∈ Icc (-(1/a)) (-(1/(2*a)))) :
    u * v ∈ Icc (-2 : ℝ) (-(1/2 : ℝ)) := by
  have hv0 : v ≤ 0 := hv.2.trans (neg_nonpos.mpr (by positivity))
  have hl := mul_le_mul_of_nonneg_left hv.1 ha.le
  have hh := mul_le_mul_of_nonneg_left hv.2 ha.le
  have hc1 : a * (-(1 / a)) = -1 := by field_simp [ha.ne'] <;> ring
  have hc2 : a * (-(1 / (2 * a))) = -(1/2 : ℝ) := by field_simp [ha.ne'] <;> ring
  rw [hc1] at hl
  rw [hc2] at hh
  have hleft := mul_le_mul_of_nonpos_right hu.2 hv0
  have hright := mul_le_mul_of_nonpos_right hu.1 hv0
  constructor <;> nlinarith

theorem uvBox_product_bounds (side : Bool) (n : ℕ) {u : E2} (hu : u ∈ uvBox side n) :
    u 0 * u 1 ∈ Icc (-2 : ℝ) (-(1/2 : ℝ)) := by
  cases side
  · exact product_bounds (boxScale_pos n) hu.1 hu.2
  · simpa (config := {congrConsts := false}) only [mul_comm] using product_bounds (boxScale_pos n) hu.2 hu.1

theorem box_native (side : Bool) (n : ℕ) : box side n ⊆ productDomain := by
  intro x hx
  have h := (uvBox_product_bounds side n hx.1).2
  change x.1 0 * x.1 1 < 1
  linarith

theorem native_box_exterior (side : Bool) (n : ℕ) {x : FullTarget}
    (hx : x.val ∈ box side n) : x ∈ exterior side := by
  have ha := boxScale_pos n
  cases side
  · change 0 < x.val.1 0 ∧ x.val.1 1 < 0
    exact ⟨ha.trans_le hx.1.1.1, hx.1.2.2.trans_lt (neg_lt_zero.mpr (by positivity))⟩
  · change x.val.1 0 < 0 ∧ 0 < x.val.1 1
    exact ⟨hx.1.1.2.trans_lt (neg_lt_zero.mpr (by positivity)), ha.trans_le hx.1.2.1⟩

theorem uvBox_volume (side : Bool) (n : ℕ) :
    (volume : Measure E2) (uvBox side n) = (1/2 : ℝ≥0∞) := by
  rw [uvBox, uvCoordinates_preserving.measure_preimage_equiv]
  have ha := boxScale_pos n
  have he : (2 * boxScale n - boxScale n) *
      (-(1 / (2 * boxScale n)) - -(1 / boxScale n)) = (1/2 : ℝ) := by
    field_simp [ha.ne'] <;> ring
  cases side
  · rw [coordinateBox, if_neg (by decide : (false : Bool) ≠ true), Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * boxScale n - boxScale n), he, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num
  · rw [coordinateBox, if_pos (show (true : Bool) = true from rfl), Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      mul_comm, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * boxScale n - boxScale n), he, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num

theorem box_base_volume (side : Bool) (n : ℕ) :
    ((volume : Measure E2).prod surface) (box side n) =
      (1/2 : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) := by
  rw [box, Measure.prod_prod, uvBox_volume, surface_total_area]

private theorem box_disjoint_of_lt (side : Bool) {m n : ℕ} (hmn : m < n) :
    Disjoint (box side m) (box side n) := by
  have hs : 4 * boxScale m ≤ boxScale n := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_iff.mpr hmn)
    simpa (config := {congrConsts := false}) only [boxScale, pow_succ, mul_comm] using h
  have hp := boxScale_pos m
  apply Set.disjoint_left.mpr
  intro x hxm hxn
  cases side
  · have hm : x.1 0 ≤ 2 * boxScale m := hxm.1.1.2
    have hn : boxScale n ≤ x.1 0 := hxn.1.1.1
    linarith
  · have hm : x.1 1 ≤ 2 * boxScale m := hxm.1.2.2
    have hn : boxScale n ≤ x.1 1 := hxn.1.2.1
    linarith

theorem boxes_disjoint (side : Bool) : Pairwise (fun m n : ℕ => Disjoint (box side m) (box side n)) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact box_disjoint_of_lt side h
  · exact (box_disjoint_of_lt side h).symm

def scalarDensity (M : ℝ) (hM : 0 < M) (s : ℝ) : ℝ :=
  16 * M^3 / C2Kruskal.radius M hM s * Real.exp (-C2Kruskal.radius M hM s / (2*M)) *
    (C2Kruskal.radius M hM s)^2

theorem scalarDensity_pos (M : ℝ) (hM : 0 < M) {s : ℝ} (hs : s < 1) :
    0 < scalarDensity M hM s := by
  have hr := (C2Kruskal.radius_spec M hM hs).1
  unfold scalarDensity
  exact mul_pos (mul_pos (div_pos (by positivity) hr) (Real.exp_pos _)) (sq_pos_of_pos hr)

theorem scalarDensity_continuousOn (M : ℝ) (hM : 0 < M) :
    ContinuousOn (scalarDensity M hM) (Iio 1) := by
  have hr := (C2Kruskal.radius_smooth M hM).continuousOn
  exact ((continuousOn_const.div hr (fun s hs =>
    ne_of_gt (C2Kruskal.radius_spec M hM hs).1)).mul
      ((hr.neg.div_const (2*M)).rexp)).mul (hr.pow 2)

theorem scalarDensity_lower_bound (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (-2 : ℝ) (-(1/2 : ℝ)), c ≤ scalarDensity M hM s := by
  have hsub : Icc (-2 : ℝ) (-(1/2 : ℝ)) ⊆ Iio 1 := by
    intro s hs
    change s < 1
    linarith [hs.2]
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-2 : ℝ) (-(1/2 : ℝ))).Nonempty from ⟨-1, by norm_num⟩)
    ((scalarDensity_continuousOn M hM).mono hsub)
  exact ⟨scalarDensity M hM s, scalarDensity_pos M hM (hsub hs), hmin⟩

theorem uniform_box_mass_lower (M : ℝ) (hM : 0 < M) :
    ∃ b : ℝ≥0∞, b ≠ 0 ∧ ∀ side n, b ≤ spacetimeMeasure M hM (box side n) := by
  obtain ⟨c, hc, hbound⟩ := scalarDensity_lower_bound M hM
  let b : ℝ≥0∞ := ENNReal.ofReal c * ((1/2 : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi))
  have hb : b ≠ 0 := by
    dsimp [b]
    exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hc))
      (mul_ne_zero (by norm_num)
        (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos))))
  refine ⟨b, hb, ?_⟩
  intro side n
  rw [spacetimeMeasure, withDensity_apply _ (box_measurable side n)]
  calc
    b = ∫⁻ _ in box side n, ENNReal.ofReal c ∂((volume : Measure E2).prod surface) := by
      simp (config := {congrConsts := false}) only [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, box_base_volume, b]
    _ ≤ _ := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem (box_measurable side n) (fun x hx => by
        rw [bulkWeight, if_pos (show x.1 ∈ uvDomain from box_native side n hx)]
        change ENNReal.ofReal c ≤ ENNReal.ofReal (scalarDensity M hM (x.1 0 * x.1 1))
        exact ENNReal.ofReal_le_ofReal (hbound _ (uvBox_product_bounds side n hx.1)))

def nativeBox (side : Bool) (n : ℕ) : Set FullTarget := Subtype.val ⁻¹' box side n

theorem nativeBox_compact (side : Bool) (n : ℕ) : IsCompact (nativeBox side n) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' nativeBox side n = box side n := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, box_native side n hx⟩, hx, rfl⟩
  rw [he]
  exact box_compact side n

theorem nativeBox_mass (M : ℝ) (hM : 0 < M) (side : Bool) (n : ℕ) :
    nativeMeasure M hM (nativeBox side n) = spacetimeMeasure M hM (box side n) := by
  rw [nativeMeasure_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, box_native side n hx⟩, hx, rfl⟩

theorem nativeBox_disjoint (side : Bool) : Pairwise (fun m n => Disjoint (nativeBox side m) (nativeBox side n)) := by
  intro m n hmn
  exact (boxes_disjoint side hmn).preimage Subtype.val

theorem exterior_infinite (M : ℝ) (hM : 0 < M) (side : Bool) :
    nativeMeasure M hM (exterior side) = ∞ := by
  obtain ⟨b, hb, hbound⟩ := uniform_box_mass_lower M hM
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, b := (ENNReal.tsum_const_eq_top_of_ne_zero hb).symm
    _ ≤ ∑' n : ℕ, nativeMeasure M hM (nativeBox side n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [nativeBox_mass]
      exact hbound side n
    _ = nativeMeasure M hM (⋃ n : ℕ, nativeBox side n) :=
      (measure_iUnion (nativeBox_disjoint side) (fun n => (nativeBox_compact side n).measurableSet)).symm
    _ ≤ nativeMeasure M hM (exterior side) := measure_mono (by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact native_box_exterior side n hn)

/-- Increasing finite unions of actual compact boost rectangles. -/
def reservoir (side : Bool) (N : ℕ) : Set FullTarget := ⋃ n ∈ Finset.range N, nativeBox side n

theorem reservoir_compact (side : Bool) (N : ℕ) : IsCompact (reservoir side N) :=
  (Finset.range N).isCompact_biUnion (fun n hn => nativeBox_compact side n)

theorem reservoir_monotone (side : Bool) : Monotone (reservoir side) := by
  intro N K hNK x hx
  obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le hNK), hx⟩

theorem reservoir_subset_exterior (side : Bool) (N : ℕ) : reservoir side N ⊆ exterior side := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
  exact native_box_exterior side n hx

/-- Actual finite compact reservoirs of arbitrarily large native mass in EACH
spacelike-separated exterior, for EVERY real M>0. -/
theorem exists_compact_reservoir (M : ℝ) (hM : 0 < M) (side : Bool) (R : ℝ≥0∞) (hR : R < ∞) :
    ∃ N : ℕ, R < nativeMeasure M hM (reservoir side N) := by
  have hunion : (⋃ N : ℕ, reservoir side N) = ⋃ n : ℕ, nativeBox side n := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hN
      exact mem_iUnion.mpr ⟨n, hx⟩
    · intro hx
      obtain ⟨n, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n+1, mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hx⟩⟩
  obtain ⟨b, hb, hbound⟩ := uniform_box_mass_lower M hM
  have hinf : nativeMeasure M hM (⋃ n : ℕ, nativeBox side n) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' _ : ℕ, b := (ENNReal.tsum_const_eq_top_of_ne_zero hb).symm
      _ ≤ ∑' n : ℕ, nativeMeasure M hM (nativeBox side n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [nativeBox_mass]
        exact hbound side n
      _ = _ := (measure_iUnion (nativeBox_disjoint side)
        (fun n => (nativeBox_compact side n).measurableSet)).symm
  have ht := tendsto_measure_iUnion_atTop (μ := nativeMeasure M hM) (reservoir_monotone side)
  rw [hunion, hinf] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds hR))
  exact ⟨N, hN N le_rfl⟩


/-- Actual native coordinate hyperplanes have zero spacetime volume. -/
theorem coordinate_slice_zero (M : ℝ) (hM : 0 < M) (j : Fin 2) (a : ℝ) :
    nativeMeasure M hM {x | x.val.1 j = a} = 0 := by
  have huv : (volume : Measure E2) {u | u j = a} = 0 := by
    fin_cases j
    · change (volume : Measure E2) {u : E2 | u 0 = a} = 0
      have he : {u : E2 | u 0 = a} = uvCoordinates ⁻¹' ({a} ×ˢ (univ : Set ℝ)) := by
        ext u
        simp (config := {congrConsts := false}) only [mem_setOf_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
        rfl
      rw [he, uvCoordinates_preserving.measure_preimage_equiv, Measure.prod_prod]
      simp (config := {congrConsts := false})
    · change (volume : Measure E2) {u : E2 | u 1 = a} = 0
      have he : {u : E2 | u 1 = a} = uvCoordinates ⁻¹' ((univ : Set ℝ) ×ˢ {a}) := by
        ext u
        simp (config := {congrConsts := false}) only [mem_setOf_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, true_and]
        rfl
      rw [he, uvCoordinates_preserving.measure_preimage_equiv, Measure.prod_prod]
      simp (config := {congrConsts := false})
  have hbase : ((volume : Measure E2).prod surface) ({u : E2 | u j = a} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, huv, zero_mul]
  have hamb : spacetimeMeasure M hM ({u : E2 | u j = a} ×ˢ univ) = 0 :=
    withDensity_absolutelyContinuous _ _ hbase
  rw [nativeMeasure_apply]
  apply measure_mono_null _ hamb
  rintro x ⟨y, hy, rfl⟩
  exact ⟨hy, mem_univ _⟩

/-- Finite native restriction used for actual moving coordinate cuts. -/
def restricted (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) : Measure FullTarget :=
  (nativeMeasure M hM).restrict (reservoir side N)

instance restricted_finite (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) :
    IsFiniteMeasure (restricted M hM side N) where
  measure_univ_lt_top := by
    rw [restricted, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (reservoir_compact side N).measure_lt_top

/-- A local finite CDF in the actual U coordinate, with no probability
normalization and no replacement of the native measure. -/
def cdf (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) (t : ℝ) : ℝ :=
  ∫ x, ({x : FullTarget | x.val.1 0 ≤ t}).indicator (fun _ => (1 : ℝ)) x
    ∂restricted M hM side N

theorem cdf_integrand_measurable (t : ℝ) :
    Measurable (({x : FullTarget | x.val.1 0 ≤ t}).indicator (fun _ => (1 : ℝ))) := by
  apply measurable_const.indicator
  exact measurableSet_le (by fun_prop) measurable_const

/-- Continuity is earned by DCT away from the actual measure-zero U slice.
Strict CDF monotonicity or a differentiable inverse is not assumed. -/
theorem cdf_continuous (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) :
    Continuous (cdf M hM side N) := by
  apply continuous_iff_continuousAt.mpr
  intro t0
  have hnull : restricted M hM side N {x | x.val.1 0 = t0} = 0 := by
    have hle : restricted M hM side N ≤ nativeMeasure M hM := Measure.restrict_le_self
    exact le_antisymm ((hle _).trans_eq (coordinate_slice_zero M hM 0 t0)) (zero_le _)
  have hne : ∀ᵐ x ∂restricted M hM side N, x.val.1 0 ≠ t0 := by
    rw [ae_iff]
    simpa (config := {congrConsts := false}) using hnull
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun t => (cdf_integrand_measurable t).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    apply ae_of_all
    intro x
    classical
    by_cases hx : x.val.1 0 ≤ t <;> simp (config := {congrConsts := false}) [hx]
  · exact integrable_const 1
  · filter_upwards [hne] with x hx
    classical
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have he : ∀ᶠ t in 𝓝 t0, x.val.1 0 ≤ t :=
        Filter.Eventually.mono (Ioi_mem_nhds hlt) (fun t ht => ht.le)
      apply Tendsto.congr' (f₁ := fun _ : ℝ => (1 : ℝ))
      · filter_upwards [he] with t ht
        simp (config := {congrConsts := false}) [ht]
      · simpa (config := {congrConsts := false}) [hlt.le] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 t0) (𝓝 1))
    · have he : ∀ᶠ t in 𝓝 t0, ¬ x.val.1 0 ≤ t :=
        Filter.Eventually.mono (Iio_mem_nhds hgt) (fun t ht => not_le.mpr ht)
      apply Tendsto.congr' (f₁ := fun _ : ℝ => (0 : ℝ))
      · filter_upwards [he] with t ht
        simp (config := {congrConsts := false}) [ht]
      · simpa (config := {congrConsts := false}) [not_le.mpr hgt] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 t0) (𝓝 0))

/-- The CDF is exactly the actual subregion volume converted after finiteness. -/
theorem cdf_actual_mass (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) (t : ℝ) :
    cdf M hM side N t = (nativeMeasure M hM).real
      (reservoir side N ∩ {x | x.val.1 0 ≤ t}) := by
  have hs : MeasurableSet {x : FullTarget | x.val.1 0 ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [cdf, integral_indicator hs, integral_const]
  simp (config := {congrConsts := false}) [restricted, measureReal_def, Measure.restrict_apply, hs, inter_comm]


private theorem null_frontier_inter (M : ℝ) (hM : 0 < M) {s t : Set FullTarget}
    (hs : nativeMeasure M hM (frontier s) = 0) (ht : nativeMeasure M hM (frontier t) = 0) :
    nativeMeasure M hM (frontier (s ∩ t)) = 0 := by
  apply measure_mono_null _ (measure_union_null hs ht)
  intro x hx
  rcases frontier_inter_subset s t hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

private theorem null_frontier_union (M : ℝ) (hM : 0 < M) {s t : Set FullTarget}
    (hs : nativeMeasure M hM (frontier s) = 0) (ht : nativeMeasure M hM (frontier t) = 0) :
    nativeMeasure M hM (frontier (s ∪ t)) = 0 := by
  apply measure_mono_null _ (measure_union_null hs ht)
  intro x hx
  rcases frontier_union_subset s t hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem coordinate_band_frontier_zero (M : ℝ) (hM : 0 < M) (j : Fin 2)
    (a b : ℝ) (hab : a ≤ b) :
    nativeMeasure M hM (frontier {x : FullTarget | x.val.1 j ∈ Icc a b}) = 0 := by
  have hc : Continuous (fun x : FullTarget => x.val.1 j) := by fun_prop
  apply measure_mono_null (hc.frontier_preimage_subset (Icc a b))
  rw [frontier_Icc hab]
  have he : (fun x : FullTarget => x.val.1 j) ⁻¹' {a, b} =
      {x | x.val.1 j = a} ∪ {x | x.val.1 j = b} := by
    ext x
    simp (config := {congrConsts := false})
  rw [he]
  exact measure_union_null (coordinate_slice_zero M hM j a) (coordinate_slice_zero M hM j b)

theorem nativeBox_frontier_zero (M : ℝ) (hM : 0 < M) (side : Bool) (n : ℕ) :
    nativeMeasure M hM (frontier (nativeBox side n)) = 0 := by
  have ha := boxScale_pos n
  have hpos : boxScale n ≤ 2 * boxScale n := by linarith
  have hneg : -(1 / boxScale n) ≤ -(1 / (2 * boxScale n)) := by
    apply neg_le_neg
    exact one_div_le_one_div_of_le ha (by linarith)
  cases side
  · have he : nativeBox false n =
        ({x : FullTarget | x.val.1 0 ∈ Icc (boxScale n) (2 * boxScale n)} ∩
         {x : FullTarget | x.val.1 1 ∈ Icc (-(1 / boxScale n)) (-(1 / (2 * boxScale n)))}) := by
      ext x
      simp (config := {congrConsts := false}) only [nativeBox, box, uvBox, coordinateBox,
        if_neg (by decide : (false : Bool) ≠ true), mem_preimage, mem_prod, uvCoordinates_apply,
        mem_univ, and_true, mem_inter_iff, mem_setOf_eq]
    rw [he]
    exact null_frontier_inter M hM (coordinate_band_frontier_zero M hM 0 _ _ hpos)
      (coordinate_band_frontier_zero M hM 1 _ _ hneg)
  · have he : nativeBox true n =
        ({x : FullTarget | x.val.1 0 ∈ Icc (-(1 / boxScale n)) (-(1 / (2 * boxScale n)))} ∩
         {x : FullTarget | x.val.1 1 ∈ Icc (boxScale n) (2 * boxScale n)}) := by
      ext x
      simp (config := {congrConsts := false}) only [nativeBox, box, uvBox, coordinateBox,
        if_pos (show (true : Bool) = true from rfl), if_true, mem_preimage, mem_prod, uvCoordinates_apply,
        mem_univ, and_true, mem_inter_iff, mem_setOf_eq]
    rw [he]
    exact null_frontier_inter M hM (coordinate_band_frontier_zero M hM 0 _ _ hneg)
      (coordinate_band_frontier_zero M hM 1 _ _ hpos)

theorem reservoir_frontier_zero (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) :
    nativeMeasure M hM (frontier (reservoir side N)) = 0 := by
  have h (s : Finset ℕ) : nativeMeasure M hM (frontier (⋃ n ∈ s, nativeBox side n)) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp (config := {congrConsts := false})
    | @insert n s hn ih =>
      simp (config := {congrConsts := false}) only [Finset.set_biUnion_insert]
      exact null_frontier_union M hM (nativeBox_frontier_zero M hM side n) ih
  exact h (Finset.range N)

/-- Exact real moving-cut existence on a fixed compact reservoir. No endpoint
volume or inverse-CDF property is an assumed record field. -/
theorem exists_cut_mass (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ)
    (r : ℝ) (hr : 0 < r ∧ r < 2)
    (hbig : ENNReal.ofReal 2 < nativeMeasure M hM (reservoir side N)) :
    ∃ t : ℝ, nativeMeasure M hM (reservoir side N ∩ {x | x.val.1 0 ≤ t}) = ENNReal.ofReal r := by
  have hc : Continuous (fun x : FullTarget => x.val.1 0) := by fun_prop
  obtain ⟨a, ha⟩ := (reservoir_compact side N).bddBelow_image hc.continuousOn
  obtain ⟨b, hb⟩ := (reservoir_compact side N).bddAbove_image hc.continuousOn
  have hlo : cdf M hM side N (a - 1) = 0 := by
    rw [cdf_actual_mass]
    have he : reservoir side N ∩ {x : FullTarget | x.val.1 0 ≤ a - 1} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hax : a ≤ x.val.1 0 := ha ⟨x, hx.1, rfl⟩
      have hxcut : x.val.1 0 ≤ a - 1 := hx.2
      linarith
    rw [he]
    simp (config := {congrConsts := false})
  have hhi : cdf M hM side N b = (nativeMeasure M hM).real (reservoir side N) := by
    rw [cdf_actual_mass]
    congr 1
    apply inter_eq_left.mpr
    intro x hx
    exact hb ⟨x, hx, rfl⟩
  have hfin : nativeMeasure M hM (reservoir side N) ≠ ∞ :=
    (reservoir_compact side N).measure_lt_top.ne
  have hmass : 2 < (nativeMeasure M hM).real (reservoir side N) := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hbig
    simpa (config := {congrConsts := false}) [measureReal_def] using h
  obtain ⟨t, ht⟩ := intermediate_value_univ (a - 1) b (cdf_continuous M hM side N)
    (show r ∈ Icc (cdf M hM side N (a - 1)) (cdf M hM side N b) by
      rw [hlo, hhi]
      exact ⟨hr.1.le, hr.2.le.trans hmass.le⟩)
  refine ⟨t, ?_⟩
  rw [cdf_actual_mass, measureReal_def] at ht
  have htfin : nativeMeasure M hM (reservoir side N ∩ {x | x.val.1 0 ≤ t}) ≠ ∞ :=
    (measure_mono inter_subset_left).trans_lt (reservoir_compact side N).measure_lt_top |>.ne
  have he := congrArg ENNReal.ofReal ht
  simpa (config := {congrConsts := false}) only [ENNReal.ofReal_toReal htfin] using he

def reservoirIndex (M : ℝ) (hM : 0 < M) (side : Bool) : ℕ :=
  Classical.choose (exists_compact_reservoir M hM side (ENNReal.ofReal 2) ENNReal.ofReal_lt_top)

theorem reservoirIndex_big (M : ℝ) (hM : 0 < M) (side : Bool) :
    ENNReal.ofReal 2 < nativeMeasure M hM (reservoir side (reservoirIndex M hM side)) :=
  Classical.choose_spec (exists_compact_reservoir M hM side (ENNReal.ofReal 2) ENNReal.ofReal_lt_top)

def cutLevel (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) : ℝ :=
  Classical.choose (exists_cut_mass M hM side (reservoirIndex M hM side) r hr (reservoirIndex_big M hM side))

def movingRegion (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) : Set FullTarget :=
  reservoir side (reservoirIndex M hM side) ∩ {x | x.val.1 0 ≤ cutLevel M hM side r hr}

theorem movingRegion_mass (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) :
    nativeMeasure M hM (movingRegion M hM side r hr) = ENNReal.ofReal r :=
  Classical.choose_spec (exists_cut_mass M hM side (reservoirIndex M hM side) r hr (reservoirIndex_big M hM side))

theorem movingRegion_compact (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) :
    IsCompact (movingRegion M hM side r hr) :=
  (reservoir_compact side (reservoirIndex M hM side)).inter_right
    (isClosed_le (by fun_prop) continuous_const)

theorem movingRegion_exterior (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) :
    movingRegion M hM side r hr ⊆ exterior side :=
  inter_subset_left.trans (reservoir_subset_exterior side (reservoirIndex M hM side))

theorem movingRegion_frontier_zero (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) :
    nativeMeasure M hM (frontier (movingRegion M hM side r hr)) = 0 := by
  apply null_frontier_inter M hM (reservoir_frontier_zero M hM side _)
  have hc : Continuous (fun x : FullTarget => x.val.1 0) := by fun_prop
  apply measure_mono_null (hc.frontier_preimage_subset (Iic (cutLevel M hM side r hr)))
  simpa (config := {congrConsts := false}) only [frontier_Iic] using coordinate_slice_zero M hM 0 (cutLevel M hM side r hr)


/-- Even though the finite-union reservoir CDF can have flat gaps, it is
monotone; strict invertibility is unnecessary for exact moving mass cuts. -/
theorem cdf_monotone (M : ℝ) (hM : 0 < M) (side : Bool) (N : ℕ) :
    Monotone (cdf M hM side N) := by
  intro s t hst
  have hi (u : ℝ) : Integrable (({x : FullTarget | x.val.1 0 ≤ u}).indicator (fun _ => (1 : ℝ)))
      (restricted M hM side N) :=
    (integrable_const 1).indicator (measurableSet_le (by fun_prop) measurable_const)
  apply integral_mono (hi s) (hi t)
  intro x
  classical
  by_cases hs : x.val.1 0 ≤ s
  · have ht := hs.trans hst
    simp (config := {congrConsts := false}) [hs, ht]
  · by_cases ht : x.val.1 0 ≤ t <;> simp (config := {congrConsts := false}) [hs, ht]

theorem cdf_cutLevel (M : ℝ) (hM : 0 < M) (side : Bool) (r : ℝ) (hr : 0 < r ∧ r < 2) :
    cdf M hM side (reservoirIndex M hM side) (cutLevel M hM side r hr) = r := by
  rw [cdf_actual_mass]
  change (nativeMeasure M hM (movingRegion M hM side r hr)).toReal = r
  rw [movingRegion_mass, ENNReal.toReal_ofReal hr.1.le]

/-- Any choices of exact CDF cut levels are strictly ordered when their target
masses are. This earns coherent moving regions without assuming an inverse law. -/
theorem cutLevel_lt (M : ℝ) (hM : 0 < M) (side : Bool) (r s : ℝ)
    (hr : 0 < r ∧ r < 2) (hs : 0 < s ∧ s < 2) (hrs : r < s) :
    cutLevel M hM side r hr < cutLevel M hM side s hs := by
  apply lt_of_not_ge
  intro h
  have hc := cdf_monotone M hM side (reservoirIndex M hM side) h
  rw [cdf_cutLevel, cdf_cutLevel] at hc
  exact (not_le.mpr hrs) hc

theorem movingRegion_nested (M : ℝ) (hM : 0 < M) (side : Bool) (r s : ℝ)
    (hr : 0 < r ∧ r < 2) (hs : 0 < s ∧ s < 2) (hrs : r ≤ s) :
    movingRegion M hM side r hr ⊆ movingRegion M hM side s hs := by
  rcases hrs.eq_or_lt with h | h
  · subst s
    exact Subset.rfl
  · intro x hx
    exact ⟨hx.1, hx.2.trans (cutLevel_lt M hM side r s hr hs h).le⟩

end SixBirdsQGGR.Continuum.C2NativeExteriorReservoir
end
