import SixBirdsQGGR.Continuum.KerrNativeConeSampleRealization
import SixBirdsQGGR.Continuum.KerrNativeOrderConeLimit
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
P5790. Original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED.
Arbitrary REAL query directions, including spacelike directions, receive
actual ORIGINAL sample pairs. No order is imposed during query sampling.
The Bool is ONLY original comparability in either direction. Native robust
tubeArcs earn eventual true for strict negative actual quadratic norm;
genuine cofinal extraction plus the accepted one-sided order-cone return
earns eventual false for strict positive norm. Null/zero signs are unclaimed.
Scales and query cutoffs precede EVERY extra B; later max merging is lawful.
No P5771/P5779/P5785 dependency, metric candidate, target-bearing record,
sign-correctness premise, physical matching or complete C2 claim is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric
open scoped Classical Topology BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeSignedQuerySamples
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrAttachedMetric C2KerrNativeLocalOrders
open C2KerrNativeTimelikeSampling C2KerrNativeConeSampleRealization
open C2KerrNativeOrderConeLimit
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- This DATA test contains only the ORIGINAL finite order. In particular
there is no occurrence of coordinateNorm, orientation, or a target sign. -/
def signedQueryBool (n : ℕ)
    (i j : C2KerrNativeSampling.PatchSample P a p u0 n) : Bool :=
  decide (@LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE i j ∨
    @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE j i)

theorem signedQueryBool_eq_true (n : ℕ)
    (i j : C2KerrNativeSampling.PatchSample P a p u0 n) :
    signedQueryBool P a p u0 n i j = true ↔
      @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE i j ∨
      @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE j i := by
  simp (config := {congrConsts := false}) only [signedQueryBool,decide_eq_true_eq]

theorem coordinateNorm_neg (v : Coord) :
    coordinateNorm P a p u0 (-v) = coordinateNorm P a p u0 v := by
  change (∑ i : Fin 4, (-v) i * lowering P a p u0 (-v) i) =
    ∑ i : Fin 4, v i * lowering P a p u0 v i
  simp (config := {congrConsts := false}) only [map_neg,Pi.neg_apply,neg_mul_neg]

theorem coordinateOrientation_neg (v : Coord) :
    coordinateOrientation P a p u0 (-v) = -coordinateOrientation P a p u0 v := by
  change (∑ i : Fin 4, (-v) i * lowering P a p u0 (timeCoordinates P a p u0) i) =
    -(∑ i : Fin 4, v i * lowering P a p u0 (timeCoordinates P a p u0) i)
  simp (config := {congrConsts := false}) only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- Strict timelike native directions cannot be orthogonal to the genuine
timelike global orientation field. This earns an orientation sign; the query
Bool itself does not consult that sign. -/
theorem timelike_orientation_ne_zero
    (hu0 : u0 ∈ (allChart P a p).target) (v : Coord)
    (hn : coordinateNorm P a p u0 v < 0) :
    coordinateOrientation P a p u0 v ≠ 0 := by
  have hv : v ≠ 0 := by
    intro hv
    have hz : coordinateNorm P a p u0 (0 : Coord) = 0 := by
      change (∑ i : Fin 4, (0 : Coord) i * lowering P a p u0 (0 : Coord) i) = 0
      simp (config := {congrConsts := false}) only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    rw [hv,hz] at hn
    exact (lt_irrefl (0 : ℝ)) hn
  let q := allParameter P a p u0
  let e := allDerivativeEquiv P a p u0 hu0
  have hne : e v ≠ 0 := by
    intro h
    apply hv
    exact e.injective (by simpa (config := {congrConsts := false}) only [map_zero] using h)
  have hnn : metric P q (e v) (e v) ≤ 0 := by
    change metric P (allParameter P a p u0)
      (allDerivativeEquiv P a p u0 hu0 v) (allDerivativeEquiv P a p u0 hu0 v) ≤ 0
    rw [coordinateNorm_return P a p u0 v hu0]
    exact hn.le
  have h := C2KerrAttachedFutureCone.native_causal_timelike_pairing_ne_zero
    P q (e v) (globalField P q) hnn hne (globalField_timelike P q)
  change metric P (allParameter P a p u0) (allDerivativeEquiv P a p u0 hu0 v)
    (globalField P (allParameter P a p u0)) ≠ 0 at h
  rwa [coordinateOrientation_return P a p u0 v hu0] at h

/-- ANY convergent positive normalized secants with actual strict future
limit eventually have a genuine straight native tubeArc. No sample-existence
or sign correctness is assumed. The closed interval's ENTIRE trace is earned. -/
theorem eventually_order_of_strict_future_secants
    (hu0 : u0 ∈ (allChart P a p).target) (stage : ℕ → ℕ)
    (i j : (k : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage k))
    (δ : ℕ → ℝ) (v : Coord)
    (hδpos : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hX : Tendsto (fun k => allChart P a p
      (C2KerrNativeSampling.site P (stage k) (i k).val)) atTop (𝓝 u0))
    (hsec : Tendsto (fun k => (δ k)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))) atTop (𝓝 v))
    (hn : coordinateNorm P a p u0 v < 0)
    (ho : coordinateOrientation P a p u0 v < 0) :
    ∀ᶠ k in atTop, @LE.le _
      (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE (i k) (j k) := by
  let X := fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val)
  let Y := fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val)
  let W := fun k => (δ k)⁻¹ • (Y k-X k)
  have hbase := strict_base_mem_coneTube P a p u0 hu0 v hn ho
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp
    (show IsOpen (coneTube P a p u0) from isOpen_interior) (u0,v) hbase
  have hbound0 : Tendsto (fun k => ‖X k-u0‖+δ k*‖W k‖) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [sub_self,norm_zero,zero_mul,zero_add] using
      ((hX.sub (tendsto_const_nhds (x := u0))).norm).add (hδ0.mul hsec.norm)
  have hWclose : ∀ᶠ k in atTop, ‖W k-v‖ < ε := by
    simpa (config := {congrConsts := false}) only [mem_ball,dist_eq_norm] using hsec.eventually (ball_mem_nhds v hε)
  filter_upwards [hbound0.eventually (Iio_mem_nhds hε),hWclose] with k hk hWk
  apply tube_original_patch_order P a p u0 (stage k) (i k) (j k)
    (δ k/2) (half_pos (hδpos k))
  intro t ht
  have hvel : lineVelocity (δ k/2) (X k) (Y k) = W k := by
    unfold lineVelocity
    rw [show 2*(δ k/2)=δ k by ring]
  have hline : line (δ k/2) (X k) (Y k) t = X k+(t+δ k/2) • W k := by
    dsimp only [line,lineVelocity,W]
    rw [show 2*(δ k/2)=δ k by ring]
    ext z
    simp (config := {congrConsts := false}) only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [(hδpos k).ne']
    <;> ring
  have hlo : 0 ≤ t+δ k/2 := by linarith [ht.1]
  have hhi : t+δ k/2 ≤ δ k := by linarith [ht.2]
  have hpoint : ‖line (δ k/2) (X k) (Y k) t-u0‖ < ε := by
    rw [hline]
    have hid : X k+(t+δ k/2) • W k-u0 = (X k-u0)+(t+δ k/2) • W k := by abel
    rw [hid]
    calc
      ‖(X k-u0)+(t+δ k/2) • W k‖ ≤ ‖X k-u0‖+‖(t+δ k/2) • W k‖ := norm_add_le _ _
      _ = ‖X k-u0‖+(t+δ k/2)*‖W k‖ := by rw [norm_smul,Real.norm_of_nonneg hlo]
      _ ≤ ‖X k-u0‖+δ k*‖W k‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hhi (norm_nonneg (W k)))
      _ < ε := hk
  apply hball
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  constructor
  · simpa (config := {congrConsts := false}) only [dist_eq_norm] using hpoint
  · change dist (lineVelocity (δ k/2) (X k) (Y k)) v < ε
    rw [dist_eq_norm,hvel]
    exact hWk

/-- A genuine cofinal extraction pays the spacelike exclusion. This uses the
accepted one-sided native order→closed-cone theorem, not an assumed converse. -/
theorem eventually_not_order_of_spacelike_secants
    (hu0 : u0 ∈ (allChart P a p).target) (stage : ℕ → ℕ)
    (i j : (k : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage k))
    (δ : ℕ → ℝ) (v : Coord)
    (hδpos : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hX : Tendsto (fun k => allChart P a p
      (C2KerrNativeSampling.site P (stage k) (i k).val)) atTop (𝓝 u0))
    (hsec : Tendsto (fun k => (δ k)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))) atTop (𝓝 v))
    (hn : 0 < coordinateNorm P a p u0 v) :
    ∀ᶠ k in atTop, ¬ @LE.le _
      (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE (i k) (j k) := by
  by_contra hbad
  have hfreq : ∃ᶠ k in atTop, @LE.le _
      (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE (i k) (j k) := by
    simpa (config := {congrConsts := false}) only [not_not] using not_eventually.mp hbad
  obtain ⟨φ,hmono,horder⟩ := extraction_of_frequently_atTop hfreq
  have hφ := hmono.tendsto_atTop
  have hclosed := sampled_order_secant_closed_cone P a p u0 hu0
    (fun k => stage (φ k)) (fun k => i (φ k)) (fun k => j (φ k))
    (fun k => δ (φ k)) v horder (fun k => hδpos (φ k))
    (hδ0.comp hφ) (hX.comp hφ) (hsec.comp hφ)
  exact (not_le_of_gt hn) hclosed.1

/-- Strict-sign correctness of the ACTUAL Bool on arbitrary honest query
secants. Null/zero directions receive no asserted sign. Reverse order uses
the earned right-endpoint convergence and the NEGATED actual secant. -/
theorem signed_query_strict_signs
    (hu0 : u0 ∈ (allChart P a p).target) (stage : ℕ → ℕ)
    (i j : (k : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage k))
    (δ : ℕ → ℝ) (v : Coord)
    (hδpos : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hX : Tendsto (fun k => allChart P a p
      (C2KerrNativeSampling.site P (stage k) (i k).val)) atTop (𝓝 u0))
    (hsec : Tendsto (fun k => (δ k)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))) atTop (𝓝 v)) :
    (coordinateNorm P a p u0 v < 0 →
      ∀ᶠ k in atTop, signedQueryBool P a p u0 (stage k) (i k) (j k) = true) ∧
    (0 < coordinateNorm P a p u0 v →
      ∀ᶠ k in atTop, signedQueryBool P a p u0 (stage k) (i k) (j k) = false) := by
  have hY := secant_right_endpoint_tendsto u0
    (fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))
    (fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val))
    δ v hδpos hδ0 hX hsec
  have hreverse : Tendsto (fun k => (δ k)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val))) atTop (𝓝 (-v)) := by
    simpa (config := {congrConsts := false}) only [← smul_neg,neg_sub] using hsec.neg
  constructor
  · intro hn
    rcases lt_or_gt_of_ne (timelike_orientation_ne_zero P a p u0 hu0 v hn) with ho | ho
    · filter_upwards [eventually_order_of_strict_future_secants P a p u0 hu0 stage i j
        δ v hδpos hδ0 hX hsec hn ho] with k hk
      exact (signedQueryBool_eq_true P a p u0 _ _ _).mpr (Or.inl hk)
    · have hnn : coordinateNorm P a p u0 (-v) < 0 := by rwa [coordinateNorm_neg]
      have hon : coordinateOrientation P a p u0 (-v) < 0 := by
        rw [coordinateOrientation_neg]
        exact neg_neg_of_pos ho
      filter_upwards [eventually_order_of_strict_future_secants P a p u0 hu0 stage j i
        δ (-v) hδpos hδ0 hY hreverse hnn hon] with k hk
      exact (signedQueryBool_eq_true P a p u0 _ _ _).mpr (Or.inr hk)
  · intro hn
    have hnn : 0 < coordinateNorm P a p u0 (-v) := by rwa [coordinateNorm_neg]
    filter_upwards [eventually_not_order_of_spacelike_secants P a p u0 hu0 stage i j
      δ v hδpos hδ0 hX hsec hn,
      eventually_not_order_of_spacelike_secants P a p u0 hu0 stage j i
        δ (-v) hδpos hδ0 hY hreverse hnn] with k hij hji
    simp (config := {congrConsts := false}) only [signedQueryBool,decide_eq_false_iff_not,not_or]
    exact ⟨hij,hji⟩

/-- Every FINITE list of ARBITRARY REAL directions receives original samples.
No causal condition is assumed and no order is demanded. Endpoint errors
are small RELATIVE to δ, so the normalized secant error is genuinely small. -/
theorem finite_arbitrary_query_control
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord) (k : ℕ)
    (b : ℝ) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ᶠ n in atTop, ∀ m : Fin (k+1),
      ∃ i j : C2KerrNativeSampling.PatchSample P a p u0 n,
        ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-
          (u0-(δ/2) • V m.val)‖ < δ*b/8 ∧
        ‖allChart P a p (C2KerrNativeSampling.site P n j.val)-
          (u0+(δ/2) • V m.val)‖ < δ*b/8 ∧
        ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-u0‖ < 2*b ∧
        ‖allChart P a p (C2KerrNativeSampling.site P n j.val)-u0‖ < 2*b ∧
        ‖δ⁻¹ • (allChart P a p (C2KerrNativeSampling.site P n j.val)-
          allChart P a p (C2KerrNativeSampling.site P n i.val))-V m.val‖ < b := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ m : Fin (k+1),
      u0-(t/2) • V m.val ∈ coordinatePatch P a p u0 ∧
      u0+(t/2) • V m.val ∈ coordinatePatch P a p u0 ∧
      ‖(t/2) • V m.val‖ < b := by
    apply Filter.eventually_all.mpr
    intro m
    have hbase := (show IsOpen (coordinatePatch P a p u0) from isOpen_interior).mem_nhds
      (base_mem_coordinatePatch P a p u0 hu0)
    have hminus : ∀ᶠ t : ℝ in 𝓝 0, u0-(t/2) • V m.val ∈ coordinatePatch P a p u0 := by
      have hc : ContinuousAt (fun t : ℝ => u0-(t/2) • V m.val) 0 := by fun_prop
      simpa (config := {congrConsts := false}) only [zero_div,zero_smul,sub_zero] using hc.preimage_mem_nhds (by simpa (config := {congrConsts := false}) only [zero_div,zero_smul,sub_zero,add_zero] using hbase)
    have hplus : ∀ᶠ t : ℝ in 𝓝 0, u0+(t/2) • V m.val ∈ coordinatePatch P a p u0 := by
      have hc : ContinuousAt (fun t : ℝ => u0+(t/2) • V m.val) 0 := by fun_prop
      simpa (config := {congrConsts := false}) only [zero_div,zero_smul,add_zero] using hc.preimage_mem_nhds (by simpa (config := {congrConsts := false}) only [zero_div,zero_smul,sub_zero,add_zero] using hbase)
    have hnorm : ∀ᶠ t : ℝ in 𝓝 0, ‖(t/2) • V m.val‖ < b := by
      have hc : ContinuousAt (fun t : ℝ => ‖(t/2) • V m.val‖) 0 := by fun_prop
      simpa (config := {congrConsts := false}) only [zero_div,zero_smul,norm_zero] using hc.preimage_mem_nhds (Iio_mem_nhds (by simpa (config := {congrConsts := false}) only [zero_div,zero_smul,norm_zero] using hb))
    exact hminus.and (hplus.and hnorm)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min (e/2) (min (b/2) (1/2))
  have hδ : 0 < δ := lt_min (half_pos he) (lt_min (half_pos hb) (by norm_num))
  have hδe : δ < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hδb : δ < b := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hb))
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by norm_num : (1 : ℝ)/2 < 1))
  have hcenters := hball (show δ ∈ ball (0 : ℝ) e from by
    simpa (config := {congrConsts := false}) only [mem_ball,dist_zero_right,Real.norm_of_nonneg hδ.le] using hδe)
  let r := δ*b/8
  have hr : 0 < r := by dsimp [r]; positivity
  have hdb : 0 < δ*b := mul_pos hδ hb
  have hrb : r < b := by
    have hm := mul_lt_mul_of_pos_right hδ1 hb
    dsimp [r]
    linarith
  have hrr : r ≤ δ*b/4 := by dsimp [r]; linarith
  refine ⟨δ,hδ,hδb,?_⟩
  apply Filter.eventually_all.mpr
  intro m
  let x0 := u0-(δ/2) • V m.val
  let y0 := u0+(δ/2) • V m.val
  have hxpatch : allParameter P a p x0 ∈ patch P a p u0 := by
    have hxt : x0 ∈ (allChart P a p).target := (interior_subset (hcenters m).1).1
    refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hxt
    · change allChart P a p (allParameter P a p x0) ∈ coordinatePatch P a p u0
      have hi : allChart P a p (allParameter P a p x0)=x0 := by
        simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hxt
      rw [hi]
      exact (hcenters m).1
  have hypatch : allParameter P a p y0 ∈ patch P a p u0 := by
    have hyt : y0 ∈ (allChart P a p).target := (interior_subset (hcenters m).2.1).1
    refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hyt
    · change allChart P a p (allParameter P a p y0) ∈ coordinatePatch P a p u0
      have hi : allChart P a p (allParameter P a p y0)=y0 := by
        simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hyt
      rw [hi]
      exact (hcenters m).2.1
  have hxchart : allChart P a p (allParameter P a p x0)=x0 := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv
      (interior_subset (hcenters m).1).1
  have hychart : allChart P a p (allParameter P a p y0)=y0 := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv
      (interior_subset (hcenters m).2.1).1
  filter_upwards
    [eventually_sample_in_coordinate_open P a p u0 ⟨_,hxpatch⟩ (ball x0 r) isOpen_ball
      (by rw [hxchart]; exact mem_ball_self hr),
     eventually_sample_in_coordinate_open P a p u0 ⟨_,hypatch⟩ (ball y0 r) isOpen_ball
      (by rw [hychart]; exact mem_ball_self hr)] with n hn hm
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  have hXi : ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-x0‖ < r :=
    mem_ball_iff_norm.mp hi
  have hYj : ‖allChart P a p (C2KerrNativeSampling.site P n j.val)-y0‖ < r :=
    mem_ball_iff_norm.mp hj
  have hx0 : ‖x0-u0‖ < b := by
    have hid : x0-u0 = -((δ/2) • V m.val) := by dsimp [x0]; abel
    rw [hid,norm_neg]
    exact (hcenters m).2.2
  have hy0 : ‖y0-u0‖ < b := by
    have hid : y0-u0 = (δ/2) • V m.val := by dsimp [y0]; abel
    rw [hid]
    exact (hcenters m).2.2
  refine ⟨i,j,hXi,hYj,?_,?_,?_⟩
  · have ht := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p (C2KerrNativeSampling.site P n i.val)) x0 u0
    linarith
  · have ht := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p (C2KerrNativeSampling.site P n j.val)) y0 u0
    linarith
  · apply normalized_secant_error _ _ x0 y0 (V m.val) δ b r hδ hb hrr hXi hYj
    dsimp only [x0,y0]
    ext z
    simp (config := {congrConsts := false}) only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Main actual signed-query DATA construction. V is ANY fixed countable real
list, with no cone or sign assumption and no target-dependent choice of list.
Scales/cutoffs precede EVERY extra B. The first k+1 queries have endpoint
errors paid relative to δ; every fixed query has the actual secant limit.
Only original comparability defines b; strict-sign correctness is DERIVED. -/
theorem countable_native_signed_query_samples
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord) :
    ∃ (δ : ℕ → ℝ) (Nquery : ℕ → ℕ),
      (∀ k, 0 < δ k) ∧ (∀ k, δ k < 1/((k : ℝ)+1)) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ B : ℕ → ℕ,
        ∃ (stage : ℕ → ℕ)
          (i j : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k))
          (b : ℕ → ℕ → Bool),
          (∀ k, stage k = max (max k (Nquery k)) (B k)) ∧
          (∀ k, max k (B k) ≤ stage k) ∧ Tendsto stage atTop atTop ∧
          (∀ k m, b k m = signedQueryBool P a p u0 (stage k) (i k m) (j k m)) ∧
          (∀ k m, m ≤ k →
            ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-
              (u0-(δ k/2) • V m)‖ < δ k*(1/((k : ℝ)+1))/8 ∧
            ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
              (u0+(δ k/2) • V m)‖ < δ k*(1/((k : ℝ)+1))/8 ∧
            ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-u0‖ <
              2*(1/((k : ℝ)+1)) ∧
            ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-u0‖ <
              2*(1/((k : ℝ)+1)) ∧
            ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
              allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val))-V m‖ <
                1/((k : ℝ)+1)) ∧
          (∀ m,
            Tendsto (fun k => allChart P a p
              (C2KerrNativeSampling.site P (stage k) (i k m).val)) atTop (𝓝 u0) ∧
            Tendsto (fun k => allChart P a p
              (C2KerrNativeSampling.site P (stage k) (j k m).val)) atTop (𝓝 u0) ∧
            Tendsto (fun k => (δ k)⁻¹ •
              (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
                allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)))
              atTop (𝓝 (V m))) ∧
          (∀ m,
            (coordinateNorm P a p u0 (V m) < 0 → ∀ᶠ k in atTop, b k m = true) ∧
            (0 < coordinateNorm P a p u0 (V m) → ∀ᶠ k in atTop, b k m = false)) := by
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε : ∀ k, 0 < ε k := by intro k; dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ hδb hlate using
    (fun k => finite_arbitrary_query_control P a p u0 hu0 V k (ε k) (hε k))
  choose Nquery hN using (fun k => eventually_atTop.mp (hlate k))
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => (hδ k).le))
      (Eventually.of_forall (fun k => (hδb k).le)) hε0
  refine ⟨δ,Nquery,hδ,hδb,hδ0,?_⟩
  intro B
  let stage := fun k => max (max k (Nquery k)) (B k)
  have hk : ∀ k, k ≤ stage k := fun k =>
    (le_max_left k (Nquery k)).trans (le_max_left _ _)
  have hB : ∀ k, max k (B k) ≤ stage k := fun k => max_le (hk k) (le_max_right _ _)
  have hcofinal : Tendsto stage atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hcontrol := fun k => hN k (stage k)
    ((le_max_right k (Nquery k)).trans (le_max_left _ _))
  choose ii jj hleft hright hstart hfinish herror using hcontrol
  let I : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then ii k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  let J : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then jj k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  let test := fun k m => signedQueryBool P a p u0 (stage k) (I k m) (J k m)
  have hactive (k m : ℕ) (h : m ≤ k) :
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val)-
        (u0-(δ k/2) • V m)‖ < δ k*ε k/8 ∧
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-
        (u0+(δ k/2) • V m)‖ < δ k*ε k/8 ∧
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val)-u0‖ < 2*ε k ∧
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-u0‖ < 2*ε k ∧
      ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val))-V m‖ < ε k := by
    simp (config := {congrConsts := false}) only [I,J,dif_pos h]
    exact ⟨hleft k ⟨m,Nat.lt_succ_iff.mpr h⟩,hright k ⟨m,Nat.lt_succ_iff.mpr h⟩,
      hstart k ⟨m,Nat.lt_succ_iff.mpr h⟩,hfinish k ⟨m,Nat.lt_succ_iff.mpr h⟩,
      herror k ⟨m,Nat.lt_succ_iff.mpr h⟩⟩
  have hlim (m : ℕ) :
      Tendsto (fun k => allChart P a p
        (C2KerrNativeSampling.site P (stage k) (I k m).val)) atTop (𝓝 u0) ∧
      Tendsto (fun k => allChart P a p
        (C2KerrNativeSampling.site P (stage k) (J k m).val)) atTop (𝓝 u0) ∧
      Tendsto (fun k => (δ k)⁻¹ •
        (allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val))) atTop (𝓝 (V m)) := by
    have hact : ∀ᶠ k in atTop, m ≤ k := eventually_ge_atTop m
    have htwo : Tendsto (fun k => 2*ε k) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [mul_zero] using tendsto_const_nhds.mul hε0
    refine ⟨?_,?_,?_⟩
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).2.2.1.le)) htwo
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).2.2.2.1.le)) htwo
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).2.2.2.2.le)) hε0
  refine ⟨stage,I,J,test,(fun _ => rfl),hB,hcofinal,(fun _ _ => rfl),hactive,hlim,?_⟩
  intro m
  exact signed_query_strict_signs P a p u0 hu0 stage (fun k => I k m) (fun k => J k m)
    δ (V m) hδ hδ0 (hlim m).1 (hlim m).2.2

end SixBirdsQGGR.Continuum.C2KerrNativeSignedQuerySamples
end
