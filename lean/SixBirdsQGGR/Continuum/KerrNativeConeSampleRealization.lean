import SixBirdsQGGR.Continuum.KerrNativeTimelikeSampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite

/-!
P5747, original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED.
Reverse realization of every ACTUAL closed base future direction by ORIGINAL
finite comparable PatchSample pairs. A countable family shares ONE cofinal
original-stage schedule and ONE positive shrinking scale schedule. Actual
timelike perturbation, native closed affine arcs, coordinate-open original
sampling, finite simultaneous control, then diagonal choice earn all inputs.
No reverse target, sample existence, limit or target-bearing record assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeConeSampleRealization
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrAttachedMetric C2KerrNativeLocalOrders
open C2KerrNativeTimelikeSampling
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- EVERY weakly oriented causal vector, including zero and metric-null,
becomes actual strictly timelike future after adding η times actual T. -/
theorem timelike_perturbation (hu0 : u0 ∈ (allChart P a p).target)
    (v : Coord) (hn : coordinateNorm P a p u0 v ≤ 0)
    (ho : coordinateOrientation P a p u0 v ≤ 0) (η : ℝ) (hη : 0 < η) :
    coordinateNorm P a p u0 (v + η • timeCoordinates P a p u0) < 0 ∧
      coordinateOrientation P a p u0 (v + η • timeCoordinates P a p u0) < 0 := by
  let q := allParameter P a p u0
  let e := allDerivativeEquiv P a p u0 hu0
  let T := globalField P q
  have heT : e (timeCoordinates P a p u0) = T := pushed_pulled P a p u0 hu0 _
  have hN : metric P q (e v) (e v) ≤ 0 := by
    rwa [coordinateNorm_return P a p u0 v hu0]
  have hO : metric P q (e v) T ≤ 0 := by
    rwa [coordinateOrientation_return P a p u0 v hu0]
  have hTT : metric P q T T < 0 := globalField_timelike P q
  have hcross : metric P q T (e v) = metric P q (e v) T := metric_symmetric P q _ _
  have hηO : η * metric P q (e v) T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le hO
  have hηT : η * metric P q T T < 0 := mul_neg_of_pos_of_neg hη hTT
  have hη2T : η ^ 2 * metric P q T T < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hTT
  constructor
  · rw [← coordinateNorm_return P a p u0 _ hu0]
    change metric P q (e (v + η • timeCoordinates P a p u0))
      (e (v + η • timeCoordinates P a p u0)) < 0
    simp (config := {congrConsts := false}) only [map_add, map_smul, heT, metric_add_left, metric_add_right,
      metric_smul_left, metric_smul_right, hcross]
    nlinarith
  · rw [← coordinateOrientation_return P a p u0 _ hu0]
    change metric P q (e (v + η • timeCoordinates P a p u0)) T < 0
    simp (config := {congrConsts := false}) only [map_add, map_smul, heT, metric_add_left, metric_smul_left]
    linarith

/-- Actual strict base inequalities earn coneTube membership for ANY strict
direction, extending the accepted T-specific base construction. -/
theorem strict_base_mem_coneTube (hu0 : u0 ∈ (allChart P a p).target)
    (w : Coord) (hn : coordinateNorm P a p u0 w < 0)
    (ho : coordinateOrientation P a p u0 w < 0) :
    (u0, w) ∈ coneTube P a p u0 := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.inter_mem
    (continuousAt_fst.preimage_mem_nhds
      ((show IsOpen (coordinatePatch P a p u0) from isOpen_interior).mem_nhds (base_mem_coordinatePatch P a p u0 hu0)))
    (Filter.inter_mem
      ((coordinateNorm_continuousAt P a p u0 w hu0).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hn))
      ((coordinateOrientation_continuousAt P a p u0 w hu0).preimage_mem_nhds
        (isOpen_Iio.mem_nhds ho)))

/-- Compact-time robustness around a GIVEN centered genuine timelike line.
The radius d is supplied only after its whole centered interval is earned. -/
theorem centered_line_endpoint_neighborhoods (w : Coord) (d : ℝ) (hd : 0 < d)
    (hcenter : ∀ t ∈ Icc (-d) d, (u0 + t • w, w) ∈ coneTube P a p u0) :
    ∃ A B : Set Coord, IsOpen A ∧ IsOpen B ∧
      u0 - d • w ∈ A ∧ u0 + d • w ∈ B ∧
      ∀ X ∈ A, ∀ Y ∈ B, ∀ t ∈ Icc (-d) d,
        (line d X Y t, lineVelocity d X Y) ∈ coneTube P a p u0 := by
  let x0 := u0 - d • w
  let y0 := u0 + d • w
  let W : Set ((Coord × Coord) × ℝ) :=
    {z | (line d z.1.1 z.1.2 z.2, lineVelocity d z.1.1 z.1.2) ∈ coneTube P a p u0}
  have hW : IsOpen W := by
    apply isOpen_interior.preimage
    dsimp only [line, lineVelocity]
    fun_prop
  have hbase : ({(x0, y0)} : Set (Coord × Coord)) ×ˢ Icc (-d) d ⊆ W := by
    rintro ⟨⟨X,Y⟩,t⟩ ⟨hXY,ht⟩
    have heq : (X,Y) = (x0,y0) := mem_singleton_iff.mp hXY
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    change (line d (u0-d • w) (u0+d • w) t,
      lineVelocity d (u0-d • w) (u0+d • w)) ∈ coneTube P a p u0
    rw [(line_centered d hd.ne' u0 w t).1, (line_centered d hd.ne' u0 w t).2]
    exact hcenter t ht
  obtain ⟨U,J,hU,hJ,hUbase,hJtime,hUJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hbase
  have hxy0 : (x0,y0) ∈ U := hUbase (mem_singleton _)
  obtain ⟨A,B,hA,hx0,hB,hy0,hAB⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hxy0)
  refine ⟨A,B,hA,hB,hx0,hy0,?_⟩
  intro X hX Y hY t ht
  exact hUJ (show ((X,Y),t) ∈ U ×ˢ J from ⟨hAB ⟨hX,hY⟩, hJtime ht⟩)

/-- Actual original patch sites eventually hit every coordinate-open
neighborhood of ANY actual patch point. No coordinate Lipschitz rate or
properness is used; native continuity and the accepted SAME sampler pay it. -/
theorem eventually_sample_in_coordinate_open
    (z : LocalCarrier P a p u0) (A : Set Coord) (hA : IsOpen A)
    (hz : allChart P a p z.val ∈ A) :
    ∀ᶠ n in atTop, ∃ i : C2KerrNativeSampling.PatchSample P a p u0 n,
      allChart P a p (C2KerrNativeSampling.site P n i.val) ∈ A := by
  letI : MetricSpace (Attached P) := C2KerrNativeSampling.auxiliaryMetric P
  have hpre : (allChart P a p) ⁻¹' A ∈ 𝓝 z.val :=
    ((allChart P a p).continuousAt z.property.1).preimage_mem_nhds (hA.mem_nhds hz)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [C2KerrNativeSampling.every_patch_point_eventually_sampled
    P a p u0 z e he] with n hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i, hball ?_⟩
  simpa (config := {congrConsts := false}) only [mem_ball, dist_comm] using hi

/-- The earned coordinate tube gives the ORIGINAL induced sample order,
through an actual retained closed native-C1/Future tubeArc. -/
theorem tube_original_patch_order (n : ℕ)
    (i j : C2KerrNativeSampling.PatchSample P a p u0 n) (d : ℝ) (hd : 0 < d)
    (htube : ∀ t ∈ Icc (-d) d,
      (line d (allChart P a p (C2KerrNativeSampling.site P n i.val))
        (allChart P a p (C2KerrNativeSampling.site P n j.val)) t,
       lineVelocity d (allChart P a p (C2KerrNativeSampling.site P n i.val))
        (allChart P a p (C2KerrNativeSampling.site P n j.val))) ∈ coneTube P a p u0) :
    @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE i j := by
  let arc := tubeArc P a p u0 d
    (allChart P a p (C2KerrNativeSampling.site P n i.val))
    (allChart P a p (C2KerrNativeSampling.site P n j.val)) htube
  have hL : arc.curve (-d) = C2KerrNativeSampling.site P n i.val := by
    change allParameter P a p (line d _ _ (-d)) = _
    rw [(line_endpoints d hd.ne' _ _).1]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv i.property.1
  have hR : arc.curve d = C2KerrNativeSampling.site P n j.val := by
    change allParameter P a p (line d _ _ d) = _
    rw [(line_endpoints d hd.ne' _ _).2]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv j.property.1
  apply (C2KerrNativeSampling.patch_order_return P a p u0 n i j).mpr
  exact Relation.ReflTransGen.single ⟨-d,d,by linarith,arc,hL,hR⟩

/-- Quantitative normalized-secant stability. All arithmetic is in the
original Fin4 sup norm; endpoint errors are small RELATIVE to δ. -/
theorem normalized_secant_error (X Y x0 y0 w : Coord) (δ b r : ℝ)
    (hδ : 0 < δ) (hb : 0 < b) (hr : r ≤ δ*b/4)
    (hX : ‖X-x0‖ < r) (hY : ‖Y-y0‖ < r) (hbase : y0-x0 = δ • w) :
    ‖δ⁻¹ • (Y-X) - w‖ < b := by
  have hid : δ⁻¹ • (Y-X) - w = δ⁻¹ • ((Y-y0)-(X-x0)) := by
    have he : (Y-y0)-(X-x0) = (Y-X)-δ • w := by rw [← hbase]; abel
    calc
      δ⁻¹ • (Y-X)-w = δ⁻¹ • (Y-X)-δ⁻¹ • (δ • w) := by
        rw [smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
      _ = δ⁻¹ • ((Y-X)-δ • w) := (smul_sub δ⁻¹ (Y-X) (δ • w)).symm
      _ = δ⁻¹ • ((Y-y0)-(X-x0)) := congrArg (fun z => δ⁻¹ • z) he.symm
  have herr : ‖(Y-y0)-(X-x0)‖ < δ*b := by
    have ht := norm_sub_le (Y-y0) (X-x0)
    have hp : 0 < δ*b := mul_pos hδ hb
    linarith
  rw [hid,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  have hm := mul_lt_mul_of_pos_left herr (inv_pos.mpr hδ)
  simpa (config := {congrConsts := false}) only [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] using hm

/-- For EVERY finite nonempty list of actual strict base future directions,
earn ONE small scale δ and an eventual ORIGINAL-stage control for ALL probes.
The coordinate start error is <2b and normalized secant error is <b. -/
theorem finite_strict_sample_control (hu0 : u0 ∈ (allChart P a p).target)
    (M : ℕ) (w : Fin (M+1) → Coord)
    (hstrict : ∀ m, coordinateNorm P a p u0 (w m) < 0 ∧
      coordinateOrientation P a p u0 (w m) < 0) (b : ℝ) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧
      ∀ᶠ n in atTop, ∀ m : Fin (M+1),
        ∃ i j : C2KerrNativeSampling.PatchSample P a p u0 n,
          @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE i j ∧
          ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-u0‖ < 2*b ∧
          ‖δ⁻¹ • (allChart P a p (C2KerrNativeSampling.site P n j.val)-
            allChart P a p (C2KerrNativeSampling.site P n i.val)) - w m‖ < b := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ m : Fin (M+1),
      (u0+t • w m,w m) ∈ coneTube P a p u0 ∧ ‖t • w m‖ < b := by
    apply Filter.eventually_all.mpr
    intro m
    have hc : Continuous (fun t : ℝ => (u0+t • w m,w m)) := by fun_prop
    have hbase := strict_base_mem_coneTube P a p u0 hu0 (w m) (hstrict m).1 (hstrict m).2
    have htube : ∀ᶠ t : ℝ in 𝓝 0, (u0+t • w m,w m) ∈ coneTube P a p u0 := by
      have hc0 : ContinuousAt (fun t : ℝ => (u0+t • w m,w m)) 0 := hc.continuousAt
      apply hc0.preimage_mem_nhds
      apply isOpen_interior.mem_nhds
      simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using hbase
    have hnorm : ∀ᶠ t : ℝ in 𝓝 0, ‖t • w m‖ < b := by
      have hcN : Continuous (fun t : ℝ => ‖t • w m‖) := by fun_prop
      have hc0 : ContinuousAt (fun t : ℝ => ‖t • w m‖) 0 := hcN.continuousAt
      change (fun t : ℝ => ‖t • w m‖) ⁻¹' Iio b ∈ 𝓝 (0 : ℝ)
      apply hc0.preimage_mem_nhds
      simpa (config := {congrConsts := false}) only [zero_smul,norm_zero] using Iio_mem_nhds hb
    exact htube.and hnorm
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let d := min (e/2) (b/4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hde : d < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hδb : 2*d < b := by have := min_le_right (e/2) (b/4); dsimp only [d]; linarith
  have hinside (t : ℝ) (ht : t ∈ Icc (-d) d) : ∀ m : Fin (M+1),
      (u0+t • w m,w m) ∈ coneTube P a p u0 ∧ ‖t • w m‖ < b := by
    apply hball
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  let δ := 2*d
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r := min b (δ*b/4)
  have hr : 0 < r := lt_min hb (by dsimp [δ]; positivity)
  have hrb : r ≤ b := min_le_left _ _
  have hrδ : r ≤ δ*b/4 := min_le_right _ _
  refine ⟨δ,hδ,hδb,?_⟩
  apply Filter.eventually_all.mpr
  intro m
  obtain ⟨A,B,hA,hB,hxA,hyB,hAB⟩ := centered_line_endpoint_neighborhoods P a p u0
    (w m) d hd (fun t ht => (hinside t ht m).1)
  let x0 := u0-d • w m
  let y0 := u0+d • w m
  have htL : -d ∈ Icc (-d) d := ⟨le_rfl,by linarith⟩
  have htR : d ∈ Icc (-d) d := ⟨by linarith,le_rfl⟩
  have hxpatch : allParameter P a p x0 ∈ patch P a p u0 := by
    have hh := (coneTube_native_return P a p u0 _ _ (hinside (-d) htL m).1).choose_spec.1
    simpa (config := {congrConsts := false}) only [x0,neg_smul,sub_eq_add_neg] using hh
  have hypatch : allParameter P a p y0 ∈ patch P a p u0 :=
    (coneTube_native_return P a p u0 _ _ (hinside d htR m).1).choose_spec.1
  have hxchart : allChart P a p (allParameter P a p x0) = x0 := by
    have htarget := (interior_subset (interior_subset (hinside (-d) htL m).1).1).1
    simpa (config := {congrConsts := false}) only [x0,allChart_inverse,neg_smul,sub_eq_add_neg] using (allChart P a p).right_inv htarget
  have hychart : allChart P a p (allParameter P a p y0) = y0 := by
    have htarget := (interior_subset (interior_subset (hinside d htR m).1).1).1
    simpa (config := {congrConsts := false}) only [y0,allChart_inverse] using (allChart P a p).right_inv htarget
  have hxopen : allChart P a p (allParameter P a p x0) ∈ A ∩ ball x0 r := by
    rw [hxchart]
    exact ⟨hxA,mem_ball_self hr⟩
  have hyopen : allChart P a p (allParameter P a p y0) ∈ B ∩ ball y0 r := by
    rw [hychart]
    exact ⟨hyB,mem_ball_self hr⟩
  filter_upwards
    [eventually_sample_in_coordinate_open P a p u0 ⟨_,hxpatch⟩ (A ∩ ball x0 r)
      (hA.inter isOpen_ball) hxopen,
     eventually_sample_in_coordinate_open P a p u0 ⟨_,hypatch⟩ (B ∩ ball y0 r)
      (hB.inter isOpen_ball) hyopen] with n hn hm
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  have hXi : ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-x0‖ < r :=
    mem_ball_iff_norm.mp hi.2
  have hYj : ‖allChart P a p (C2KerrNativeSampling.site P n j.val)-y0‖ < r :=
    mem_ball_iff_norm.mp hj.2
  have hx0 : ‖x0-u0‖ < b := by
    have hid : x0-u0 = -(d • w m) := by dsimp [x0]; abel
    rw [hid,norm_neg]
    exact (hinside d htR m).2
  refine ⟨i,j,tube_original_patch_order P a p u0 n i j d hd
    (hAB _ hi.1 _ hj.1),?_,?_⟩
  · have ht := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p (C2KerrNativeSampling.site P n i.val)) x0 u0
    linarith
  · apply normalized_secant_error _ _ x0 y0 (w m) δ b r hδ hb hrδ hXi hYj
    dsimp only [x0,y0,δ]
    ext z
    simp (config := {congrConsts := false}) only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Every finite initial list of CLOSED directions is realized at one scale
and every sufficiently late ORIGINAL stage, with an explicit common error.
Zero and null directions use actual timelike perturbation, never deletion. -/
theorem finite_closed_sample_control (hu0 : u0 ∈ (allChart P a p).target)
    (V : ℕ → Coord) (hclosed : ∀ m, coordinateNorm P a p u0 (V m) ≤ 0 ∧
      coordinateOrientation P a p u0 (V m) ≤ 0) (k : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ᶠ n in atTop, ∀ m : Fin (k+1),
      ∃ i j : C2KerrNativeSampling.PatchSample P a p u0 n,
        @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLE i j ∧
        ‖allChart P a p (C2KerrNativeSampling.site P n i.val)-u0‖ < 2*b ∧
        ‖δ⁻¹ • (allChart P a p (C2KerrNativeSampling.site P n j.val)-
          allChart P a p (C2KerrNativeSampling.site P n i.val)) - V m.val‖ <
            b*(1+‖timeCoordinates P a p u0‖) := by
  let w : Fin (k+1) → Coord := fun m => V m.val + b • timeCoordinates P a p u0
  have hs : ∀ m, coordinateNorm P a p u0 (w m) < 0 ∧
      coordinateOrientation P a p u0 (w m) < 0 := fun m =>
    timelike_perturbation P a p u0 hu0 (V m.val) (hclosed m.val).1 (hclosed m.val).2 b hb
  obtain ⟨δ,hδ,hδb,hlate⟩ := finite_strict_sample_control P a p u0 hu0 k w hs b hb
  refine ⟨δ,hδ,hδb,?_⟩
  filter_upwards [hlate] with n hn
  intro m
  obtain ⟨i,j,horder,hstart,herror⟩ := hn m
  refine ⟨i,j,horder,hstart,?_⟩
  have hw : ‖w m-V m.val‖ = b*‖timeCoordinates P a p u0‖ := by
    have hid : w m-V m.val = b • timeCoordinates P a p u0 := by dsimp [w]; abel
    rw [hid,norm_smul,Real.norm_of_nonneg hb.le]
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (δ⁻¹ • (allChart P a p (C2KerrNativeSampling.site P n j.val)-
      allChart P a p (C2KerrNativeSampling.site P n i.val))) (w m) (V m.val)
  rw [hw] at ht
  nlinarith

/-- Main common-family construction. EVERY fixed countable closed-cone list
shares ONE cofinal ORIGINAL stage sequence and ONE positive scale sequence.
At step k all probes m≤k are controlled simultaneously. Inactive probes use
an earned reflexive pair at that same stage, so empty early patch samples
are handled by the chosen cutoff, not by an assumed global nonempty instance. -/
theorem countable_closed_cone_sample_realization
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord)
    (hclosed : ∀ m, coordinateNorm P a p u0 (V m) ≤ 0 ∧
      coordinateOrientation P a p u0 (V m) ≤ 0) :
    ∃ (stage : ℕ → ℕ) (δ : ℕ → ℝ)
      (i j : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
      (∀ k, k ≤ stage k) ∧ Tendsto stage atTop atTop ∧
      (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k m, @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
        (i k m) (j k m)) ∧
      (∀ k m, m ≤ k →
        ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-u0‖ <
          2*(1/((k : ℝ)+1)) ∧
        ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)) - V m‖ <
            (1/((k : ℝ)+1))*(1+‖timeCoordinates P a p u0‖)) ∧
      (∀ m,
        Tendsto (fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val))
          atTop (𝓝 u0) ∧
        Tendsto (fun k => (δ k)⁻¹ •
          (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
            allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)))
          atTop (𝓝 (V m))) := by
  let b : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hb : ∀ k, 0 < b k := by intro k; dsimp [b]; positivity
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ hδb hlate using
    (fun k => finite_closed_sample_control P a p u0 hu0 V hclosed k (b k) (hb k))
  choose N hN using (fun k => eventually_atTop.mp (hlate k))
  let stage : ℕ → ℕ := fun k => max k (N k)
  have hstage : ∀ k, k ≤ stage k := fun k => le_max_left _ _
  have hcontrol : ∀ k, ∀ m : Fin (k+1),
      ∃ i j : C2KerrNativeSampling.PatchSample P a p u0 (stage k),
        @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE i j ∧
        ‖allChart P a p (C2KerrNativeSampling.site P (stage k) i.val)-u0‖ < 2*b k ∧
        ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) j.val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) i.val)) - V m.val‖ <
            b k*(1+‖timeCoordinates P a p u0‖) := by
    intro k
    exact hN k (stage k) (le_max_right _ _)
  choose ii jj hij hstart herror using hcontrol
  let I : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then ii k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  let J : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then jj k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  have hactive (k m : ℕ) (h : m ≤ k) :
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val)-u0‖ < 2*b k ∧
      ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val)) - V m‖ <
          b k*(1+‖timeCoordinates P a p u0‖) := by
    simp (config := {congrConsts := false}) only [I,J,dif_pos h]
    exact ⟨hstart k ⟨m,Nat.lt_succ_iff.mpr h⟩,herror k ⟨m,Nat.lt_succ_iff.mpr h⟩⟩
  refine ⟨stage,δ,I,J,hstage,tendsto_atTop_mono hstage tendsto_id,hδ,?_,?_,?_,?_⟩
  · exact squeeze_zero' (Eventually.of_forall (fun k => (hδ k).le))
      (Eventually.of_forall (fun k => (hδb k).le)) hb0
  · intro k m
    by_cases h : m ≤ k
    · simp (config := {congrConsts := false}) only [I,J,dif_pos h]
      exact hij k ⟨m,Nat.lt_succ_iff.mpr h⟩
    · simp (config := {congrConsts := false}) only [I,J,dif_neg h]
      apply (C2KerrNativeSampling.patch_order_return P a p u0 (stage k) _ _).mpr
      exact Relation.ReflTransGen.refl
  · exact hactive
  · intro m
    have hact : ∀ᶠ k in atTop, m ≤ k := eventually_ge_atTop m
    have hstart0 : Tendsto (fun k => 2*b k) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [mul_zero] using tendsto_const_nhds.mul hb0
    have herr0 : Tendsto (fun k => b k*(1+‖timeCoordinates P a p u0‖)) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [zero_mul] using hb0.mul tendsto_const_nhds
    constructor
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).1.le)) hstart0
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).2.le)) herr0

/-- One-direction reverse realization, directly on ORIGINAL sites and their
original induced orders. It is a specialization of the earned common family,
not an assumed nonempty sampling or target-limit field. -/
theorem closed_cone_sample_realization (hu0 : u0 ∈ (allChart P a p).target)
    (v : Coord) (hn : coordinateNorm P a p u0 v ≤ 0)
    (ho : coordinateOrientation P a p u0 v ≤ 0) :
    ∃ (stage : ℕ → ℕ) (δ : ℕ → ℝ)
      (i j : (k : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
      (∀ k, k ≤ stage k) ∧ Tendsto stage atTop atTop ∧
      (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k, @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
        (i k) (j k)) ∧
      Tendsto (fun k => allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))
        atTop (𝓝 u0) ∧
      Tendsto (fun k => (δ k)⁻¹ •
        (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k).val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) (i k).val))) atTop (𝓝 v) := by
  obtain ⟨stage,δ,i,j,hstage,hcofinal,hδ,hδ0,horder,_,hlim⟩ :=
    countable_closed_cone_sample_realization P a p u0 hu0 (fun _ => v) (fun _ => ⟨hn,ho⟩)
  exact ⟨stage,δ,(fun k => i k 0),(fun k => j k 0),hstage,hcofinal,hδ,hδ0,
    (fun k => horder k 0),(hlim 0).1,(hlim 0).2⟩

end SixBirdsQGGR.Continuum.C2KerrNativeConeSampleRealization
end
