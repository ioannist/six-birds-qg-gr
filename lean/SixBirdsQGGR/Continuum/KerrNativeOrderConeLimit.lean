import SixBirdsQGGR.Continuum.KerrNativeFirstExit
import Mathlib.Topology.Order.OrderClosed

/-!
P5745, original V2.C2.JOINT / FAMILY. SOURCE ONLY, UNCOMPILED.
One-sided ACTUAL native local order to the CLOSED actual base future cone.
Shrinking normalized comparable secants are tested against every cooriented
timelike covector. Each test is independently earned temporal near the base;
P5736 earns retention of every actual finite-path trace there. Pointwise
Lorentz duality is proved explicitly, with zero and null limits retained.
No reverse realization, metric scale, global causality or C2 closure claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeOrderConeLimit
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrAttachedMetric
open C2KerrNativeLocalOrders C2KerrNativePathCapacity C2KerrNativeFirstExit
open C2KerrNativeTimelikeSampling (coordinateNorm coordinateOrientation
  coordinateNorm_return coordinateOrientation_return)
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)
open C2KerrActualTimeOrientation (coordinatePair spatial coordinatePair_negative_iff)
open C2KerrAttachedLorentzianSignature (globalFrame)
open C2KerrAttachedFutureCone (nativeCoordinates metric_nativeCoordinates_return
  native_causal_cone_transitive)

/-- Explicit pointwise Lorentz duality. Testing all timelike vectors on the
same side as T recovers BOTH the quadratic closed cone and its orientation.
The argument approaches a null test from inside the timelike cone. -/
theorem coordinate_closed_cone_of_timelike_tests (y T : Coord)
    (hT : coordinatePair T T < 0)
    (htest : ∀ z : Coord, coordinatePair z z < 0 →
      coordinatePair T z < 0 → coordinatePair y z ≤ 0) :
    coordinatePair y y ≤ 0 ∧ coordinatePair y T ≤ 0 := by
  refine ⟨?_, htest T hT hT⟩
  have hT0 : T 0 ≠ 0 := by
    intro hz
    dsimp only [C2KerrActualTimeOrientation.coordinatePair] at hT
    rw [hz] at hT
    nlinarith [sq_nonneg (T 1), sq_nonneg (T 2), sq_nonneg (T 3)]
  obtain ⟨σ, hσ, hσT⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * T 0 := by
    by_cases hp : 0 < T 0
    · exact ⟨1, by norm_num, by simpa (config := {congrConsts := false}) using hp⟩
    · exact ⟨-1, by norm_num, by
        have hn : T 0 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hT0
        simpa (config := {congrConsts := false}) only [neg_one_mul] using neg_pos.mpr hn⟩
  let S : ℝ := ‖spatial y‖
  have hS : 0 ≤ S := norm_nonneg _
  have hSsq : S ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 :=
    vec3_norm_sq _ _ _
  let z : ℝ → Coord := fun η => ![σ * (S + η), y 1, y 2, y 3]
  have hzpair (η : ℝ) : coordinatePair (z η) (z η) = -(S + η) ^ 2 + S ^ 2 := by
    have ht2 : (σ * (S + η)) ^ 2 = (S + η) ^ 2 := by
      rw [mul_pow, hσ, one_mul]
    calc
      coordinatePair (z η) (z η) = -(σ * (S + η)) ^ 2 +
          ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by
        dsimp [z, C2KerrActualTimeOrientation.coordinatePair]
        ring
      _ = -(S + η) ^ 2 + S ^ 2 := by rw [ht2, hSsq]
  have hypair (η : ℝ) : coordinatePair y (z η) =
      -(σ * y 0) * (S + η) + S ^ 2 := by
    rw [hSsq]
    dsimp [z, C2KerrActualTimeOrientation.coordinatePair]
    ring
  have hb (η : ℝ) (hη : 0 < η) : -(σ * y 0) * (S + η) + S ^ 2 ≤ 0 := by
    have hz : coordinatePair (z η) (z η) < 0 := by rw [hzpair]; nlinarith
    have htz : coordinatePair T (z η) < 0 := by
      apply (coordinatePair_negative_iff T (z η) hT hz).mpr
      change 0 < T 0 * (σ * (S + η))
      convert mul_pos hσT (add_pos_of_nonneg_of_pos hS hη) using 1 <;> ring
    rw [← hypair]
    exact htest (z η) hz htz
  have hlim : Tendsto (fun η : ℝ => -(σ * y 0) * (S + η) + S ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(σ * y 0) * S + S ^ 2)) := by
    have hc : ContinuousAt (fun η : ℝ => -(σ * y 0) * (S + η) + S ^ 2) 0 := by
      fun_prop
    simpa (config := {congrConsts := false}) only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : -(σ * y 0) * S + S ^ 2 ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with η hη
    exact hb η hη
  have hyy : coordinatePair y y = -(y 0) ^ 2 + S ^ 2 := by
    rw [hSsq]
    dsimp only [C2KerrActualTimeOrientation.coordinatePair]
    ring
  rw [hyy]
  by_cases hzero : S = 0
  · rw [hzero]
    nlinarith [sq_nonneg (y 0)]
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    have hlinear : S ≤ σ * y 0 := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      nlinarith [hbound]
    have hsign : 0 ≤ σ * y 0 := hS.trans hlinear
    have hmul := mul_nonneg (sub_nonneg.mpr hlinear) (add_nonneg hsign hS)
    have hsq : (σ * y 0) ^ 2 = (y 0) ^ 2 := by rw [mul_pow, hσ, one_mul]
    nlinarith

variable (P : C2KerrCornerAttachment.Parameters)

/-- Return the proved algebra through the ACTUAL pointwise Lorentz frame.
The frame is used only at q; no frame continuity is asserted or needed. -/
theorem native_closed_cone_of_timelike_tests (q : Attached P) (X : GlobalNative P q)
    (htest : ∀ Z : GlobalNative P q, metric P q Z Z < 0 →
      metric P q Z (globalField P q) < 0 → metric P q X Z ≤ 0) :
    metric P q X X ≤ 0 ∧ metric P q X (globalField P q) ≤ 0 := by
  let y := nativeCoordinates P q X
  let T := nativeCoordinates P q (globalField P q)
  have hT : coordinatePair T T < 0 := by
    have ht := globalField_timelike P q
    rw [metric_nativeCoordinates_return] at ht
    exact ht
  have hcoords (z : Coord) : nativeCoordinates P q (globalFrame P q z) = z :=
    (globalFrame P q).symm_apply_apply z
  have hh := coordinate_closed_cone_of_timelike_tests y T hT (by
    intro z hz htz
    have hzz : metric P q (globalFrame P q z) (globalFrame P q z) < 0 := by
      simpa (config := {congrConsts := false}) only [metric_nativeCoordinates_return, hcoords] using hz
    have hzt : metric P q (globalFrame P q z) (globalField P q) < 0 := by
      rw [metric_symmetric, metric_nativeCoordinates_return, hcoords]
      exact htz
    have hb := htest (globalFrame P q z) hzz hzt
    rwa [metric_nativeCoordinates_return, hcoords] at hb)
  simpa (config := {congrConsts := false}) only [metric_nativeCoordinates_return] using hh

variable (a : Piece) (p : Sphere) (u0 : Coord)

/-- The same good inequalities as the accepted native clock patch, now for
one arbitrary FIXED covector c. Its base membership is earned below. -/
def covectorPatch (c : Coord) : Set Coord :=
  interior {u | u ∈ (allChart P a p).target ∧
    normReadout P a p c u < 0 ∧ orientationReadout P a p c u < 0}

theorem mem_covectorPatch (c : Coord) (hu0 : u0 ∈ (allChart P a p).target)
    (hn : normReadout P a p c u0 < 0)
    (ho : orientationReadout P a p c u0 < 0) : u0 ∈ covectorPatch P a p c := by
  have hN : ContinuousAt (normReadout P a p c) u0 := by
    apply tendsto_finset_sum
    intro i hi
    exact ((continuous_apply i).continuousAt.comp
      (raised_continuousAt P a p c u0 hu0)).mul continuousAt_const
  have hO : ContinuousAt (orientationReadout P a p c) u0 := by
    apply tendsto_finset_sum
    intro i hi
    exact ((continuous_apply i).continuousAt.comp
      (timeCoordinates_continuousAt P a p u0 hu0)).mul continuousAt_const
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.inter_mem ((allChart P a p).open_target.mem_nhds hu0)
    (Filter.inter_mem (hN.preimage_mem_nhds (isOpen_Iio.mem_nhds hn))
      (hO.preimage_mem_nhds (isOpen_Iio.mem_nhds ho)))

/-- A fixed covector with actual nearby timelike/cooriented raising is
positive on every actual native Future vector in that chart. -/
theorem covector_future_positive (c u v : Coord) (hu : u ∈ covectorPatch P a p c)
    (hf : Future P (allParameter P a p u)
      (allDerivativeEquiv P a p u (interior_subset hu).1 v)) :
    0 < clockForm c v := by
  have hg := interior_subset hu
  let e := allDerivativeEquiv P a p u hg.1
  let A := e (raised P a p c u)
  have hA : metric P (allParameter P a p u) A A < 0 := by
    rw [raised_norm_return P a p c u hg.1]
    exact hg.2.1
  have hTA : metric P (allParameter P a p u)
      (globalField P (allParameter P a p u)) A < 0 := by
    rw [raised_orientation_return P a p c u hg.1]
    exact hg.2.2
  have hXA := native_causal_cone_transitive P (allParameter P a p u) (e v)
    (globalField P (allParameter P a p u)) A hf.2.1 hf.1
    (globalField_timelike P _) hA hf.2.2 hTA
  have he : metric P (allParameter P a p u) (e v) A = ∑ i : Fin 4, v i * c i := by
    change metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hg.1 v)
      (allDerivativeEquiv P a p u hg.1 (raised P a p c u)) = _
    rw [lowering_pairing P a p u hg.1, lowering_raised P a p c u hg.1]
  rw [clockForm_apply]
  exact neg_pos.mpr (he ▸ hXA)

/-- The fixed chart covector is monotone on an ACTUAL closed native arc once
its full image lies in its independently earned good neighborhood. -/
theorem arc_covector_monotone (c : Coord) (l r : ℝ)
    (arc : NativeArc P a p u0 l r)
    (hret : ∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ covectorPatch P a p c) :
    MonotoneOn (fun t => clockForm c (allChart P a p (arc.curve t))) (Icc l r) := by
  let vf : ℝ → Coord := fun t =>
    mfderiv ProductModel C2KerrNativeEulerCoordinates.CoordinateModel
      (allChart P a p) (arc.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
  have hd (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivAt (fun s => clockForm c (allChart P a p (arc.curve s)))
        (clockForm c (vf t)) t :=
    (clockForm c).hasFDerivAt.comp_hasDerivAt t
      (C2KerrNativeCausalSpeed.NativeArc.coordinate_derivative arc t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc l r) : 0 < clockForm c (vf t) := by
    let u := allChart P a p (arc.curve t)
    have hu := (interior_subset (hret t ht)).1
    have hinv : allParameter P a p u = arc.curve t := by
      simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv (arc.retained t ht).1
    have hpush : allDerivativeEquiv P a p u hu (vf t) =
        mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1 := by
      dsimp [vf]
      rw [← hinv, allChart_derivative_return P a p u hu]
      exact (allDerivativeEquiv P a p u hu).apply_symm_apply _
    apply covector_future_positive P a p c u (vf t) (hret t ht)
    rw [hpush, hinv]
    exact arc.future t ht
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (hpos t (interior_subset ht)).le

/-- Actual finite joins preserve the SAME fixed covector endpoint inequality.
This helper is later applied only after actual full-trace retention is earned. -/
theorem path_covector_endpoints (c : Coord) {x y : LocalCarrier P a p u0}
    (path : NativePath P a p u0 x y) :
    (∀ q ∈ path.trace, allChart P a p q ∈ covectorPatch P a p c) →
    clockForm c (allChart P a p x.val) ≤ clockForm c (allChart P a p y.val) := by
  induction path with
  | nil => intro _; exact le_rfl
  | @snoc y z head last ih =>
    intro hret
    have hhead := ih (fun q hq => hret q (Or.inl hq))
    have hlast := arc_covector_monotone P a p u0 c last.l last.r last.arc
      (fun t ht => hret (last.arc.curve t) (Or.inr ⟨t, ht, rfl⟩))
      (left_mem_Icc.mpr last.ordered) (right_mem_Icc.mpr last.ordered) last.ordered
    dsimp only at hlast
    rw [last.first, last.last] at hlast
    exact hhead.trans hlast

/-- Positive shrinking scales and convergent normalized secants earn vanishing
unscaled coordinate displacement. No endpoint y convergence is assumed. -/
theorem secant_displacement_tendsto (X Y : ℕ → Coord) (δ : ℕ → ℝ) (v : Coord)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ • (Y n - X n)) atTop (𝓝 v)) :
    Tendsto (fun n => Y n - X n) atTop (𝓝 0) := by
  have heq (n : ℕ) : δ n • ((δ n)⁻¹ • (Y n - X n)) = Y n - X n := by
    rw [smul_smul, mul_inv_cancel₀ (hδpos n).ne', one_smul]
  simpa (config := {congrConsts := false}) only [heq, zero_smul] using hδ.smul hsec

theorem secant_right_endpoint_tendsto (X Y : ℕ → Coord) (δ : ℕ → ℝ) (v : Coord)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hX : Tendsto X atTop (𝓝 u0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ • (Y n - X n)) atTop (𝓝 v)) :
    Tendsto Y atTop (𝓝 u0) := by
  have hd := secant_displacement_tendsto X Y δ v hδpos hδ hsec
  have heq (n : ℕ) : X n + (Y n - X n) = Y n := by abel
  simpa (config := {congrConsts := false}) only [heq, add_zero] using hX.add hd

/-- Uniform concentration: for ANY neighborhood of u0, eventually EVERY
genuine path between these endpoints has its ENTIRE actual trace there.
This is earned from P5736's small SAME-clock budget, not assumed. -/
theorem eventually_all_native_path_traces
    (hu0 : u0 ∈ (allChart P a p).target)
    (x y : ℕ → LocalCarrier P a p u0)
    (hx : Tendsto (fun n => allChart P a p (x n).val) atTop (𝓝 u0))
    (hd : Tendsto (fun n => allChart P a p (y n).val - allChart P a p (x n).val)
      atTop (𝓝 0)) (U : Set Coord) (hU : U ∈ 𝓝 u0) :
    ∀ᶠ n in atTop, ∀ path : NativePath P a p u0 (x n) (y n),
      ∀ q ∈ path.trace, allChart P a p q ∈ U := by
  obtain ⟨ε, hε, C, hC, _, hpath, _⟩ := local_native_path_retention P a p u0 hu0
  have hn : Tendsto (fun n => ‖allChart P a p (x n).val - u0‖) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [sub_self, norm_zero] using (hx.sub (show Tendsto (fun _ : ℕ => u0) atTop (𝓝 u0) from tendsto_const_nhds)).norm
  have hclock : Tendsto (fun n => clock P a p u0 (y n).val - clock P a p u0 (x n).val)
      atTop (𝓝 0) := by
    have heq (n : ℕ) : clock P a p u0 (y n).val - clock P a p u0 (x n).val =
        clockForm (frozenCovector P a p u0)
          (allChart P a p (y n).val - allChart P a p (x n).val) := by
      exact (map_sub (clockForm (frozenCovector P a p u0)) _ _).symm
    have hh := (clockForm (frozenCovector P a p u0)).continuous.continuousAt.tendsto.comp hd
    simpa (config := {congrConsts := false}) only [Function.comp_def, ← heq, map_zero] using hh
  let B : ℕ → ℝ := fun n => ‖allChart P a p (x n).val - u0‖ +
    C * (clock P a p u0 (y n).val - clock P a p u0 (x n).val)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [mul_zero, add_zero] using hn.add (tendsto_const_nhds.mul hclock)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [hB.eventually (Iio_mem_nhds (lt_min hε hρ))] with n hnB
  intro path q hq
  have hbε : B n < ε := lt_of_lt_of_le hnB (min_le_left _ _)
  have hbρ : B n < ρ := lt_of_lt_of_le hnB (min_le_right _ _)
  have hp := hpath path hbε q hq
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (allChart P a p q) (allChart P a p (x n).val) u0
  have hqb : ‖allChart P a p q - u0‖ < ρ := by
    change ‖allChart P a p (x n).val - u0‖ +
      C * (clock P a p u0 (y n).val - clock P a p u0 (x n).val) < ρ at hbρ
    have hqclock := (trace_clock_bounds P a p u0 path q hq).2
    have hscaled := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hqclock (clock P a p u0 (x n).val)) hC.le
    linarith [hp.2]
  exact hball (mem_ball_iff_norm.mpr hqb)

/-- Every fixed base timelike, cooriented covector earns a nonnegative test on
the limiting secant. Nearby temporal behavior and full trace retention are
constructed, not hypotheses. -/
theorem limiting_covector_nonnegative
    (hu0 : u0 ∈ (allChart P a p).target)
    (x y : ℕ → LocalCarrier P a p u0) (δ : ℕ → ℝ) (v : Coord)
    (hreach : ∀ n, LocalReach P a p u0 (x n) (y n))
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto (fun n => allChart P a p (x n).val) atTop (𝓝 u0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ •
      (allChart P a p (y n).val - allChart P a p (x n).val)) atTop (𝓝 v))
    (c : Coord) (hn : normReadout P a p c u0 < 0)
    (ho : orientationReadout P a p c u0 < 0) : 0 ≤ clockForm c v := by
  have hd := secant_displacement_tendsto
    (fun n => allChart P a p (x n).val) (fun n => allChart P a p (y n).val)
    δ v hδpos hδ hsec
  have hbase := mem_covectorPatch P a p u0 c hu0 hn ho
  have hret := eventually_all_native_path_traces P a p u0 hu0 x y hx hd
    (covectorPatch P a p c) (isOpen_interior.mem_nhds hbase)
  have hevent : ∀ᶠ n in atTop, 0 ≤ clockForm c ((δ n)⁻¹ •
      (allChart P a p (y n).val - allChart P a p (x n).val)) := by
    filter_upwards [hret] with n hnret
    obtain ⟨path⟩ := native_path_exists P a p u0 (hreach n)
    have hm := path_covector_endpoints P a p u0 c path (hnret path)
    rw [map_smul, smul_eq_mul, map_sub]
    exact mul_nonneg (inv_nonneg.mpr (hδpos n).le) (sub_nonneg.mpr hm)
  exact ge_of_tendsto ((clockForm c).continuous.continuousAt.tendsto.comp hsec) hevent

/-- Main actual one-sided order-to-closed-cone return. Scales are positive;
only the first endpoint's chart convergence is assumed. Zero and nonzero
null limits remain included. No new metric observation is introduced. -/
theorem local_order_secant_closed_cone
    (hu0 : u0 ∈ (allChart P a p).target)
    (x y : ℕ → LocalCarrier P a p u0) (δ : ℕ → ℝ) (v : Coord)
    (hreach : ∀ n, LocalReach P a p u0 (x n) (y n))
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto (fun n => allChart P a p (x n).val) atTop (𝓝 u0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ •
      (allChart P a p (y n).val - allChart P a p (x n).val)) atTop (𝓝 v)) :
    coordinateNorm P a p u0 v ≤ 0 ∧ coordinateOrientation P a p u0 v ≤ 0 := by
  let q := allParameter P a p u0
  let e := allDerivativeEquiv P a p u0 hu0
  have hh := native_closed_cone_of_timelike_tests P q (e v) (by
    intro Z hZZ hZT
    let w := e.symm Z
    let c := lowering P a p u0 w
    have hew : e w = Z := e.apply_symm_apply Z
    have hr : raised P a p c u0 = w := raised_lowering P a p u0 hu0 w
    have hn : normReadout P a p c u0 < 0 := by
      rw [← raised_norm_return P a p c u0 hu0]
      simp (config := {congrConsts := false}) only [hr]
      change metric P q (e w) (e w) < 0
      simpa (config := {congrConsts := false}) only [hew] using hZZ
    have ho : orientationReadout P a p c u0 < 0 := by
      rw [← raised_orientation_return P a p c u0 hu0]
      simp (config := {congrConsts := false}) only [hr]
      change metric P q (globalField P q) (e w) < 0
      rw [hew, metric_symmetric]
      exact hZT
    have hc := limiting_covector_nonnegative P a p u0 hu0 x y δ v
      hreach hδpos hδ hx hsec c hn ho
    have hpair : metric P q (e v) Z = ∑ i : Fin 4, v i * c i := by
      rw [← hew]
      exact lowering_pairing P a p u0 hu0 v w
    rw [clockForm_apply] at hc
    linarith)
  constructor
  · rw [← coordinateNorm_return P a p u0 v hu0]
    exact hh.1
  · rw [← coordinateOrientation_return P a p u0 v hu0]
    exact hh.2

/-- Equivalent native presentation, including the ZERO limiting vector. -/
theorem local_order_secant_native_return
    (hu0 : u0 ∈ (allChart P a p).target)
    (x y : ℕ → LocalCarrier P a p u0) (δ : ℕ → ℝ) (v : Coord)
    (hreach : ∀ n, LocalReach P a p u0 (x n) (y n))
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto (fun n => allChart P a p (x n).val) atTop (𝓝 u0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ •
      (allChart P a p (y n).val - allChart P a p (x n).val)) atTop (𝓝 v)) :
    v = 0 ∨ Future P (allParameter P a p u0) (allDerivativeEquiv P a p u0 hu0 v) := by
  by_cases hv : v = 0
  · exact Or.inl hv
  · obtain ⟨hn, ho⟩ := local_order_secant_closed_cone P a p u0 hu0 x y δ v
      hreach hδpos hδ hx hsec
    exact Or.inr (C2KerrNativeCausalSpeed.coordinate_weak_future_strict
      P a p u0 v hu0 hv hn ho)

/-- Original finite sampler/order corollary. Stage labels and zero-weight
labels are untouched; only the accepted patch-membership subtype is used.
Stages may be any sequence: cofinality is unnecessary for this one-sided
implication once the honest endpoint/secant hypotheses are supplied. -/
theorem sampled_order_secant_closed_cone
    (hu0 : u0 ∈ (allChart P a p).target) (stage : ℕ → ℕ)
    (i j : (n : ℕ) → C2KerrNativeSampling.PatchSample P a p u0 (stage n))
    (δ : ℕ → ℝ) (v : Coord)
    (horder : ∀ n, @LE.le _
      (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage n)).toPreorder.toLE
      (i n) (j n))
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto (fun n => allChart P a p
      (C2KerrNativeSampling.site P (stage n) (i n).val)) atTop (𝓝 u0))
    (hsec : Tendsto (fun n => (δ n)⁻¹ •
      (allChart P a p (C2KerrNativeSampling.site P (stage n) (j n).val) -
        allChart P a p (C2KerrNativeSampling.site P (stage n) (i n).val))) atTop (𝓝 v)) :
    coordinateNorm P a p u0 v ≤ 0 ∧ coordinateOrientation P a p u0 v ≤ 0 := by
  apply local_order_secant_closed_cone P a p u0 hu0
    (fun n => C2KerrNativeSampling.patchSite P a p u0 (stage n) (i n))
    (fun n => C2KerrNativeSampling.patchSite P a p u0 (stage n) (j n)) δ v
  · intro n
    exact (C2KerrNativeSampling.patch_order_return P a p u0 (stage n) (i n) (j n)).mp
      (horder n)
  · exact hδpos
  · exact hδ
  · exact hx
  · exact hsec

end SixBirdsQGGR.Continuum.C2KerrNativeOrderConeLimit
end
