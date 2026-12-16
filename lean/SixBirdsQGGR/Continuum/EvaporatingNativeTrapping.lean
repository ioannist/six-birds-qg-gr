import SixBirdsQGGR.Continuum.EvaporatingConformalEnd
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
P5590, original V2.C2.FAMILY. UNCOMPILED construction; root owns qualification.
Actual native positive-radius Future curves for the decreasing-mass ingoing
metric cannot advance through a specified positive advanced-time window
when they start sufficiently deep inside. Every sphere point and arbitrary
angular velocities are retained. No trapping or coordinate-derivative
endpoint is a field. Finite concatenations are actual ReflTransGen paths.
This is positive trapping geometry, not a full-family negative certificate.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeTrapping
open C2GlobalSphere C2EvaporatingConformalEnd

/-- A positive advanced-time window on which the chosen mass loses a half. -/
def halfWindow (κ : ℝ) : ℝ := Real.log 2/κ

theorem halfWindow_positive (κ : ℝ) (hκ : 0< κ) : 0< halfWindow κ :=
  div_pos (Real.log_pos (by norm_num)) hκ

theorem mass_antitone (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) : Antitone (mass μ κ) := by
  intro v w hvw
  unfold mass
  apply mul_le_mul_of_nonneg_left _ hμ.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hvw (neg_nonpos.mpr hκ.le)

theorem mass_at_halfWindow (μ κ v0 : ℝ) (hκ : 0< κ) :
    mass μ κ (v0+halfWindow κ)=mass μ κ v0/2 := by
  have he : -κ*(v0+halfWindow κ)= -κ*v0-Real.log 2 := by
    unfold halfWindow
    field_simp [ne_of_gt hκ]
    ring
  unfold mass
  rw [he,Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]
  ring

/-- A genuine real exponential estimate, valid on the whole actual window. -/
theorem mass_window_lower (μ κ v0 v : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hv : v∈Icc v0 (v0+halfWindow κ)) : mass μ κ v0/2≤ mass μ κ v := by
  rw [←mass_at_halfWindow μ κ v0 hκ]
  exact mass_antitone μ κ hμ hκ hv.2

def coordinateRate (γ : ℝ → ProductSpace) (t : ℝ) (i : Fin 2) : ℝ :=
  (mfderiv 𝓘(ℝ,ℝ) ProductModel γ t 1).1 i

/-- Scalar derivatives are earned from the actual manifold C1 curve;
they are not primitive rate/evolution fields. -/
theorem coordinate_curve_hasDerivAt (γ : ℝ → ProductSpace) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 γ t) (i : Fin 2) :
    HasDerivAt (fun s => (γ s).1 i) (coordinateRate γ t i) t := by
  have hc := hγ.mdifferentiableAt (by norm_num)
  exact ((C2EvaporatingConformalEnd.coordinate_hasMFDerivAt i (γ t)).comp t
    hc.hasMFDerivAt).hasFDerivAt.hasDerivAt

/-- Local genuine C1 on every point of the closed interval is sufficient.
The actual native Future is metric causality plus STRICT orientation. -/
structure NativeArc (μ κ a b : ℝ) where
  curve : ℝ → ProductSpace
  regular : ∀ t∈Icc a b, ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 curve t
  positive : ∀ t∈Icc a b, 0<(curve t).1 1
  future : ∀ t∈Icc a b, physicalNativeFuture μ κ (curve t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel curve t 1)

namespace NativeArc
variable {μ κ a b : ℝ}

def restrict (c : NativeArc μ κ a b) (l r : ℝ) (hsub : Icc l r⊆Icc a b) :
    NativeArc μ κ l r where
  curve := c.curve
  regular := fun t ht => c.regular t (hsub ht)
  positive := fun t ht => c.positive t (hsub ht)
  future := fun t ht => c.future t (hsub ht)

theorem coordinate_derivative (c : NativeArc μ κ a b) (i : Fin 2) (t : ℝ) (ht : t∈Icc a b) :
    HasDerivAt (fun s => (c.curve s).1 i) (coordinateRate c.curve t i) t :=
  coordinate_curve_hasDerivAt c.curve t (c.regular t ht) i

theorem coordinate_continuousOn (c : NativeArc μ κ a b) (i : Fin 2) :
    ContinuousOn (fun t => (c.curve t).1 i) (Icc a b) :=
  fun t ht => (c.coordinate_derivative i t ht).continuousAt.continuousWithinAt

/-- The imported coframe implication was derived from the ACTUAL metric,
round positivity and timelike orientation; all angular velocities remain. -/
theorem rate_coframe (c : NativeArc μ κ a b) (t : ℝ) (ht : t∈Icc a b) :
    0≤ coordinateRate c.curve t 0 ∧
    coordinateRate c.curve t 1≤ physicalLapse μ κ (c.curve t)/2*coordinateRate c.curve t 0 ∧
    0< coordinateRate c.curve t 0-
      (coordinateRate c.curve t 1-physicalLapse μ κ (c.curve t)/2*coordinateRate c.curve t 0) := by
  have hf := c.future t ht
  change physicalFuture μ κ (c.curve t)
    (actualProductTangentEquiv (c.curve t) (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t 1)) at hf
  exact physicalFuture_coframe μ κ (c.curve t) (c.positive t ht)
    (actualProductTangentEquiv (c.curve t) (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t 1)) hf

theorem time_monotone (c : NativeArc μ κ a b) : MonotoneOn (fun t => (c.curve t).1 0) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (c.coordinate_continuousOn 0)
  · intro t ht
    exact (c.coordinate_derivative 0 t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(c.coordinate_derivative 0 t (interior_subset ht)).deriv]
    exact (c.rate_coframe t (interior_subset ht)).1

theorem time_window (c : NativeArc μ κ a b) (hab : a≤ b) (v0 : ℝ)
    (ha : v0≤(c.curve a).1 0) (hb : (c.curve b).1 0≤ v0+halfWindow κ)
    (t : ℝ) (ht : t∈Icc a b) : (c.curve t).1 0∈Icc v0 (v0+halfWindow κ) :=
  ⟨ha.trans (c.time_monotone (left_mem_Icc.mpr hab) ht ht.1),
    (c.time_monotone ht (right_mem_Icc.mpr hab) ht.2).trans hb⟩

end NativeArc

/-- In the fixed window, r≤ m(v0)/2 implies f≤-1. No exterior restriction. -/
theorem lapse_le_neg_one (μ κ v0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (x : ProductSpace) (hr : 0< x.1 1)
    (hv : x.1 0∈Icc v0 (v0+halfWindow κ)) (hcap : x.1 1≤ mass μ κ v0/2) :
    physicalLapse μ κ x≤ -1 := by
  have hm := mass_window_lower μ κ v0 (x.1 0) hμ hκ hv
  have hd : 2≤2*mass μ κ (x.1 0)/(x.1 1) :=
    (le_div_iff₀ hr).mpr (by linarith)
  unfold physicalLapse
  linarith

/-- Actual coframe estimates yield both the integrated inequality and the
strict radial sign used to fence the radius. -/
theorem trapped_rate (f V R : ℝ) (hV : 0≤ V) (hR : R≤ f/2*V)
    (hstrict : 0< V-(R-f/2*V)) (hf : f≤ -1) : R+V/2≤0 ∧ R<0 := by
  have hp : (f+1)*V≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hV
  have hs : R+V/2≤0 := by nlinarith
  refine ⟨hs,?_⟩
  by_cases hz : V=0
  · rw [hz] at hstrict
    linarith
  · have hVp : 0< V := lt_of_le_of_ne hV (Ne.symm hz)
    linarith

/-- The first genuine radius barrier: actual derivative fencing at r=m0/2
earns persistence before the integrated estimate is applied. -/
theorem native_radius_barrier (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    {a b : ℝ} (c : NativeArc μ κ a b) (hab : a≤ b) (v0 : ℝ)
    (ha : v0≤(c.curve a).1 0) (hb : (c.curve b).1 0≤ v0+halfWindow κ)
    (hstart : (c.curve a).1 1< mass μ κ v0/2) :
    ∀ t∈Icc a b, (c.curve t).1 1≤ mass μ κ v0/2 := by
  have hfence := image_le_of_deriv_right_lt_deriv_boundary
    (f:=fun t => (c.curve t).1 1) (f':=fun t => coordinateRate c.curve t 1)
    (B:=fun _ => mass μ κ v0/2) (B':=fun _ => (0 : ℝ))
    (c.coordinate_continuousOn 1)
    (fun t ht => (c.coordinate_derivative 1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hstart.le (fun t => hasDerivAt_const t (mass μ κ v0/2)) (by
      intro t ht heq
      have htJ := Ico_subset_Icc_self ht
      have hl := lapse_le_neg_one μ κ v0 hμ hκ (c.curve t) (c.positive t htJ)
        (c.time_window hab v0 ha hb t htJ) heq.le
      have hc := c.rate_coframe t htJ
      exact (trapped_rate _ _ _ hc.1 hc.2.1 hc.2.2 hl).2)
  exact fun t ht => hfence ht

/-- Integrate r'+v'/2≤0 after the earned barrier. This estimate permits
different starting advanced times inside the SAME original mass window. -/
theorem native_window_estimate (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    {a b : ℝ} (c : NativeArc μ κ a b) (hab : a≤ b) (v0 : ℝ)
    (ha : v0≤(c.curve a).1 0) (hb : (c.curve b).1 0≤ v0+halfWindow κ)
    (hstart : (c.curve a).1 1< mass μ κ v0/2) :
    (c.curve b).1 1+((c.curve b).1 0-(c.curve a).1 0)/2≤(c.curve a).1 1 := by
  have hbar := native_radius_barrier μ κ hμ hκ c hab v0 ha hb hstart
  have hder (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt (fun s => (c.curve s).1 1+(c.curve s).1 0/2)
        (coordinateRate c.curve t 1+coordinateRate c.curve t 0/2) t :=
    (c.coordinate_derivative 1 t ht).add ((c.coordinate_derivative 0 t ht).div_const 2)
  have hanti : AntitoneOn (fun t => (c.curve t).1 1+(c.curve t).1 0/2) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htJ := interior_subset ht
      rw [(hder t htJ).deriv]
      have hl := lapse_le_neg_one μ κ v0 hμ hκ (c.curve t) (c.positive t htJ)
        (c.time_window hab v0 ha hb t htJ) (hbar t htJ)
      have hc := c.rate_coframe t htJ
      exact (trapped_rate _ _ _ hc.1 hc.2.1 hc.2.2 hl).1
  have hh := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith

/-- Literal finite future-curve segments, with arbitrary parameter intervals.
There is no derivative matching requirement at the endpoints of a join. -/
def ArcStep (μ κ : ℝ) (x y : ProductSpace) : Prop :=
  ∃ a b : ℝ, a≤ b ∧ ∃ c : NativeArc μ κ a b, c.curve a=x ∧ c.curve b=y

def NativeReach (μ κ : ℝ) : ProductSpace → ProductSpace → Prop :=
  Relation.ReflTransGen (ArcStep μ κ)

theorem native_reach_time_mono {μ κ : ℝ} {x y : ProductSpace} (h : NativeReach μ κ x y) :
    x.1 0≤ y.1 0 := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl q => exact le_rfl
  | single h =>
    rcases h with ⟨a,b,hab,c,ha,hb⟩
    have hh := c.time_monotone (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    simpa (config := {congrConsts := false}) only [ha,hb] using hh
  | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem native_reach_positive {μ κ : ℝ} {x y : ProductSpace}
    (h : NativeReach μ κ x y) (hx : 0< x.1 1) : 0< y.1 1 := by
  revert hx
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl q => intro hx; exact hx
  | single h =>
    intro hx
    rcases h with ⟨a,b,hab,c,ha,hb⟩
    simpa (config := {congrConsts := false}) only [hb] using c.positive b (right_mem_Icc.mpr hab)
  | trans hxy hyz ihxy ihyz => intro hx; exact ihyz (ihxy hx)

/-- The exact concatenation lemma: monotonicity puts each intermediate
endpoint in the original window, and the integrated bounds telescope. -/
theorem native_reach_window_estimate (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) (v0 : ℝ)
    {x y : ProductSpace} (h : NativeReach μ κ x y)
    (ha : v0≤ x.1 0) (hb : y.1 0≤ v0+halfWindow κ) (hr : x.1 1< mass μ κ v0/2) :
    y.1 1+(y.1 0-x.1 0)/2≤ x.1 1 := by
  revert ha hb hr
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl q => intro ha hb hr; simp (config := {congrConsts := false})
  | single h =>
    intro hstart hend hr
    rcases h with ⟨a,b,hab,c,ha,hb⟩
    have hh := native_window_estimate μ κ hμ hκ c hab v0
      (by simpa (config := {congrConsts := false}) only [ha] using hstart) (by simpa (config := {congrConsts := false}) only [hb] using hend)
      (by simpa (config := {congrConsts := false}) only [ha] using hr)
    simpa (config := {congrConsts := false}) only [ha,hb] using hh
  | @trans x mid y hxy hyz ihxy ihyz =>
    intro hstart hend hr
    have hxyv := native_reach_time_mono hxy
    have hyzv := native_reach_time_mono hyz
    have he1 := ihxy hstart (hyzv.trans hend) hr
    have hry : mid.1 1 < mass μ κ v0/2 := by linarith
    have he2 := ihyz (hstart.trans hxyv) hend hry
    linarith

/-- Exact target, including every actual sphere point and arbitrary angular
motion along the curve: no finite native causal path reaches v0+delta. -/
theorem native_trapped_no_reach (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {y : ProductSpace}
    (hreach : NativeReach μ κ (angles v0 r0,p) y)
    (htime : y.1 0=v0+halfWindow κ) : False := by
  have hstartR : ((angles v0 r0,p) : ProductSpace).1 1< mass μ κ v0/2 := by
    simpa (config := {congrConsts := false}) only [angles,Matrix.cons_val_one] using hsmall.trans_le (min_le_left _ _)
  have he := native_reach_window_estimate μ κ hμ hκ v0 hreach
    (by exact le_rfl) htime.le hstartR
  have hy := native_reach_positive hreach hr0
  change y.1 1+(y.1 0-v0)/2≤ r0 at he
  have hs : r0< halfWindow κ/2 := hsmall.trans_le (min_le_right _ _)
  rw [htime] at he
  linarith

/-- Actual IVT extraction through a finite chain: an overshoot cannot skip a
time level merely by choosing fewer segment endpoints. -/
theorem native_reach_hits_time {μ κ : ℝ} {x y : ProductSpace}
    (h : NativeReach μ κ x y) (L : ℝ) (hx : x.1 0≤ L) (hy : L≤ y.1 0) :
    ∃ z : ProductSpace, NativeReach μ κ x z ∧ z.1 0=L := by
  revert hx hy
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl q =>
    intro hx hy
    exact ⟨q,Relation.ReflTransGen.refl,le_antisymm hx hy⟩
  | @single x y h =>
    intro hx hy
    rcases h with ⟨a,b,hab,c,ha,hb⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab (c.coordinate_continuousOn 0)
      (by simpa (config := {congrConsts := false}) only [ha,hb] using (show L∈Icc (x.1 0) (y.1 0) from ⟨hx,hy⟩))
    let d := c.restrict a t (Icc_subset_Icc le_rfl ht.2)
    refine ⟨c.curve t,Relation.ReflTransGen.single ?_,he⟩
    exact ⟨a,t,ht.1,d,ha,rfl⟩
  | @trans x mid y hxy hyz ihxy ihyz =>
    intro hx hy
    by_cases hm : L≤ mid.1 0
    · exact ihxy hx hm
    · obtain ⟨z,hz,he⟩ := ihyz (le_of_not_ge hm) hy
      exact ⟨z,hxy.trans hz,he⟩

/-- Stronger finite-concatenation conclusion: every reachable point remains
strictly below the fixed future advanced-time level. -/
theorem native_trapped_time_bound (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {y : ProductSpace}
    (hreach : NativeReach μ κ (angles v0 r0,p) y) : y.1 0< v0+halfWindow κ := by
  by_contra hn
  obtain ⟨z,hz,he⟩ := native_reach_hits_time hreach (v0+halfWindow κ)
    (by change v0≤ v0+halfWindow κ; linarith [halfWindow_positive κ hκ]) (le_of_not_gt hn)
  exact native_trapped_no_reach μ κ v0 r0 hμ hκ hr0 hsmall p hz he

/-- Direct one-curve form of the requested theorem, with actual native
C1/mfderiv/Future and positive radius on the entire closed pre-end interval. -/
theorem native_curve_no_reach (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {a b : ℝ} (c : NativeArc μ κ a b) (hab : a≤ b)
    (hstart : c.curve a=(angles v0 r0,p)) : (c.curve b).1 0< v0+halfWindow κ := by
  apply native_trapped_time_bound μ κ v0 r0 hμ hκ hr0 hsmall p
  exact Relation.ReflTransGen.single ⟨a,b,hab,c,hstart,rfl⟩

/-- The region in the theorem is nonempty for EVERY positive pair μ,κ and
every actual sphere point. No hand-selected numerical parameter is used. -/
theorem native_trapping_region_nonempty (μ κ v0 : ℝ) (hμ : 0< μ) (hκ : 0< κ) (p : Sphere) :
    ∃ r0 : ℝ, 0< r0 ∧ ∀ y : ProductSpace,
      NativeReach μ κ (angles v0 r0,p) y → y.1 0< v0+halfWindow κ := by
  have hm : 0< mass μ κ v0/2 := div_pos (C2EvaporatingConformalEnd.mass_positive μ κ v0 hμ) (by norm_num)
  have hd : 0< halfWindow κ/2 := div_pos (halfWindow_positive κ hκ) (by norm_num)
  obtain ⟨r0,hr0,hsmall⟩ := exists_between (lt_min hm hd)
  exact ⟨r0,hr0,fun y hy => native_trapped_time_bound μ κ v0 r0 hμ hκ hr0 hsmall p hy⟩

/-- Actual ambient end approaches. Only pre-end points require genuine C1
and Future; continuity at the finite endpoint is sufficient. The endpoint
condition is the reachability challenge, not an assumed trapping result. -/
structure EndApproach (μ κ a b : ℝ) where
  curve : ℝ → ProductSpace
  regular : ∀ t∈Ico a b, ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 curve t
  physical : ∀ t∈Ico a b, 0< omega (curve t)
  future : ∀ t∈Ico a b, ambientNativeFuture μ κ (curve t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel curve t 1)
  end_continuous : ContinuousAt curve b
  end_zero : omega (curve b)=0

namespace EndApproach
variable {μ κ a b : ℝ}

/-- Every closed pre-end prefix is a genuine native Future curve. The chain
rule uses P5589's ACTUAL chart differential and derived Future equivalence. -/
def nativePrefix (c : EndApproach μ κ a b) (hκ : 0< κ) (t : ℝ) (hat : a≤ t) (htb : t< b) :
    NativeArc μ κ a t where
  curve := physicalPoint ∘ c.curve
  regular := by
    intro s hs
    have hsJ : s∈Ico a b := ⟨hs.1,hs.2.trans_lt htb⟩
    exact ((physicalPoint_smoothAt (c.curve s) (c.physical s hsJ)).of_le (by simp)).comp s
      (c.regular s hsJ)
  positive := by
    intro s hs
    exact physicalPoint_mem (c.curve s) (c.physical s ⟨hs.1,hs.2.trans_lt htb⟩)
  future := by
    intro s hs
    have hsJ : s∈Ico a b := ⟨hs.1,hs.2.trans_lt htb⟩
    have hp := (physicalPoint_smoothAt (c.curve s) (c.physical s hsJ)).mdifferentiableAt (by simp)
    have hc := (c.regular s hsJ).mdifferentiableAt (by norm_num)
    change physicalNativeFuture μ κ (physicalChart (c.curve s))
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (physicalChart ∘ c.curve) s 1)
    have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (physicalChart ∘ c.curve) s 1 =
        mfderiv ProductModel ProductModel physicalChart (c.curve s)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve s 1) :=
      mfderiv_comp_apply s hp hc 1
    rw [hd]
    exact (actual_native_future_return μ κ hκ (c.curve s) (c.physical s hsJ)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve s 1)).mp (c.future s hsJ)

/-- The actual transition v=u+2/R diverges at EVERY finite-u endpoint with
R→0 from the physical side. No infinity readout is a structure field. -/
theorem physical_time_tendsto_atTop (c : EndApproach μ κ a b) (hab : a< b) :
    Tendsto (fun t => (physicalPoint (c.curve t)).1 0) (𝓝[<] b) atTop := by
  have hafter : ∀ᶠ t in 𝓝[<] b, a< t :=
    (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t< b := self_mem_nhdsWithin
  have hpos : ∀ᶠ t in 𝓝[<] b, 0< omega (c.curve t) := by
    filter_upwards [hafter,hbefore] with t hat htb
    exact c.physical t ⟨hat.le,htb⟩
  have hRc : ContinuousAt (fun t => omega (c.curve t)) b :=
    (((angleProj 1).continuous.comp continuous_fst).continuousAt).comp c.end_continuous
  have hR : Tendsto (fun t => omega (c.curve t)) (𝓝[<] b) (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [c.end_zero] using hRc.tendsto.mono_left nhdsWithin_le_nhds
  have hRpos : Tendsto (fun t => omega (c.curve t)) (𝓝[<] b) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hR,hpos⟩
  have hInv := hRpos.inv_tendsto_nhdsGT_zero
  have hUc : ContinuousAt (fun t => (c.curve t).1 0) b :=
    (((angleProj 0).continuous.comp continuous_fst).continuousAt).comp c.end_continuous
  have hUlower : ∀ᶠ t in 𝓝[<] b, (c.curve b).1 0-1≤(c.curve t).1 0 := by
    have hh := hUc.tendsto.eventually (eventually_gt_nhds (by linarith :
      (c.curve b).1 0-1<(c.curve b).1 0))
    exact (hh.filter_mono nhdsWithin_le_nhds).mono (fun t ht => ht.le)
  apply tendsto_atTop.mpr
  intro C
  have hlarge := (tendsto_atTop.mp hInv) ((C-(c.curve b).1 0+1)/2)
  filter_upwards [hUlower,hlarge] with t hu hi
  change (C-(c.curve b).1 0+1)/2≤(omega (c.curve t))⁻¹ at hi
  change C≤(c.curve t).1 0+2/(omega (c.curve t))
  rw [div_eq_mul_inv]
  linarith

end EndApproach

/-- Actual no-reach of the pending model's literal Omega=0 end by this
genuine pre-end curve class. This is not a standard-I+ or all-curve classifier. -/
theorem trapped_no_ambient_end (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {a b : ℝ} (c : EndApproach μ κ a b) (hab : a< b)
    (hstart : physicalPoint (c.curve a)=(angles v0 r0,p)) : False := by
  have hlarge := (tendsto_atTop.mp (c.physical_time_tendsto_atTop hab)) (v0+halfWindow κ+1)
  have hafter : ∀ᶠ t in 𝓝[<] b, a< t :=
    (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t< b := self_mem_nhdsWithin
  obtain ⟨t,htlarge,hat,htb⟩ := (hlarge.and (hafter.and hbefore)).exists
  have hbound := native_curve_no_reach μ κ v0 r0 hμ hκ hr0 hsmall p
    (c.nativePrefix hκ t hat.le htb) hat.le hstart
  change (physicalPoint (c.curve t)).1 0< v0+halfWindow κ at hbound
  linarith

end SixBirdsQGGR.Continuum.C2EvaporatingNativeTrapping

end
