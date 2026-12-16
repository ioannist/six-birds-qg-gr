import SixBirdsQGGR.Continuum.EvaporatingNativeSampling
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Encodable

/-!
P5963 / original V2.C2.FAMILY genuinely evaporating subtarget and CONSUMPTION.
Rechecked radial estimates, line and distance prerequisites from Continuum/EvaporatingNativeProfileReturn, with namespace change.

Primary endpoint: ACTUAL continuous NativeReach/radial-embedding decoder for
the nonstationary lapse, mass and mass derivative. The full angular/global
finite-path upper bound and strict radial reverse arcs are proved below.
Its original finite-site strict-probe acquisition is NOT supplied here.

The analytic comparison component uses the SAME EvaporatingNativeSampling
raw/site/whole-cell/weight family, all time/r>0/full sphere. Sampled target
coefficient labels return compact uniformly, but are not claimed as new
original finite q_G inputs or an order decoder reconstructed from a bare poset.
The analytic round-sphere comparison tensor is retained at the comparison
point; finite labels supply its sampled radial coefficient. No stationary
slice family, desired-limit fields, quantum/carrier identification, capacity
limit or BH area/entropy normalization is introduced.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory IsManifold
open scoped Classical Topology BigOperators ENNReal NNReal Matrix Manifold ContDiff CompactlySupported

namespace SixBirdsQGGR.Continuum.C2IncomingProfile
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume hiding Physical
open C2EvaporatingNativeSampling hiding mass

/-! Actual order applicability, before the analytic target interpolation.
These estimates concern the literal FULL NativeReach, including arbitrary
finite joins and angular motion. They do not assume a metric label decoder.
-/
open C2EvaporatingNativeTrapping (NativeArc NativeReach ArcStep coordinateRate)

theorem arc_radial_bound_of_lapse {μ κ a b : ℝ} (c : NativeArc μ κ a b)
    (hab : a ≤ b) (F : ℝ) (hF : ∀ t ∈ Icc a b,physicalLapse μ κ (c.curve t) ≤ F) :
    (c.curve b).1 1-(c.curve a).1 1 ≤ F/2*((c.curve b).1 0-(c.curve a).1 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => (c.curve s).1 1-F/2*(c.curve s).1 0)
        (coordinateRate c.curve t 1-F/2*coordinateRate c.curve t 0) t :=
    (c.coordinate_derivative 1 t ht).sub ((c.coordinate_derivative 0 t ht).const_mul (F/2))
  have ha : AntitoneOn (fun t => (c.curve t).1 1-F/2*(c.curve t).1 0) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htJ := interior_subset ht
      rw [(hd t htJ).deriv]
      have hc := c.rate_coframe t htJ
      have hb := mul_le_mul_of_nonneg_right
        (show physicalLapse μ κ (c.curve t)/2 ≤ F/2 by linarith [hF t htJ]) hc.1
      linarith [hc.2.1]
  have hend := ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  nlinarith

/-- Conditional helper on ACTUAL causal intervals. The lapse upper bound is
instantiated below from the source's mass law and global reach estimates;
it is not a supplied desired metric/kernel/limit field. -/
theorem native_radial_bound_of_lapse {μ κ : ℝ} {x y : ProductSpace}
    (hxy : NativeReach μ κ x y) : ∀ F : ℝ,
      (∀ z,NativeReach μ κ x z → NativeReach μ κ z y → physicalLapse μ κ z ≤ F) →
      y.1 1-x.1 1 ≤ F/2*(y.1 0-x.1 0) := by
  induction hxy using Relation.ReflTransGen.trans_induction_on with
  | refl x => intro F hF; simp (config := {congrConsts := false})
  | @single x y h =>
    intro F hF
    obtain ⟨a,b,hab,c,hx,hy⟩ := h
    have hbnd : ∀ t ∈ Icc a b,physicalLapse μ κ (c.curve t) ≤ F := by
      intro t ht
      have hpre : NativeReach μ κ x (c.curve t) := Relation.ReflTransGen.single
        ⟨a,t,ht.1,c.restrict a t (fun s hs => ⟨hs.1,hs.2.trans ht.2⟩),hx,rfl⟩
      have hpost : NativeReach μ κ (c.curve t) y := Relation.ReflTransGen.single
        ⟨t,b,ht.2,c.restrict t b (fun s hs => ⟨ht.1.trans hs.1,hs.2⟩),rfl,hy⟩
      exact hF _ hpre hpost
    simpa (config := {congrConsts := false}) only [hx,hy] using arc_radial_bound_of_lapse c hab F hbnd
  | @trans x z y hxz hzy ihxz ihzy =>
    intro F hF
    have hleft := ihxz F (fun q hxq hqz => hF q hxq (hqz.trans hzy))
    have hright := ihzy F (fun q hzq hqy => hF q (hxz.trans hzq) hqy)
    nlinarith

/-- Global one-sided radial speed bound from the FULL angular native cone.
It prevents a short-endpoint path from escaping to arbitrarily large radius. -/
theorem native_reach_radial_half_bound {μ κ : ℝ} (hμ : 0 < μ) {x y : ProductSpace}
    (hx : 0 < x.1 1) (hxy : NativeReach μ κ x y) :
    y.1 1-x.1 1 ≤ (y.1 0-x.1 0)/2 := by
  have hh := native_radial_bound_of_lapse hxy 1 (fun z hxz hzy =>
    (C2EvaporatingNativeOrder.physical_lapse_lt_one μ κ hμ z
      (C2EvaporatingNativeTrapping.native_reach_positive hxz hx)).le)
  linarith

/-- BOTH endpoint returns earn radial retention for every intermediate point
of any actual finite history. No properness or assumed causal convexity.
All angles remain allowed because they are part of the original cone. -/
theorem native_interval_vr_bounds {μ κ : ℝ} (hμ : 0 < μ) {x y z : ProductSpace}
    (hx : 0 < x.1 1) (hxz : NativeReach μ κ x z) (hzy : NativeReach μ κ z y) :
    x.1 0 ≤ z.1 0 ∧ z.1 0 ≤ y.1 0 ∧
      y.1 1-(y.1 0-x.1 0)/2 ≤ z.1 1 ∧
      z.1 1 ≤ x.1 1+(y.1 0-x.1 0)/2 := by
  have hvx := C2EvaporatingNativeTrapping.native_reach_time_mono hxz
  have hvy := C2EvaporatingNativeTrapping.native_reach_time_mono hzy
  have hz := C2EvaporatingNativeTrapping.native_reach_positive hxz hx
  have hleft := native_reach_radial_half_bound hμ hx hxz
  have hright := native_reach_radial_half_bound hμ hz hzy
  exact ⟨hvx,hvy,by linarith,by linarith⟩

/-- NEW actual-order decoder applicability estimate. Every literal finite
NativeReach, with arbitrary angular paths/detours, obeys this quantitative
mass-dependent radial endpoint bound. No sampled target label is a premise.
Its small-time secant limit gives the necessary radial cone threshold f/2. -/
theorem native_causal_secant_upper {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ)
    {x y : ProductSpace} (hx : 0 < x.1 1) (hxy : NativeReach μ κ x y) :
    y.1 1-x.1 1 ≤
      (1-2*mass μ κ (y.1 0)/(x.1 1+(y.1 0-x.1 0)/2))/2*(y.1 0-x.1 0) := by
  apply native_radial_bound_of_lapse hxy
  intro z hxz hzy
  have hb := native_interval_vr_bounds hμ hx hxz hzy
  have hz := C2EvaporatingNativeTrapping.native_reach_positive hxz hx
  have hm : mass μ κ (y.1 0) ≤ mass μ κ (z.1 0) :=
    C2EvaporatingNativeTrapping.mass_antitone μ κ hμ hκ hb.2.1
  have hfrac : 2*mass μ κ (y.1 0)/(x.1 1+(y.1 0-x.1 0)/2) ≤
      2*mass μ κ (z.1 0)/(z.1 1) :=
    (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (mass_positive μ κ _ hμ).le) hz hb.2.2.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hz.le)
  unfold physicalLapse
  linarith

def radialLine (v r s : ℝ) (p : Sphere) (t : ℝ) : ProductSpace :=
  (angles v r+t • angles 1 s,p)

theorem radialLine_coordinates (v r s : ℝ) (p : Sphere) (t : ℝ) :
    radialLine v r s p t=(angles (v+t) (r+s*t),p) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [radialLine,angles]
    ring
  · rfl

theorem radialLine_smooth (v r s : ℝ) (p : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ∞ (radialLine v r s p) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => angles v r+t • angles 1 s) := by fun_prop
  exact h.contMDiff.prodMk contMDiff_const

theorem vr_distance_le (x y : Physical) : dist x.val.1 y.val.1 ≤ dist x y :=
  le_max_left _ _

end SixBirdsQGGR.Continuum.C2IncomingProfile
end


/-!
Direct recheck of Continuum/EvaporatingFiniteProbes (P5967), renamed
for the spherical joint theorem. Original proof content and dependencies.
The only finite test is the ORIGINAL induced order between ORIGINAL raw
sampler labels. No target metric, sign, mass or decoder label is read by it.
All original labels/weights, including null-weight labels, remain.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory IsManifold
open scoped Classical Topology BigOperators ENNReal NNReal Matrix Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2IncomingConeReadout
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume hiding Physical
open C2EvaporatingNativeSampling hiding mass
open C2IncomingProfile
open C2EvaporatingNativeTrapping (NativeArc NativeReach)

def epsilon (n : ℕ) : ℝ := Real.sqrt (mesh n)

theorem epsilon_pos (n : ℕ) : 0 < epsilon n := Real.sqrt_pos.2 (mesh_pos n)

theorem epsilon_zero : Tendsto epsilon atTop (𝓝 (0 : ℝ)) := by
  simpa (config := {congrConsts := false}) only [epsilon,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp mesh_tendsto_zero

theorem mesh_div_epsilon (n : ℕ) : mesh n/epsilon n=epsilon n := by
  have hs := Real.sq_sqrt (mesh_pos n).le
  have he := epsilon_pos n
  dsimp [epsilon] at he ⊢
  apply (div_eq_iff he.ne').mpr
  nlinarith

theorem mesh_div_epsilon_zero : Tendsto (fun n => mesh n/epsilon n) atTop (𝓝 (0 : ℝ)) := by
  simpa (config := {congrConsts := false}) only [mesh_div_epsilon] using epsilon_zero

def event (x : Physical) (s t : ℝ) : ProductSpace :=
  (angles (x.val.1 0+t) (x.val.1 1+s*t),x.val.2)

theorem event_radialLine (x : Physical) (s t : ℝ) :
    event x s t=radialLine (x.val.1 0) (x.val.1 1) s x.val.2 t :=
  (radialLine_coordinates _ _ _ _ _).symm

/-- Validity checks use only embedding coordinates and original compact
stages. They are checked BEFORE passing either point to the raw quantizer. -/
def ProbeValid (x : Physical) (s : ℝ) (n : ℕ) : Prop :=
  x ∈ targetStage n ∧ 0 < (event x s (epsilon n)).1 1 ∧ event x s (epsilon n) ∈ stage n

def sourceIndex (x : Physical) (s : ℝ) (n : ℕ) (h : ProbeValid x s n) : Sample n :=
  label n ⟨x,h.1⟩

def endIndex (x : Physical) (s : ℝ) (n : ℕ) (h : ProbeValid x s n) : Sample n :=
  label n ⟨⟨event x s (epsilon n),h.2.1⟩,h.2.2⟩

/-- Original finite order only. Invalid early probes are rejected, never
silently evaluated in a nonphysical or nonexistent stage subtype. -/
def probeOrder (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (s : ℝ) (n : ℕ) : Prop :=
  ∃ h : ProbeValid x s n,
    @LE.le _ (C2EvaporatingNativeSampling.sampleOrder μ κ hμ n).toPreorder.toLE
      (sourceIndex x s n h) (endIndex x s n h)

def probeBool (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (s : ℝ) (n : ℕ) : Bool :=
  decide (probeOrder μ κ hμ x s n)

/-- Comparison sequences totalize invalid early stages at x. On every valid
stage their values are the actual original sites of the two checked labels. -/
def sampledEnds (x : Physical) (s : ℝ) (n : ℕ) : Physical × Physical :=
  if h : ProbeValid x s n then (site n (sourceIndex x s n h),site n (endIndex x s n h)) else (x,x)

theorem event_zero (x : Physical) (s : ℝ) : event x s 0=x.val := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [event,angles]
  · rfl

theorem event_tendsto (x : Physical) (s : ℝ) :
    Tendsto (fun n => event x s (epsilon n)) atTop (𝓝 x.val) := by
  have hc : Continuous (event x s) := by
    have he : event x s=radialLine (x.val.1 0) (x.val.1 1) s x.val.2 :=
      funext (event_radialLine x s)
    rw [he]
    exact (radialLine_smooth (x.val.1 0) (x.val.1 1) s x.val.2).continuous
  simpa (config := {congrConsts := false}) only [event_zero] using hc.continuousAt.tendsto.comp epsilon_zero

/-- One fixed open core supplies ALL moving endpoint stage guards. This is
earned from actual stage cofinality/openness, before any order evaluation. -/
theorem probeValid_eventually (x : Physical) (s : ℝ) : ∀ᶠ n in atTop,ProbeValid x s n := by
  obtain ⟨N,hN⟩ := exists_mem_core x.property
  have hend : ∀ᶠ n in atTop,event x s (epsilon n) ∈ core N :=
    (event_tendsto x s).eventually ((core_open N).mem_nhds hN)
  filter_upwards [eventually_mem_targetStage x,eventually_ge_atTop N,hend] with n hx hn hy
  have hyN := core_subset_stage N hy
  have hyn := stage_monotone hn hyN
  exact ⟨hx,stage_physical n hyn,hyn⟩

theorem sampledEnds_on_valid (x : Physical) (s : ℝ) (n : ℕ) (h : ProbeValid x s n) :
    sampledEnds x s n=(site n (sourceIndex x s n h),site n (endIndex x s n h)) := by
  simp (config := {congrConsts := false}) only [sampledEnds,dif_pos h]

theorem sampled_source_close (x : Physical) (s : ℝ) (n : ℕ) :
    dist (sampledEnds x s n).1 x ≤ mesh n/2 := by
  by_cases h : ProbeValid x s n
  · rw [sampledEnds_on_valid x s n h,dist_comm]
    exact (quantizedPoint_close n ⟨x,h.1⟩).le
  · simp (config := {congrConsts := false}) only [sampledEnds,dif_neg h,dist_self]
    exact (div_pos (mesh_pos n) (by norm_num : (0 : ℝ) < 2)).le

theorem sampled_end_close (x : Physical) (s : ℝ) (n : ℕ) (h : ProbeValid x s n) :
    dist (sampledEnds x s n).2 (⟨event x s (epsilon n),h.2.1⟩ : Physical) ≤ mesh n/2 := by
  rw [sampledEnds_on_valid x s n h,dist_comm]
  exact (quantizedPoint_close n ⟨⟨event x s (epsilon n),h.2.1⟩,h.2.2⟩).le

def coordinates (q : Sphere) (x : Physical) : StereoCoordinates := (x.val.1,chart q x.val.2)
def radialDirection (s : ℝ) : StereoCoordinates := (angles 1 s,0)

/-- Actual true-chart Lipschitz applicability around p. The ambient chart
extension is C1 off its pole; q=-p is a genuine chart, including at the poles
of any other fixed spherical coordinate system. No chart regularity field. -/
theorem chart_lipschitz_near (p : Sphere) :
    ∃ q : Sphere, p ∈ (chart q).source ∧ ∃ C : ℝ≥0, ∃ ρ : ℝ,0 < ρ ∧
      ∀ a b : Physical, a.val.2=p → dist a b < ρ →
        b.val.2 ∈ (chart q).source ∧ dist (coordinates q b) (coordinates q a) ≤ (C : ℝ)*dist b a := by
  let q : Sphere := -p
  have hpq : p ∈ (chart q).source := by
    simpa (config := {congrConsts := false}) [q,chart_source] using (ne_neg_of_mem_unit_sphere ℝ p)
  let D : Set E3 := {z | inner ℝ (q:E3) z ≠ 1}
  have hD : IsOpen D :=
    (isOpen_ne : IsOpen {t : ℝ | t ≠ 1}).preimage (innerSL ℝ (q:E3)).continuous
  have hpD : (p:E3) ∈ D := by
    change inner ℝ (-(p:E3)) (p:E3) ≠ 1
    rw [inner_neg_left,pole_inner]
    norm_num
  have hs : ContDiffAt ℝ 1 (ambientForward q) (p:E3) :=
    ((ambientForward_smooth q).contDiffAt (hD.mem_nhds hpD)).of_le (by simp)
  obtain ⟨L,U,hU,hLip⟩ := hs.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hD.mem_nhds hpD))
  refine ⟨q,hpq,max 1 L,ρ,hρ,?_⟩
  intro a b hap hab
  have hpU : (p:E3) ∈ U := (hball (by simpa (config := {congrConsts := false}) using hρ)).1
  have hbball : (b.val.2:E3) ∈ ball (p:E3) ρ := by
    rw [mem_ball]
    have hh : dist b.val.2 a.val.2 ≤ dist b a := le_max_right _ _
    simpa (config := {congrConsts := false}) [hap,dist_comm] using hh.trans_lt (by simpa (config := {congrConsts := false}) [dist_comm] using hab)
  have hbU := (hball hbball).1
  have hbD := (hball hbball).2
  have hbsource : b.val.2 ∈ (chart q).source := by
    rw [chart_source]
    intro heq
    have hh : inner ℝ (q:E3) (b.val.2:E3)=1 := by rw [heq,pole_inner]
    exact hbD hh
  have hC1 : (1 : ℝ) ≤ ((max 1 L : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left (1 : ℝ≥0) L
  have hCL : (L : ℝ) ≤ ((max 1 L : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right (1 : ℝ≥0) L
  refine ⟨hbsource,?_⟩
  rw [Prod.dist_eq]
  apply max_le
  · exact (vr_distance_le b a).trans (le_mul_of_one_le_left dist_nonneg hC1)
  · have hh := hLip.dist_le_mul _ hbU _ hpU
    rw [← chart_forward_formula q b.val.2,← chart_forward_formula q p] at hh
    have hdist : dist b.val.2 p ≤ dist b a := by
      simpa only [hap] using
        (show dist b.val.2 a.val.2 ≤ dist b a from le_max_right _ _)
    have hbound : (L : ℝ)*dist b.val.2 p ≤ ((max 1 L : ℝ≥0) : ℝ)*dist b a :=
      (mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right hCL dist_nonneg)
    simpa (config := {congrConsts := false}) [coordinates,hap] using hh.trans hbound

def X (q : Sphere) (x : Physical) (s : ℝ) (n : ℕ) := coordinates q (sampledEnds x s n).1
def Y (q : Sphere) (x : Physical) (s : ℝ) (n : ℕ) := coordinates q (sampledEnds x s n).2
def velocity (q : Sphere) (x : Physical) (s : ℝ) (n : ℕ) : StereoCoordinates :=
  (epsilon n)⁻¹ • (Y q x s n-X q x s n)

/-- Actual mesh/epsilon error, reusable for the two earned coordinate errors.
The bound premise is a geometric norm estimate proved below, not sign/limit. -/
theorem scaled_mesh_error_zero (e : ℕ → StereoCoordinates) (C : ℝ≥0)
    (he : ∀ᶠ n in atTop,‖e n‖ ≤ (C : ℝ)*mesh n) :
    Tendsto (fun n => (epsilon n)⁻¹ • e n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : ∀ᶠ n in atTop,‖(epsilon n)⁻¹ • e n‖ ≤ (C : ℝ)*(mesh n/epsilon n) := by
    filter_upwards [he] with n hn
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (epsilon_pos n).le)]
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (epsilon_pos n).le)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _)) hb
    (by simpa (config := {congrConsts := false}) using mesh_div_epsilon_zero.const_mul (C : ℝ))

theorem coordinates_event (q : Sphere) (x : Physical) (s t : ℝ)
    (h : 0 < (event x s t).1 1) :
    coordinates q (⟨event x s t,h⟩ : Physical)=coordinates q x+t • radialDirection s := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [coordinates,event,radialDirection,angles]
    ring
  · simp (config := {congrConsts := false}) [coordinates,event,radialDirection]

/-- Both actual labels acquire O(mesh) errors in ONE true chart, including
their angular coordinates. The ideal endpoint has unchanged angle p. -/
theorem actual_coordinate_errors (x : Physical) (s : ℝ) :
    ∃ q : Sphere, x.val.2 ∈ (chart q).source ∧ ∃ C : ℝ≥0,
      ∀ᶠ n in atTop,
        (sampledEnds x s n).1.val.2 ∈ (chart q).source ∧
        (sampledEnds x s n).2.val.2 ∈ (chart q).source ∧
        ‖X q x s n-coordinates q x‖ ≤ (C : ℝ)*mesh n ∧
        ‖Y q x s n-(coordinates q x+epsilon n • radialDirection s)‖ ≤ (C : ℝ)*mesh n := by
  obtain ⟨q,hq,C,ρ,hρ,hchart⟩ := chart_lipschitz_near x.val.2
  refine ⟨q,hq,C,?_⟩
  have hm : ∀ᶠ n in atTop,mesh n/2 < ρ := by
    have hh : Tendsto (fun n => mesh n/2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using mesh_tendsto_zero.div_const 2
    exact hh.eventually (Iio_mem_nhds hρ)
  filter_upwards [probeValid_eventually x s,hm] with n hn hmesh
  have hsclose := sampled_source_close x s n
  have heclose := sampled_end_close x s n hn
  obtain ⟨hsSrc,hsCoord⟩ := hchart x (sampledEnds x s n).1 rfl (by
    rw [dist_comm]; exact hsclose.trans_lt hmesh)
  obtain ⟨heSrc,heCoord⟩ := hchart (⟨event x s (epsilon n),hn.2.1⟩ : Physical)
    (sampledEnds x s n).2 rfl (by rw [dist_comm]; exact heclose.trans_lt hmesh)
  refine ⟨hsSrc,heSrc,?_,?_⟩
  · calc
      _ ≤ (C : ℝ)*dist (sampledEnds x s n).1 x := by simpa (config := {congrConsts := false}) [X,dist_eq_norm] using hsCoord
      _ ≤ (C : ℝ)*(mesh n/2) := mul_le_mul_of_nonneg_left hsclose C.coe_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mesh_pos n]) C.coe_nonneg
  · rw [← coordinates_event q x s (epsilon n) hn.2.1]
    calc
      _ ≤ (C : ℝ)*dist (sampledEnds x s n).2 (⟨event x s (epsilon n),hn.2.1⟩ : Physical) := by
        simpa (config := {congrConsts := false}) [Y,dist_eq_norm] using heCoord
      _ ≤ (C : ℝ)*(mesh n/2) := mul_le_mul_of_nonneg_left heclose C.coe_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mesh_pos n]) C.coe_nonneg

theorem actual_normalized_secants (x : Physical) (s : ℝ) :
    ∃ q : Sphere, x.val.2 ∈ (chart q).source ∧
      (∀ᶠ n in atTop,(sampledEnds x s n).1.val.2 ∈ (chart q).source ∧
        (sampledEnds x s n).2.val.2 ∈ (chart q).source) ∧
      Tendsto (X q x s) atTop (𝓝 (coordinates q x)) ∧
      Tendsto (velocity q x s) atTop (𝓝 (radialDirection s)) := by
  obtain ⟨q,hq,C,herrors⟩ := actual_coordinate_errors x s
  have hE : ∀ᶠ n in atTop,‖X q x s n-coordinates q x‖ ≤ (C : ℝ)*mesh n :=
    herrors.mono (fun n hn => hn.2.2.1)
  have hF : ∀ᶠ n in atTop,
      ‖Y q x s n-(coordinates q x+epsilon n • radialDirection s)‖ ≤ (C : ℝ)*mesh n :=
    herrors.mono (fun n hn => hn.2.2.2)
  have hE0 : Tendsto (fun n => X q x s n-coordinates q x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _)) hE
      (by simpa (config := {congrConsts := false}) using mesh_tendsto_zero.const_mul (C : ℝ))
  have hEX := scaled_mesh_error_zero _ C hE
  have hFY := scaled_mesh_error_zero _ C hF
  have heq (n : ℕ) : velocity q x s n=
      (epsilon n)⁻¹ • (Y q x s n-(coordinates q x+epsilon n • radialDirection s))-
        (epsilon n)⁻¹ • (X q x s n-coordinates q x)+radialDirection s := by
    dsimp only [velocity]
    simp (config := {congrConsts := false}) only [smul_sub,smul_add,smul_smul,inv_mul_cancel₀ (epsilon_pos n).ne',one_smul]
    abel
  refine ⟨q,hq,herrors.mono (fun n hn => ⟨hn.1,hn.2.1⟩),?_,?_⟩
  · simpa (config := {congrConsts := false}) only [sub_add_cancel,zero_add] using hE0.add_const (coordinates q x)
  · have hh : Tendsto (fun n =>
        (epsilon n)⁻¹ • (Y q x s n-(coordinates q x+epsilon n • radialDirection s))-
          (epsilon n)⁻¹ • (X q x s n-coordinates q x)+radialDirection s)
        atTop (𝓝 (radialDirection s)) := by
      simpa only [sub_self,zero_add] using (hFY.sub hEX).add_const (radialDirection s)
    exact hh.congr' (Filter.Eventually.of_forall (fun n => (heq n).symm))

def orientationReadout (μ κ : ℝ) (u d : StereoCoordinates) : ℝ :=
  d.1 1-(1-2*mass μ κ (u.1 0)/(u.1 1))/2*d.1 0-d.1 0

def coneTube (μ κ : ℝ) : Set (StereoCoordinates × StereoCoordinates) :=
  interior {z | 0 < z.1.1 1 ∧ stereoPhysicalMetric μ κ z.1 z.2 z.2 < 0 ∧
    orientationReadout μ κ z.1 z.2 < 0}

theorem radial_base_mem_coneTube (μ κ : ℝ) (x : Physical) (q : Sphere) (s : ℝ)
    (hs : s < physicalLapse μ κ x.val/2) :
    (coordinates q x,radialDirection s) ∈ coneTube μ κ := by
  let u := coordinates q x
  let d := radialDirection s
  have hr : 0 < u.1 1 := x.property
  have hn : stereoPhysicalMetric μ κ u d d < 0 := by
    have hh : 2*s < physicalLapse μ κ x.val := by linarith
    change -(1-2*mass μ κ (x.val.1 0)/(x.val.1 1))*1*1+
      1*s+s*1+(x.val.1 1)^2*
        (16/(((chart q x.val.2) 0)^2+((chart q x.val.2) 1)^2+4)^2)*
          inner ℝ (0 : E2) 0 < 0
    simp only [inner_zero_left,mul_zero,add_zero,mul_one,one_mul]
    change 2*s < 1-2*mass μ κ (x.val.1 0)/(x.val.1 1) at hh
    linarith
  have ho : orientationReadout μ κ u d < 0 := by
    dsimp [orientationReadout,u,d,coordinates,radialDirection,physicalLapse,angles] at *
    linarith
  have hnorm : ContinuousAt (fun z : StereoCoordinates × StereoCoordinates =>
      stereoPhysicalMetric μ κ z.1 z.2 z.2) (u,d) := by
    unfold stereoPhysicalMetric mass
    fun_prop (disch := first | exact hr.ne' | positivity)
  have hori : ContinuousAt (fun z : StereoCoordinates × StereoCoordinates =>
      orientationReadout μ κ z.1 z.2) (u,d) := by
    unfold orientationReadout mass
    fun_prop (disch := exact hr.ne')
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [
    (show ContinuousAt (fun z : StereoCoordinates × StereoCoordinates => z.1.1 1) (u,d) by
      fun_prop).preimage_mem_nhds (isOpen_Ioi.mem_nhds hr),
    hnorm.preimage_mem_nhds (isOpen_Iio.mem_nhds hn),
    hori.preimage_mem_nhds (isOpen_Iio.mem_nhds ho)] with z hz hm ho
  exact ⟨hz,hm,ho⟩

def coordinateLine (A V : StereoCoordinates) (t : ℝ) : StereoCoordinates := A+t • V
def nativeLine (q : Sphere) (A V : StereoCoordinates) : ℝ → ProductSpace :=
  stereoPoint q ∘ coordinateLine A V

/-- The source's private inverse-chart smoothness argument, repeated here
from its actual ambient formula rather than referencing a private name. -/
private theorem sphereInverse_smooth (p : Sphere) :
    ContMDiff 𝓘(ℝ,E2) (𝓡 2) ∞ (chart p).symm := by
  let f : E2 → Sphere := fun w => ⟨ambientInverse p w,by
    rw [mem_sphere_zero_iff_norm]
    exact ambientInverse_norm p w⟩
  have hf : ContMDiff 𝓘(ℝ,E2) (𝓡 2) ∞ f :=
    (ambientInverse_smooth p).contMDiff.codRestrict_sphere (fun w => by
      rw [mem_sphere_zero_iff_norm]
      exact ambientInverse_norm p w)
  have he : f=(chart p).symm := by
    funext w
    apply Subtype.ext
    exact (chart_inverse_ambient p w).symm
  rwa [he] at hf

theorem coordinateLine_hasDerivAt (A V : StereoCoordinates) (t : ℝ) :
    HasDerivAt (coordinateLine A V) V t := by
  simpa (config := {congrConsts := false}) only [coordinateLine,one_smul] using ((hasDerivAt_id t).smul_const V).const_add A

theorem nativeLine_regular (q : Sphere) (A V : StereoCoordinates) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 (nativeLine q A V) t := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ => A.1+t • V.1) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun t : ℝ => A.2+t • V.2) := by fun_prop
  exact h1.contMDiff.contMDiffAt.prodMk
    (((sphereInverse_smooth q (A.2+t • V.2)).of_le (by simp)).comp t h2.contMDiff.contMDiffAt)

theorem nativeLine_actual_velocity (q : Sphere) (A V : StereoCoordinates) (t : ℝ) :
    actualProductTangentEquiv (nativeLine q A V t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine q A V) t 1)=
        (V.1,inverseTangentMap q (A.2+t • V.2) V.2) := by
  have h1 : HasDerivAt (fun s : ℝ => A.1+s • V.1) V.1 t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const V.1).const_add A.1
  have h2 : HasDerivAt (fun s : ℝ => A.2+s • V.2) V.2 t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const V.2).const_add A.2
  have hsp := (sphereInverse_smooth q (A.2+t • V.2)).mdifferentiableAt (by norm_num)
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) ((chart q).symm (A.2+t • V.2))) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight V.1)
      ((mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart q).symm (A.2+t • V.2)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight V.2))
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine q A V) t=D :=
    (h1.hasFDerivAt.hasMFDerivAt.prodMk
      (hsp.hasMFDerivAt.comp t h2.hasFDerivAt.hasMFDerivAt)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1:ℝ) • V.1=V.1
    exact one_smul _ _
  · change manifoldTangentEquiv ((chart q).symm (A.2+t • V.2))
      (mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart q).symm (A.2+t • V.2) ((1:ℝ) • V.2))=
        inverseTangentMap q (A.2+t • V.2) V.2
    rw [one_smul]
    exact actual_sphere_inverse_differential q (A.2+t • V.2) V.2

theorem stereoPoint_coordinates (q : Sphere) (x : Physical)
    (hx : x.val.2 ∈ (chart q).source) : stereoPoint q (coordinates q x)=x.val := by
  apply Prod.ext
  · rfl
  · exact (chart q).left_inv hx

theorem line_cone_native_reach (μ κ : ℝ) (q : Sphere) (a b : Physical)
    (ha : a.val.2 ∈ (chart q).source) (hb : b.val.2 ∈ (chart q).source)
    (δ : ℝ) (hδ : 0 < δ)
    (hcone : ∀ t ∈ Icc (0 : ℝ) δ,
      (coordinateLine (coordinates q a) (δ⁻¹ • (coordinates q b-coordinates q a)) t,
        δ⁻¹ • (coordinates q b-coordinates q a)) ∈ coneTube μ κ) :
    NativeReach μ κ a.val b.val := by
  let A := coordinates q a
  let V := δ⁻¹ • (coordinates q b-coordinates q a)
  let arc : NativeArc μ κ 0 δ :=
    { curve := nativeLine q A V
      regular := fun t ht => nativeLine_regular q A V t
      positive := fun t ht => (interior_subset (hcone t ht)).1
      future := by
        intro t ht
        have hg := interior_subset (hcone t ht)
        change physicalFuture μ κ (nativeLine q A V t)
          (actualProductTangentEquiv (nativeLine q A V t)
            (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine q A V) t 1))
        rw [nativeLine_actual_velocity]
        constructor
        · change physicalMetric μ κ ((coordinateLine A V t).1,(chart q).symm (coordinateLine A V t).2)
            (V.1,inverseTangentMap q (coordinateLine A V t).2 V.2)
            (V.1,inverseTangentMap q (coordinateLine A V t).2 V.2) ≤ 0
          rw [physical_stereo_metric_return]
          exact hg.2.1.le
        · rw [physical_orientation_pairing]
          exact hg.2.2 }
  refine Relation.ReflTransGen.single ⟨0,δ,hδ.le,arc,?_,?_⟩
  · simpa (config := {congrConsts := false}) [arc,nativeLine,coordinateLine,A] using stereoPoint_coordinates q a ha
  · have hend : coordinateLine A V δ=coordinates q b := by
      dsimp [coordinateLine,A,V]
      rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
      abel
    simpa (config := {congrConsts := false}) [arc,nativeLine,hend] using stereoPoint_coordinates q b hb

/-- Strict future secants return actual NativeReach for ALL sufficiently
late original sample pairs. The entire interpolating chart line is retained;
no openness claim about causal/null/reflexive NativeReach is made. -/
theorem sampledEnds_eventually_nativeReach (μ κ : ℝ) (x : Physical) (s : ℝ)
    (hs : s < physicalLapse μ κ x.val/2) :
    ∀ᶠ n in atTop,NativeReach μ κ (sampledEnds x s n).1.val (sampledEnds x s n).2.val := by
  obtain ⟨q,hq,hchart,hX,hV⟩ := actual_normalized_secants x s
  let u := coordinates q x
  let d := radialDirection s
  have hbase := radial_base_mem_coneTube μ κ x q s hs
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp
    (show IsOpen (coneTube μ κ) from isOpen_interior) (u,d) hbase
  have hbound : Tendsto (fun n => ‖X q x s n-u‖+epsilon n*‖velocity q x s n‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [sub_self,norm_zero,zero_mul,zero_add] using
      ((hX.sub (tendsto_const_nhds (x := coordinates q x))).norm).add (epsilon_zero.mul hV.norm)
  have hvel : ∀ᶠ n in atTop,‖velocity q x s n-d‖ < η := by
    simpa (config := {congrConsts := false}) only [mem_ball,dist_eq_norm] using hV.eventually (ball_mem_nhds d hη)
  filter_upwards [hchart,hbound.eventually (Iio_mem_nhds hη),hvel] with n hn hsmall hv
  apply line_cone_native_reach μ κ q (sampledEnds x s n).1 (sampledEnds x s n).2
    hn.1 hn.2 (epsilon n) (epsilon_pos n)
  intro t ht
  apply hball
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨?_,by simpa (config := {congrConsts := false}) only [dist_eq_norm,velocity,X,Y] using hv⟩
  rw [dist_eq_norm]
  change ‖coordinateLine (X q x s n) (velocity q x s n) t-u‖ < η
  have hid : coordinateLine (X q x s n) (velocity q x s n) t-u=
      (X q x s n-u)+t • velocity q x s n := by dsimp [coordinateLine]; abel
  rw [hid]
  calc
    _ ≤ ‖X q x s n-u‖+‖t • velocity q x s n‖ := norm_add_le _ _
    _ = ‖X q x s n-u‖+t*‖velocity q x s n‖ := by rw [norm_smul,Real.norm_of_nonneg ht.1]
    _ ≤ ‖X q x s n-u‖+epsilon n*‖velocity q x s n‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    _ < η := hsmall

/-- MAIN positive acquisition: the real test is ORIGINAL finite order on
the two raw labels; arbitrary angular quantizer perturbations are paid above. -/
theorem eventually_probeOrder (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (s : ℝ)
    (hs : s < physicalLapse μ κ x.val/2) :
    ∀ᶠ n in atTop,probeOrder μ κ hμ x s n := by
  filter_upwards [probeValid_eventually x s,sampledEnds_eventually_nativeReach μ κ x s hs] with n hn hr
  refine ⟨hn,?_⟩
  apply (C2EvaporatingNativeSampling.sample_order_return μ κ hμ n
    (sourceIndex x s n hn) (endIndex x s n hn)).mpr
  simpa (config := {congrConsts := false}) only [sampledEnds_on_valid x s n hn] using hr

def deltaV (x : Physical) (s : ℝ) (n : ℕ) : ℝ :=
  (sampledEnds x s n).2.val.1 0-(sampledEnds x s n).1.val.1 0
def deltaR (x : Physical) (s : ℝ) (n : ℕ) : ℝ :=
  (sampledEnds x s n).2.val.1 1-(sampledEnds x s n).1.val.1 1

/-- Actual scalar secants and endpoint coordinates for the global negative
bound. They are consequences of raw closeness, not input sign assertions. -/
theorem actual_scalar_secants (x : Physical) (s : ℝ) :
    Tendsto (fun n => (sampledEnds x s n).1.val.1 1) atTop (𝓝 (x.val.1 1)) ∧
    Tendsto (fun n => (sampledEnds x s n).2.val.1 0) atTop (𝓝 (x.val.1 0)) ∧
    Tendsto (deltaV x s) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n => deltaV x s n/epsilon n) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun n => deltaR x s n/epsilon n) atTop (𝓝 s) := by
  obtain ⟨q,hq,hchart,hX,hV⟩ := actual_normalized_secants x s
  have hy_eq (n : ℕ) : Y q x s n=X q x s n+epsilon n • velocity q x s n := by
    dsimp only [velocity]
    rw [smul_smul,mul_inv_cancel₀ (epsilon_pos n).ne',one_smul]
    abel
  have hY : Tendsto (Y q x s) atTop (𝓝 (coordinates q x)) := by
    have hh : Tendsto (fun n => X q x s n+epsilon n • velocity q x s n)
        atTop (𝓝 (coordinates q x)) := by
      simpa only [zero_smul,add_zero] using hX.add (epsilon_zero.smul hV)
    exact hh.congr' (Filter.Eventually.of_forall (fun n => (hy_eq n).symm))
  have hXr := (show Continuous (fun z : StereoCoordinates => z.1 1) by fun_prop).continuousAt.tendsto.comp hX
  have hXv := (show Continuous (fun z : StereoCoordinates => z.1 0) by fun_prop).continuousAt.tendsto.comp hX
  have hYv := (show Continuous (fun z : StereoCoordinates => z.1 0) by fun_prop).continuousAt.tendsto.comp hY
  have hVv := (show Continuous (fun z : StereoCoordinates => z.1 0) by fun_prop).continuousAt.tendsto.comp hV
  have hVr := (show Continuous (fun z : StereoCoordinates => z.1 1) by fun_prop).continuousAt.tendsto.comp hV
  refine ⟨by simpa (config := {congrConsts := false}) [X,coordinates] using hXr,by simpa (config := {congrConsts := false}) [Y,coordinates] using hYv,?_,?_,?_⟩
  · simpa (config := {congrConsts := false}) [X,Y,coordinates,deltaV] using hYv.sub hXv
  · simpa (config := {congrConsts := false}) [velocity,X,Y,coordinates,deltaV,radialDirection,angles,div_eq_mul_inv,mul_comm] using hVv
  · simpa (config := {congrConsts := false}) [velocity,X,Y,coordinates,deltaR,radialDirection,angles,div_eq_mul_inv,mul_comm] using hVr

def globalSecantUpper (μ κ : ℝ) (x : Physical) (s : ℝ) (n : ℕ) : ℝ :=
  (1-2*mass μ κ ((sampledEnds x s n).2.val.1 0)/
    ((sampledEnds x s n).1.val.1 1+deltaV x s n/2))/2*(deltaV x s n/epsilon n)

theorem globalSecantUpper_tendsto (μ κ : ℝ) (x : Physical) (s : ℝ) :
    Tendsto (globalSecantUpper μ κ x s) atTop (𝓝 (physicalLapse μ κ x.val/2)) := by
  obtain ⟨hr,hv,hdv,hratio,hrratio⟩ := actual_scalar_secants x s
  have hm := (mass_smooth μ κ).continuous.continuousAt.tendsto.comp hv
  have hden := hr.add (hdv.div_const 2)
  have hfrac := (((tendsto_const_nhds (x := (2 : ℝ))).mul hm).div hden (by simpa (config := {congrConsts := false}) using x.property.ne'))
  have hf := (((tendsto_const_nhds (x := (1 : ℝ))).sub hfrac).div_const 2).mul hratio
  simpa (config := {congrConsts := false}) [globalSecantUpper,physicalLapse] using hf

/-- MAIN negative acquisition: the P5963 bound applies to ANY global native
path, so no angular or radial detour can turn a strict-above-threshold query
into a comparison. Null slope and equality are deliberately not classified. -/
theorem eventually_not_probeOrder (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Physical) (s : ℝ) (hs : physicalLapse μ κ x.val/2 < s) :
    ∀ᶠ n in atTop,¬probeOrder μ κ hμ x s n := by
  have hpos : ∀ᶠ n in atTop,0 < deltaR x s n/epsilon n-globalSecantUpper μ κ x s n :=
    (((actual_scalar_secants x s).2.2.2.2).sub (globalSecantUpper_tendsto μ κ x s)).eventually
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hs))
  filter_upwards [hpos] with n hn
  rintro ⟨hvalid,horder⟩
  have hreach := (C2EvaporatingNativeSampling.sample_order_return μ κ hμ n
    (sourceIndex x s n hvalid) (endIndex x s n hvalid)).mp horder
  have hraw := native_causal_secant_upper hμ hκ
    (site n (sourceIndex x s n hvalid)).property hreach
  have hdiv := div_le_div_of_nonneg_right hraw (epsilon_pos n).le
  have hh : deltaR x s n/epsilon n ≤ globalSecantUpper μ κ x s n := by
    simpa (config := {congrConsts := false}) only [sampledEnds_on_valid x s n hvalid,globalSecantUpper,deltaR,deltaV,mul_div_assoc] using hdiv
  linarith

/-- Actual Bool return for EVERY fixed strict radial slope at every fixed
physical event. No compact-uniform or all-slope common threshold is asserted. -/
theorem actual_probe_strict_signs (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Physical) (s : ℝ) :
    (s < physicalLapse μ κ x.val/2 → ∀ᶠ n in atTop,probeBool μ κ hμ x s n=true) ∧
    (physicalLapse μ κ x.val/2 < s → ∀ᶠ n in atTop,probeBool μ κ hμ x s n=false) := by
  constructor
  · intro hs
    exact (eventually_probeOrder μ κ hμ x s hs).mono (fun n hn => by simp (config := {congrConsts := false}) [probeBool,hn])
  · intro hs
    exact (eventually_not_probeOrder μ κ hμ hκ x s hs).mono (fun n hn => by simp (config := {congrConsts := false}) [probeBool,hn])

/-! A separate slope-UNIFORM upper estimate. It is NOT inferred from the
fixed-s convergence above. Only endpoint v and source r enter the global
native bound, and their raw errors are independent of the queried slope. -/

theorem coordinate_distance_le (a b : Physical) (i : Fin 2) :
    |a.val.1 i-b.val.1 i| ≤ dist a b := by
  calc
    _ = dist (a.val.1 i) (b.val.1 i) := (Real.dist_eq _ _).symm
    _ ≤ dist a.val.1 b.val.1 := PiLp.dist_apply_le _ _ i
    _ ≤ dist a b := vr_distance_le a b

theorem raw_probe_scalar_errors (x : Physical) (s : ℝ) (n : ℕ)
    (h : ProbeValid x s n) :
    |(sampledEnds x s n).1.val.1 1-x.val.1 1| ≤ mesh n/2 ∧
    |(sampledEnds x s n).2.val.1 0-(x.val.1 0+epsilon n)| ≤ mesh n/2 ∧
    |deltaV x s n-epsilon n| ≤ mesh n ∧
    |deltaR x s n-s*epsilon n| ≤ mesh n := by
  have hsrc (i : Fin 2) : |(sampledEnds x s n).1.val.1 i-x.val.1 i| ≤ mesh n/2 :=
    (coordinate_distance_le _ _ i).trans (sampled_source_close x s n)
  have hend (i : Fin 2) :
      |(sampledEnds x s n).2.val.1 i-(event x s (epsilon n)).1 i| ≤ mesh n/2 :=
    (coordinate_distance_le _ (⟨event x s (epsilon n),h.2.1⟩ : Physical) i).trans
      (sampled_end_close x s n h)
  have hev := hend 0
  have her := hend 1
  simp (config := {congrConsts := false}) only [event,angles,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one] at hev her
  refine ⟨hsrc 1,hev,?_,?_⟩
  · have hid : deltaV x s n-epsilon n=
        ((sampledEnds x s n).2.val.1 0-(x.val.1 0+epsilon n))-
        ((sampledEnds x s n).1.val.1 0-x.val.1 0) := by dsimp [deltaV]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hsrc 0])
  · have hid : deltaR x s n-s*epsilon n=
        ((sampledEnds x s n).2.val.1 1-(x.val.1 1+s*epsilon n))-
        ((sampledEnds x s n).1.val.1 1-x.val.1 1) := by dsimp [deltaR]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hsrc 1])

/-- Analytic error bound, never a finite input label. Its denominator uses
only the fixed source embedding and mesh/time budgets, not a target radius. -/
def uniformLapseUpper (μ κ : ℝ) (x : Physical) (n : ℕ) : ℝ :=
  1-2*mass μ κ (x.val.1 0+epsilon n+mesh n)/
    (x.val.1 1+epsilon n/2+2*mesh n)

def uniformSlopeBudget (μ κ : ℝ) (x : Physical) (n : ℕ) : ℝ :=
  uniformLapseUpper μ κ x n/2+
    (|uniformLapseUpper μ κ x n|/2+1)*(mesh n/epsilon n)

/-- EVERY valid ordered native probe obeys this one bound, independently of
its slope, target radius or angle. In particular this covers moving rational
prefixes, including arbitrarily negative slopes that remain stage-valid. -/
theorem ordered_probe_uniform_upper (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Physical) (s : ℝ) (n : ℕ) (ho : probeOrder μ κ hμ x s n) :
    s ≤ uniformSlopeBudget μ κ x n := by
  obtain ⟨hv,ho⟩ := ho
  have hr := (C2EvaporatingNativeSampling.sample_order_return μ κ hμ n
    (sourceIndex x s n hv) (endIndex x s n hv)).mp ho
  have hr' : NativeReach μ κ (sampledEnds x s n).1.val (sampledEnds x s n).2.val := by
    simpa (config := {congrConsts := false}) only [sampledEnds_on_valid x s n hv] using hr
  have htime := C2EvaporatingNativeTrapping.native_reach_time_mono hr'
  have hdv : 0 ≤ deltaV x s n := sub_nonneg.mpr htime
  have hraw := native_causal_secant_upper hμ hκ (sampledEnds x s n).1.property hr'
  obtain ⟨hAr,hBv,hV,hR⟩ := raw_probe_scalar_errors x s n hv
  have hAr' := (abs_le.mp hAr).2
  have hBv' : (sampledEnds x s n).2.val.1 0 ≤ x.val.1 0+epsilon n+mesh n := by
    have hh := (abs_le.mp hBv).2
    linarith [mesh_pos n]
  have hV' := abs_le.mp hV
  have hR' := (abs_le.mp hR).1
  let D := (sampledEnds x s n).1.val.1 1+deltaV x s n/2
  let B := x.val.1 1+epsilon n/2+2*mesh n
  have hx : 0 < x.val.1 1 := x.property
  have hA : 0 < (sampledEnds x s n).1.val.1 1 := (sampledEnds x s n).1.property
  have hD : 0 < D := by dsimp only [D]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith [epsilon_pos n,mesh_pos n]
  have hDB : D ≤ B := by dsimp [D,B]; linarith [mesh_pos n]
  have hm := C2EvaporatingNativeTrapping.mass_antitone μ κ hμ hκ hBv'
  have hmpos := mass_positive μ κ (x.val.1 0+epsilon n+mesh n) hμ
  have hfrac : 2*mass μ κ (x.val.1 0+epsilon n+mesh n)/B ≤
      2*mass μ κ ((sampledEnds x s n).2.val.1 0)/D := by
    calc
      _ ≤ 2*mass μ κ (x.val.1 0+epsilon n+mesh n)/D :=
        div_le_div_of_nonneg_left (by positivity) hD hDB
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hD.le
  have hF : (1-2*mass μ κ ((sampledEnds x s n).2.val.1 0)/D)/2 ≤
      uniformLapseUpper μ κ x n/2 := by dsimp [uniformLapseUpper,B] at *; linarith
  have hsec : deltaR x s n ≤ uniformLapseUpper μ κ x n/2*deltaV x s n :=
    hraw.trans (mul_le_mul_of_nonneg_right hF hdv)
  have herr : uniformLapseUpper μ κ x n/2*(deltaV x s n-epsilon n) ≤
      |uniformLapseUpper μ κ x n|/2*mesh n := by
    calc
      _ ≤ |uniformLapseUpper μ κ x n/2*(deltaV x s n-epsilon n)| := le_abs_self _
      _ = (|uniformLapseUpper μ κ x n|/2)*|deltaV x s n-epsilon n| := by
        rw [abs_mul,abs_div]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hs : s*epsilon n ≤ uniformLapseUpper μ κ x n/2*epsilon n+
      (|uniformLapseUpper μ κ x n|/2+1)*mesh n := by nlinarith
  have hs' := (le_div_iff₀ (epsilon_pos n)).mpr hs
  convert hs' using 1
  dsimp [uniformSlopeBudget]
  field_simp [(epsilon_pos n).ne']

theorem uniformLapseUpper_tendsto (μ κ : ℝ) (x : Physical) :
    Tendsto (uniformLapseUpper μ κ x) atTop (𝓝 (physicalLapse μ κ x.val)) := by
  have ht : Tendsto (fun n => x.val.1 0+epsilon n+mesh n) atTop (𝓝 (x.val.1 0)) := by
    simpa (config := {congrConsts := false}) using (((tendsto_const_nhds (x := x.val.1 0)).add epsilon_zero).add mesh_tendsto_zero)
  have hm := (mass_smooth μ κ).continuous.continuousAt.tendsto.comp ht
  have hd : Tendsto (fun n => x.val.1 1+epsilon n/2+2*mesh n) atTop (𝓝 (x.val.1 1)) := by
    simpa (config := {congrConsts := false}) using ((tendsto_const_nhds (x := x.val.1 1)).add (epsilon_zero.div_const 2)).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul mesh_tendsto_zero)
  simpa (config := {congrConsts := false}) [uniformLapseUpper,physicalLapse] using
    (tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_const_nhds (x := (2:ℝ))).mul hm).div hd x.property.ne')

theorem uniformSlopeBudget_tendsto (μ κ : ℝ) (x : Physical) :
    Tendsto (uniformSlopeBudget μ κ x) atTop (𝓝 (physicalLapse μ κ x.val/2)) := by
  have hf := uniformLapseUpper_tendsto μ κ x
  simpa (config := {congrConsts := false}) [uniformSlopeBudget] using (hf.div_const 2).add
    (((hf.abs.div_const 2).add (tendsto_const_nhds (x := (1:ℝ)))).mul mesh_div_epsilon_zero)

/-! Literal finite rational threshold decoder. Its only variable readout is
the original finite order at stage n; rational slopes and source embedding
specify which native labels to query. No target coefficient is attached to
any original label or inserted into a query response. -/

def rationalSlope (j : ℕ) : ℚ := (Encodable.decode j : Option ℚ).getD 0

theorem rationalSlope_surjective : Surjective rationalSlope :=
  Encodable.surjective_decode_getD ℚ 0

def candidates (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (n : ℕ) : Finset ℝ :=
  insert (-(n:ℝ)) (((Finset.range (n+1)).filter
    (fun j => probeOrder μ κ hμ x (rationalSlope j : ℝ) n)).image
      (fun j => (rationalSlope j : ℝ)))

theorem candidates_nonempty (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (n : ℕ) :
    (candidates μ κ hμ x n).Nonempty := ⟨-(n:ℝ),Finset.mem_insert_self _ _⟩

def thresholdDecoder (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (n : ℕ) : ℝ :=
  (candidates μ κ hμ x n).max' (candidates_nonempty μ κ hμ x n)

theorem thresholdDecoder_upper (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Physical) (n : ℕ) :
    thresholdDecoder μ κ hμ x n ≤ max (-(n:ℝ)) (uniformSlopeBudget μ κ x n) := by
  apply Finset.max'_le
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact le_max_left _ _
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact (ordered_probe_uniform_upper μ κ hμ hκ x _ n (Finset.mem_filter.mp hj).2).trans
      (le_max_right _ _)

theorem thresholdDecoder_fixed_lower (μ κ : ℝ) (hμ : 0 < μ) (x : Physical)
    (j n : ℕ) (hjn : j ≤ n) (ho : probeOrder μ κ hμ x (rationalSlope j : ℝ) n) :
    (rationalSlope j : ℝ) ≤ thresholdDecoder μ κ hμ x n := by
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho⟩,rfl⟩

/-- FINITE q_G ACQUISITION RETURN, pointwise in the actual physical event.
One fixed rational earns each lower bound. The independently derived global
upper bound controls the ENTIRE moving prefix. Neither proof interchanges
fixed-s and uniform quantifiers. Every original sampling stage is retained. -/
theorem thresholdDecoder_tendsto (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (x : Physical) :
    Tendsto (thresholdDecoder μ κ hμ x) atTop (𝓝 (physicalLapse μ κ x.val/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,haq,hq⟩ := exists_rat_btwn ha
    obtain ⟨j,hj⟩ := rationalSlope_surjective q
    have ho := eventually_probeOrder μ κ hμ x (q:ℝ) hq
    filter_upwards [eventually_ge_atTop j,ho] with n hn ho
    have hh := thresholdDecoder_fixed_lower μ κ hμ x j n hn (by simpa (config := {congrConsts := false}) [hj] using ho)
    exact haq.trans_le (by simpa (config := {congrConsts := false}) [hj] using hh)
  · intro b hb
    have hbudget : ∀ᶠ n in atTop,uniformSlopeBudget μ κ x n < b :=
      (uniformSlopeBudget_tendsto μ κ x).eventually (isOpen_Iio.mem_nhds hb)
    obtain ⟨N,hN⟩ := exists_nat_gt (-b)
    filter_upwards [eventually_ge_atTop N,hbudget] with n hn hbn
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hdefault : -(n:ℝ) < b := by linarith
    exact (thresholdDecoder_upper μ κ hμ hκ x n).trans_lt (max_lt hdefault hbn)

/-- Derived lapse uses only the finite threshold response, and returns the
actual genuinely time-dependent lapse; μ,κ are physical proof parameters,
not additional target-evaluation labels in the finite readout. -/
def finiteLapseDecoder (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (n : ℕ) : ℝ :=
  2*thresholdDecoder μ κ hμ x n

theorem finiteLapseDecoder_tendsto (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (x : Physical) :
    Tendsto (finiteLapseDecoder μ κ hμ x) atTop (𝓝 (physicalLapse μ κ x.val)) := by
  have hh := (tendsto_const_nhds (x := (2:ℝ))).mul
    (thresholdDecoder_tendsto μ κ hμ hκ x)
  have he : 2*(physicalLapse μ κ x.val/2)=physicalLapse μ κ x.val := by ring
  simpa only [finiteLapseDecoder,he] using hh

/-- The areal-radius embedding fixes the radial normalization. This is a
derived native finite-order readout, unlike a sampled target-mass label. -/
def finiteMassDecoder (μ κ : ℝ) (hμ : 0 < μ) (x : Physical) (n : ℕ) : ℝ :=
  x.val.1 1/2*(1-finiteLapseDecoder μ κ hμ x n)

theorem finiteMassDecoder_tendsto (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (x : Physical) :
    Tendsto (finiteMassDecoder μ κ hμ x) atTop (𝓝 (mass μ κ (x.val.1 0))) := by
  have hh := (tendsto_const_nhds (x := x.val.1 1/2)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (finiteLapseDecoder_tendsto μ κ hμ hκ x))
  have hr : 0 < x.val.1 1 := x.property
  have he : x.val.1 1/2*(1-physicalLapse μ κ x.val)=mass μ κ (x.val.1 0) := by
    dsimp only [physicalLapse]
    field_simp [hr.ne']
    ring
  simpa only [finiteMassDecoder,he] using hh

end SixBirdsQGGR.Continuum.C2IncomingConeReadout
end
