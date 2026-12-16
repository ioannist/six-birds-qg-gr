import SixBirdsQGGR.Continuum.EvaporatingNativeKernelReturn
import SixBirdsQGGR.Continuum.NativeContinuumMinimum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Count

/-!
P5984 / original V2.C2.FAMILY and V2.C2.CONSUMPTION. SOURCE ONLY.
ROOT owns compiler/provider/axiom qualification; no theorem credit here.
P5977/P5983 are pinned pending sources. Accepted generic finite-block
rounding and ALL-measurable-cut infimum laws are reused at exact hypotheses.

Actual full evaporating Physical/raw/site/cell/weights/NativeReach. Construct
original finite native path DATA and choose each channel path ONCE before U.
Earn small precompact null-frontier ALL-original-path convex windows from
actual global v and tau=v-r, full angular cone speed and actual compact stages.
Then identify literal retained-trace Channel/Boundary/Cut minimumValue with
the distinct WHOLE-cell kernel infimum and return its full continuum minimum.
No target-limit field, continuum optimizer, forced-rectangle lower bound,
trimmed/renormalized cell, finite total mass or arbitrary-U strengthening.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory IsManifold
open scoped Classical Topology BigOperators ENNReal Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingFullMinimum
open C2GlobalSphere C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume hiding Physical
open C2EvaporatingNativeOrder hiding Physical
open C2EvaporatingNativeSampling hiding mass
open C2EvaporatingNativeTrapping (NativeArc NativeReach coordinateRate)
open C2EvaporatingNativeKernelReturn
open C2NativeCutKernelStability C2NativeContinuumMinimum

local instance sigmaFinite : SigmaFinite physicalVolume := inferInstance
abbrev Region := {R : Set Physical // MeasurableSet R ∧ physicalVolume (frontier R)=0}

/-! Original full native finite-path DATA, not a new causal relation. -/
structure Segment (μ κ : ℝ) (x y : Physical) where
  l : ℝ
  r : ℝ
  ordered : l ≤ r
  arc : NativeArc μ κ l r
  first : arc.curve l=x.val
  last : arc.curve r=y.val

inductive NativePath (μ κ : ℝ) : Physical → Physical → Type
  | nil (x : Physical) : NativePath μ κ x x
  | snoc {x y z : Physical} (head : NativePath μ κ x y) (last : Segment μ κ y z) : NativePath μ κ x z

namespace NativePath
variable {μ κ : ℝ} {x y : Physical}
def trace (path : NativePath μ κ x y) : Set Physical :=
  NativePath.rec (motive := fun y (_ : NativePath μ κ x y) => Set Physical) {x}
    (fun {_ _} _ last ih => ih ∪ {q | ∃ t∈Icc last.l last.r,last.arc.curve t=q.val}) path

theorem first_mem (path : NativePath μ κ x y) : x ∈ path.trace := by
  induction path with
  | nil => exact mem_singleton _
  | snoc head last ih => exact Or.inl ih

theorem last_mem (path : NativePath μ κ x y) : y ∈ path.trace := by
  cases path with
  | nil => exact mem_singleton _
  | snoc head last => exact Or.inr ⟨last.r,right_mem_Icc.mpr last.ordered,last.last⟩

theorem reaches (path : NativePath μ κ x y) : NativeReach μ κ x.val y.val := by
  induction path with
  | nil => exact Relation.ReflTransGen.refl
  | snoc head last ih => exact ih.tail ⟨last.l,last.r,last.ordered,last.arc,last.first,last.last⟩

/-- Every trace point has literal native prefix AND suffix reaches. -/
theorem trace_reaches (path : NativePath μ κ x y) {q : Physical} (hq : q ∈ path.trace) :
    NativeReach μ κ x.val q.val ∧ NativeReach μ κ q.val y.val := by
  induction path with
  | nil =>
    have he : q=x := mem_singleton_iff.mp hq
    subst q
    exact ⟨Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
  | @snoc y z head last ih =>
    have hlast : NativeReach μ κ y.val z.val :=
      Relation.ReflTransGen.single ⟨last.l,last.r,last.ordered,last.arc,last.first,last.last⟩
    rcases hq with hq | ⟨t,ht,he⟩
    · exact ⟨(ih hq).1,(ih hq).2.trans hlast⟩
    · have hpre : NativeReach μ κ y.val q.val := Relation.ReflTransGen.single
        ⟨last.l,t,ht.1,last.arc.restrict last.l t
          (fun s hs => ⟨hs.1,hs.2.trans ht.2⟩),last.first,he⟩
      have hsuf : NativeReach μ κ q.val z.val := Relation.ReflTransGen.single
        ⟨t,last.r,ht.2,last.arc.restrict t last.r
          (fun s hs => ⟨ht.1.trans hs.1,hs.2⟩),he,last.last⟩
      exact ⟨head.reaches.trans hpre,hsuf⟩
end NativePath

theorem native_path_exists (μ κ : ℝ) {x y : Physical} (h : NativeReach μ κ x.val y.val) :
    Nonempty (NativePath μ κ x y) := by
  -- Retain positive-radius intermediate endpoints from each literal arc.
  have aux : ∀ {a b : ProductSpace},NativeReach μ κ a b →
      ∀ ha : a∈physicalDomain,∀ hb : b∈physicalDomain,
        Nonempty (NativePath μ κ ⟨a,ha⟩ ⟨b,hb⟩) := by
    intro a b h
    induction h with
    | refl => intro ha hb; exact ⟨NativePath.nil _⟩
    | @tail b c h step ih =>
      intro ha hc
      rcases step with ⟨l,r,hlr,arc,hl,hr⟩
      have hb : b∈physicalDomain := by rw [← hl]; exact arc.positive l (left_mem_Icc.mpr hlr)
      obtain ⟨head⟩ := ih ha hb
      exact ⟨NativePath.snoc head ⟨l,r,hlr,arc,hl,hr⟩⟩
  exact aux h x.property y.property

/-! Actual full-angular speed in the global physical embedding. -/
abbrev Ambient := E2 × E3
def embed (x : ProductSpace) : Ambient := (x.1,(x.2:E3))
def tauP (x : Physical) : ℝ := tau x.val

theorem embed_distance (x y : Physical) : ‖embed x.val-embed y.val‖=dist x y := by
  rw [← dist_eq_norm]
  rfl

theorem radial_distance (x y : Physical) : |x.val.1 1-y.val.1 1| ≤ dist x y := by
  calc
    _=dist (x.val.1 1) (y.val.1 1) := (Real.dist_eq _ _).symm
    _≤dist x.val.1 y.val.1 := PiLp.dist_apply_le _ _ _
    _≤dist x y := le_max_left _ _

private theorem e2_norm_sq (w : E2) : ‖w‖^2=(w 0)^2+(w 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  change (∑ i : Fin 2,w i*w i)=(w 0)^2+(w 1)^2
  simp (config := {congrConsts := false}) only [Fin.sum_univ_two,pow_two]

/-- Direct source-specific estimate: f<1 pays ALL angular velocities too.
No compact tangent/frame, geodesic or auxiliary cone estimate is an input. -/
theorem actual_cone_speed (μ κ : ℝ) (hμ : 0 < μ) (ρ : ℝ) (hρ : 0 < ρ)
    (x : ProductSpace) (hr : ρ ≤ x.1 1) (X : Fiber x) (hX : physicalFuture μ κ x X) :
    ‖(X.1,(X.2:E3))‖ ≤ (3+2/ρ)*(X.1 0-X.1 1) := by
  let V := X.1 0
  let R := X.1 1
  let w := V-R
  have hx : 0 < x.1 1 := hρ.trans_le hr
  have hf := (physical_lapse_lt_one μ κ hμ x hx).le
  have hc := physicalFuture_coframe μ κ x hx X hX
  have hw : 0 < w := coframe_tau_positive _ _ _ hf hc.1 hc.2.1 hc.2.2
  have hfV := mul_le_mul_of_nonneg_right hf hc.1
  have hV : 0 ≤ V := hc.1
  have hVw : V ≤ 2*w := by dsimp [V,R,w] at *; nlinarith [hc.2.1]
  have hRw : |R| ≤ w := by apply abs_le.mpr; dsimp [w]; constructor <;> linarith
  have hV2 : V^2 ≤ (2*w)^2 := (sq_le_sq₀ hV (by positivity)).mpr hVw
  have hR2 : R^2 ≤ w^2 := by simpa (config := {congrConsts := false}) only [sq_abs] using (sq_le_sq₀ (abs_nonneg R) hw.le).mpr hRw
  have hA : ‖X.1‖ ≤ 3*w := by
    have hh := e2_norm_sq X.1
    change ‖X.1‖^2=V^2+R^2 at hh
    nlinarith [norm_nonneg X.1]
  have hg := hX.1
  rw [physicalMetric,round_positive] at hg
  have hfV2 := mul_le_mul_of_nonneg_right hf (sq_nonneg V)
  have hVw2 := mul_le_mul_of_nonneg_right hVw hw.le
  have hZsq : (x.1 1*‖X.2‖)^2 ≤ (2*w)^2 := by
    dsimp [V,R,w] at *
    nlinarith [sq_nonneg (X.1 0)]
  have hZr : x.1 1*‖X.2‖ ≤ 2*w :=
    (sq_le_sq₀ (mul_nonneg hx.le (norm_nonneg _)) (by positivity)).mp hZsq
  have hZ : ‖X.2‖ ≤ (2/ρ)*w := by
    have hh := (mul_le_mul_of_nonneg_right hr (norm_nonneg X.2)).trans hZr
    have hh' : ‖X.2‖ ≤ (2*w)/ρ := (le_div_iff₀ hρ).mpr (by nlinarith)
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh'
  rw [Prod.norm_def]
  apply max_le
  · exact hA.trans (by have hh := mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) hρ.le) hw.le; nlinarith)
  · change ‖X.2‖ ≤ _
    exact hZ.trans (by nlinarith [hw.le])

/-- Actual manifold derivative of the global physical embedding. -/
theorem embedded_arc_derivative {μ κ l r : ℝ} (arc : NativeArc μ κ l r) (t : ℝ) (ht : t∈Icc l r) :
    HasDerivAt (fun s => embed (arc.curve s))
      ((actualProductTangentEquiv (arc.curve t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)).1,
       ((actualProductTangentEquiv (arc.curve t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)).2:E3)) t := by
  have hd := (arc.regular t ht).mdifferentiableAt (by norm_num)
  have hfst := (hasMFDerivAt_fst (arc.curve t)).comp t hd.hasMFDerivAt
  have hsnd := (hasMFDerivAt_snd (arc.curve t)).comp t hd.hasMFDerivAt
  have h1 := hfst.hasFDerivAt.hasDerivAt
  have h2 := ((contMDiff_coe_sphere (m:=∞) (arc.curve t).2).mdifferentiableAt
    (by norm_num)).hasMFDerivAt.comp t hsnd
  convert h1.prodMk h2.hasFDerivAt.hasDerivAt using 1

private theorem endpoint_bound (l r C : ℝ) (hlr : l ≤ r) (f vf : ℝ → Ambient) (g vg : ℝ → ℝ)
    (hf : ∀ t∈Icc l r,HasDerivAt f (vf t) t) (hg : ∀ t∈Icc l r,HasDerivAt g (vg t) t)
    (hb : ∀ t∈Icc l r,‖vf t‖ ≤ C*vg t) : ‖f r-f l‖ ≤ C*(g r-g l) := by
  obtain ⟨L,hL,hLe⟩ := exists_dual_vector'' ℝ (f r-f l)
  have hminus (t : ℝ) (ht : t∈Icc l r) :
      HasDerivAt (fun s => C*g s-L (f s)) (C*vg t-L (vf t)) t :=
    ((hg t ht).const_mul C).sub (L.hasFDerivAt.comp_hasDerivAt t (hf t ht))
  have hm : MonotoneOn (fun s => C*g s-L (f s)) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun t ht => (hminus t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hminus t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hminus t (interior_subset ht)).deriv]
      have hh : L (vf t) ≤ C*vg t := calc
        _≤‖L (vf t)‖ := le_abs_self _
        _≤‖L‖*‖vf t‖ := L.le_opNorm _
        _≤‖vf t‖ := mul_le_of_le_one_left (norm_nonneg _) hL
        _≤_ := hb t (interior_subset ht)
      linarith
  have he := hm (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  rw [map_sub] at hLe
  change L (f r)-L (f l)=‖f r-f l‖ at hLe
  dsimp only at he
  linarith

theorem arc_distance_return (μ κ : ℝ) (hμ : 0 < μ) (ρ : ℝ) (hρ : 0 < ρ)
    {l r : ℝ} (hlr : l ≤ r) (arc : NativeArc μ κ l r)
    (hret : ∀ t∈Icc l r,ρ ≤ (arc.curve t).1 1) :
    ‖embed (arc.curve r)-embed (arc.curve l)‖ ≤
      (3+2/ρ)*(tau (arc.curve r)-tau (arc.curve l)) := by
  apply endpoint_bound l r (3+2/ρ) hlr _ _ _ _
    (embedded_arc_derivative arc) (fun t ht => C2EvaporatingNativeOrder.NativeArc.tau_derivative arc t ht)
  intro t ht
  exact actual_cone_speed μ κ hμ ρ hρ _ (hret t ht) _ (arc.future t ht)

theorem segment_trace_distances (μ κ : ℝ) (hμ : 0 < μ) (ρ : ℝ) (hρ : 0 < ρ)
    {x y : Physical} (seg : Segment μ κ x y)
    (hret : ∀ t∈Icc seg.l seg.r,ρ ≤ (seg.arc.curve t).1 1)
    (t : ℝ) (ht : t∈Icc seg.l seg.r) (q : Physical) (he : seg.arc.curve t=q.val) :
    dist q x ≤ (3+2/ρ)*(tauP q-tauP x) ∧ dist y q ≤ (3+2/ρ)*(tauP y-tauP q) := by
  have hp := arc_distance_return μ κ hμ ρ hρ ht.1
    (seg.arc.restrict seg.l t (fun s hs => ⟨hs.1,hs.2.trans ht.2⟩))
    (fun s hs => hret s ⟨hs.1,hs.2.trans ht.2⟩)
  have hs := arc_distance_return μ κ hμ ρ hρ ht.2
    (seg.arc.restrict t seg.r (fun s hs => ⟨ht.1.trans hs.1,hs.2⟩))
    (fun s hs => hret s ⟨ht.1.trans hs.1,hs.2⟩)
  change ‖embed (seg.arc.curve t)-embed (seg.arc.curve seg.l)‖ ≤
    (3+2/ρ)*(tau (seg.arc.curve t)-tau (seg.arc.curve seg.l)) at hp
  change ‖embed (seg.arc.curve seg.r)-embed (seg.arc.curve t)‖ ≤
    (3+2/ρ)*(tau (seg.arc.curve seg.r)-tau (seg.arc.curve t)) at hs
  constructor
  · simpa (config := {congrConsts := false}) only [seg.first,he,embed_distance,tauP] using hp
  · simpa (config := {congrConsts := false}) only [seg.last,he,embed_distance,tauP] using hs

theorem path_trace_distances (μ κ : ℝ) (hμ : 0 < μ) (ρ : ℝ) (hρ : 0 < ρ)
    {x y : Physical} (path : NativePath μ κ x y) :
    (∀ q∈path.trace,ρ ≤ q.val.1 1) → ∀ q∈path.trace,
      dist q x ≤ (3+2/ρ)*(tauP q-tauP x) ∧ dist y q ≤ (3+2/ρ)*(tauP y-tauP q) := by
  induction path with
  | nil =>
    intro hret q hq
    have he : q=x := mem_singleton_iff.mp hq
    subst q
    simp (config := {congrConsts := false})
  | @snoc y z head last ih =>
    intro hret
    have hhret := fun q hq => hret q (Or.inl hq)
    have hlret : ∀ t∈Icc last.l last.r,ρ ≤ (last.arc.curve t).1 1 := by
      intro t ht
      exact hret ⟨last.arc.curve t,last.arc.positive t ht⟩ (Or.inr ⟨t,ht,rfl⟩)
    have hy := (ih hhret y head.last_mem).1
    have hlast := (segment_trace_distances μ κ hμ ρ hρ last hlret last.r
      (right_mem_Icc.mpr last.ordered) z last.last).1
    intro q hq
    rcases hq with hq | ⟨t,ht,he⟩
    · refine ⟨(ih hhret q hq).1,?_⟩
      have hs := (ih hhret q hq).2
      have htri := dist_triangle z y q
      nlinarith
    · have hseg := segment_trace_distances μ κ hμ ρ hρ last hlret t ht q he
      refine ⟨?_,hseg.2⟩
      have htri := dist_triangle q y x
      nlinarith [hseg.1]

/-- Entire full paths earn their radial buffer from global v/tau, BEFORE
any speed estimate. No first-exit or retained-chart hypothesis is assumed. -/
theorem path_radial_lower (μ κ : ℝ) (hμ : 0 < μ) {x y : Physical}
    (path : NativePath μ κ x y) {q : Physical} (hq : q∈path.trace) :
    x.val.1 1-(tauP y-tauP x) ≤ q.val.1 1 := by
  have hp := path.trace_reaches hq
  have hv := C2EvaporatingNativeTrapping.native_reach_time_mono hp.1
  have ht := native_reach_tau_mono hμ hp.2
  change q.val.1 0-q.val.1 1 ≤ y.val.1 0-y.val.1 1 at ht
  change x.val.1 1-((y.val.1 0-y.val.1 1)-(x.val.1 0-x.val.1 1)) ≤ q.val.1 1
  linarith

def gauge (c : Physical) (K : ℝ) (q : Physical) : ℝ := dist q c+K*|tauP q-tauP c|
def window (c : Physical) (K r : ℝ) : Set Physical := {q | gauge c K q < r}

theorem gauge_continuous (c : Physical) (K : ℝ) : Continuous (gauge c K) := by
  change Continuous (fun q : Physical => dist q c+K*|q.val.1 0-q.val.1 1-(c.val.1 0-c.val.1 1)|)
  fun_prop

theorem window_open (c : Physical) (K r : ℝ) : IsOpen (window c K r) :=
  isOpen_lt (gauge_continuous c K) continuous_const

theorem gauge_sides (c : Physical) (K r : ℝ) (hK : 0 ≤ K) (q : Physical) :
    q∈window c K r ↔ dist q c < r+K*(tauP q-tauP c) ∧ dist q c < r-K*(tauP q-tauP c) := by
  change dist q c+K*|tauP q-tauP c| < r ↔ _
  by_cases h : 0 ≤ tauP q-tauP c
  · rw [abs_of_nonneg h]
    have hn := mul_nonneg hK h
    constructor
    · intro hh; constructor <;> linarith
    · intro hh; linarith [hh.2]
  · rw [abs_of_nonpos (le_of_not_ge h)]
    have hn := mul_nonpos_of_nonneg_of_nonpos hK (le_of_not_ge h)
    constructor
    · intro hh; constructor <;> linarith
    · intro hh; linarith [hh.1]

theorem window_controls (c : Physical) (K r : ℝ) (hK : 1 ≤ K) {q : Physical}
    (hq : q∈window c K r) : dist q c < r ∧ |tauP q-tauP c| < r := by
  have hh : dist q c+K*|tauP q-tauP c| < r := hq
  have hm := mul_le_mul_of_nonneg_right hK (abs_nonneg (tauP q-tauP c))
  constructor <;> nlinarith [dist_nonneg (x:=q) (y:=c),abs_nonneg (tauP q-tauP c)]

theorem window_all_paths (μ κ : ℝ) (hμ : 0 < μ) (c : Physical)
    (K r : ℝ) (hK : 1 ≤ K) (hCK : 3+2/(c.val.1 1/2) ≤ K) (hr : 3*r < c.val.1 1/2)
    {x y : Physical} (path : NativePath μ κ x y) (hx : x∈window c K r) (hy : y∈window c K r) :
    path.trace ⊆ window c K r := by
  have hρ : 0 < c.val.1 1/2 := half_pos c.property
  have hxc := window_controls c K r hK hx
  have hyc := window_controls c K r hK hy
  have htaux := abs_lt.mp hxc.2
  have htauy := abs_lt.mp hyc.2
  have hrad := abs_le.mp (radial_distance x c)
  have hret : ∀ q∈path.trace,c.val.1 1/2 ≤ q.val.1 1 := by
    intro q hq
    have hqrad := path_radial_lower μ κ hμ path hq
    nlinarith [hxc.1,hrad.1,htaux.1,htauy.2]
  have hb := path_trace_distances μ κ hμ _ hρ path hret
  have hsx := (gauge_sides c K r (by linarith) x).mp hx
  have hsy := (gauge_sides c K r (by linarith) y).mp hy
  intro q hq
  have hqreach := path.trace_reaches hq
  have hpre := native_reach_tau_mono hμ hqreach.1
  have hsuf := native_reach_tau_mono hμ hqreach.2
  have hps := mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hpre)
  have hss := mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hsuf)
  have hdist := hb q hq
  have ht1 := dist_triangle q x c
  have ht2 := dist_triangle q y c
  rw [dist_comm q y] at ht2
  apply (gauge_sides c K r (by linarith) q).mpr
  constructor <;> dsimp [tauP] at * <;> nlinarith [hdist.1,hdist.2,hsx.1,hsy.2]

/-- Actual level selection; the exceptional positive-mass levels are
countable by native sigma-finiteness. The radius is fixed before stages. -/
theorem exists_null_level (c : Physical) (K ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ,0 < r ∧ r < ε ∧ physicalVolume {q | gauge c K q=r}=0 := by
  let B : Set ℝ := {r | 0 < physicalVolume {q | gauge c K q=r}}
  have hB : B.Countable := Measure.countable_meas_level_set_pos
    (μ := physicalVolume) (g := gauge c K) (gauge_continuous c K).measurable
  obtain ⟨r,hrB,hr⟩ := (hB.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
  exact ⟨r,hr.1,hr.2,le_antisymm (le_of_not_gt hrB) (zero_le _)⟩

theorem native_causal_window_basis (μ κ : ℝ) (hμ : 0 < μ) (c : Physical)
    (O : Set Physical) (hO : IsOpen O) (hcO : c∈O) :
    ∃ U : Region,IsOpen U.val ∧ c∈U.val ∧ IsCompact (closure U.val) ∧ closure U.val ⊆ O ∧
      ∀ {x y : Physical} (path : NativePath μ κ x y),x∈U.val → y∈U.val → path.trace ⊆ U.val := by
  obtain ⟨N,hN⟩ := exists_mem_core c.property
  let V : Set Physical := ((Subtype.val : Physical → ProductSpace) ⁻¹' core N) ∩ O
  have hV : IsOpen V := ((core_open N).preimage continuous_subtype_val).inter hO
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV c ⟨hN,hcO⟩
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have hclosed : closedBall c ε ⊆ V :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hstage : closedBall c ε ⊆ targetStage N := fun q hq => core_subset_stage N (hclosed hq).1
  have hcompact : IsCompact (closedBall c ε) :=
    (targetStage_compact N).of_isClosed_subset isClosed_closedBall hstage
  have hrc : 0 < c.val.1 1 := c.property
  have hρ : 0 < c.val.1 1/2 := half_pos hrc
  let K := (3+2/(c.val.1 1/2))+1
  have hK : 1 ≤ K := by
    have hd := div_nonneg (by norm_num : (0:ℝ)≤2) hρ.le
    dsimp [K]
    linarith
  have hCK : 3+2/(c.val.1 1/2) ≤ K := by dsimp [K]; linarith
  obtain ⟨r,hr,hrsmall,hnlevel⟩ := exists_null_level c K (min ε (c.val.1 1/6))
    (lt_min hε (by positivity))
  have hrε : r ≤ ε := (hrsmall.trans_le (min_le_left _ _)).le
  have hradius : 3*r < c.val.1 1/2 := by have hh := hrsmall.trans_le (min_le_right _ _); linarith
  let U := window c K r
  have hUo : IsOpen U := window_open c K r
  have hcU : c∈U := by simpa (config := {congrConsts := false}) [U,window,gauge] using hr
  have hcl : closure U ⊆ closedBall c ε := by
    apply closure_minimal
    · exact fun q hq => mem_closedBall.mpr ((window_controls c K r hK hq).1.le.trans hrε)
    · exact isClosed_closedBall
  have hfrontlevel : frontier U ⊆ {q | gauge c K q=r} := by
    have hle : closure U ⊆ {q | gauge c K q ≤ r} :=
      closure_minimal (fun q (hq : q∈U) =>
        show gauge c K q ≤ r from le_of_lt hq) (isClosed_le (gauge_continuous c K) continuous_const)
    intro q hq
    have hh : q∈closure U \ U := by simpa (config := {congrConsts := false}) only [hUo.frontier_eq] using hq
    exact le_antisymm (hle hh.1) (le_of_not_gt hh.2)
  have hnull : physicalVolume (frontier U)=0 := measure_mono_null hfrontlevel hnlevel
  refine ⟨⟨U,hUo.measurableSet,hnull⟩,hUo,hcU,hcompact.of_isClosed_subset isClosed_closure hcl,
    (fun q hq => (hclosed (hcl hq)).2),?_⟩
  exact fun path hx hy => window_all_paths μ κ hμ c K r hK hCK hradius path hx hy

/-! Literal original path/network/Boundary/Cut convention, now on the actual
FULL evaporating sampler. Paths are chosen ONCE before observation U. -/
def nativePair (μ κ : ℝ) (n : ℕ) (ij : Sample n × Sample n) : Prop :=
  ij.1 ≠ ij.2 ∧ NativeReach μ κ (site n ij.1).val (site n ij.2).val
def Channel (μ κ : ℝ) (n : ℕ) := {e : Sample n × Sample n // nativePair μ κ n e}
instance channel_fintype (μ κ : ℝ) (n : ℕ) : Fintype (Channel μ κ n) := by
  unfold Channel
  exact Fintype.ofFinite _

def chosenPath (μ κ : ℝ) (n : ℕ) (e : Channel μ κ n) :
    NativePath μ κ (site n e.val.1) (site n e.val.2) :=
  Classical.choice (native_path_exists μ κ e.property.2)
def channelTrace (μ κ : ℝ) (n : ℕ) (e : Channel μ κ n) : Set Physical := (chosenPath μ κ n e).trace
def channelWeight (μ κ : ℝ) (n : ℕ) (e : Channel μ κ n) : ℝ :=
  (weight n e.val.1).toReal*(weight n e.val.2).toReal
def retainedChannels (μ κ : ℝ) (n : ℕ) (U : Set Physical) : Finset (Channel μ κ n) :=
  Finset.univ.filter (fun e => channelTrace μ κ n e ⊆ U)
def retainedSites (n : ℕ) (U : Set Physical) : Finset (Sample n) :=
  Finset.univ.filter (fun i => site n i∈U)

theorem mem_retained (μ κ : ℝ) (n : ℕ) (U : Set Physical) (e : Channel μ κ n) :
    e∈retainedChannels μ κ n U ↔ channelTrace μ κ n e ⊆ U := by simp (config := {congrConsts := false}) [retainedChannels]
theorem mem_retained_site (n : ℕ) (U : Set Physical) (i : Sample n) :
    i∈retainedSites n U ↔ site n i∈U := by simp (config := {congrConsts := false}) [retainedSites]

theorem retained_channel_endpoints (μ κ : ℝ) (n : ℕ) (U : Set Physical) (e : Channel μ κ n)
    (he : e∈retainedChannels μ κ n U) : site n e.val.1∈U ∧ site n e.val.2∈U := by
  have htrace := (mem_retained μ κ n U e).mp he
  exact ⟨htrace (chosenPath μ κ n e).first_mem,htrace (chosenPath μ κ n e).last_mem⟩

theorem retained_iff_endpoints (μ κ : ℝ) (U : Set Physical)
    (hpaths : ∀ {x y : Physical} (path : NativePath μ κ x y),x∈U → y∈U → path.trace ⊆ U)
    (n : ℕ) (e : Channel μ κ n) :
    e∈retainedChannels μ κ n U ↔ site n e.val.1∈U ∧ site n e.val.2∈U := by
  constructor
  · exact retained_channel_endpoints μ κ n U e
  · intro he
    exact (mem_retained μ κ n U e).mpr (hpaths (chosenPath μ κ n e) he.1 he.2)

structure Boundary (n : ℕ) (U : Set Physical) where
  sources : Finset (Sample n)
  sinks : Finset (Sample n)
  sources_retained : sources ⊆ retainedSites n U
  sinks_retained : sinks ⊆ retainedSites n U
  separated : Disjoint sources sinks

def Cut {n : ℕ} {U : Set Physical} (b : Boundary n U) :=
  {C : Finset (Sample n) // C ⊆ retainedSites n U ∧ b.sources ⊆ C ∧ Disjoint C b.sinks}
instance cut_fintype {n : ℕ} {U : Set Physical} (b : Boundary n U) : Fintype (Cut b) := by
  unfold Cut
  exact Fintype.ofFinite _
def sourceCut {n : ℕ} {U : Set Physical} (b : Boundary n U) : Cut b :=
  ⟨b.sources,b.sources_retained,Subset.rfl,b.separated⟩
instance cut_nonempty {n : ℕ} {U : Set Physical} (b : Boundary n U) : Nonempty (Cut b) := ⟨sourceCut b⟩

def crossingChannels (μ κ : ℝ) (n : ℕ) (U : Set Physical) (C : Finset (Sample n)) : Finset (Channel μ κ n) :=
  (retainedChannels μ κ n U).filter (fun e => e.val.1∈C ∧ e.val.2∉C)
def capacity (μ κ : ℝ) (n : ℕ) (U : Set Physical) (C : Finset (Sample n)) : ℝ :=
  ∑ e∈crossingChannels μ κ n U C,channelWeight μ κ n e
def cutProfile (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) (c : Cut b) : ℝ :=
  capacity μ κ n U c.val
def minimumCut (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) : Cut b := argmin (cutProfile μ κ b)
def minimumValue (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) : ℝ :=
  cutProfile μ κ b (minimumCut μ κ b)

theorem minimum_lower_bound (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) (c : Cut b) :
    minimumValue μ κ b ≤ cutProfile μ κ b c := minimum_le _ c

def extendChannel (μ κ : ℝ) (n : ℕ) (f : Channel μ κ n → ℝ) (ij : Sample n × Sample n) : ℝ :=
  if h : nativePair μ κ n ij then f ⟨ij,h⟩ else 0
def originalKernel (μ κ : ℝ) (n : ℕ) (U : Set Physical) (i j : Sample n) : ℝ :=
  extendChannel μ κ n (fun e => if e∈retainedChannels μ κ n U then 1 else 0) (i,j)
def vertexWeight (n : ℕ) (i : Sample n) : ℝ := (weight n i).toReal
def cutVector {n : ℕ} {U : Set Physical} {b : Boundary n U} (c : Cut b) (i : Sample n) : ℝ := if i∈c.val then 1 else 0

theorem sum_extend_channel (μ κ : ℝ) (n : ℕ) (f : Channel μ κ n → ℝ) :
    (∑ i,∑ j,extendChannel μ κ n f (i,j))=∑ e,f e := by
  rw [← Fintype.sum_prod_type]
  calc
    (∑ ij,extendChannel μ κ n f ij)=∑ ij∈Finset.univ.filter (nativePair μ κ n),extendChannel μ κ n f ij := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ij hij
      by_cases h : nativePair μ κ n ij <;> simp (config := {congrConsts := false}) [extendChannel,h]
    _=∑ e : Channel μ κ n,extendChannel μ κ n f e.val := Finset.sum_subtype _ (by
      intro ij
      simp (config := {congrConsts := false}) only [Finset.mem_filter,Finset.mem_univ,true_and]) _
    _=∑ e,f e := by
      apply Finset.sum_congr rfl
      intro e he
      simp (config := {congrConsts := false}) [extendChannel,e.property]

theorem original_kernel_profile (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) (c : Cut b) :
    energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j) (cutVector c)=cutProfile μ κ b c := by
  let f : Channel μ κ n → ℝ := fun e => channelWeight μ κ n e *
    (if e∈retainedChannels μ κ n U then 1 else 0)*cutVector c e.val.1*(1-cutVector c e.val.2)
  have he : energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j) (cutVector c)=
      ∑ i,∑ j,extendChannel μ κ n f (i,j) := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : nativePair μ κ n (i,j) <;>
      simp (config := {congrConsts := false}) [originalKernel,extendChannel,h,f,channelWeight,vertexWeight]
  rw [he,sum_extend_channel]
  change (∑ e,f e)=∑ e∈crossingChannels μ κ n U c.val,channelWeight μ κ n e
  rw [crossingChannels,Finset.sum_filter]
  have hfilter : retainedChannels μ κ n U=Finset.univ.filter (fun e => e∈retainedChannels μ κ n U) := by ext e; simp (config := {congrConsts := false})
  rw [hfilter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hr : e∈retainedChannels μ κ n U <;> by_cases hi : e.val.1∈c.val <;>
    by_cases hj : e.val.2∈c.val <;> simp (config := {congrConsts := false}) [f,cutVector,hr,hi,hj]

theorem original_kernel_diagonal (μ κ : ℝ) (n : ℕ) (U : Set Physical) (i : Sample n) :
    originalKernel μ κ n U i i=0 := by simp (config := {congrConsts := false}) [originalKernel,extendChannel,nativePair]

def networkBlockBoundary {n : ℕ} {U : Set Physical} (b : Boundary n U) : BlockBoundary (B:=Sample n) :=
  ⟨b.sources,b.sinks,b.separated⟩

theorem originalKernel_zero_outside (μ κ : ℝ) (n : ℕ) (U : Set Physical) (i j : Sample n)
    (h : i∉retainedSites n U ∨ j∉retainedSites n U) : originalKernel μ κ n U i j=0 := by
  unfold originalKernel extendChannel
  by_cases hp : nativePair μ κ n (i,j)
  · rw [dif_pos hp]
    have hn : (⟨(i,j),hp⟩ : Channel μ κ n) ∉ retainedChannels μ κ n U := by
      intro hr
      have he := retained_channel_endpoints μ κ n U ⟨(i,j),hp⟩ hr
      rcases h with h | h
      · exact h ((mem_retained_site n U i).mpr he.1)
      · exact h ((mem_retained_site n U j).mpr he.2)
    dsimp only
    rw [if_neg hn]
  · rw [dif_neg hp]

def stripBlockCut {n : ℕ} {U : Set Physical} (b : Boundary n U) (q : BlockCut (networkBlockBoundary b)) : Cut b := by
  refine ⟨Finset.univ.filter (fun i => i∈retainedSites n U ∧ q.val i=true),?_,?_,?_⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2.1
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.sources_retained hi,q.property.1 i hi⟩
  · apply Finset.disjoint_left.mpr
    intro i hi ht
    have hh := (Finset.mem_filter.mp hi).2.2
    rw [q.property.2 i ht] at hh
    cases hh

def blockCutOfOriginal {n : ℕ} {U : Set Physical} (b : Boundary n U) (c : Cut b) : BlockCut (networkBlockBoundary b) := by
  refine ⟨fun i => decide (i∈c.val),?_,?_⟩
  · exact fun i hi => by simp (config := {congrConsts := false}) [c.property.2.1 hi]
  · intro i hi
    have hn : i∉c.val := fun hc => Finset.disjoint_left.mp c.property.2.2 hc hi
    simp (config := {congrConsts := false}) [hn]

theorem stripBlockCut_profile (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U)
    (q : BlockCut (networkBlockBoundary b)) :
    cutProfile μ κ b (stripBlockCut b q)=
      energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j) (bit q.val) := by
  rw [← original_kernel_profile]
  unfold energy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  by_cases hi : i∈retainedSites n U <;> by_cases hj : j∈retainedSites n U
  · simp (config := {congrConsts := false}) [cutVector,stripBlockCut,bit,hi,hj]
  · rw [originalKernel_zero_outside μ κ n U i j (Or.inr hj)]; ring
  · rw [originalKernel_zero_outside μ κ n U i j (Or.inl hi)]; ring
  · rw [originalKernel_zero_outside μ κ n U i j (Or.inl hi)]; ring

theorem blockCutOfOriginal_profile (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) (c : Cut b) :
    energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j)
      (bit (blockCutOfOriginal b c).val)=cutProfile μ κ b c := by
  rw [← original_kernel_profile]
  congr 1
  funext i
  simp (config := {congrConsts := false}) [bit,blockCutOfOriginal,cutVector]

theorem network_finiteCellValue_eq (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) :
    finiteCellValue physicalVolume (nativeCell n) (networkBlockBoundary b) (originalKernel μ κ n U)=minimumValue μ κ b := by
  unfold finiteCellValue
  simp (config := {congrConsts := false}) only [measureReal_def,nativeCell_mass]
  change minimum (fun q : BlockCut (networkBlockBoundary b) =>
    energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j)
      (bit q.val))=minimumValue μ κ b
  apply le_antisymm
  · have hh := minimum_le (fun q : BlockCut (networkBlockBoundary b) =>
      energy (fun i j => vertexWeight n i*vertexWeight n j*originalKernel μ κ n U i j) (bit q.val))
      (blockCutOfOriginal b (minimumCut μ κ b))
    rw [blockCutOfOriginal_profile] at hh
    exact hh
  · apply le_minimum
    intro q
    rw [← stripBlockCut_profile μ κ b q]
    exact minimum_lower_bound μ κ b _

/-- Accepted exact finite-block rounding descends over ALL measurable cuts,
not just rectangles; zero cells and isolated outside-U labels are retained. -/
theorem original_network_step_infimum_eq (μ κ : ℝ) {n : ℕ} {U : Set Physical} (b : Boundary n U) :
    continuumMinimum physicalVolume (stepKernel (nativeCell n) (originalKernel μ κ n U))
      (cellBoundary (nativeCell n) (nativeCell_measurable n) (nativeCell_disjoint n) (networkBlockBoundary b))=
      minimumValue μ κ b := by
  rw [stepKernel_continuumMinimum_eq physicalVolume (nativeCell n) (nativeCell_measurable n)
    (fun i => by rw [nativeCell_mass]; exact weight_lt_top n i) (nativeCell_disjoint n)
    (networkBlockBoundary b) (originalKernel μ κ n U) (original_kernel_diagonal μ κ n U)]
  exact network_finiteCellValue_eq μ κ b

/-! Exact original finite-network → SAME whole-cell sampled kernel adapter.
All-path retention is used only here, and is earned by the window basis. -/
theorem originalKernel_endpoint_formula (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (U : Set Physical)
    (hret : ∀ e : Channel μ κ n,e∈retainedChannels μ κ n U ↔ site n e.val.1∈U ∧ site n e.val.2∈U)
    (i j : Sample n) : originalKernel μ κ n U i j=
      if selectedPair μ κ hμ true n U U (i,j) then 1 else 0 := by
  unfold originalKernel extendChannel
  by_cases h : nativePair μ κ n (i,j)
  · rw [dif_pos h]
    have ho := (sample_order_return μ κ hμ n i j).mpr h.2
    simp (config := {congrConsts := false}) only [hret ⟨(i,j),h⟩]
    have hsel : selectedPair μ κ hμ true n U U (i,j) ↔ site n i∈U ∧ site n j∈U := by
      constructor
      · exact fun hs => ⟨hs.1,hs.2.1⟩
      · exact fun hs => ⟨hs.1,hs.2,ho,fun _ => h.1⟩
    simp (config := {congrConsts := false}) only [hsel]
  · rw [dif_neg h]
    have hn : ¬selectedPair μ κ hμ true n U U (i,j) := by
      intro hs
      exact h ⟨hs.2.2.2 rfl,(sample_order_return μ κ hμ n i j).mp hs.2.2.1⟩
    simp (config := {congrConsts := false}) only [if_neg hn]

theorem networkStep_eq_distinctSampleKernel (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (U : Set Physical)
    (hret : ∀ e : Channel μ κ n,e∈retainedChannels μ κ n U ↔ site n e.val.1∈U ∧ site n e.val.2∈U) :
    stepKernel (nativeCell n) (originalKernel μ κ n U)=sampleKernel μ κ hμ true n U U := by
  funext z
  by_cases hx : z.1∈targetStage n
  · by_cases hy : z.2∈targetStage n
    · let i := label n ⟨z.1,hx⟩
      let j := label n ⟨z.2,hy⟩
      have hi : z.1∈nativeCell n i := nativeCell_label n z.1 hx
      have hj : z.2∈nativeCell n j := nativeCell_label n z.2 hy
      rw [stepKernel_on_cells (nativeCell n) (nativeCell_disjoint n) (originalKernel μ κ n U) i j z hi hj,
        originalKernel_endpoint_formula μ κ hμ n U hret i j]
      have he := wholeCellSet_on_cells μ κ hμ true n U U (i,j) (z:=z) ⟨hi,hj⟩
      by_cases hs : selectedPair μ κ hμ true n U U (i,j) <;>
        simp (config := {congrConsts := false}) [sampleKernel,he,hs]
    · have hz : z∉wholeCellSet μ κ hμ true n U U :=
        fun h => hy (wholeCellSet_subset_stage μ κ hμ true n U U h).2
      rw [stepKernel_zero_of_no_second (nativeCell n) (originalKernel μ κ n U) z
        (fun j hj => hy (C2EvaporatingNativeKernelReturn.nativeCell_subset_stage n j hj))]
      simp (config := {congrConsts := false}) [sampleKernel,hz]
  · have hz : z∉wholeCellSet μ κ hμ true n U U :=
      fun h => hx (wholeCellSet_subset_stage μ κ hμ true n U U h).1
    rw [stepKernel_zero_of_no_first (nativeCell n) (originalKernel μ κ n U) z
      (fun i hi => hx (C2EvaporatingNativeKernelReturn.nativeCell_subset_stage n i hi))]
    simp (config := {congrConsts := false}) [sampleKernel,hz]

def nativeBoundaryData (S T : Region) (hST : Disjoint S.val T.val) : BoundaryData (X:=Physical) :=
  ⟨S.val,T.val,S.property.1,T.property.1,hST⟩

theorem selectedCells_disjoint (n : ℕ) (S T : Set Physical) (hST : Disjoint S T) :
    Disjoint (selectedCells n S) (selectedCells n T) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hxi⟩ := (mem_selectedCells n S x).mp hx
  obtain ⟨j,hj,hxj⟩ := (mem_selectedCells n T x).mp hy
  have he := nativeCell_unique n hxi hxj
  exact Set.disjoint_left.mp hST hi (he.symm ▸ hj)

def selectedBoundaryData (n : ℕ) (S T : Region) (hST : Disjoint S.val T.val) : BoundaryData (X:=Physical) :=
  ⟨selectedCells n S.val,selectedCells n T.val,selectedCells_measurable n S.val,
    selectedCells_measurable n T.val,selectedCells_disjoint n S.val T.val hST⟩

def windowBoundary (n : ℕ) (U : Set Physical) (S T : Region)
    (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val) : Boundary n U where
  sources := retainedSites n S.val
  sinks := retainedSites n T.val
  sources_retained := fun i hi => (mem_retained_site n U i).mpr (hSU ((mem_retained_site n S.val i).mp hi))
  sinks_retained := fun i hi => (mem_retained_site n U i).mpr (hTU ((mem_retained_site n T.val i).mp hi))
  separated := Finset.disjoint_left.mpr (fun i hi ht => Set.disjoint_left.mp hST
    ((mem_retained_site n S.val i).mp hi) ((mem_retained_site n T.val i).mp ht))

theorem network_selected_cell_union (n : ℕ) (R : Set Physical) :
    (⋃ i∈retainedSites n R,nativeCell n i)=selectedCells n R := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact (mem_selectedCells n R x).mpr ⟨i,(mem_retained_site n R i).mp hi,hxi⟩
  · intro hx
    obtain ⟨i,hi,hxi⟩ := (mem_selectedCells n R x).mp hx
    exact mem_iUnion₂.mpr ⟨i,(mem_retained_site n R i).mpr hi,hxi⟩

theorem window_cellBoundary_eq (n : ℕ) (U : Set Physical) (S T : Region)
    (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val) :
    cellBoundary (nativeCell n) (nativeCell_measurable n) (nativeCell_disjoint n)
      (networkBlockBoundary (windowBoundary n U S T hSU hTU hST))=selectedBoundaryData n S T hST := by
  apply BoundaryData.ext_sets
  · exact network_selected_cell_union n S.val
  · exact network_selected_cell_union n T.val

/-- ALL original cut candidates, exact retained-trace convention and full
original weights return to the SAME distinct whole-cell kernel infimum. -/
theorem original_minimum_eq_distinct_continuum (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ)
    (U : Set Physical) (S T : Region) (hSU : S.val ⊆ U) (hTU : T.val ⊆ U) (hST : Disjoint S.val T.val)
    (hret : ∀ e : Channel μ κ n,e∈retainedChannels μ κ n U ↔ site n e.val.1∈U ∧ site n e.val.2∈U) :
    minimumValue μ κ (windowBoundary n U S T hSU hTU hST)=
      continuumMinimum physicalVolume (sampleKernel μ κ hμ true n U U) (selectedBoundaryData n S T hST) := by
  rw [← original_network_step_infimum_eq μ κ (windowBoundary n U S T hSU hTU hST),
    networkStep_eq_distinctSampleKernel μ κ hμ n U hret,
    window_cellBoundary_eq n U S T hSU hTU hST]

/-! Actual source/sink selector tail; no selector convergence premise. -/
theorem selectedCells_on_cell (n : ℕ) (R : Set Physical) (i : Sample n) {x : Physical}
    (hx : x∈nativeCell n i) : x∈selectedCells n R ↔ site n i∈R := by
  constructor
  · intro h
    obtain ⟨j,hj,hxj⟩ := (mem_selectedCells n R x).mp h
    exact (nativeCell_unique n hxj hx) ▸ hj
  · exact fun hi => (mem_selectedCells n R x).mpr ⟨i,hi,hx⟩

theorem selectedCells_eventually (R : Set Physical) (x : Physical) (hx : x∉frontier R) :
    ∀ᶠ n in atTop,(x∈selectedCells n R ↔ x∈R) := by
  have hi : x∈interior R ∪ interior Rᶜ := by rw [← compl_frontier_eq_union_interior]; exact hx
  have hball : ∃ r : ℝ,0 < r ∧ ∀ y,dist y x < r → (y∈R ↔ x∈R) := by
    rcases hi with hi | hi
    · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
      exact ⟨r,hr,fun y hy => ⟨fun _ => interior_subset hi,fun _ => interior_subset (hb hy)⟩⟩
    · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
      have hxn : x∉R := interior_subset hi
      exact ⟨r,hr,fun y hy => ⟨fun h => (interior_subset (hb hy) h).elim,fun h => (hxn h).elim⟩⟩
  obtain ⟨r,hr,hb⟩ := hball
  have hm : ∀ᶠ n in atTop,mesh n/2 < r := by
    have ht : Tendsto (fun n => mesh n/2) atTop (𝓝 (0:ℝ)) := by
      simpa (config := {congrConsts := false}) only [zero_div] using mesh_tendsto_zero.div_const 2
    exact ht.eventually (Iio_mem_nhds hr)
  filter_upwards [eventually_mem_targetStage x,hm] with n hn hmesh
  rw [selectedCells_on_cell n R (label n ⟨x,hn⟩) (nativeCell_label n x hn)]
  exact hb _ (by rw [dist_comm]; exact (quantizedPoint_close n ⟨x,hn⟩).trans hmesh)

theorem native_selector_return (S T : Region) (hST : Disjoint S.val T.val) :
    ∀ᵐ x ∂physicalVolume,∀ᶠ n in atTop,
      (x∈(selectedBoundaryData n S T hST).sources ↔ x∈(nativeBoundaryData S T hST).sources) ∧
      (x∈(selectedBoundaryData n S T hST).sinks ↔ x∈(nativeBoundaryData S T hST).sinks) := by
  have hS : ∀ᵐ x ∂physicalVolume,x∉frontier S.val := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,Set.setOf_mem_eq] using S.property.2
  have hT : ∀ᵐ x ∂physicalVolume,x∉frontier T.val := by
    simpa (config := {congrConsts := false}) only [ae_iff,not_not,Set.setOf_mem_eq] using T.property.2
  filter_upwards [hS,hT] with x hxS hxT
  filter_upwards [selectedCells_eventually S.val x hxS,selectedCells_eventually T.val x hxT] with n hnS hnT
  exact ⟨hnS,hnT⟩

/-- Actual applicability of accepted measurable-cut infimum stability:
P5983 earns kernel L1; this file earns the independent selector strip tail. -/
theorem native_distinct_continuum_infimum_tendsto (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (U S T : Region) (hU : IsCompact (closure U.val)) (hST : Disjoint S.val T.val) :
    Tendsto (fun n => continuumMinimum physicalVolume (sampleKernel μ κ hμ true n U.val U.val)
      (selectedBoundaryData n S T hST)) atTop
      (𝓝 (continuumMinimum physicalVolume (targetKernel μ κ U.val U.val) (nativeBoundaryData S T hST))) := by
  apply continuumMinimum_tendsto_of_L1_and_selectors physicalVolume
    (fun n => sampleKernel μ κ hμ true n U.val U.val) (targetKernel μ κ U.val U.val)
    (fun n => sampleKernel_integrable μ κ hμ true n U.val U.val)
    (targetKernel_integrable μ κ hμ hκ U.val U.val U.property.1 U.property.1 hU hU)
    (fun n => selectedBoundaryData n S T hST) (nativeBoundaryData S T hST)
  · exact distinct_windowed_kernel_L1 μ κ hμ hκ U.val U.val
      U.property.1 U.property.1 U.property.2 U.property.2 hU hU
  · exact native_selector_return S T hST

/-- FULL ORIGINAL minimumValue return, not a forced-rectangle lower bound.
All lawful measurable cuts are admitted on the right. Only the literal path
retention condition appears here; the final basis theorem EARNS it. -/
theorem original_full_minimum_tendsto_for_window (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (U S T : Region) (hU : IsCompact (closure U.val))
    (hSU : S.val ⊆ U.val) (hTU : T.val ⊆ U.val) (hST : Disjoint S.val T.val)
    (hpaths : ∀ {x y : Physical} (path : NativePath μ κ x y),x∈U.val → y∈U.val → path.trace ⊆ U.val) :
    Tendsto (fun n => minimumValue μ κ (windowBoundary n U.val S T hSU hTU hST)) atTop
      (𝓝 (continuumMinimum physicalVolume (targetKernel μ κ U.val U.val) (nativeBoundaryData S T hST))) := by
  have heq (n : ℕ) := original_minimum_eq_distinct_continuum μ κ hμ n U.val S T hSU hTU hST
    (retained_iff_endpoints μ κ U.val hpaths n)
  simp_rw (config := {congrConsts := false}) [heq]
  exact native_distinct_continuum_infimum_tendsto μ κ hμ hκ U S T hU hST

/-- PRIMARY actual evaporating endpoint. EVERY physical point and prescribed
open neighborhood earn U BEFORE all stages, with compact closure, native-null
frontier and ALL ORIGINAL native finite paths retained. For EVERY disjoint
actual source/sink Region S,T contained in U, the SAME original chosen-path
network's full finite minimumValue converges to the literal global NativeReach
kernel infimum over ALL measurable lawful cuts, with volume-squared units.
No uniform stage in points/windows, ambient reflection, global finite mass,
quantum return, area/entropy coefficient or original139 promotion is claimed. -/
theorem original_full_continuum_minimum_basis (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (c : Physical) (O : Set Physical) (hO : IsOpen O) (hcO : c∈O) :
    ∃ U : Region,IsOpen U.val ∧ c∈U.val ∧ IsCompact (closure U.val) ∧ closure U.val ⊆ O ∧
      (∀ {x y : Physical} (path : NativePath μ κ x y),x∈U.val → y∈U.val → path.trace ⊆ U.val) ∧
      (∀ n : ℕ,∀ e : Channel μ κ n,e∈retainedChannels μ κ n U.val ↔ site n e.val.1∈U.val ∧ site n e.val.2∈U.val) ∧
      ∀ (S T : Region) (hSU : S.val ⊆ U.val) (hTU : T.val ⊆ U.val) (hST : Disjoint S.val T.val),
        Tendsto (fun n => minimumValue μ κ (windowBoundary n U.val S T hSU hTU hST)) atTop
          (𝓝 (continuumMinimum physicalVolume (targetKernel μ κ U.val U.val) (nativeBoundaryData S T hST))) := by
  obtain ⟨U,hUo,hcU,hU,hsub,hpaths⟩ := native_causal_window_basis μ κ hμ c O hO hcO
  refine ⟨U,hUo,hcU,hU,hsub,hpaths,retained_iff_endpoints μ κ U.val hpaths,?_⟩
  exact fun S T hSU hTU hST => original_full_minimum_tendsto_for_window μ κ hμ hκ U S T hU hSU hTU hST hpaths

end SixBirdsQGGR.Continuum.C2EvaporatingFullMinimum
end
