import SixBirdsQGGR.Continuum.EvaporatingNativeSampling
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
P5963 / original V2.C2.FAMILY genuinely evaporating subtarget and CONSUMPTION.
SOURCE ONLY. ROOT owns all compiler/provider/axiom checks and acceptance.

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

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeProfileReturn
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
    fin_cases i <;> simp (config := {congrConsts := false}) [radialLine,angles] <;> ring
  · rfl

theorem radialLine_smooth (v r s : ℝ) (p : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ∞ (radialLine v r s p) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => angles v r+t • angles 1 s) := by fun_prop
  exact h.contMDiff.prodMk contMDiff_const

/-- True native mfderiv, including both ends of each closed interval. -/
theorem radialLine_actual_velocity (v r s : ℝ) (p : Sphere) (t : ℝ) :
    actualProductTangentEquiv (radialLine v r s p t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (radialLine v r s p) t 1)=(angles 1 s,0) := by
  have hr : HasDerivAt (fun q : ℝ => angles v r+q • angles 1 s) (angles 1 s) t := by
    simpa (config := {congrConsts := false}) only [zero_add,one_smul] using
      (hasDerivAt_const t (angles v r)).add ((hasDerivAt_id t).smul_const (angles 1 s))
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) p) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight (angles 1 s))
      (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (radialLine v r s p) t=D :=
    (hr.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const p t)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1 : ℝ) • angles 1 s=angles 1 s
    exact one_smul _ _
  · change manifoldTangentEquiv p 0=0
    exact map_zero _

/-- Reverse strict half of the actual-order threshold. Continuity earns a
positive radius/time interval; every subinterval is a genuine retained native
C1 future arc. This is not an assumed push-up or a target-label input. -/
theorem strict_radial_reach (μ κ v r s : ℝ) (p : Sphere) (hr : 0 < r)
    (hs : s < physicalLapse μ κ (angles v r,p)/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      NativeReach μ κ (angles v r,p) (angles (v+t) (r+s*t),p) := by
  have hrcont : Continuous (fun t : ℝ => (radialLine v r s p t).1 1) := by
    dsimp only [radialLine]
    fun_prop
  have hfcont : ContinuousAt (fun t : ℝ => physicalLapse μ κ (radialLine v r s p t)) 0 := by
    unfold physicalLapse mass
    fun_prop (disch := simpa (config := {congrConsts := false}) [radialLine,angles] using hr.ne')
  have hzero : radialLine v r s p 0=(angles v r,p) := by simp (config := {congrConsts := false}) [radialLine]
  have hrzero : 0 < (radialLine v r s p (0 : ℝ)).1 1 := by
    rw [hzero]
    exact hr
  have hfzero : 2*s < physicalLapse μ κ (radialLine v r s p (0 : ℝ)) := by
    rw [hzero]
    linarith
  have hrad : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (radialLine v r s p t).1 1 :=
    hrcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hrzero)
  have hlapse : ∀ᶠ t in 𝓝 (0 : ℝ), 2*s < physicalLapse μ κ (radialLine v r s p t) :=
    hfcont.preimage_mem_nhds (Ioi_mem_nhds hfzero)
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < (radialLine v r s p t).1 1 ∧ 2*s < physicalLapse μ κ (radialLine v r s p t) :=
    hrad.and hlapse
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hgood
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hg : ∀ t ∈ Icc (0 : ℝ) δ,
      0 < (radialLine v r s p t).1 1 ∧ 2*s < physicalLapse μ κ (radialLine v r s p t) := by
    intro t ht
    apply hball
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [δ]; linarith)
  let arc : NativeArc μ κ 0 δ :=
    { curve := radialLine v r s p
      regular := fun t ht => (radialLine_smooth v r s p).contMDiffAt.of_le (by simp)
      positive := fun t ht => (hg t ht).1
      future := by
        intro t ht
        change physicalFuture μ κ (radialLine v r s p t)
          (actualProductTangentEquiv (radialLine v r s p t)
            (mfderiv 𝓘(ℝ,ℝ) ProductModel (radialLine v r s p) t 1))
        rw [radialLine_actual_velocity]
        constructor
        · have hh := (hg t ht).2
          simp (config := {congrConsts := false}) [physicalMetric,angles,C2GlobalSphere.round]
          nlinarith
        · rw [physical_orientation_pairing]
          have hh := (hg t ht).2
          simp (config := {congrConsts := false}) [angles]
          linarith }
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  refine Relation.ReflTransGen.single ⟨0,t,ht.le,
    arc.restrict 0 t (fun q hq => ⟨hq.1,hq.2.trans htδ⟩),?_,?_⟩
  · exact hzero
  · exact radialLine_coordinates v r s p t

/-- Forward strict exclusion half, using the GLOBAL NativeReach bound, so
an endpoint cannot become reachable by a remote angular/radial detour. -/
theorem strict_radial_no_reach (μ κ v r s : ℝ) (p : Sphere)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r)
    (hs : physicalLapse μ κ (angles v r,p)/2 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ¬NativeReach μ κ (angles v r,p) (angles (v+t) (r+s*t),p) := by
  let F : ℝ → ℝ := fun t => (1-2*mass μ κ (v+t)/(r+t/2))/2
  have hF : ContinuousAt F 0 := by
    dsimp [F,mass]
    fun_prop (disch := simpa (config := {congrConsts := false}) using hr.ne')
  have hFs : F 0 < s := by simpa (config := {congrConsts := false}) [F,physicalLapse,angles] using hs
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),F t < s := hF.preimage_mem_nhds (isOpen_Iio.mem_nhds hFs)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε/2,by positivity,?_⟩
  intro t ht htε hreach
  have hFt : F t < s := hball (by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    linarith)
  have hupper := native_causal_secant_upper hμ hκ
    (show 0 < (angles v r,p).1 1 from hr) hreach
  have hh : s*t ≤ F t*t := by simpa (config := {congrConsts := false}) [angles,F] using hupper
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hFt ht)) hh

/-- Decoder domain is defined ONLY from actual NativeReach and the fixed
physical radial embedding. No metric/mass samples occur in this definition. -/
def radialAdmissibleSlopes (μ κ v r : ℝ) (p : Sphere) : Set ℝ :=
  {s | ∃ δ : ℝ,0 < δ ∧ ∀ t : ℝ,0 < t → t ≤ δ →
    NativeReach μ κ (angles v r,p) (angles (v+t) (r+s*t),p)}

/-- Exact original-domain continuous radial-order decoder. The null slope's
own membership is immaterial; strict lower/upper halves determine the LUB. -/
theorem native_radial_slope_lub (μ κ v r : ℝ) (p : Sphere)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r) :
    IsLUB (radialAdmissibleSlopes μ κ v r p) (physicalLapse μ κ (angles v r,p)/2) := by
  constructor
  · intro s hs
    by_contra hn
    have hgt : physicalLapse μ κ (angles v r,p)/2 < s := lt_of_not_ge hn
    obtain ⟨δ,hδ,hy⟩ := hs
    obtain ⟨ε,hε,hnoreach⟩ := strict_radial_no_reach μ κ v r s p hμ hκ hr hgt
    let t := min δ ε/2
    have ht : 0 < t := by dsimp [t]; positivity
    have htδ : t ≤ δ := by dsimp [t]; linarith [min_le_left δ ε]
    have htε : t ≤ ε := by dsimp [t]; linarith [min_le_right δ ε]
    exact hnoreach t ht htε (hy t ht htδ)
  · intro b hb
    by_contra hn
    have hlt : b < physicalLapse μ κ (angles v r,p)/2 := lt_of_not_ge hn
    let s := (b+physicalLapse μ κ (angles v r,p)/2)/2
    have hs : s < physicalLapse μ κ (angles v r,p)/2 := by dsimp [s]; linarith
    have hmem : s ∈ radialAdmissibleSlopes μ κ v r p := strict_radial_reach μ κ v r s p hr hs
    have hsb := hb hmem
    dsimp [s] at hsb
    linarith

def nativeLapseDecoder (μ κ v r : ℝ) (p : Sphere) : ℝ :=
  2*sSup (radialAdmissibleSlopes μ κ v r p)

/-- The decoder definition uses only native causal comparisons/radial
embedding. Its equality to the target lapse is DERIVED, never an input. -/
theorem native_lapse_decoder_return (μ κ v r : ℝ) (p : Sphere)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r) :
    nativeLapseDecoder μ κ v r p=physicalLapse μ κ (angles v r,p) := by
  have hne : (radialAdmissibleSlopes μ κ v r p).Nonempty :=
    ⟨physicalLapse μ κ (angles v r,p)/2-1,
      strict_radial_reach μ κ v r _ p hr (by linarith)⟩
  unfold nativeLapseDecoder
  rw [(native_radial_slope_lub μ κ v r p hμ hκ hr).csSup_eq hne]
  ring

def nativeMassDecoder (μ κ v r : ℝ) (p : Sphere) : ℝ :=
  r/2*(1-nativeLapseDecoder μ κ v r p)

/-- Native areal radius is the fixed physical embedding/volume coordinate.
Its combination with the earned causal lapse returns actual time-varying m. -/
theorem native_mass_decoder_return (μ κ v r : ℝ) (p : Sphere)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r) :
    nativeMassDecoder μ κ v r p=mass μ κ v := by
  rw [nativeMassDecoder,native_lapse_decoder_return μ κ v r p hμ hκ hr]
  change r/2*(1-(1-2*mass μ κ v/r))=mass μ κ v
  field_simp [hr.ne']
  ring

theorem native_mass_decoder_derivative (μ κ v r : ℝ) (p : Sphere)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r) :
    HasDerivAt (fun t => nativeMassDecoder μ κ t r p) (-κ*mass μ κ v) v := by
  have he : (fun t => nativeMassDecoder μ κ t r p)=mass μ κ :=
    funext (fun t => native_mass_decoder_return μ κ t r p hμ hκ hr)
  rw [he]
  exact mass_hasDerivAt μ κ v

abbrev Profile := Fin 4 → ℝ

/-- All entries live on the SAME 4D spacetime, not frozen-time spacetimes.
0=g_vv, 1=round-sphere radial factor, 2=mass, 3=advanced-time mass derivative. -/
def vrProfile (μ κ : ℝ) (z : E2) : Profile :=
  ![-(1-2*mass μ κ (z 0)/(z 1)),(z 1)^2,mass μ κ (z 0),-κ*mass μ κ (z 0)]

def targetProfile (μ κ : ℝ) (x : Physical) : Profile := vrProfile μ κ x.val.1

theorem vrStage_positive (N : ℕ) {z : E2} (hz : z ∈ vrStage N) : 0 < z 1 :=
  (one_div_pos.mpr (bound_pos N)).trans_le hz.2

theorem vrStage_convex (N : ℕ) : Convex ℝ (vrStage N) := by
  have hbox : Convex ℝ (vrBox N) := by
    have he : vrBox N = ⋂ i : Fin 2,(angleProj i) ⁻¹' Icc (-bound N) (bound N) := by
      ext z
      simp (config := {congrConsts := false}) only [vrBox,mem_setOf_eq,mem_iInter,mem_preimage,mem_Icc,angleProj]
      exact forall_congr' (fun i => abs_le)
    rw [he]
    exact convex_iInter (fun i => (convex_Icc _ _).linear_preimage (angleProj i).toLinearMap)
  exact hbox.inter ((convex_Ici (1/bound N)).linear_preimage (angleProj 1).toLinearMap)

/-- Smoothness is proved for these actual exponential/radial coefficients,
including the genuine mass derivative. No regularity interface is supplied. -/
theorem vrProfile_smooth_on_stage (μ κ : ℝ) (N : ℕ) :
    ContDiffOn ℝ ∞ (vrProfile μ κ) (vrStage N) := by
  intro z hz
  have hr := vrStage_positive N hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [vrProfile,mass] <;>
    fun_prop (disch := exact ne_of_gt hr)

/-- A compact constant is EARNED from the actual finite-dimensional C1
formula and convex compact native stage, before any late-stage/epsilon choice. -/
theorem vrProfile_stage_lipschitz (μ κ : ℝ) (N : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (vrProfile μ κ) (vrStage N) :=
  (vrProfile_smooth_on_stage μ κ N).exists_lipschitzOnWith (by simp)
    (vrStage_convex N) (vrStage_compact N)

def nativeCell (n : ℕ) (i : Sample n) : Set Physical := Subtype.val '' cell n i

theorem nativeCell_mass (n : ℕ) (i : Sample n) : physicalVolume (nativeCell n i)=weight n i :=
  (weight_actual n i).symm

theorem nativeCell_site_distance (n : ℕ) (i : Sample n) {x : Physical}
    (hx : x ∈ nativeCell n i) : dist x (site n i) < mesh n/2 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he : raw n y=i.val := hy
  have hclose := quantizedPoint_close n y
  change dist y.val (raw n y).val < mesh n/2 at hclose
  simpa (config := {congrConsts := false}) only [he] using hclose

theorem vr_distance_le (x y : Physical) : dist x.val.1 y.val.1 ≤ dist x y :=
  le_max_left _ _

def finiteProfile (μ κ : ℝ) (n : ℕ) (i : Sample n) : Profile := targetProfile μ κ (site n i)

/-- Exact finite scalar labels on the original sites; original null-weight
labels are retained. The outside-stage value only totalizes the interpolation. -/
def sampledProfile (μ κ : ℝ) (n : ℕ) (x : Physical) : Profile :=
  if hx : x ∈ targetStage n then finiteProfile μ κ n (label n ⟨x,hx⟩) else 0

/-- Fixed compact applicability estimate for actual WHOLE original cells.
The compact set K need not be a coordinate box and may include either pole.
L and the comparison stage are earned before the eventual stage assertion. -/
theorem compact_cell_profile_estimate (μ κ : ℝ) (K : Set Physical) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ L : ℝ≥0, K ⊆ targetStage N ∧
      ∀ᶠ n in atTop, ∀ i : Sample n, ∀ x ∈ K, x ∈ nativeCell n i →
        site n i ∈ targetStage N ∧
        ‖finiteProfile μ κ n i-targetProfile μ κ x‖ ≤ (L : ℝ)*(mesh n/2) := by
  obtain ⟨M,hM⟩ := targetStage_cofinal hK
  let N := M+1
  let U : Set Physical := Subtype.val ⁻¹' interior (stage N)
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hKU : K ⊆ U := fun x hx => stage_subset_interior_succ M (hM hx)
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨L,hL⟩ := vrProfile_stage_lipschitz μ κ N
  have hKN : K ⊆ targetStage N := by
    intro x hx
    change x.val ∈ stage N
    exact interior_subset (show x.val ∈ interior (stage N) from hKU hx)
  refine ⟨N,L,hKN,?_⟩
  have hm : ∀ᶠ n in atTop, mesh n/2 < δ := by
    have ht := mesh_tendsto_zero.div_const (2 : ℝ)
    exact (show Tendsto (fun n => mesh n/2) atTop (𝓝 (0 : ℝ)) by
      simpa (config := {congrConsts := false}) only [zero_div] using ht).eventually (gt_mem_nhds hδ)
  filter_upwards [hm] with n hn
  intro i x hx hcell
  have hsite : site n i ∈ targetStage N := by
    change (site n i).val ∈ stage N
    apply interior_subset (hthick ?_)
    exact mem_thickening_iff.mpr ⟨x,hx,by
      rw [dist_comm]
      exact (nativeCell_site_distance n i hcell).trans hn⟩
  refine ⟨hsite,?_⟩
  have hs : (site n i).val.1 ∈ vrStage N := hsite.1
  have hxN : x.val.1 ∈ vrStage N := (hKN hx).1
  calc
    ‖finiteProfile μ κ n i-targetProfile μ κ x‖ ≤
        (L : ℝ)*dist (site n i).val.1 x.val.1 := by
      simpa (config := {congrConsts := false}) only [finiteProfile,targetProfile,dist_eq_norm] using
        hL.dist_le_mul _ hs _ hxN
    _ ≤ (L : ℝ)*dist (site n i) x :=
      mul_le_mul_of_nonneg_left (vr_distance_le _ _) L.coe_nonneg
    _ ≤ (L : ℝ)*(mesh n/2) := by
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      rw [dist_comm]
      exact (nativeCell_site_distance n i hcell).le

theorem sampledProfile_on_stage (μ κ : ℝ) (n : ℕ) (x : Physical)
    (hx : x ∈ targetStage n) :
    sampledProfile μ κ n x=finiteProfile μ κ n (label n ⟨x,hx⟩) := by
  simp (config := {congrConsts := false}) only [sampledProfile,dif_pos hx]

/-- Actual compact-uniform convergence of the four dynamic fields on the
literal original mesh, with no fixed-time slicing or input limit record. -/
theorem native_profile_compact_uniform (μ κ : ℝ) (K : Set Physical) (hK : IsCompact K) :
    TendstoUniformlyOn (sampledProfile μ κ) (targetProfile μ κ) atTop K := by
  obtain ⟨N,L,hKN,herr⟩ := compact_cell_profile_estimate μ κ K hK
  have hlimit : Tendsto (fun n => (L : ℝ)*(mesh n/2)) atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [zero_div,mul_zero] using (mesh_tendsto_zero.div_const 2).const_mul (L : ℝ)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [herr,eventually_ge_atTop N,hlimit.eventually (Iio_mem_nhds hε)] with n hn hnN hsmall
  intro x hx
  have hxstage : x ∈ targetStage n := targetStage_monotone hnN (hKN hx)
  rw [sampledProfile_on_stage μ κ n x hxstage,dist_comm,dist_eq_norm]
  have hcell : x ∈ nativeCell n (label n ⟨x,hxstage⟩) := ⟨⟨x,hxstage⟩,rfl,rfl⟩
  exact (hn _ x hx hcell).2.trans_lt hsmall

/-- The analytic angular comparison tensor is fixed at the comparison point.
The original finite labels supply BOTH time/radial scalar coefficients. -/
def coefficientFromProfile (h : Profile) (w : E2) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![h 0,1,0,0; 1,0,0,0; 0,0,h 1*lambda w,0; 0,0,0,h 1*lambda w]

theorem actual_native_coefficient_identification (μ κ : ℝ) (p : Sphere) (z : StereoCoordinates) :
    coefficientFromProfile (vrProfile μ κ z.1) z.2 = nativeCoefficientMatrix μ κ p z := by
  rw [nativeCoefficientMatrix_formula]
  rfl

/-- The full16 true-chart coefficient comparison is controlled by the actual
profile sup norm. Global lambda<=1 avoids any chart-angle compactness field. -/
theorem coefficientFromProfile_entry_bound (h k : Profile) (w : E2) (i j : Fin 4) :
    |coefficientFromProfile h w i j-coefficientFromProfile k w i j| ≤ ‖h-k‖ := by
  have h0 : |h 0-k 0| ≤ ‖h-k‖ := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (h-k) (0 : Fin 4)
  have h1 : |h 1-k 1| ≤ ‖h-k‖ := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (h-k) (1 : Fin 4)
  have hang : |h 1*lambda w-k 1*lambda w| ≤ ‖h-k‖ := by
    rw [← sub_mul,abs_mul,abs_of_pos (lambda_pos w)]
    exact (mul_le_mul_of_nonneg_left (lambda_le_one w) (abs_nonneg _)).trans
      (by simpa (config := {congrConsts := false}) only [mul_one] using h1)
  fin_cases i <;> fin_cases j <;>
    first | simpa (config := {congrConsts := false}) [coefficientFromProfile] using h0
          | simpa (config := {congrConsts := false}) [coefficientFromProfile] using hang
          | simpa (config := {congrConsts := false}) [coefficientFromProfile] using norm_nonneg (h-k)

/-- Full native true-chart metric return, uniformly for comparison points
whose underlying physical event lies in K, and simultaneously all16 entries.
No stationarity, horizon excision or spherical pole deletion is introduced. -/
theorem native_metric_compact_uniform (μ κ : ℝ) (K : Set Physical) (hK : IsCompact K) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : Sphere, ∀ z : Coordinates,
      physicalStereo p z ∈ K → ∀ i j : Fin 4,
      |coefficientFromProfile (sampledProfile μ κ n (physicalStereo p z)) z.val.2 i j-
        nativeCoefficientMatrix μ κ p z.val i j| < ε := by
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (native_profile_compact_uniform μ κ K hK) ε hε
  filter_upwards [hu] with n hn
  intro p z hz i j
  rw [← actual_native_coefficient_identification μ κ p z.val]
  apply (coefficientFromProfile_entry_bound _ _ _ i j).trans_lt
  have h : dist (vrProfile μ κ z.val.1)
      (sampledProfile μ κ n (physicalStereo p z)) < ε := hn (physicalStereo p z) hz
  simpa (config := {congrConsts := false}) only [dist_eq_norm,norm_sub_rev] using h

/-- Genuine advanced-time loss, directly at EVERY positive physical radius.
This proves variation of the metric coefficient, not a no-Killing theorem. -/
theorem time_metric_derivative (μ κ v r : ℝ) :
    HasDerivAt (fun t => vrProfile μ κ (angles t r) 0)
      (-2*κ*mass μ κ v/r) v := by
  change HasDerivAt (fun t => -(1-2*mass μ κ t/r)) (-2*κ*mass μ κ v/r) v
  convert ((((mass_hasDerivAt μ κ v).const_mul 2).div_const r).const_sub 1).neg using 1 <;> ring

theorem time_metric_derivative_negative (μ κ v r : ℝ)
    (hμ : 0 < μ) (hκ : 0 < κ) (hr : 0 < r) : -2*κ*mass μ κ v/r < 0 := by
  have hm := mass_positive μ κ v hμ
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith) hm) hr

theorem profile_mass_derivative_return (μ κ : ℝ) (x : Physical) :
    targetProfile μ κ x 3=deriv (mass μ κ) (x.val.1 0) := by
  rw [(mass_hasDerivAt μ κ (x.val.1 0)).deriv]
  rfl

/-- Every original finite site carries the GENUINE negative mass derivative
for μ,κ>0; the weights remain mass blind and cannot supply this by themselves. -/
theorem finite_profile_mass_loss (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (n : ℕ) (i : Sample n) :
    finiteProfile μ κ n i 3=deriv (mass μ κ) ((site n i).val.1 0) ∧
      finiteProfile μ κ n i 3 < 0 := by
  refine ⟨profile_mass_derivative_return μ κ (site n i),?_⟩
  rw [show finiteProfile μ κ n i 3=deriv (mass μ κ) ((site n i).val.1 0) from
    profile_mass_derivative_return μ κ (site n i)]
  exact mass_derivative_negative μ κ _ hμ hκ

/-- SAME original n/sites/weights: metric compact-uniform return plus the
accepted native-volume weak return for EACH original compact Lipschitz test.
This is a geometric/measure marginal, not the original quantum product. -/
theorem same_stage_metric_measure_return (μ κ : ℝ) (K : Set Physical) (hK : IsCompact K)
    (f : C_c(Physical,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    TendstoUniformlyOn (sampledProfile μ κ) (targetProfile μ κ) atTop K ∧
      Tendsto (fun n => ∑ i : Sample n,(weight n i).toReal*f (site n i)) atTop
        (𝓝 (∫ x,f x ∂physicalVolume)) :=
  ⟨native_profile_compact_uniform μ κ K hK,weighted_events_compact_lipschitz_tendsto f L hf⟩

/-- Exact original closed-native-path protocol on those same physical sites.
Paths are not restricted to the compact comparison stage. -/
theorem same_stage_native_order (μ κ : ℝ) (hμ : 0 < μ) (n : ℕ) (i j : Sample n) :
    @LE.le _ (C2EvaporatingNativeSampling.sampleOrder μ κ hμ n).toPreorder.toLE i j ↔
      C2EvaporatingNativeTrapping.NativeReach μ κ (site n i).val (site n j).val :=
  C2EvaporatingNativeSampling.sample_order_return μ κ hμ n i j

/-- Direct return on the ORIGINAL finite q_G order alphabet. Every true
sampled comparison earns the quantitative nonstationary native secant bound;
no newly supplied metric-label array occurs in this theorem's hypotheses. -/
theorem original_sample_order_secant_bound (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (n : ℕ) (i j : Sample n)
    (hij : @LE.le _ (C2EvaporatingNativeSampling.sampleOrder μ κ hμ n).toPreorder.toLE i j) :
    (site n j).val.1 1-(site n i).val.1 1 ≤
      (1-2*mass μ κ ((site n j).val.1 0)/
        ((site n i).val.1 1+((site n j).val.1 0-(site n i).val.1 0)/2))/2*
        ((site n j).val.1 0-(site n i).val.1 0) :=
  native_causal_secant_upper hμ hκ (site n i).property
    ((same_stage_native_order μ κ hμ n i j).mp hij)

end SixBirdsQGGR.Continuum.C2EvaporatingNativeProfileReturn
end
