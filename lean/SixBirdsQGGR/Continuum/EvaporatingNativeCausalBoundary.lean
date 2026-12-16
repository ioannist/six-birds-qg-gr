import SixBirdsQGGR.Continuum.EvaporatingNativeSampling
import SixBirdsQGGR.Continuum.AffineLineNull
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.LocalAtTarget

/-!
P5977 / original V2.C2.CONSUMPTION, genuinely evaporating applicability.
SOURCE ONLY: no compiler/build/science/review; ROOT owns qualification.

The joint relation is the FULL original NativeReach on Physical: actual
closed-interval native-C1 causal arcs, strict physical orientation and every
finite join, including arbitrary angular motion. No patch-restricted path
class, causal openness/closedness, geodesic/null oracle or target-nullity
premise is introduced. Actual true-chart connectors earn a two-ended closure
sandwich. The accepted Haar/Fubini law then gives coordinate nullity, and the
accepted r^2/sphere determinant-density maps return native product nullity.
No P5963/P5967 source-only theorem is imported.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold MeasureTheory Topology
open scoped Classical Topology Manifold ContDiff BigOperators ENNReal Matrix

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeCausalBoundary
open C2GlobalSphere hiding coordinateDomain coordinateDomain_open
open C2GlobalSphereVolume C2EvaporatingConformalEnd
open C2EvaporatingNativeVolume
open C2EvaporatingNativeTrapping (NativeArc NativeReach)

/-- Actual strict cone in TRUE stereo coordinates, with positive radius.
The scalar orientation expression is identified with physicalFuture below. -/
def orientation (μ κ : ℝ) (u d : StereoCoordinates) : ℝ :=
  d.1 1-(1-2*mass μ κ (u.1 0)/(u.1 1))/2*d.1 0-d.1 0

def coneTube (μ κ : ℝ) : Set (StereoCoordinates × StereoCoordinates) :=
  interior {z | 0 < z.1.1 1 ∧ stereoPhysicalMetric μ κ z.1 z.2 z.2 < 0 ∧
    orientation μ κ z.1 z.2 < 0}

/-- Coordinate form of the actual native timelike orientation, frozen at u.
Its norm is -2; no lapse sign or stationary/weak-field bound is required. -/
def timeDirection (μ κ : ℝ) (u : StereoCoordinates) : StereoCoordinates :=
  (angles 1 ((1-2*mass μ κ (u.1 0)/(u.1 1))/2-1),0)

theorem timeDirection_ne_zero (μ κ : ℝ) (u : StereoCoordinates) :
    timeDirection μ κ u ≠ 0 := by
  intro h
  have hh := congrArg (fun d : StereoCoordinates => d.1 0) h
  simpa (config := {congrConsts := false}) [timeDirection,angles] using hh

theorem point_mem_coneTube (μ κ : ℝ) (u : StereoCoordinates)
    (hu : u ∈ coordinateDomain) : (u,timeDirection μ κ u) ∈ coneTube μ κ := by
  have hr : 0 < u.1 1 := hu
  have hn : stereoPhysicalMetric μ κ u (timeDirection μ κ u) (timeDirection μ κ u) < 0 := by
    change -(1-2*mass μ κ (u.1 0)/(u.1 1))*1*1+
      1*((1-2*mass μ κ (u.1 0)/(u.1 1))/2-1)+
      ((1-2*mass μ κ (u.1 0)/(u.1 1))/2-1)*1+
      (u.1 1)^2*(16/((u.2 0)^2+(u.2 1)^2+4)^2)*inner ℝ (0 : E2) 0 < 0
    simp (config := {congrConsts := false}) only [inner_zero_left,mul_zero,add_zero,mul_one,one_mul]
    linarith
  have ho : orientation μ κ u (timeDirection μ κ u) < 0 := by
    simp (config := {congrConsts := false}) [orientation,timeDirection,angles] <;> ring_nf <;> norm_num
  have hcN : ContinuousAt (fun z : StereoCoordinates × StereoCoordinates =>
      stereoPhysicalMetric μ κ z.1 z.2 z.2) (u,timeDirection μ κ u) := by
    unfold stereoPhysicalMetric mass
    fun_prop (disch := first | exact hr.ne' | positivity)
  have hcO : ContinuousAt (fun z : StereoCoordinates × StereoCoordinates =>
      orientation μ κ z.1 z.2) (u,timeDirection μ κ u) := by
    unfold orientation mass
    fun_prop (disch := exact hr.ne')
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [
    (show ContinuousAt (fun z : StereoCoordinates × StereoCoordinates => z.1.1 1)
      (u,timeDirection μ κ u) by fun_prop).preimage_mem_nhds (isOpen_Ioi.mem_nhds hr),
    hcN.preimage_mem_nhds (isOpen_Iio.mem_nhds hn),
    hcO.preimage_mem_nhds (isOpen_Iio.mem_nhds ho)] with z hz hm ho
  exact ⟨hz,hm,ho⟩

/-- Constant actual future direction on an EARNED convex neighborhood. -/
theorem exists_constant_cone_ball (μ κ : ℝ) (u : StereoCoordinates)
    (hu : u ∈ coordinateDomain) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball u r,(w,timeDirection μ κ u) ∈ coneTube μ κ := by
  have hc : Continuous (fun w : StereoCoordinates => (w,timeDirection μ κ u)) := by fun_prop
  exact Metric.isOpen_iff.mp (isOpen_interior.preimage hc) u (point_mem_coneTube μ κ u hu)

/-- Endpoint charts may have DIFFERENT poles. The middle native path is
global and is not required to lie in either endpoint chart or compact stage. -/
def joint (μ κ : ℝ) (p q : Sphere) : Set (StereoCoordinates × StereoCoordinates) :=
  {z | z.1 ∈ coordinateDomain ∧ z.2 ∈ coordinateDomain ∧
    NativeReach μ κ (stereoPoint p z.1) (stereoPoint q z.2)}

theorem joint_comp (μ κ : ℝ) {p q r : Sphere} {x y z : StereoCoordinates}
    (hxy : (x,y) ∈ joint μ κ p q) (hyz : (y,z) ∈ joint μ κ q r) :
    (x,z) ∈ joint μ κ p r := ⟨hxy.1,hyz.2.1,hxy.2.2.trans hyz.2.2⟩

def lineVelocity (δ : ℝ) (x y : StereoCoordinates) : StereoCoordinates := δ⁻¹ • (y-x)
def line (δ : ℝ) (x y : StereoCoordinates) (t : ℝ) : StereoCoordinates :=
  x+t • lineVelocity δ x y

theorem line_endpoints (δ : ℝ) (hδ : δ ≠ 0) (x y : StereoCoordinates) :
    line δ x y 0=x ∧ line δ x y δ=y := by
  constructor
  · simp (config := {congrConsts := false}) [line]
  · simp (config := {congrConsts := false}) only [line,lineVelocity,smul_smul,mul_inv_cancel₀ hδ,one_smul]
    abel

theorem line_hasDerivAt (δ : ℝ) (x y : StereoCoordinates) (t : ℝ) :
    HasDerivAt (line δ x y) (lineVelocity δ x y) t := by
  simpa (config := {congrConsts := false}) only [line,one_smul] using
    ((hasDerivAt_id t).smul_const (lineVelocity δ x y)).const_add x

/-- The accepted source's private inverse-chart smoothness proof, repeated
from the actual ambient formula; no inaccessible private declaration used. -/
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

def nativeLine (p : Sphere) (δ : ℝ) (x y : StereoCoordinates) : ℝ → ProductSpace :=
  stereoPoint p ∘ line δ x y

theorem nativeLine_regular (p : Sphere) (δ : ℝ) (x y : StereoCoordinates) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 (nativeLine p δ x y) t := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ => x.1+t • (lineVelocity δ x y).1) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun t : ℝ => x.2+t • (lineVelocity δ x y).2) := by fun_prop
  exact h1.contMDiff.contMDiffAt.prodMk
    (((sphereInverse_smooth p (x.2+t • (lineVelocity δ x y).2)).of_le (by simp)).comp t
      h2.contMDiff.contMDiffAt)

theorem nativeLine_actual_velocity (p : Sphere) (δ : ℝ)
    (x y : StereoCoordinates) (t : ℝ) :
    actualProductTangentEquiv (nativeLine p δ x y t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine p δ x y) t 1)=
        ((lineVelocity δ x y).1,
          inverseTangentMap p (line δ x y t).2 (lineVelocity δ x y).2) := by
  let V := lineVelocity δ x y
  have h1 : HasDerivAt (fun s : ℝ => x.1+s • V.1) V.1 t := by
    simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id t).smul_const V.1).const_add x.1
  have h2 : HasDerivAt (fun s : ℝ => x.2+s • V.2) V.2 t := by
    simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id t).smul_const V.2).const_add x.2
  have hsp := (sphereInverse_smooth p (line δ x y t).2).mdifferentiableAt (by norm_num)
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) ((chart p).symm (line δ x y t).2)) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight V.1)
      ((mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart p).symm (line δ x y t).2).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight V.2))
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine p δ x y) t=D :=
    (h1.hasFDerivAt.hasMFDerivAt.prodMk
      (hsp.hasMFDerivAt.comp t h2.hasFDerivAt.hasMFDerivAt)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1:ℝ) • V.1=V.1
    exact one_smul _ _
  · change manifoldTangentEquiv ((chart p).symm (line δ x y t).2)
      (mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart p).symm (line δ x y t).2 ((1:ℝ) • V.2))=
        inverseTangentMap p (line δ x y t).2 V.2
    rw [one_smul]
    exact actual_sphere_inverse_differential p (line δ x y t).2 V.2

/-- Literal one-step full native connector, including both closed endpoints.
The entire curve stays at positive radius by the earned cone tube. -/
theorem tube_line_joint (μ κ : ℝ) (p : Sphere) (δ : ℝ) (hδ : 0 < δ)
    (x y : StereoCoordinates)
    (h : ∀ t ∈ Icc (0:ℝ) δ,(line δ x y t,lineVelocity δ x y) ∈ coneTube μ κ) :
    (x,y) ∈ joint μ κ p p := by
  let arc : NativeArc μ κ 0 δ :=
    { curve := nativeLine p δ x y
      regular := fun t ht => nativeLine_regular p δ x y t
      positive := fun t ht => (interior_subset (h t ht)).1
      future := by
        intro t ht
        have hg := interior_subset (h t ht)
        change physicalFuture μ κ (nativeLine p δ x y t)
          (actualProductTangentEquiv (nativeLine p δ x y t)
            (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine p δ x y) t 1))
        rw [nativeLine_actual_velocity]
        constructor
        · change physicalMetric μ κ ((line δ x y t).1,(chart p).symm (line δ x y t).2)
            ((lineVelocity δ x y).1,inverseTangentMap p (line δ x y t).2 (lineVelocity δ x y).2)
            ((lineVelocity δ x y).1,inverseTangentMap p (line δ x y t).2 (lineVelocity δ x y).2) ≤ 0
          rw [physical_stereo_metric_return]
          exact hg.2.1.le
        · rw [physical_orientation_pairing]
          exact hg.2.2 }
  have hx : x ∈ coordinateDomain := by
    have hh := (interior_subset (h 0 ⟨le_rfl,hδ.le⟩)).1
    rwa [(line_endpoints δ hδ.ne' x y).1] at hh
  have hy : y ∈ coordinateDomain := by
    have hh := (interior_subset (h δ ⟨hδ.le,le_rfl⟩)).1
    rwa [(line_endpoints δ hδ.ne' x y).2] at hh
  refine ⟨hx,hy,Relation.ReflTransGen.single ⟨0,δ,hδ.le,arc,?_,?_⟩⟩
  · change stereoPoint p (line δ x y 0)=stereoPoint p x
    rw [(line_endpoints δ hδ.ne' x y).1]
  · change stereoPoint p (line δ x y δ)=stereoPoint p y
    rw [(line_endpoints δ hδ.ne' x y).2]

/-- Robustness is at the SPECIFIED connector endpoints, obtained by an
actual open tube over its compact closed parameter interval. -/
theorem robust_tube_line_joint (μ κ : ℝ) (p : Sphere) (δ : ℝ) (hδ : 0 < δ)
    (x y : StereoCoordinates)
    (h : ∀ t ∈ Icc (0:ℝ) δ,(line δ x y t,lineVelocity δ x y) ∈ coneTube μ κ) :
    ∃ A B : Set StereoCoordinates, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ x' ∈ A, ∀ y' ∈ B,(x',y') ∈ joint μ κ p p := by
  let W : Set ((StereoCoordinates × StereoCoordinates) × ℝ) :=
    {z | (line δ z.1.1 z.1.2 z.2,lineVelocity δ z.1.1 z.1.2) ∈ coneTube μ κ}
  have hW : IsOpen W := by
    apply isOpen_interior.preimage
    dsimp only [line,lineVelocity]
    fun_prop
  have hbase : ({(x,y)} : Set (StereoCoordinates × StereoCoordinates)) ×ˢ Icc (0:ℝ) δ ⊆ W := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    have he : z=(x,y) := mem_singleton_iff.mp hz
    subst z
    exact h t ht
  obtain ⟨U,J,hU,hJ,hUbase,hJtime,hUJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hbase
  obtain ⟨A,B,hA,hx,hB,hy,hAB⟩ :=
    mem_nhds_prod_iff'.mp (hU.mem_nhds (hUbase (mem_singleton _)))
  refine ⟨A,B,hA,hB,hx,hy,?_⟩
  intro x' hx' y' hy'
  apply tube_line_joint μ κ p δ hδ x' y'
  intro t ht
  exact (show ((x',y'),t) ∈ W from hUJ ⟨hAB ⟨hx',hy'⟩,hJtime ht⟩)

/-- Two-ended sandwich on the JOINT closure. The middle path is the literal
approximating global NativeReach; prepend and append actual strict native
connectors and obtain an OPEN OUTER product. No assertion that joint is open. -/
theorem closure_sandwich (μ κ : ℝ) (p q : Sphere)
    (x y x' y' : StereoCoordinates) (hxy : (x,y) ∈ closure (joint μ κ p q))
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hleft : ∀ t ∈ Icc (0:ℝ) δ,(line δ x' x t,lineVelocity δ x' x) ∈ coneTube μ κ)
    (hright : ∀ t ∈ Icc (0:ℝ) η,(line η y y' t,lineVelocity η y y') ∈ coneTube μ κ) :
    (x',y') ∈ interior (joint μ κ p q) := by
  obtain ⟨A,B,hA,hB,hx',hx,hAB⟩ := robust_tube_line_joint μ κ p δ hδ x' x hleft
  obtain ⟨C,D,hC,hD,hy,hy',hCD⟩ := robust_tube_line_joint μ κ q η hη y y' hright
  obtain ⟨⟨v,w⟩,hvw,hreach⟩ :=
    mem_closure_iff.mp hxy (B ×ˢ C) (hB.prod hC) ⟨hx,hy⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((hA.prod hD).mem_nhds ⟨hx',hy'⟩)
  rintro ⟨v',w'⟩ ⟨hv',hw'⟩
  exact joint_comp μ κ (joint_comp μ κ (hAB v' hv' v hvw.1) hreach) (hCD w hvw.2 w' hw')

theorem line_eq_lineMap (δ : ℝ) (x y : StereoCoordinates) (t : ℝ) :
    line δ x y t=AffineMap.lineMap x y (t/δ) := by
  simp (config := {congrConsts := false}) only [line,lineVelocity,AffineMap.lineMap_apply_module,div_eq_mul_inv,smul_smul]
  module

theorem convex_fixed_direction_tube (μ κ : ℝ) (V : Set StereoCoordinates)
    (hV : Convex ℝ V) (v : StereoCoordinates) (hcone : ∀ w ∈ V,(w,v) ∈ coneTube μ κ)
    (δ : ℝ) (hδ : 0 < δ) (x y : StereoCoordinates) (hx : x ∈ V) (hy : y ∈ V)
    (hvel : lineVelocity δ x y=v) :
    ∀ t ∈ Icc (0:ℝ) δ,(line δ x y t,lineVelocity δ x y) ∈ coneTube μ κ := by
  intro t ht
  rw [hvel]
  apply hcone
  rw [line_eq_lineMap]
  apply hV.lineMap_mem hx hy
  exact ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩

theorem backward_velocity (t : ℝ) (ht : t ≠ 0) (x v : StereoCoordinates) :
    lineVelocity t (x-t • v) x=v := by
  have hh : x-(x-t • v)=t • v := by abel
  simp (config := {congrConsts := false}) only [lineVelocity,hh,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem forward_velocity (t : ℝ) (ht : t ≠ 0) (x v : StereoCoordinates) :
    lineVelocity t x (x+t • v)=v := by
  have hh : x+t • v-x=t • v := by abel
  simp (config := {congrConsts := false}) only [lineVelocity,hh,smul_smul,inv_mul_cancel₀ ht,one_smul]

def shift (vx vy : StereoCoordinates) (z : StereoCoordinates × StereoCoordinates)
    (t : ℝ) : StereoCoordinates × StereoCoordinates := (z.1-t • vx,z.2+t • vy)

theorem joint_direction_ne_zero (μ κ : ℝ) (x y : StereoCoordinates) :
    (-timeDirection μ κ x,timeDirection μ κ y) ≠ 0 := by
  intro h
  exact timeDirection_ne_zero μ κ y (congrArg Prod.snd h)

theorem shift_add (vx vy : StereoCoordinates) (z : StereoCoordinates × StereoCoordinates)
    (s t : ℝ) : shift vx vy (shift vx vy z s) t=shift vx vy z (s+t) := by
  apply Prod.ext <;> simp (config := {congrConsts := false}) only [shift,add_smul] <;> abel

/-- Earned actual-domain strict thickening on any two constant-cone balls. -/
theorem closure_strict_thickening (μ κ : ℝ) (p q : Sphere)
    (V W : Set StereoCoordinates) (hV : Convex ℝ V) (hW : Convex ℝ W)
    (vx vy : StereoCoordinates)
    (hVcone : ∀ w ∈ V,(w,vx) ∈ coneTube μ κ)
    (hWcone : ∀ w ∈ W,(w,vy) ∈ coneTube μ κ)
    (z : StereoCoordinates × StereoCoordinates) (hz : z ∈ closure (joint μ κ p q))
    (t : ℝ) (ht : 0 < t) (hzin : z ∈ V ×ˢ W) (hshift : shift vx vy z t ∈ V ×ˢ W) :
    shift vx vy z t ∈ interior (joint μ κ p q) := by
  apply closure_sandwich μ κ p q z.1 z.2 (z.1-t • vx) (z.2+t • vy) hz t t ht ht
  · exact convex_fixed_direction_tube μ κ V hV vx hVcone t ht _ _ hshift.1 hzin.1
      (backward_velocity t ht.ne' z.1 vx)
  · exact convex_fixed_direction_tube μ κ W hW vy hWcone t ht _ _ hzin.2 hshift.2
      (forward_velocity t ht.ne' z.2 vy)

theorem native_joint_closure_strict_thickening (μ κ : ℝ) (p q : Sphere)
    (x y : StereoCoordinates) (hx : x ∈ coordinateDomain) (hy : y ∈ coordinateDomain) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      ∀ z ∈ closure (joint μ κ p q), ∀ t : ℝ,0 < t →
        z ∈ ball x r ×ˢ ball y s →
        shift (timeDirection μ κ x) (timeDirection μ κ y) z t ∈ ball x r ×ˢ ball y s →
        shift (timeDirection μ κ x) (timeDirection μ κ y) z t ∈ interior (joint μ κ p q) := by
  obtain ⟨r,hr,hconeX⟩ := exists_constant_cone_ball μ κ x hx
  obtain ⟨s,hs,hconeY⟩ := exists_constant_cone_ball μ κ y hy
  refine ⟨r,s,hr,hs,?_⟩
  intro z hz t ht hzin hshift
  exact closure_strict_thickening μ κ p q _ _ (convex_ball x r) (convex_ball y s)
    _ _ hconeX hconeY z hz t ht hzin hshift

theorem native_joint_frontier_local_line_unique (μ κ : ℝ) (p q : Sphere)
    (x y : StereoCoordinates) (hx : x ∈ coordinateDomain) (hy : y ∈ coordinateDomain) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ a : StereoCoordinates × StereoCoordinates,
      {t : ℝ | shift (timeDirection μ κ x) (timeDirection μ κ y) a t ∈
        frontier (joint μ κ p q) ∩ (ball x r ×ˢ ball y s)}.Subsingleton := by
  obtain ⟨r,s,hr,hs,hthick⟩ := native_joint_closure_strict_thickening μ κ p q x y hx hy
  refine ⟨r,s,hr,hs,?_⟩
  intro a t ht u hu
  have no_lt : ∀ t u : ℝ,
      shift (timeDirection μ κ x) (timeDirection μ κ y) a t ∈
        frontier (joint μ κ p q) ∩ (ball x r ×ˢ ball y s) →
      shift (timeDirection μ κ x) (timeDirection μ κ y) a u ∈
        frontier (joint μ κ p q) ∩ (ball x r ×ˢ ball y s) → ¬t < u := by
    intro t u ht hu htu
    have hshift : shift (timeDirection μ κ x) (timeDirection μ κ y)
        (shift (timeDirection μ κ x) (timeDirection μ κ y) a t) (u-t)=
        shift (timeDirection μ κ x) (timeDirection μ κ y) a u := by
      rw [shift_add]
      congr 1
      ring
    have hi := hthick _ (frontier_subset_closure ht.1) (u-t) (sub_pos.mpr htu)
      ht.2 (hshift.symm ▸ hu.2)
    rw [hshift] at hi
    exact hu.1.2 hi
  exact le_antisymm (le_of_not_gt (no_lt u t hu ht)) (le_of_not_gt (no_lt t u ht hu))

def coordinateBoundary (μ κ : ℝ) (p q : Sphere) : Set (StereoCoordinates × StereoCoordinates) :=
  frontier (joint μ κ p q) ∩ (coordinateDomain ×ˢ coordinateDomain)

/-- Actual product-Lebesgue nullity from earned local shift-line exclusion.
Only the accepted pure Haar/Fubini law is transferred from the Kerr route. -/
theorem coordinate_joint_frontier_null (μ κ : ℝ) (p q : Sphere) :
    ((volume : Measure StereoCoordinates).prod volume) (coordinateBoundary μ κ p q)=0 := by
  haveI : (volume : Measure E2).IsAddLeftInvariant := inferInstance
  haveI : (volume : Measure StereoCoordinates).IsAddLeftInvariant := by
    change ((volume : Measure E2).prod (volume : Measure E2)).IsAddLeftInvariant
    infer_instance
  apply measure_null_of_locally_null
  rintro ⟨x,y⟩ hz
  obtain ⟨r,s,hr,hs,hline⟩ := native_joint_frontier_local_line_unique μ κ p q x y hz.2.1 hz.2.2
  let U : Set (StereoCoordinates × StereoCoordinates) := ball x r ×ˢ ball y s
  have hnull : ((volume : Measure StereoCoordinates).prod volume)
      (frontier (joint μ κ p q) ∩ U)=0 := by
    exact C2AffineLineNull.product_measure_zero_of_line_subsingleton
      (volume : Measure StereoCoordinates) (volume : Measure StereoCoordinates)
      (isClosed_frontier.measurableSet.inter (isOpen_ball.prod isOpen_ball).measurableSet)
      (-timeDirection μ κ x,timeDirection μ κ y) (fun a => by
      have heq : {t : ℝ | a+t • (-timeDirection μ κ x,timeDirection μ κ y) ∈
          frontier (joint μ κ p q) ∩ U}=
          {t : ℝ | shift (timeDirection μ κ x) (timeDirection μ κ y) a t ∈
            frontier (joint μ κ p q) ∩ U} := by
        ext t
        change (a.1+t • (-timeDirection μ κ x),a.2+t • timeDirection μ κ y) ∈
          (frontier (joint μ κ p q) ∩ U) ↔
          shift (timeDirection μ κ x) (timeDirection μ κ y) a t ∈
            (frontier (joint μ κ p q) ∩ U)
        simp (config := {congrConsts := false}) only [smul_neg,← sub_eq_add_neg,shift]
      rw [heq]
      exact hline a)
  refine ⟨coordinateBoundary μ κ p q ∩ U,
    inter_mem_nhdsWithin _ ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hr,mem_ball_self hs⟩),?_⟩
  apply measure_mono_null (t := frontier (joint μ κ p q) ∩ U) _ hnull
  intro z hz
  exact ⟨hz.1.1,hz.2⟩

/-- Literal full original native joint relation on the actual Physical
subtype; no patch, stage, selected trace or chosen path is substituted. -/
def nativeJoint (μ κ : ℝ) : Set (Physical × Physical) :=
  {z | NativeReach μ κ z.1.val z.2.val}

/-- The TRUE inverse sphere chart is an open embedding because its target
is ALL E2. Restriction to r>0 gives the actual physicalStereo open embedding. -/
theorem physicalStereo_openEmbedding (p : Sphere) : IsOpenEmbedding (physicalStereo p) := by
  have hs : IsOpenEmbedding (fun w : E2 => (chart p).symm w) :=
    (chart p).symm.to_isOpenEmbedding (chart_target p)
  have hprod : IsOpenEmbedding (stereoPoint p) := IsOpenEmbedding.id.prodMap hs
  have hm : MapsTo (stereoPoint p) coordinateDomain physicalDomain := fun z hz => hz
  exact hprod.restrict hm coordinateDomain_open

def parameterPair (p q : Sphere) : Coordinates × Coordinates → Physical × Physical :=
  Prod.map (physicalStereo p) (physicalStereo q)

def coordinatePair : Coordinates × Coordinates → StereoCoordinates × StereoCoordinates :=
  Prod.map Subtype.val Subtype.val

theorem parameterPair_preimage_joint (μ κ : ℝ) (p q : Sphere) :
    parameterPair p q ⁻¹' nativeJoint μ κ=coordinatePair ⁻¹' joint μ κ p q := by
  ext z
  change NativeReach μ κ (stereoPoint p z.1.val) (stereoPoint q z.2.val) ↔
    z.1.val ∈ coordinateDomain ∧ z.2.val ∈ coordinateDomain ∧
      NativeReach μ κ (stereoPoint p z.1.val) (stereoPoint q z.2.val)
  exact ⟨fun h => ⟨z.1.property,z.2.property,h⟩,fun h => h.2.2⟩

/-- Frontier of the JOINT relation transports through actual OPEN chart
embeddings. No closedness or measurability of NativeReach is assumed. -/
theorem parameterPair_preimage_frontier (μ κ : ℝ) (p q : Sphere) :
    parameterPair p q ⁻¹' frontier (nativeJoint μ κ)=
      coordinatePair ⁻¹' frontier (joint μ κ p q) := by
  have hF := (physicalStereo_openEmbedding p).prodMap (physicalStereo_openEmbedding q)
  have hG := coordinateDomain_open.isOpenEmbedding_subtypeVal.prodMap
    coordinateDomain_open.isOpenEmbedding_subtypeVal
  calc
    _ = frontier (parameterPair p q ⁻¹' nativeJoint μ κ) :=
      hF.isOpenMap.preimage_frontier_eq_frontier_preimage hF.continuous _
    _ = frontier (coordinatePair ⁻¹' joint μ κ p q) := by rw [parameterPair_preimage_joint]
    _ = _ := (hG.isOpenMap.preimage_frontier_eq_frontier_preimage hG.continuous _).symm

/-- Actual density absolute continuity; determinant density, not a supplied
nullity field or a uniform-bound/properness assumption. -/
theorem coordinateVolume_coordinate_ac (μ κ : ℝ) (p : Sphere) :
    coordinateVolume.map (Subtype.val : Coordinates → StereoCoordinates) ≪
      (volume : Measure StereoCoordinates) := by
  have hst : stereoVolume ≪ (volume : Measure StereoCoordinates) := by
    rw [stereoVolume_native_determinant μ κ p]
    exact withDensity_absolutelyContinuous _ _
  rw [coordinateVolume,map_comap_subtype_coe coordinateDomain_open.measurableSet]
  exact Measure.restrict_le_self.absolutelyContinuous.trans hst

/-- σ-finiteness comes from actual local finiteness on the second-countable
physical carrier and its accepted coordinate readout map, not finite total mass. -/
theorem coordinateVolume_sFinite : SFinite coordinateVolume := by
  haveI : SigmaFinite physicalVolume := inferInstance
  rw [← physicalCoordinates_map north]
  infer_instance

/-- PRIMARY native endpoint: the ambient JOINT frontier of FULL original
NativeReach has zero actual native product volume for every μ,κ>0, all real v,
all r>0 and the full sphere. A single true chart per endpoint suffices in
measure because its omitted pole is already native-null by the accepted
actual determinant-density map. No global finite-volume premise is used. -/
theorem native_joint_frontier_null (μ κ : ℝ) (_hμ : 0 < μ) (_hκ : 0 < κ) :
    (physicalVolume.prod physicalVolume) (frontier (nativeJoint μ κ))=0 := by
  letI : SFinite coordinateVolume := coordinateVolume_sFinite
  let p : Sphere := north
  let q : Sphere := north
  have hGmeas : Measurable coordinatePair := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hFmeas : Measurable (parameterPair p q) :=
    (physicalStereo_continuous p).measurable.prodMap (physicalStereo_continuous q).measurable
  have hcoordMeas : MeasurableSet (coordinateBoundary μ κ p q) :=
    isClosed_frontier.measurableSet.inter (coordinateDomain_open.prod coordinateDomain_open).measurableSet
  have hac : ((coordinateVolume.prod coordinateVolume).map coordinatePair) ≪
      ((volume : Measure StereoCoordinates).prod volume) := by
    change Measure.map (Prod.map (Subtype.val : Coordinates → StereoCoordinates)
      (Subtype.val : Coordinates → StereoCoordinates)) (coordinateVolume.prod coordinateVolume) ≪ _
    rw [← Measure.map_prod_map coordinateVolume coordinateVolume measurable_subtype_coe measurable_subtype_coe]
    exact (coordinateVolume_coordinate_ac μ κ p).prod (coordinateVolume_coordinate_ac μ κ q)
  have hpreNull : (coordinateVolume.prod coordinateVolume)
      (coordinatePair ⁻¹' coordinateBoundary μ κ p q)=0 := by
    rw [← Measure.map_apply hGmeas hcoordMeas]
    exact hac (coordinate_joint_frontier_null μ κ p q)
  have hsub : parameterPair p q ⁻¹' frontier (nativeJoint μ κ) ⊆
      coordinatePair ⁻¹' coordinateBoundary μ κ p q := by
    intro z hz
    exact ⟨(Set.ext_iff.mp (parameterPair_preimage_frontier μ κ p q) z).mp hz,
      z.1.property,z.2.property⟩
  have hn := measure_mono_null hsub hpreNull
  have hmap : (coordinateVolume.prod coordinateVolume).map (parameterPair p q)=
      physicalVolume.prod physicalVolume := by
    change Measure.map (Prod.map (physicalStereo p) (physicalStereo q))
      (coordinateVolume.prod coordinateVolume)=_
    rw [← Measure.map_prod_map coordinateVolume coordinateVolume
      (physicalStereo_continuous p).measurable (physicalStereo_continuous q).measurable]
    exact congrArg₂ Measure.prod (physicalStereo_map p) (physicalStereo_map q)
  rw [← Measure.map_apply hFmeas isClosed_frontier.measurableSet,hmap] at hn
  exact hn

/-- Requested fixed compact endpoint-product form, on the SAME native
carrier and measure. It follows by monotonicity; compactness adds no hidden
global mass, curve-retention or source-return assumption. -/
theorem native_joint_frontier_compact_null (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (K L : Set Physical) (_hK : IsCompact K) (_hL : IsCompact L) :
    (physicalVolume.prod physicalVolume) (frontier (nativeJoint μ κ) ∩ (K ×ˢ L))=0 :=
  measure_mono_null inter_subset_left (native_joint_frontier_null μ κ hμ hκ)

end SixBirdsQGGR.Continuum.C2EvaporatingNativeCausalBoundary
end
