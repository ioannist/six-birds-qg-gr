import Mathlib
import Mathlib.Geometry.Manifold.Instances.Sphere
import SixBirdsQGGR.Continuum.KruskalTargets
set_option autoImplicit false
noncomputable section
open Set Function Module Metric
open scoped BigOperators Topology Manifold ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/- P4036 SOURCE ONLY. Genuine S2 in Euclidean R3, its actual manifold
tangent identified with p-perp, and two actual stereographic charts.
No dimension, chart coverage, or round-metric endpoint is an assumed field. -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0:E3) 1
abbrev Tangent (p : Sphere) := (ℝ ∙ (p:E3))ᗮ

instance ambient_dimension_fact : Fact (finrank ℝ E3=2+1) := ⟨by simp [E3]⟩

def vec3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a,b,c]
theorem inner_vec3 (a b c d e f : ℝ) :
    inner ℝ (vec3 a b c) (vec3 d e f)=a*d+b*e+c*f := by
  simp [vec3,PiLp.inner_apply,Fin.sum_univ_succ]
  ring
theorem vec3_norm_sq (a b c : ℝ) : ‖vec3 a b c‖^2=a^2+b^2+c^2 := by
  rw [←real_inner_self_eq_norm_sq,inner_vec3]
  ring

def north : Sphere := ⟨vec3 0 0 1,by
  rw [mem_sphere_zero_iff_norm]
  have h := vec3_norm_sq 0 0 1
  nlinarith [norm_nonneg (vec3 0 0 1)]⟩
def south : Sphere := -north

theorem north_ne_south : north≠south := by
  intro h
  have hc := congrArg (fun p : Sphere => (p:E3) 2) h
  change (1:ℝ)= -1 at hc
  norm_num at hc

/-- Pointwise orthonormal coordinates on the actual normal complement.
These choices are not asserted to form a continuous global frame on S2. -/
def tangentEuclideanEquiv (p : Sphere) : Tangent p ≃ₗᵢ[ℝ] E2 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere p)).repr

theorem tangent_finrank (p : Sphere) : finrank ℝ (Tangent p)=2 := by
  rw [(tangentEuclideanEquiv p).toLinearEquiv.finrank_eq]
  simp [E2]

def inclusionDerivative (p : Sphere) : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ,E3) (Subtype.val : Sphere → E3) p

theorem inclusionDerivative_range (p : Sphere) : (inclusionDerivative p).range=Tangent p :=
  range_mfderiv_coe_sphere p
theorem inclusionDerivative_injective (p : Sphere) : Function.Injective (inclusionDerivative p) :=
  mfderiv_coe_sphere_injective p

/-- Earned equivalence to the ACTUAL manifold tangent, using the genuine
inclusion derivative's proved range and injectivity from Mathlib. -/
def manifoldTangentEquiv (p : Sphere) : TangentSpace (𝓡 2) p ≃ₗ[ℝ] Tangent p :=
  (LinearEquiv.ofInjective (inclusionDerivative p).toLinearMap (inclusionDerivative_injective p)).trans
    (LinearEquiv.ofEq _ _ (inclusionDerivative_range p))

theorem manifold_tangent_finrank (p : Sphere) : finrank ℝ (TangentSpace (𝓡 2) p)=2 := by
  rw [(manifoldTangentEquiv p).finrank_eq,tangent_finrank]

def round (p : Sphere) (u v : Tangent p) : ℝ := inner ℝ (u:E3) (v:E3)
theorem round_symmetric (p : Sphere) (u v : Tangent p) : round p u v=round p v u :=
  real_inner_comm _ _
theorem round_positive (p : Sphere) (u : Tangent p) : round p u u=‖u‖^2 := by
  simp [round,real_inner_self_eq_norm_sq]
theorem round_nondegenerate (p : Sphere) (u : Tangent p) (hu : ∀ v,round p u v=0) : u=0 := by
  have h := hu u
  rw [round_positive] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg u]

def manifoldRound (p : Sphere) (u v : TangentSpace (𝓡 2) p) : ℝ :=
  round p (manifoldTangentEquiv p u) (manifoldTangentEquiv p v)

def chart (p : Sphere) : OpenPartialHomeomorph Sphere E2 := stereographic' 2 p
def northChart := chart north
def southChart := chart south

theorem chart_source (p : Sphere) : (chart p).source={p}ᶜ := stereographic'_source p
theorem chart_target (p : Sphere) : (chart p).target=univ := stereographic'_target p
theorem sphere_point_ne_zero (p : Sphere) : (p:E3)≠0 := ne_zero_of_mem_unit_sphere p
theorem chart_antipode_zero (p : Sphere) : chart p (-p)=0 := by
  change tangentEuclideanEquiv p (stereographic (norm_eq_of_mem_sphere p) (-p))=0
  rw [stereographic_apply_neg p]
  simp
theorem chart_zero_iff_antipode (p x : Sphere) (hx : x∈(chart p).source) :
    chart p x=0 ↔ x= -p := by
  constructor
  · intro hz
    have hneg : (-p)∈(chart p).source := by
      simpa [chart_source] using (ne_neg_of_mem_unit_sphere ℝ p).symm
    exact (chart p).injOn hx hneg (hz.trans (chart_antipode_zero p).symm)
  · rintro rfl
    exact chart_antipode_zero p
theorem two_chart_cover (p : Sphere) : p∈northChart.source ∨ p∈southChart.source := by
  by_cases hp : p=north
  · right
    rw [southChart,chart_source]
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,hp] using north_ne_south
  · left
    simpa [northChart,chart_source] using hp
theorem two_chart_union : northChart.source∪southChart.source=univ := by
  ext p
  simp only [Set.mem_union,Set.mem_univ,iff_true]
  exact two_chart_cover p

def planeEmbed (p : Sphere) : E2 →L[ℝ] E3 :=
  (Tangent p).subtypeL.comp (tangentEuclideanEquiv p).symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem planeEmbed_norm (p : Sphere) (w : E2) : ‖planeEmbed p w‖=‖w‖ := by
  change ‖(tangentEuclideanEquiv p).symm w‖=‖w‖
  exact (tangentEuclideanEquiv p).symm.norm_map w
theorem planeEmbed_inner (p : Sphere) (u v : E2) :
    inner ℝ (planeEmbed p u) (planeEmbed p v)=inner ℝ u v := by
  change inner ℝ ((tangentEuclideanEquiv p).symm u) ((tangentEuclideanEquiv p).symm v)=inner ℝ u v
  exact (tangentEuclideanEquiv p).symm.inner_map_map u v
theorem pole_plane_inner (p : Sphere) (w : E2) : inner ℝ (p:E3) (planeEmbed p w)=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((tangentEuclideanEquiv p).symm w).property
theorem plane_pole_inner (p : Sphere) (w : E2) : inner ℝ (planeEmbed p w) (p:E3)=0 := by
  rw [real_inner_comm,pole_plane_inner]
theorem pole_inner (p : Sphere) : inner ℝ (p:E3) (p:E3)=1 := by
  rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p]
  norm_num

def ambientInverse (p : Sphere) (w : E2) : E3 :=
  (‖w‖^2+4)⁻¹ • ((4:ℝ) • planeEmbed p w+(‖w‖^2-4) • (p:E3))
def ambientForward (p : Sphere) (x : E3) : E2 := tangentEuclideanEquiv p (stereoToFun (p:E3) x)

theorem chart_forward_formula (p x : Sphere) : chart p x=ambientForward p (x:E3) := rfl
theorem chart_inverse_ambient (p : Sphere) (w : E2) : ((chart p).symm w:E3)=ambientInverse p w := by
  have h := stereographic'_symm_apply p w
  change ((chart p).symm w:E3)=
    (‖planeEmbed p w‖^2+4)⁻¹ • (4:ℝ) • planeEmbed p w+
    (‖planeEmbed p w‖^2+4)⁻¹ • (‖planeEmbed p w‖^2-4) • (p:E3) at h
  rw [planeEmbed_norm] at h
  simpa only [ambientInverse,smul_add] using h

theorem ambientInverse_eq_mathlib (p : Sphere) :
    ambientInverse p=stereoInvFunAux (p:E3) ∘ planeEmbed p := by
  funext w
  simp [ambientInverse,stereoInvFunAux,planeEmbed_norm]
theorem ambientInverse_smooth (p : Sphere) : ContDiff ℝ ∞ (ambientInverse p) := by
  rw [ambientInverse_eq_mathlib]
  exact contDiff_stereoInvFunAux.comp (planeEmbed p).contDiff
theorem ambientForward_smooth (p : Sphere) :
    ContDiffOn ℝ ∞ (ambientForward p) {x | inner ℝ (p:E3) x≠1} :=
  (tangentEuclideanEquiv p).contDiff.comp_contDiffOn contDiffOn_stereoToFun

/-- Actual coordinate change, including its actual overlap domain. -/
def overlap (p q : Sphere) : Set E2 := {w | (chart p).symm w≠q}
def transition (p q : Sphere) : E2 → E2 := ambientForward q ∘ ambientInverse p
theorem transition_actual (p q : Sphere) (w : E2) :
    transition p q w=chart q ((chart p).symm w) := by
  rw [chart_forward_formula,chart_inverse_ambient]
  rfl

theorem transition_smooth (p q : Sphere) : ContDiffOn ℝ ∞ (transition p q) (overlap p q) := by
  apply (ambientForward_smooth q).comp (ambientInverse_smooth p).contDiffOn
  intro w hw
  change inner ℝ (q:E3) (ambientInverse p w)≠1
  rw [←chart_inverse_ambient]
  intro h
  have he := (sphere_ext_iff q ((chart p).symm w)).mpr h
  exact hw he.symm

theorem transition_inverse (p q : Sphere) {w : E2} (hw : w∈overlap p q) :
    transition q p (transition p q w)=w := by
  have hq : (chart p).symm w∈(chart q).source := by simpa [chart_source] using hw
  rw [transition_actual,transition_actual,(chart q).left_inv hq]
  exact (chart p).right_inv (by simp [chart_target])

/-- The imported sphere is actually a smooth/analytic two-dimensional
manifold; this is the existing constructed atlas instance, not new data fields. -/
theorem sphere_is_analytic_manifold : IsManifold (𝓡 2) ω Sphere := inferInstance

/- P4036 SOURCE ONLY. Actual stereographic inverse derivative and round
metric pullback, on the full chart target, including each opposite pole. -/

def denominator (w : E2) : ℝ := ‖w‖^2+4
def numerator (p : Sphere) (w : E2) : E3 :=
  (4:ℝ) • planeEmbed p w+(‖w‖^2-4) • (p:E3)
theorem denominator_positive (w : E2) : 0< denominator w := by unfold denominator; positivity

def inverseDerivative (p : Sphere) (w : E2) : E2 →L[ℝ] E3 :=
  (denominator w)⁻¹ • ((4:ℝ) • planeEmbed p+(2 • innerSL ℝ w).smulRight (p:E3))+
    ((-(denominator w^2)⁻¹) • (2 • innerSL ℝ w)).smulRight (numerator p w)

theorem inverse_hasFDerivAt (p : Sphere) (w : E2) :
    HasFDerivAt (ambientInverse p) (inverseDerivative p w) w := by
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hd : HasFDerivAt denominator (2 • innerSL ℝ w) w := by
    simpa [denominator] using hn.add (hasFDerivAt_const (4:ℝ) w)
  have hi := (hasDerivAt_inv (ne_of_gt (denominator_positive w))).comp_hasFDerivAt w hd
  have hA : HasFDerivAt (numerator p)
      ((4:ℝ) • planeEmbed p+(2 • innerSL ℝ w).smulRight (p:E3)) w := by
    convert ((planeEmbed p).hasFDerivAt.const_smul (4:ℝ)).add
      ((hn.sub (hasFDerivAt_const (4:ℝ) w)).smul_const (p:E3)) using 1 <;>
      simp [numerator]
  exact hi.smul hA

theorem inverseDerivative_apply (p : Sphere) (w u : E2) :
    inverseDerivative p w u=
      (denominator w)⁻¹ • ((4:ℝ) • planeEmbed p u+(2*inner ℝ w u) • (p:E3))-
        (2*inner ℝ w u/(denominator w)^2) • numerator p w := by
  simp [inverseDerivative,smul_smul,div_eq_mul_inv,sub_eq_add_neg]
  module

/-- Exact round-metric pullback in the actual scale2 stereographic coordinates.
At w=0 this is the opposite pole, and the conformal coefficient is1. -/
theorem inverse_round_pullback (p : Sphere) (w u v : E2) :
    inner ℝ (inverseDerivative p w u) (inverseDerivative p w v)=
      16/(‖w‖^2+4)^2*inner ℝ u v := by
  rw [inverseDerivative_apply,inverseDerivative_apply]
  simp only [numerator,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,planeEmbed_inner,pole_plane_inner,plane_pole_inner,pole_inner,
    mul_zero,zero_mul,zero_add,add_zero,real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply,star_trivial,planeEmbed_norm,norm_eq_of_mem_sphere,one_pow]
  rw [real_inner_comm u w,real_inner_comm v w]
  unfold denominator
  field_simp [ne_of_gt (denominator_positive w)]
  <;> ring

theorem actual_stereographic_round_pullback (p : Sphere) (w u v : E2) :
    inner ℝ (fderiv ℝ (ambientInverse p) w u) (fderiv ℝ (ambientInverse p) w v)=
      16/(‖w‖^2+4)^2*inner ℝ u v := by
  rw [(inverse_hasFDerivAt p w).fderiv]
  exact inverse_round_pullback p w u v

theorem ambientInverse_norm (p : Sphere) (w : E2) : ‖ambientInverse p w‖=1 := by
  rw [←chart_inverse_ambient]
  exact norm_eq_of_mem_sphere ((chart p).symm w)

theorem inverseDerivative_tangent (p : Sphere) (w u : E2) :
    inverseDerivative p w u∈Tangent ((chart p).symm w) := by
  have hd := (inverse_hasFDerivAt p w).norm_sq
  have hf : (fun z : E2 => ‖ambientInverse p z‖^2)=(fun _ => (1:ℝ)) := by
    funext z
    rw [ambientInverse_norm]
    norm_num
  rw [hf] at hd
  have he := hd.unique (hasFDerivAt_const (1:ℝ) w)
  have hu := congrArg (fun L : E2 →L[ℝ] ℝ => L u) he
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,smul_eq_mul,ContinuousLinearMap.zero_apply] at hu
  simp only [two_smul] at hu
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [chart_inverse_ambient]
  linarith

def inverseTangentMap (p : Sphere) (w : E2) : E2 →L[ℝ] Tangent ((chart p).symm w) :=
  (inverseDerivative p w).codRestrict (Tangent ((chart p).symm w)) (inverseDerivative_tangent p w)

theorem intrinsic_stereographic_return (p : Sphere) (w u v : E2) :
    round ((chart p).symm w) (inverseTangentMap p w u) (inverseTangentMap p w v)=
      16/(‖w‖^2+4)^2*inner ℝ u v := inverse_round_pullback p w u v

theorem stereo_round_coefficient_positive (w : E2) : 0<16/(‖w‖^2+4)^2 := by positivity
theorem stereo_round_coefficient_smooth : ContDiff ℝ ∞ (fun w : E2 => 16/(‖w‖^2+4)^2) := by
  have hn : ContDiff ℝ ∞ (fun w : E2 => ‖w‖^2) := contDiff_norm_sq ℝ
  exact contDiff_const.div ((hn.add contDiff_const).pow 2) (fun w => by positivity)

/-- The derivative is an earned tangent isomorphism, not merely a formal
coefficient array on a declared plane. -/
theorem inverseTangentMap_injective (p : Sphere) (w : E2) :
    Function.Injective (inverseTangentMap p w) := by
  intro u v huv
  have hzero : inverseTangentMap p w (u-v)=0 := by rw [map_sub,huv,sub_self]
  have hm := intrinsic_stereographic_return p w (u-v) (u-v)
  rw [hzero] at hm
  have hp := stereo_round_coefficient_positive w
  have hn : ‖u-v‖^2=0 := by
    rw [round_positive,real_inner_self_eq_norm_sq] at hm
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (ne_of_gt hp)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))

def inverseTangentEquiv (p : Sphere) (w : E2) : E2 ≃ₗ[ℝ] Tangent ((chart p).symm w) :=
  LinearEquiv.ofInjectiveOfFinrankEq (inverseTangentMap p w).toLinearMap
    (inverseTangentMap_injective p w) (by simp [E2,tangent_finrank])

/- P4036 SOURCE ONLY. Actual Euler parametrization of the unit sphere and
actual coordinate derivative. The parametrization is periodic and collapses
phi at the poles; injectivity is only claimed on the stated regular window. -/

abbrev angleProj (a : Fin 2) : E2 →L[ℝ] ℝ :=
  PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 2 => ℝ) a
abbrev toE3 : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

def eulerAmbient (x : E2) : E3 :=
  vec3 (Real.sin (x 0)*Real.cos (x 1)) (Real.sin (x 0)*Real.sin (x 1)) (Real.cos (x 0))

theorem eulerAmbient_norm (x : E2) : ‖eulerAmbient x‖=1 := by
  have hs := Real.sin_sq_add_cos_sq (x 0)
  have ht := Real.sin_sq_add_cos_sq (x 1)
  have hn : ‖eulerAmbient x‖^2=1 := by
    rw [eulerAmbient,vec3_norm_sq]
    calc
      _ = (Real.sin (x 0))^2*((Real.sin (x 1))^2+(Real.cos (x 1))^2)+(Real.cos (x 0))^2 := by ring
      _ = 1 := by rw [ht]; nlinarith
  nlinarith [norm_nonneg (eulerAmbient x)]

def eulerMap (x : E2) : Sphere := ⟨eulerAmbient x,by
  rw [mem_sphere_zero_iff_norm]
  exact eulerAmbient_norm x⟩

theorem eulerAmbient_smooth : ContDiff ℝ ∞ eulerAmbient := by
  unfold eulerAmbient vec3
  apply toE3.contDiff.comp
  apply contDiff_pi.mpr
  intro a
  fin_cases a
  · change ContDiff ℝ ∞ (fun x : E2 => Real.sin (x 0)*Real.cos (x 1))
    exact (angleProj 0).contDiff.sin.mul (angleProj 1).contDiff.cos
  · change ContDiff ℝ ∞ (fun x : E2 => Real.sin (x 0)*Real.sin (x 1))
    exact (angleProj 0).contDiff.sin.mul (angleProj 1).contDiff.sin
  · change ContDiff ℝ ∞ (fun x : E2 => Real.cos (x 0))
    exact (angleProj 0).contDiff.cos

theorem eulerMap_smooth : ContMDiff 𝓘(ℝ,E2) (𝓡 2) ∞ eulerMap := by
  exact eulerAmbient_smooth.contMDiff.codRestrict_sphere
    (fun x => by rw [mem_sphere_zero_iff_norm]; exact eulerAmbient_norm x)

def eulerDerivative (x : E2) : E2 →L[ℝ] E3 :=
  toE3.comp (ContinuousLinearMap.pi (fun a =>
    ![Real.sin (x 0) • (-Real.sin (x 1) • angleProj 1)+
        Real.cos (x 1) • (Real.cos (x 0) • angleProj 0),
      Real.sin (x 0) • (Real.cos (x 1) • angleProj 1)+
        Real.sin (x 1) • (Real.cos (x 0) • angleProj 0),
      -Real.sin (x 0) • angleProj 0] a))

theorem euler_hasFDerivAt (x : E2) : HasFDerivAt eulerAmbient (eulerDerivative x) x := by
  have hθ : HasFDerivAt (fun y : E2 => y 0) (angleProj 0) x := (angleProj 0).hasFDerivAt
  have hφ : HasFDerivAt (fun y : E2 => y 1) (angleProj 1) x := (angleProj 1).hasFDerivAt
  have h0 := hθ.sin.mul hφ.cos
  have h1 := hθ.sin.mul hφ.sin
  have h2 := hθ.cos
  have hvec : HasFDerivAt (fun y : E2 =>
      ![Real.sin (y 0)*Real.cos (y 1),Real.sin (y 0)*Real.sin (y 1),Real.cos (y 0)])
      (ContinuousLinearMap.pi (fun a =>
        ![Real.sin (x 0) • (-Real.sin (x 1) • angleProj 1)+
            Real.cos (x 1) • (Real.cos (x 0) • angleProj 0),
          Real.sin (x 0) • (Real.cos (x 1) • angleProj 1)+
            Real.sin (x 1) • (Real.cos (x 0) • angleProj 0),
          -Real.sin (x 0) • angleProj 0] a)) x := by
    apply hasFDerivAt_pi.mpr
    intro a
    fin_cases a
    · change HasFDerivAt (fun y : E2 => Real.sin (y 0)*Real.cos (y 1))
        (Real.sin (x 0) • (-Real.sin (x 1) • angleProj 1)+
          Real.cos (x 1) • (Real.cos (x 0) • angleProj 0)) x
      exact h0
    · simpa using h1
    · change HasFDerivAt (fun y : E2 => Real.cos (y 0)) (-Real.sin (x 0) • angleProj 0) x
      exact h2
  exact toE3.hasFDerivAt.comp x hvec

theorem eulerDerivative_apply (x u : E2) :
    eulerDerivative x u=vec3
      (Real.cos (x 0)*Real.cos (x 1)*u 0-Real.sin (x 0)*Real.sin (x 1)*u 1)
      (Real.cos (x 0)*Real.sin (x 1)*u 0+Real.sin (x 0)*Real.cos (x 1)*u 1)
      (-Real.sin (x 0)*u 0) := by
  ext a
  fin_cases a <;> simp [eulerDerivative,toE3,angleProj,vec3,smul_eq_mul] <;> ring

/-- Full mixed pullback, not just a diagonal length calculation. -/
theorem euler_round_pullback (x u v : E2) :
    inner ℝ (eulerDerivative x u) (eulerDerivative x v)=
      u 0*v 0+(Real.sin (x 0))^2*u 1*v 1 := by
  rw [eulerDerivative_apply,eulerDerivative_apply,inner_vec3]
  have hθ := Real.sin_sq_add_cos_sq (x 0)
  have hφ := Real.sin_sq_add_cos_sq (x 1)
  calc
    _ = ((Real.cos (x 0))^2*((Real.sin (x 1))^2+(Real.cos (x 1))^2)+(Real.sin (x 0))^2)*u 0*v 0+
        (Real.sin (x 0))^2*((Real.sin (x 1))^2+(Real.cos (x 1))^2)*u 1*v 1 := by ring
    _ = _ := by
      have hθ' : (Real.cos (x 0))^2+(Real.sin (x 0))^2=1 := by nlinarith
      rw [hφ]
      simp only [mul_one,one_mul,hθ']

theorem actual_Euler_round_pullback (x u v : E2) :
    inner ℝ (fderiv ℝ eulerAmbient x u) (fderiv ℝ eulerAmbient x v)=
      u 0*v 0+(Real.sin (x 0))^2*u 1*v 1 := by
  rw [(euler_hasFDerivAt x).fderiv]
  exact euler_round_pullback x u v

theorem eulerDerivative_tangent (x u : E2) : eulerDerivative x u∈Tangent (eulerMap x) := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [show (eulerMap x:E3)=eulerAmbient x by rfl,eulerAmbient,eulerDerivative_apply,inner_vec3]
  have hφ := Real.sin_sq_add_cos_sq (x 1)
  calc
    _ = Real.sin (x 0)*Real.cos (x 0)*
      ((Real.sin (x 1))^2+(Real.cos (x 1))^2-1)*u 0 := by ring
    _ = 0 := by rw [hφ]; ring

def eulerTangentMap (x : E2) : E2 →L[ℝ] Tangent (eulerMap x) :=
  (eulerDerivative x).codRestrict (Tangent (eulerMap x)) (eulerDerivative_tangent x)

theorem intrinsic_Euler_return (x u v : E2) :
    round (eulerMap x) (eulerTangentMap x u) (eulerTangentMap x v)=
      u 0*v 0+(Real.sin (x 0))^2*u 1*v 1 := euler_round_pullback x u v

def eulerDomain : Set E2 := {x | x 0∈Ioo (0:ℝ) Real.pi ∧ x 1∈Ioo (-Real.pi) Real.pi}

theorem eulerDerivative_injective {x : E2} (hx : x∈eulerDomain) : Function.Injective (eulerTangentMap x) := by
  intro u v huv
  have h0 : eulerTangentMap x (u-v)=0 := by rw [map_sub,huv,sub_self]
  have hm := intrinsic_Euler_return x (u-v) (u-v)
  rw [h0] at hm
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hz0 : (u-v) 0=0 := by
    simp only [round,Submodule.coe_zero,inner_zero_left] at hm
    nlinarith [sq_nonneg (Real.sin (x 0)*(u-v) 1)]
  have hz1 : (u-v) 1=0 := by
    simp only [round,Submodule.coe_zero,inner_zero_left] at hm
    have hp : (Real.sin (x 0))^2*((u-v) 1)^2=0 := by nlinarith
    have hz := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 (ne_of_gt hs))
    nlinarith
  ext a
  fin_cases a
  · change u 0=v 0
    change u 0-v 0=0 at hz0
    exact sub_eq_zero.mp hz0
  · change u 1=v 1
    change u 1-v 1=0 at hz1
    exact sub_eq_zero.mp hz1

theorem eulerMap_injective_regular : Set.InjOn eulerMap eulerDomain := by
  intro x hx y hy hxy
  have h2 := congrArg (fun p : Sphere => (p:E3) 2) hxy
  have hθ : x 0=y 0 := Real.injOn_cos ⟨hx.1.1.le,hx.1.2.le⟩ ⟨hy.1.1.le,hy.1.2.le⟩
    (by simpa [eulerMap,eulerAmbient,vec3] using h2)
  have hs : Real.sin (y 0)≠0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hy.1.1 hy.1.2)
  have h0 := congrArg (fun p : Sphere => (p:E3) 0) hxy
  have h1 := congrArg (fun p : Sphere => (p:E3) 1) hxy
  have hc : Real.cos (x 1)=Real.cos (y 1) := by
    apply mul_left_cancel₀ hs
    simpa [eulerMap,eulerAmbient,vec3,hθ] using h0
  have hsin : Real.sin (x 1)=Real.sin (y 1) := by
    apply mul_left_cancel₀ hs
    simpa [eulerMap,eulerAmbient,vec3,hθ] using h1
  have ha := Real.Angle.cos_sin_inj hc hsin
  have hφ := congrArg Real.Angle.toReal ha
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hx.2.1,hx.2.2.le⟩,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hy.2.1,hy.2.2.le⟩] at hφ
  ext a
  fin_cases a
  · exact hθ
  · exact hφ

def angles (θ φ : ℝ) : E2 := WithLp.toLp 2 ![θ,φ]
theorem euler_north_all_phi (φ : ℝ) : eulerMap (angles 0 φ)=north := by
  apply Subtype.ext
  simp [eulerMap,eulerAmbient,angles,north,vec3]
theorem euler_south_all_phi (φ : ℝ) : eulerMap (angles Real.pi φ)=south := by
  apply Subtype.ext
  ext a
  fin_cases a <;> simp [eulerMap,eulerAmbient,angles,south,north,vec3]
theorem euler_phi_periodic (θ φ : ℝ) :
    eulerMap (angles θ (φ+2*Real.pi))=eulerMap (angles θ φ) := by
  apply Subtype.ext
  simp [eulerMap,eulerAmbient,angles,Real.sin_add_two_pi,Real.cos_add_two_pi]
theorem euler_meridian_boundary (θ : ℝ) :
    eulerMap (angles θ (-Real.pi))=eulerMap (angles θ Real.pi) := by
  apply Subtype.ext
  simp [eulerMap,eulerAmbient,angles]

/- P4036 SOURCE ONLY. A full-sphere product target using the actual P4019
radius. The spacelike radial line mixes with p-perp in the explicit stable
frame; no continuous global frame on the sphere's tangent bundle is assumed. -/

abbrev ProductSpace := E2 × Sphere
def productDomain : Set ProductSpace := {x | x.1 0*x.1 1<1}
abbrev Fiber (x : ProductSpace) := E2 × Tangent x.2
abbrev StableModel := ℝ × E3
abbrev ProductModel := (𝓘(ℝ,E2)).prod (𝓡 2)

/-- Product tangent identification, through the independently earned actual
sphere inclusion derivative, on the actual product manifold E2 x S2. -/
def actualProductTangentEquiv (x : ProductSpace) : TangentSpace ProductModel x ≃ₗ[ℝ] Fiber x :=
  (LinearEquiv.refl ℝ E2).prodCongr (manifoldTangentEquiv x.2)

theorem fiber_finrank (x : ProductSpace) : finrank ℝ (Fiber x)=4 := by
  simp [Fiber,E2,Module.finrank_prod,tangent_finrank]
theorem actual_product_dimension (x : ProductSpace) : finrank ℝ (TangentSpace ProductModel x)=4 := by
  rw [(actualProductTangentEquiv x).finrank_eq,fiber_finrank]

def productRadius (M : ℝ) (hM : 0< M) (x : ProductSpace) : ℝ :=
  C2Kruskal.radius M hM (x.1 0*x.1 1)
def productC (M : ℝ) (hM : 0< M) (x : ProductSpace) : ℝ :=
  16*M^3/productRadius M hM x*Real.exp (-productRadius M hM x/(2*M))
theorem productRadius_positive (M : ℝ) (hM : 0< M) {x : ProductSpace} (hx : x∈productDomain) :
    0< productRadius M hM x := (C2Kruskal.radius_spec M hM hx).1
theorem productC_positive (M : ℝ) (hM : 0< M) {x : ProductSpace} (hx : x∈productDomain) :
    0< productC M hM x := by
  unfold productC
  exact mul_pos (div_pos (by positivity) (productRadius_positive M hM hx)) (Real.exp_pos _)

def productPairing (M : ℝ) (hM : 0< M) (x : ProductSpace) (u v : Fiber x) : ℝ :=
  -productC M hM x*(u.1 0*v.1 1+u.1 1*v.1 0)+
    (productRadius M hM x)^2*round x.2 u.2 v.2

def perpendicularPart (p : Sphere) (y : E3) : Tangent p :=
  ⟨y-inner ℝ (p:E3) y • (p:E3),by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_right,inner_smul_right,pole_inner]⟩

theorem perpendicular_inner (p : Sphere) (y z : E3) :
    round p (perpendicularPart p y) (perpendicularPart p z)=
      inner ℝ y z-inner ℝ (p:E3) y*inner ℝ (p:E3) z := by
  simp only [round,perpendicularPart,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,pole_inner]
  rw [real_inner_comm y (p:E3)]
  ring

/-- Global stable Lorentz frame. The normal component < p,y> is assigned to
the radial spacelike direction, and y-< p,y>p to the angular tangent. -/
def productFrame (M : ℝ) (hM : 0< M) (x : ProductSpace) (y : StableModel) : Fiber x :=
  (WithLp.toLp 2 ![y.1+inner ℝ (x.2:E3) y.2,
      (y.1-inner ℝ (x.2:E3) y.2)/(2*productC M hM x)],
    (productRadius M hM x)⁻¹ • perpendicularPart x.2 y.2)
def productUnframe (M : ℝ) (hM : 0< M) (x : ProductSpace) (u : Fiber x) : StableModel :=
  ((u.1 0+2*productC M hM x*u.1 1)/2,
    ((u.1 0-2*productC M hM x*u.1 1)/2) • (x.2:E3)+productRadius M hM x • (u.2:E3))

theorem productFrame_left_inverse (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain)
    (y : StableModel) : productUnframe M hM x (productFrame M hM x y)=y := by
  have hr := ne_of_gt (productRadius_positive M hM hx)
  have hC := ne_of_gt (productC_positive M hM hx)
  apply Prod.ext
  · simp [productFrame,productUnframe]
    field_simp [hC]
    <;> ring
  · ext a
    simp [productFrame,productUnframe,perpendicularPart,smul_eq_mul]
    field_simp [hr,hC]
    <;> ring

theorem productFrame_right_inverse (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain)
    (u : Fiber x) : productFrame M hM x (productUnframe M hM x u)=u := by
  have hr := ne_of_gt (productRadius_positive M hM hx)
  have hC := ne_of_gt (productC_positive M hM hx)
  have hu : inner ℝ (x.2:E3) (u.2:E3)=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2.property
  apply Prod.ext
  · ext a
    fin_cases a <;>
      simp [productFrame,productUnframe,inner_add_right,inner_smul_right,pole_inner,hu]
      <;> field_simp [hC] <;> ring
  · apply Subtype.ext
    ext a
    simp [productFrame,productUnframe,perpendicularPart,inner_add_right,inner_smul_right,pole_inner,hu,smul_eq_mul]
    field_simp [hr,hC]
    <;> ring

def productFrameEquiv (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain) :
    StableModel ≃ₗ[ℝ] Fiber x where
  toFun := productFrame M hM x
  invFun := productUnframe M hM x
  left_inv := productFrame_left_inverse M hM x hx
  right_inv := productFrame_right_inverse M hM x hx
  map_add' := by
    intro y z
    apply Prod.ext
    · ext a; fin_cases a <;> simp [productFrame,inner_add_right] <;> ring
    · apply Subtype.ext; ext a; simp [productFrame,perpendicularPart,inner_add_right,smul_eq_mul]; ring
  map_smul' := by
    intro c y
    apply Prod.ext
    · ext a; fin_cases a <;> simp [productFrame,inner_smul_right,smul_eq_mul] <;> ring
    · apply Subtype.ext; ext a; simp [productFrame,perpendicularPart,inner_smul_right,smul_eq_mul]; ring

/-- Full Lorentzian signature (-,+,+,+), from an actual invertible stable
frame on every angular point, including both poles. -/
theorem productFrame_pairing (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain)
    (y z : StableModel) :
    productPairing M hM x (productFrame M hM x y) (productFrame M hM x z)=
      -y.1*z.1+inner ℝ y.2 z.2 := by
  have hr := ne_of_gt (productRadius_positive M hM hx)
  have hC := ne_of_gt (productC_positive M hM hx)
  change -productC M hM x*
    ((y.1+inner ℝ (x.2:E3) y.2)*((z.1-inner ℝ (x.2:E3) z.2)/(2*productC M hM x))+
      ((y.1-inner ℝ (x.2:E3) y.2)/(2*productC M hM x))*(z.1+inner ℝ (x.2:E3) z.2))+
    (productRadius M hM x)^2*inner ℝ
      ((productRadius M hM x)⁻¹ • (perpendicularPart x.2 y.2:E3))
      ((productRadius M hM x)⁻¹ • (perpendicularPart x.2 z.2:E3))=
    -y.1*z.1+inner ℝ y.2 z.2
  simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
  rw [show inner ℝ (perpendicularPart x.2 y.2:E3) (perpendicularPart x.2 z.2:E3)=
    inner ℝ y.2 z.2-inner ℝ (x.2:E3) y.2*inner ℝ (x.2:E3) z.2 from perpendicular_inner x.2 y.2 z.2]
  field_simp [hr,hC]
  <;> ring

def stableBasis (a : Fin 4) : StableModel :=
  ![(1,vec3 0 0 0),(0,vec3 1 0 0),(0,vec3 0 1 0),(0,vec3 0 0 1)] a
theorem actual_global_Lorentz_Gram (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain) :
    (fun a b : Fin 4 => productPairing M hM x
      (productFrame M hM x (stableBasis a)) (productFrame M hM x (stableBasis b)))=
      Matrix.diagonal (fun a : Fin 4 => if a=0 then -1 else 1) := by
  have hv0 : vec3 0 0 0=0 := by ext a; fin_cases a <;> rfl
  have hv1 : ‖vec3 1 0 0‖=1 := by
    have h := vec3_norm_sq 1 0 0
    nlinarith [norm_nonneg (vec3 1 0 0)]
  have hv2 : ‖vec3 0 1 0‖=1 := by
    have h := vec3_norm_sq 0 1 0
    nlinarith [norm_nonneg (vec3 0 1 0)]
  have hv3 : ‖vec3 0 0 1‖=1 := by
    have h := vec3_norm_sq 0 0 1
    nlinarith [norm_nonneg (vec3 0 0 1)]
  ext a b
  rw [productFrame_pairing M hM x hx]
  fin_cases a <;> fin_cases b <;> norm_num [stableBasis,inner_vec3,Matrix.diagonal_apply,hv0,hv1,hv2,hv3]

theorem productPairing_nondegenerate (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain)
    (u : Fiber x) (hu : ∀ v,productPairing M hM x u v=0) : u=0 := by
  let y := productUnframe M hM x u
  have hy : y=0 := by
    have htime := hu (productFrame M hM x (1,0))
    rw [←productFrame_right_inverse M hM x hx u,productFrame_pairing M hM x hx] at htime
    have ht : y.1=0 := by simpa [y] using htime
    have hspace := hu (productFrame M hM x (0,y.2))
    rw [←productFrame_right_inverse M hM x hx u,productFrame_pairing M hM x hx] at hspace
    have hn : ‖y.2‖^2=0 := by simpa [y,real_inner_self_eq_norm_sq] using hspace
    apply Prod.ext
    · exact ht
    · apply norm_eq_zero.mp; nlinarith [norm_nonneg y.2]
  rw [←productFrame_right_inverse M hM x hx u,show productUnframe M hM x u=0 from hy]
  simp [productFrame,perpendicularPart]

def productOrientation (M : ℝ) (hM : 0< M) (x : ProductSpace) : Fiber x := productFrame M hM x (1,0)
theorem productOrientation_unit (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain) :
    productPairing M hM x (productOrientation M hM x) (productOrientation M hM x)= -1 := by
  rw [productOrientation,productFrame_pairing M hM x hx]
  simp

def ProductFuture (M : ℝ) (hM : 0< M) (x : ProductSpace) (u : Fiber x) : Prop :=
  productPairing M hM x u u≤0 ∧ productPairing M hM x u (productOrientation M hM x)≤0
theorem productOrientation_future (M : ℝ) (hM : 0< M) (x : ProductSpace) (hx : x∈productDomain) :
    ProductFuture M hM x (productOrientation M hM x) := by
  constructor <;> rw [productOrientation_unit M hM x hx] <;> norm_num

def bifurcationSphere (p : Sphere) : ProductSpace := (angles 0 0,p)
theorem bifurcationSphere_in_domain (p : Sphere) : bifurcationSphere p∈productDomain := by
  norm_num [bifurcationSphere,productDomain,angles]
theorem bifurcationSphere_injective : Function.Injective bifurcationSphere := by
  intro p q h
  exact congrArg Prod.snd h
theorem bifurcationSphere_smooth : ContMDiff (𝓡 2) ProductModel ∞ bifurcationSphere :=
  contMDiff_const.prodMk contMDiff_id
theorem bifurcationSphere_range : Set.range bifurcationSphere={x : ProductSpace | x.1 0=0 ∧ x.1 1=0} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    simp [bifurcationSphere,angles]
  · intro hx
    refine ⟨x.2,?_⟩
    apply Prod.ext
    · ext a
      fin_cases a
      · simpa [bifurcationSphere,angles] using hx.1.symm
      · simpa [bifurcationSphere,angles] using hx.2.symm
    · rfl
theorem bifurcationSphere_compact : IsCompact (Set.range bifurcationSphere) := by
  have hc : Continuous bifurcationSphere := continuous_const.prodMk continuous_id
  simpa only [Set.image_univ] using (isCompact_univ : IsCompact (univ : Set Sphere)).image hc

def bifurcationHomeomorph : Sphere ≃ₜ {x : ProductSpace | x.1 0=0 ∧ x.1 1=0} where
  toFun p := ⟨bifurcationSphere p,by simp [bifurcationSphere,angles]⟩
  invFun x := x.val.2
  left_inv := fun _ => rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · ext a
      fin_cases a
      · simpa [bifurcationSphere,angles] using x.property.1.symm
      · simpa [bifurcationSphere,angles] using x.property.2.symm
    · rfl
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_snd.comp continuous_subtype_val
theorem full_horizon_axes (U V : ℝ) (p : Sphere) :
    (angles 0 V,p)∈productDomain ∧ (angles U 0,p)∈productDomain := by
  constructor <;> norm_num [productDomain,angles]
theorem product_horizon_radius (M : ℝ) (hM : 0< M) (x : ProductSpace)
    (hx : x.1 0=0 ∨ x.1 1=0) : productRadius M hM x=2*M := by
  rcases hx with hx | hx <;> simp [productRadius,hx,C2Kruskal.radius_zero]
theorem full_bifurcation_round_return (M : ℝ) (hM : 0< M) (p : Sphere) (u v : Tangent p) :
    productPairing M hM (bifurcationSphere p) (0,u) (0,v)=(2*M)^2*round p u v := by
  simp [productPairing,productRadius,bifurcationSphere,angles,C2Kruskal.radius_zero]

/-- Exact full-sphere target return to the old Euler angular metric. The
angular vectors here are the actual coordinate derivatives proved above. -/
theorem product_Euler_pullback (M : ℝ) (hM : 0< M) (uv θφ a b u v : E2) :
    productPairing M hM (uv,eulerMap θφ) (a,eulerTangentMap θφ u) (b,eulerTangentMap θφ v)=
      -productC M hM (uv,eulerMap θφ)*(a 0*b 1+a 1*b 0)+
        (productRadius M hM (uv,eulerMap θφ))^2*
          (u 0*v 0+(Real.sin (θφ 0))^2*u 1*v 1) := by
  rw [productPairing,intrinsic_Euler_return]

theorem product_stereo_pullback (M : ℝ) (hM : 0< M) (uv : E2) (p : Sphere) (w a b u v : E2) :
    productPairing M hM (uv,(chart p).symm w) (a,inverseTangentMap p w u) (b,inverseTangentMap p w v)=
      -productC M hM (uv,(chart p).symm w)*(a 0*b 1+a 1*b 0)+
        (productRadius M hM (uv,(chart p).symm w))^2*(16/(‖w‖^2+4)^2)*inner ℝ u v := by
  rw [productPairing,intrinsic_stereographic_return]
  ring

/- P4036 SOURCE ONLY. Actual sphere-chart coefficient smoothness of the full
product metric/time orientation, and exact return of the old Kruskal patch. -/

abbrev StereoCoordinates := E2 × E2
def coordinateDomain : Set StereoCoordinates := {z | z.1 0*z.1 1<1}
def coordinateRadius (M : ℝ) (hM : 0< M) (z : StereoCoordinates) : ℝ :=
  C2Kruskal.radius M hM (z.1 0*z.1 1)
def coordinateC (M : ℝ) (hM : 0< M) (z : StereoCoordinates) : ℝ :=
  16*M^3/coordinateRadius M hM z*Real.exp (-coordinateRadius M hM z/(2*M))
def coordinatePairing (M : ℝ) (hM : 0< M) (z u v : StereoCoordinates) : ℝ :=
  -coordinateC M hM z*(u.1 0*v.1 1+u.1 1*v.1 0)+
    (coordinateRadius M hM z)^2*(16/(‖z.2‖^2+4)^2)*inner ℝ u.2 v.2

theorem productDomain_open : IsOpen productDomain := by
  exact isOpen_lt
    (((angleProj 0).continuous.comp continuous_fst).mul
      ((angleProj 1).continuous.comp continuous_fst)) continuous_const

def productOpen : TopologicalSpace.Opens ProductSpace := ⟨productDomain,productDomain_open⟩
abbrev FullTarget := productOpen
theorem fullTarget_is_analytic_manifold : IsManifold ProductModel ω FullTarget := inferInstance
theorem fullTarget_dimension (x : FullTarget) : finrank ℝ (TangentSpace ProductModel x)=4 := by
  change finrank ℝ (E2 × E2)=4
  simp [E2,Module.finrank_prod]
theorem coordinateDomain_open : IsOpen coordinateDomain := by
  exact isOpen_lt
    (((angleProj 0).continuous.comp continuous_fst).mul
      ((angleProj 1).continuous.comp continuous_fst)) continuous_const

theorem coordinateRadius_positive (M : ℝ) (hM : 0< M) {z : StereoCoordinates} (hz : z∈coordinateDomain) :
    0< coordinateRadius M hM z := (C2Kruskal.radius_spec M hM hz).1
theorem coordinateC_positive (M : ℝ) (hM : 0< M) {z : StereoCoordinates} (hz : z∈coordinateDomain) :
    0< coordinateC M hM z := by
  unfold coordinateC
  exact mul_pos (div_pos (by positivity) (coordinateRadius_positive M hM hz)) (Real.exp_pos _)

theorem coordinateRadius_smooth (M : ℝ) (hM : 0< M) :
    ContDiffOn ℝ ∞ (coordinateRadius M hM) coordinateDomain := by
  intro z hz
  have h0 : ContDiffAt ℝ ∞ (fun y : StereoCoordinates => y.1 0) z :=
    (angleProj 0).contDiff.contDiffAt.comp z contDiff_fst.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : StereoCoordinates => y.1 1) z :=
    (angleProj 1).contDiff.contDiffAt.comp z contDiff_fst.contDiffAt
  exact ((C2Kruskal.radius_analyticAt M hM hz).contDiffAt.comp z (h0.mul h1)).contDiffWithinAt

theorem coordinateC_smooth (M : ℝ) (hM : 0< M) : ContDiffOn ℝ ∞ (coordinateC M hM) coordinateDomain := by
  have hr := coordinateRadius_smooth M hM
  have hquot : ContDiffOn ℝ ∞ (fun z => 16*M^3/coordinateRadius M hM z) coordinateDomain :=
    contDiffOn_const.div hr (fun z hz => ne_of_gt (coordinateRadius_positive M hM hz))
  exact hquot.mul (hr.neg.div_const (2*M)).exp

/-- These are the actual metric coefficients in EVERY stereographic chart
of the product, from product_stereo_pullback; positivity removes all denominators. -/
theorem coordinatePairing_smooth (M : ℝ) (hM : 0< M) (u v : StereoCoordinates) :
    ContDiffOn ℝ ∞ (fun z => coordinatePairing M hM z u v) coordinateDomain := by
  have hr := coordinateRadius_smooth M hM
  have hC := coordinateC_smooth M hM
  have hs : ContDiff ℝ ∞ (fun z : StereoCoordinates => 16/(‖z.2‖^2+4)^2) :=
    stereo_round_coefficient_smooth.comp contDiff_snd
  unfold coordinatePairing
  exact (hC.neg.mul contDiffOn_const).add (((hr.pow 2).mul hs.contDiffOn).mul contDiffOn_const)

def coordinateOrientation (M : ℝ) (hM : 0< M) (z : StereoCoordinates) : StereoCoordinates :=
  (WithLp.toLp 2 ![1,1/(2*coordinateC M hM z)],0)

theorem coordinateOrientation_smooth (M : ℝ) (hM : 0< M) :
    ContDiffOn ℝ ∞ (coordinateOrientation M hM) coordinateDomain := by
  have hC := coordinateC_smooth M hM
  have hV : ContDiffOn ℝ ∞ (fun z => 1/(2*coordinateC M hM z)) coordinateDomain :=
    contDiffOn_const.div (contDiffOn_const.mul hC)
      (fun z hz => mul_ne_zero (by norm_num) (ne_of_gt (coordinateC_positive M hM hz)))
  have hfun : ContDiffOn ℝ ∞ (fun z : StereoCoordinates => ![1,1/(2*coordinateC M hM z)]) coordinateDomain := by
    apply contDiffOn_pi.mpr
    intro a
    fin_cases a
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : StereoCoordinates => (1:ℝ)) coordinateDomain)
    · simpa using hV
  have hrad := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp_contDiffOn hfun
  exact hrad.prodMk contDiffOn_const

theorem orientation_chart_return (M : ℝ) (hM : 0< M) (p : Sphere) (z : StereoCoordinates) :
    productOrientation M hM (z.1,(chart p).symm z.2)=
      ((coordinateOrientation M hM z).1,inverseTangentMap p z.2 (coordinateOrientation M hM z).2) := by
  simp [productOrientation,productFrame,coordinateOrientation,coordinateC,coordinateRadius,productC,productRadius,
    perpendicularPart]

theorem product_coordinate_metric_return (M : ℝ) (hM : 0< M) (p : Sphere) (z u v : StereoCoordinates) :
    productPairing M hM (z.1,(chart p).symm z.2)
      (u.1,inverseTangentMap p z.2 u.2) (v.1,inverseTangentMap p z.2 v.2)=
      coordinatePairing M hM z u v := by
  rw [product_stereo_pullback]
  rfl

def oldToProduct (x : C2Kruskal.Coord) : ProductSpace :=
  (angles (x 0) (x 1),eulerMap (angles (x 2) (x 3)))
def oldTangent (x u : C2Kruskal.Coord) : Fiber (oldToProduct x) :=
  (angles (u 0) (u 1),eulerTangentMap (angles (x 2) (x 3)) (angles (u 2) (u 3)))

def radialCoordinates : C2Kruskal.Coord →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a =>
      ![(ContinuousLinearMap.proj 0 : C2Kruskal.Coord →L[ℝ] ℝ),ContinuousLinearMap.proj 1] a))
def angularCoordinates : C2Kruskal.Coord →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a =>
      ![(ContinuousLinearMap.proj 2 : C2Kruskal.Coord →L[ℝ] ℝ),ContinuousLinearMap.proj 3] a))
theorem radialCoordinates_apply (x : C2Kruskal.Coord) : radialCoordinates x=angles (x 0) (x 1) := by
  ext a
  fin_cases a <;> rfl

theorem angularCoordinates_apply (x : C2Kruskal.Coord) : angularCoordinates x=angles (x 2) (x 3) := by
  ext a
  fin_cases a <;> rfl

def oldAmbientMap (x : C2Kruskal.Coord) : E2 × E3 :=
  (radialCoordinates x,eulerAmbient (angularCoordinates x))
def oldAmbientDerivative (x : C2Kruskal.Coord) : C2Kruskal.Coord →L[ℝ] E2 × E3 :=
  radialCoordinates.prod ((eulerDerivative (angularCoordinates x)).comp angularCoordinates)

theorem oldToProduct_actual_ambient (x : C2Kruskal.Coord) :
    ((oldToProduct x).1,((oldToProduct x).2:E3))=oldAmbientMap x := by
  unfold oldToProduct oldAmbientMap
  rw [radialCoordinates_apply,angularCoordinates_apply]
  rfl

theorem oldAmbient_hasFDerivAt (x : C2Kruskal.Coord) :
    HasFDerivAt oldAmbientMap (oldAmbientDerivative x) x :=
  radialCoordinates.hasFDerivAt.prodMk ((euler_hasFDerivAt (angularCoordinates x)).comp x angularCoordinates.hasFDerivAt)

theorem oldTangent_actual_ambient (x u : C2Kruskal.Coord) :
    fderiv ℝ oldAmbientMap x u=((oldTangent x u).1,((oldTangent x u).2:E3)) := by
  rw [(oldAmbient_hasFDerivAt x).fderiv]
  change (radialCoordinates u,eulerDerivative (angularCoordinates x) (angularCoordinates u))=
    (angles (u 0) (u 1),(eulerTangentMap (angles (x 2) (x 3)) (angles (u 2) (u 3)):E3))
  rw [radialCoordinates_apply,angularCoordinates_apply,angularCoordinates_apply]
  rfl

theorem oldToProduct_in_domain {x : C2Kruskal.Coord} (hx : x∈C2Kruskal.targetDomain) :
    oldToProduct x∈productDomain := by simpa [oldToProduct,productDomain,angles] using hx.1

/-- The complete old target metric, not merely its angular term, returns
exactly. The angular tangent in oldTangent is the actual Euler derivative. -/
theorem old_Kruskal_metric_return (M : ℝ) (hM : 0< M) (x u v : C2Kruskal.Coord) :
    productPairing M hM (oldToProduct x) (oldTangent x u) (oldTangent x v)=
      C2Kruskal.pairing M hM x u v := by
  change productPairing M hM (angles (x 0) (x 1),eulerMap (angles (x 2) (x 3)))
    (angles (u 0) (u 1),eulerTangentMap (angles (x 2) (x 3)) (angles (u 2) (u 3)))
    (angles (v 0) (v 1),eulerTangentMap (angles (x 2) (x 3)) (angles (v 2) (v 3)))=
    C2Kruskal.pairing M hM x u v
  rw [product_Euler_pullback]
  change -C2Kruskal.coefficient M hM x*(u 0*v 1+u 1*v 0)+
    (C2Kruskal.radiusCoord M hM x)^2*(u 2*v 2+(Real.sin (x 2))^2*u 3*v 3)=
    -C2Kruskal.coefficient M hM x*(u 0*v 1+u 1*v 0)+
    (C2Kruskal.radiusCoord M hM x)^2*u 2*v 2+
    (C2Kruskal.radiusCoord M hM x)^2*(Real.sin (x 2))^2*u 3*v 3
  ring

theorem oldToProduct_injective_regular : Set.InjOn oldToProduct C2Kruskal.targetDomain := by
  intro x hx y hy hxy
  have huv := congrArg Prod.fst hxy
  have hpoint := congrArg Prod.snd hxy
  have hxang : angles (x 2) (x 3)∈eulerDomain := by
    simpa [angles,eulerDomain,C2Kruskal.angularChart] using hx.2
  have hyang : angles (y 2) (y 3)∈eulerDomain := by
    simpa [angles,eulerDomain,C2Kruskal.angularChart] using hy.2
  have hang := eulerMap_injective_regular hxang hyang hpoint
  ext a
  fin_cases a
  · simpa [oldToProduct,angles] using congrFun (congrArg WithLp.ofLp huv) 0
  · simpa [oldToProduct,angles] using congrFun (congrArg WithLp.ofLp huv) 1
  · simpa [angles] using congrFun (congrArg WithLp.ofLp hang) 0
  · simpa [angles] using congrFun (congrArg WithLp.ofLp hang) 1

end SixBirdsQGGR.Continuum.C2GlobalSphere
