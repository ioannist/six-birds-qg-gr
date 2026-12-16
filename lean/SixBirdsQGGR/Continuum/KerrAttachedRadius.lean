import SixBirdsQGGR.Continuum.KerrAttachedMetric

/-! P5156 SOURCE ONLY. ORIGINAL V2.C2.FAMILY. Analyticity and actual native
differential/critical-set returns for the EXISTING attachedRadius. No new
global radius, supplied inverse derivative or critical-set field is used.
Root owns compiler/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff
namespace SixBirdsQGGR.Continuum.C2KerrAttachedRadius
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedHausdorff C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
variable (P : C2KerrCornerAttachment.Parameters)

/-! Native coordinate projections are earned directly from the existing
Mathlib product projection derivative. No P5152 causal algebra is repeated. -/
def coordinate (i : Fin 2) (x : Space) : ℝ := x.1 i
def coordinateDifferential (i : Fin 2) (x : Space) : Native x →L[ℝ] ℝ :=
  (angleProj i).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))
theorem coordinate_hasMFDerivAt (i : Fin 2) (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) (coordinate i) x (coordinateDifferential i x) :=
  (angleProj i).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
theorem coordinate_mfderiv (i : Fin 2) (x : Space) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (coordinate i) x X=X.1 i := by
  rw [(coordinate_hasMFDerivAt i x).mfderiv]
  rfl
theorem coordinate_analytic (i : Fin 2) : ContMDiff ProductModel 𝓘(ℝ,ℝ) ω (coordinate i) :=
  (angleProj i).contMDiff.comp contMDiff_fst

def productSDifferential (x : Space) : Native x →L[ℝ] ℝ :=
  -(x.1 1) • coordinateDifferential 0 x-(x.1 0) • coordinateDifferential 1 x
theorem productS_hasMFDerivAt (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) C2KerrCornerAttachment.s x (productSDifferential x) := by
  have h := ((coordinate_hasMFDerivAt 0 x).mul (coordinate_hasMFDerivAt 1 x)).neg
  convert h using 1
  ext X
  simp (config := {congrConsts := false}) only [productSDifferential,coordinate,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring
theorem productS_differential (x : Space) (X : Native x) :
    productSDifferential x X= -(x.1 1)*X.1 0-(x.1 0)*X.1 1 := rfl
theorem productS_analytic : ContMDiff ProductModel 𝓘(ℝ,ℝ) ω C2KerrCornerAttachment.s :=
  ((coordinate_analytic 0).mul (coordinate_analytic 1)).neg

/-- Literal derivative of the existing analytic inverse radial functions. -/
def inverseSlope (inner : Bool) (w : ℝ) : ℝ :=
  if inner then
    (C2KerrInnerBifurcation.radius P w-C2KerrInnerBifurcation.opposite P)/
      (2*C2KerrInnerBifurcation.kappa P*C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.radius P w)*
        C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P w))
  else
    (C2KerrOuterBifurcation.radius P w-C2KerrOuterBifurcation.inner P)/
      (2*C2KerrOuterBifurcation.kappa P*C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.radius P w)*
        C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P w))

theorem radialInverse_analyticAt (inner : Bool) (x : Space) (hx : x∈collarSet P inner) :
    AnalyticAt ℝ (radialInverse P inner) (s x) := by
  have hb := (shrink_spec P inner x hx).1
  cases inner
  · have hc := C2KerrOuterEFCharts.subcollar_subset P hb
    exact (C2KerrOuterBifurcation.radius_collar P _ hc).2.2
  · have hc := C2KerrInnerEFCharts.subcollar_subset P hb
    exact (C2KerrInnerBifurcation.radius_collar P _ hc).2.2

theorem radialInverse_hasDerivAt (inner : Bool) (x : Space) (hx : x∈collarSet P inner) :
    HasDerivAt (radialInverse P inner) (inverseSlope P inner (s x)) (s x) := by
  have hb := (shrink_spec P inner x hx).1
  cases inner
  · exact C2KerrOuterBifurcation.radius_derivative P _ (C2KerrOuterEFCharts.subcollar_subset P hb)
  · exact C2KerrInnerBifurcation.radius_derivative P _ (C2KerrInnerEFCharts.subcollar_subset P hb)

theorem inverseSlope_positive (inner : Bool) (x : Space) (hx : x∈collarSet P inner) :
    0 < inverseSlope P inner (s x) := by
  have hb := (shrink_spec P inner x hx).1
  cases inner
  · have hc := C2KerrOuterBifurcation.radius_collar P _ (C2KerrOuterEFCharts.subcollar_subset P hb)
    exact div_pos (sub_pos.mpr hc.2.1)
      (mul_pos (mul_pos (mul_pos (by norm_num) (C2KerrOuterBifurcation.kappa_positive P))
        (C2KerrOuterBifurcation.R_positive P _)) (C2KerrOuterBifurcation.E_positive P _))
  · have hc := C2KerrInnerBifurcation.radius_collar P _ (C2KerrInnerEFCharts.subcollar_subset P hb)
    apply div_pos_of_neg_of_neg (sub_neg.mpr hc.2.1)
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (C2KerrInnerBifurcation.kappa_negative P))
        (C2KerrInnerBifurcation.R_positive P _)) (C2KerrInnerBifurcation.E_positive P _)

/-- These are native representatives only; the global target throughout
is the already defined C2KerrAttachedHausdorff.attachedRadius. -/
def representative : Piece → Space → ℝ
  | .ef _,x => coordinate 1 x
  | .corner t,x => radialInverse P t.1 (s x)
def representativeDifferential (a : Piece) (x : Space) : Native x →L[ℝ] ℝ :=
  match a with
  | .ef _ => coordinateDifferential 1 x
  | .corner t => inverseSlope P t.1 (s x) • productSDifferential x

theorem radius_parameter_return (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    attachedRadius P (parameter P a x)=representative P a x := by
  have hd : x∈domainSet P a := by rwa [←parameter_source]
  rw [parameter_apply P a ⟨x,hd⟩]
  cases a with
  | ef c => exact oldRadius_chart P c ⟨x,hd⟩
  | corner t => exact (attachedRadius_fullChart P t ⟨x,hd⟩).trans (radialValue_inverse P t.1 x)

theorem representative_analyticAt (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ω (representative P a) x := by
  cases a with
  | ef c => exact (coordinate_analytic 1).contMDiffAt
  | corner t =>
    have hc : x∈collarSet P t.1 := by rwa [parameter_source] at hx
    exact (radialInverse_analyticAt P t.1 x hc).contDiffAt.contMDiffAt.comp x productS_analytic.contMDiffAt

theorem representative_hasMFDerivAt (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) (representative P a) x (representativeDifferential P a x) := by
  cases a with
  | ef c => exact coordinate_hasMFDerivAt 1 x
  | corner t =>
    have hc : x∈collarSet P t.1 := by rwa [parameter_source] at hx
    have hr := (radialInverse_hasDerivAt P t.1 x hc).hasFDerivAt.hasMFDerivAt
    have h := hr.comp x (productS_hasMFDerivAt x)
    convert h using 1
    ext X
    change inverseSlope P t.1 (s x)*(productSDifferential x X)=
      (productSDifferential x X)*inverseSlope P t.1 (s x)
    ring

theorem radius_inverse_return (a : Piece) (z : Attached P) (hz : z∈(parameter P a).target) :
    attachedRadius P z=representative P a ((parameter P a).symm z) := by
  have h := radius_parameter_return P a ((parameter P a).symm z) ((parameter P a).map_target hz)
  rwa [(parameter P a).right_inv hz] at h

/-- Native manifold real analyticity of the EXISTING actual global radius. -/
theorem attachedRadius_analytic : ContMDiff ProductModel 𝓘(ℝ,ℝ) ω (attachedRadius P) := by
  intro z
  obtain ⟨a,ha⟩ := parameter_cover P z
  have hx := (parameter P a).map_target ha
  have h := (representative_analyticAt P a _ hx).comp z (parameter_inverse_analyticAt P a z ha)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter P a).open_target.mem_nhds ha] with w hw
  exact radius_inverse_return P a w hw

theorem attachedRadius_hasMFDerivAt (a : Piece) (z : Attached P)
    (hz : z∈(parameter P a).target) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z
      ((representativeDifferential P a ((parameter P a).symm z)).comp
        (mfderiv ProductModel ProductModel (parameter P a).symm z)) := by
  have h := (representative_hasMFDerivAt P a _ ((parameter P a).map_target hz)).comp z
    ((parameter_inverse_analyticAt P a z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter P a).open_target.mem_nhds hz] with w hw
  exact radius_inverse_return P a w hw

theorem attachedRadius_mfderiv_in_parameter (a : Piece) (z : Attached P)
    (hz : z∈(parameter P a).target) (X : GlobalNative P z) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z X=
      representativeDifferential P a ((parameter P a).symm z)
        (mfderiv ProductModel ProductModel (parameter P a).symm z X) := by
  rw [(attachedRadius_hasMFDerivAt P a z hz).mfderiv]
  rfl

/-- Complete actual native pullback differential on EVERY parameter map. -/
theorem radius_parameter_mfderiv (a : Piece) (x : Space) (hx : x∈(parameter P a).source) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=representativeDifferential P a x X := by
  have he : attachedRadius P ∘ parameter P a=ᶠ[𝓝 x] representative P a := by
    filter_upwards [(parameter P a).open_source.mem_nhds hx] with y hy
    exact radius_parameter_return P a y hy
  rw [←mfderiv_comp_apply x
    ((attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by simp))
    ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp)),
    he.mfderiv_eq (I:=ProductModel) (I':=𝓘(ℝ,ℝ)),(representative_hasMFDerivAt P a x hx).mfderiv]
  rfl

theorem old_radius_mfderiv (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)=X.1 1 :=
  radius_parameter_mfderiv P (.ef c) x (by rwa [parameter_source]) X

theorem fullCollar_radius_mfderiv (t : Tag) (x : Space) (hx : x∈collarSet P t.1) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X)=
        inverseSlope P t.1 (s x)*(-(x.1 1)*X.1 0-(x.1 0)*X.1 1) :=
  radius_parameter_mfderiv P (.corner t) x (by rwa [parameter_source]) X

/-! Critical points are tested on genuine native tangent vectors and
actual parameter differentials. Old root points are not new corners. -/
theorem old_parameter_noncritical (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.ef c) x)≠0 := by
  intro hzero
  let X : Native x := (angles 0 1,0)
  have h := old_radius_mfderiv P c x hx X
  rw [hzero,ContinuousLinearMap.zero_apply] at h
  change (0:ℝ)=1 at h
  exact zero_ne_one h

theorem old_noncritical (q : Old P) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (old P q)≠0 := by
  obtain ⟨c,x,hx⟩ := chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q
  have hp : parameter P (.ef c) x.val=old P q :=
    (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
  rw [←hp]
  exact old_parameter_noncritical P c x.val x.property

/-- Exact corner criterion on the FULL product collar, not a small ball.
Both nonzero axes are included and have nonzero differential. -/
theorem fullCollar_critical_iff (t : Tag) (x : Space) (hx : x∈collarSet P t.1) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.corner t) x)=0 ↔ isCorner x := by
  have hsource : x∈(parameter P (.corner t)).source := by rwa [parameter_source]
  have hm : inverseSlope P t.1 (s x)≠0 := ne_of_gt (inverseSlope_positive P t.1 x hx)
  constructor
  · intro hzero
    have hU := fullCollar_radius_mfderiv P t x hx (show Native x from (angles 0 1,0))
    have hV := fullCollar_radius_mfderiv P t x hx (show Native x from (angles 1 0,0))
    rw [hzero,ContinuousLinearMap.zero_apply] at hU hV
    have hU0 : inverseSlope P t.1 (s x)*x.1 0=0 := by
      change (0:ℝ)=inverseSlope P t.1 (s x)*(-(x.1 1)*0-(x.1 0)*1) at hU
      nlinarith only [hU]
    have hV0 : inverseSlope P t.1 (s x)*x.1 1=0 := by
      change (0:ℝ)=inverseSlope P t.1 (s x)*(-(x.1 1)*1-(x.1 0)*0) at hV
      nlinarith only [hV]
    exact ⟨(mul_eq_zero.mp hU0).resolve_left hm,(mul_eq_zero.mp hV0).resolve_left hm⟩
  · intro hcorner
    ext Y
    obtain ⟨X,hX⟩ := (parameter_derivative_bijective P (.corner t) x hsource).2 Y
    rw [←hX,fullCollar_radius_mfderiv P t x hx X]
    simp (config := {congrConsts := false}) only [hcorner.1,hcorner.2,neg_zero,zero_mul,sub_self,ContinuousLinearMap.zero_apply,mul_zero]

theorem fullCollar_axisU_noncritical (t : Tag) (v : ℝ) (p : Sphere) (hv : v≠0) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P)
      (parameter P (.corner t) (angles 0 v,p))≠0 := by
  have hx : (angles 0 v,p)∈collarSet P t.1 := by
    change |-(0*v)|<size P t.1
    simpa (config := {congrConsts := false}) only [zero_mul,neg_zero,abs_zero] using size_positive P t.1
  intro hzero
  have h := (fullCollar_critical_iff P t (angles 0 v,p) hx).mp hzero
  exact hv h.2
theorem fullCollar_axisV_noncritical (t : Tag) (u : ℝ) (p : Sphere) (hu : u≠0) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P)
      (parameter P (.corner t) (angles u 0,p))≠0 := by
  have hx : (angles u 0,p)∈collarSet P t.1 := by
    change |-(u*0)|<size P t.1
    simpa (config := {congrConsts := false}) only [mul_zero,neg_zero,abs_zero] using size_positive P t.1
  intro hzero
  have h := (fullCollar_critical_iff P t (angles u 0,p) hx).mp hzero
  exact hu h.1

theorem corner_critical (t : Tag) (p : Sphere) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (Sum.inr (t,p))=0 := by
  let x := C2KerrCornerAttachment.cornerPoint P t p
  have hp : parameter P (.corner t) x.val=Sum.inr (t,p) :=
    (parameter_apply P (.corner t) x).trans (fullChart_corner P t p)
  rw [←hp]
  apply (fullCollar_critical_iff P t x.val x.property).mpr
  exact ⟨rfl,rfl⟩

/-- The global critical points are EXACTLY the literal new corner spheres.
Every old point, including either old root level, remains noncritical. -/
theorem attachedRadius_critical_iff (z : Attached P) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z=0 ↔
      ∃ t : Tag,∃ p : Sphere,z=Sum.inr (t,p) := by
  cases z with
  | inl q =>
    constructor
    · intro hzero; exact False.elim (old_noncritical P q hzero)
    · rintro ⟨t,p,h⟩; cases h
  | inr tp =>
    rcases tp with ⟨t,p⟩
    exact ⟨fun _ => ⟨t,p,rfl⟩,fun _ => corner_critical P t p⟩

theorem attachedRadius_criticalSet :
    {z : Attached P | mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z=0}=
      Set.range (fun c : Tag × Sphere => (Sum.inr c : Attached P)) := by
  ext z
  change (mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z=0) ↔ _
  rw [attachedRadius_critical_iff]
  constructor
  · rintro ⟨t,p,h⟩; exact ⟨(t,p),h.symm⟩
  · rintro ⟨⟨t,p⟩,h⟩; exact ⟨t,p,h.symm⟩

end SixBirdsQGGR.Continuum.C2KerrAttachedRadius
end
