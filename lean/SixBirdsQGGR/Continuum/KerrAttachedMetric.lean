import SixBirdsQGGR.Continuum.KerrAttachedAnalyticAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! P5130 SOURCE ONLY, ORIGINAL V2.C2.FAMILY. A metric on the ACTUAL
Attached native tangent bundle. No gluing/isometry/nondegeneracy endpoint
is a supplied field. Root owns compilation/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrAttachedMetric
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
variable (P : C2KerrCornerAttachment.Parameters)

abbrev Native (x : Space) := TangentSpace ProductModel x
abbrev GlobalNative (z : Attached P) := TangentSpace ProductModel z
def chartSign (c : Chart) : ℝ := if c.1 then 1 else -1
theorem chartSign_square (c : Chart) : (chartSign c)^2=1 := by
  cases h : c.1 <;> norm_num [chartSign,h]

/-- The independently defined original local forms, on genuine fibers. -/
def fiberMetric (a : Piece) (x : Space) (u v : Fiber x) : ℝ :=
  match a with
  | .ef c => signedKerr (chartSign c) P.M P.a x u v
  | .corner t => if t.1 then C2KerrInnerBifurcation.metric P x u v
      else C2KerrOuterBifurcation.metric P x u v
def localMetric (a : Piece) (x : Space) (X Y : Native x) : ℝ :=
  fiberMetric P a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

theorem fiberMetric_symmetric (a : Piece) (x : Space) (u v : Fiber x) :
    fiberMetric P a x u v=fiberMetric P a x v u := by
  cases a with
  | ef c =>
    dsimp only [fiberMetric,signedKerr]
    rw [round_symmetric x.2 u.2 v.2]
    ring
  | corner t =>
    cases h : t.1 <;>
      dsimp only [fiberMetric] <;>
      simp (config := {congrConsts := false}) only [h,Bool.false_eq_true,if_false,if_true] <;>
      dsimp only [C2KerrOuterBifurcation.metric,C2KerrInnerBifurcation.metric] <;>
      rw [round_symmetric x.2 u.2 v.2] <;> ring
theorem fiberMetric_add_left (a : Piece) (x : Space) (u v w : Fiber x) :
    fiberMetric P a x (u+v) w=fiberMetric P a x u w+fiberMetric P a x v w := by
  cases a with
  | ef c =>
    dsimp only [fiberMetric,signedKerr,C2GlobalSphere.round]
    simp (config := {congrConsts := false}) [inner_add_left,map_add]
    <;> ring
  | corner t =>
    cases h : t.1 <;>
      dsimp only [fiberMetric] <;>
      simp (config := {congrConsts := false}) only [h,Bool.false_eq_true,if_false,if_true] <;>
      dsimp only [C2KerrOuterBifurcation.metric,C2KerrInnerBifurcation.metric,
        C2KerrOuterBifurcation.eta,C2KerrInnerBifurcation.eta,C2GlobalSphere.round] <;>
      simp (config := {congrConsts := false}) [inner_add_left,map_add] <;> ring
theorem fiberMetric_smul_left (a : Piece) (x : Space) (r : ℝ) (u v : Fiber x) :
    fiberMetric P a x (r • u) v=r*fiberMetric P a x u v := by
  cases a with
  | ef c =>
    dsimp only [fiberMetric,signedKerr,C2GlobalSphere.round]
    simp (config := {congrConsts := false}) [inner_smul_left,map_smul]
    <;> ring
  | corner t =>
    cases h : t.1 <;>
      dsimp only [fiberMetric] <;>
      simp (config := {congrConsts := false}) only [h,Bool.false_eq_true,if_false,if_true] <;>
      dsimp only [C2KerrOuterBifurcation.metric,C2KerrInnerBifurcation.metric,
        C2KerrOuterBifurcation.eta,C2KerrInnerBifurcation.eta,C2GlobalSphere.round] <;>
      simp (config := {congrConsts := false}) [inner_smul_left,map_smul] <;> ring
theorem localMetric_symmetric (a : Piece) (x : Space) (X Y : Native x) :
    localMetric P a x X Y=localMetric P a x Y X := fiberMetric_symmetric P a x _ _
theorem localMetric_add_left (a : Piece) (x : Space) (X Y Z : Native x) :
    localMetric P a x (X+Y) Z=localMetric P a x X Z+localMetric P a x Y Z := by
  simp (config := {congrConsts := false}) only [localMetric,map_add,fiberMetric_add_left]
theorem localMetric_smul_left (a : Piece) (x : Space) (r : ℝ) (X Y : Native x) :
    localMetric P a x (r • X) Y=r*localMetric P a x X Y := by
  simp (config := {congrConsts := false}) only [localMetric,map_smul,fiberMetric_smul_left]

/-! The native parameter maps are actual local analytic diffeomorphisms.
This is derived from the constructed atlas, not assumed as a Jacobian. -/
theorem globalChart_mem (a : Piece) (e : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) : globalChart P a e∈atlas H (Attached P) :=
  (atlas_member_iff P _).mpr ⟨a,e,he,rfl⟩

theorem parameter_analyticAt (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    ContMDiffAt ProductModel ProductModel ω (parameter P a) x := by
  let e := chartAt H x
  let g := globalChart P a e
  have he : x∈e.source := mem_chart_source H x
  have hg : e x∈g.target := by
    change e x∈e.target ∧ e.symm (e x)∈(parameter P a).source
    exact ⟨e.map_source he,by rwa [e.left_inv he]⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := ProductModel) (n := ω) (globalChart_mem P a e (chart_mem_atlas H x))) hg).comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := ProductModel) (n := ω)
        (chart_mem_atlas H x)) he)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter P a).open_source.mem_nhds hx,e.open_source.mem_nhds he] with y hy hey
  change parameter P a y=parameter P a (e.symm (e y))
  rw [e.left_inv hey]

theorem parameter_inverse_analyticAt (a : Piece) (z : Attached P)
    (hz : z∈(parameter P a).target) :
    ContMDiffAt ProductModel ProductModel ω (parameter P a).symm z := by
  let x := (parameter P a).symm z
  let e := chartAt H x
  let g := globalChart P a e
  have he : x∈e.source := mem_chart_source H x
  have hg : z∈g.source := ⟨hz,he⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := ProductModel) (n := ω) (chart_mem_atlas H x)) (e.map_source he)).comp z
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := ProductModel) (n := ω) (globalChart_mem P a e (chart_mem_atlas H x))) hg)
  apply h.congr_of_eventuallyEq
  filter_upwards [g.open_source.mem_nhds hg] with w hw
  change (parameter P a).symm w=e.symm (e ((parameter P a).symm w))
  have hw' : (parameter P a).symm w∈e.source := hw.2
  exact (e.left_inv hw').symm

theorem parameter_mDifferentiable (a : Piece) :
    (parameter P a).MDifferentiable ProductModel ProductModel := by
  constructor
  · intro x hx; exact ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro z hz; exact ((parameter_inverse_analyticAt P a z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt
theorem parameter_inverse_derivative (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) (X : Native x) :
    mfderiv ProductModel ProductModel (parameter P a).symm (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=X := by
  exact congrFun (congrArg DFunLike.coe ((parameter_mDifferentiable P a).symm_comp_deriv hx)) X
theorem parameter_derivative_bijective (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) :
    Bijective (mfderiv ProductModel ProductModel (parameter P a) x) :=
  (parameter_mDifferentiable P a).mfderiv_bijective hx

theorem change_mDifferentiable (a b : Piece) :
    (changeMap P a b).MDifferentiable ProductModel ProductModel := by
  constructor
  · intro x hx
    exact ((changeMap_analyticAt P a b x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro x hx
    exact ((changeMap_analyticAt P b a x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt

def Compatible (a b : Piece) (x : Space) : Prop := ∀ X Y : Native x,
  localMetric P b (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)=localMetric P a x X Y

/-- Reversal uses the proved actual derivative inverse, not an inverse field. -/
theorem compatible_reverse (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source)
    (h : Compatible P b a (changeMap P a b x)) : Compatible P a b x := by
  intro X Y
  have hi := (change_mDifferentiable P a b).symm_comp_deriv hx
  have hiX := congrFun (congrArg DFunLike.coe hi) X
  have hiY := congrFun (congrArg DFunLike.coe hi) Y
  have he := h (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)
  have hinv : (⇑(changeMap P b a))=⇑(changeMap P a b).symm := rfl
  rw [hinv] at he
  change mfderiv ProductModel ProductModel (changeMap P a b).symm (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x X)=X at hiX
  change mfderiv ProductModel ProductModel (changeMap P a b).symm (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x Y)=Y at hiY
  rw [hiX,hiY] at he
  rw [(changeMap P a b).left_inv hx] at he
  exact he.symm

theorem old_same_polarity_compatible (c d : Chart) (hpol : c.1=d.1) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) : Compatible P (.ef c) (.ef d) x := by
  have he : ∀ y∈(changeMap P (.ef c) (.ef d)).source,
      changeMap P (.ef c) (.ef d) y=y := by
    intro y hy
    by_cases hcd : c=d
    · subst d; exact old_change_self P c y hy
    · have h := (old_change_nontrivial P c d hcd y hy).2
      have hz : potential d-potential c=0 := by simp (config := {congrConsts := false}) only [potential,hpol,sub_self]
      rw [hz,AnalyticGeometry.transition_zero_value] at h
      exact h
  have hev : changeMap P (.ef c) (.ef d)=ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem ((changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx) he
  intro X Y
  rw [he x hx,hev.mfderiv_eq,mfderiv_id]
  simp (config := {congrConsts := false}) only [localMetric,fiberMetric,chartSign,hpol,ContinuousLinearMap.id_apply]

theorem old_out_to_in_compatible (c d : Chart) (hc : c.1=false) (hd : d.1=true)
    (x : Space) (hx : x∈(changeMap P (.ef c) (.ef d)).source) : Compatible P (.ef c) (.ef d) x := by
  have hcd : c≠d := by intro he; have := congrArg Prod.fst he; simp (config := {congrConsts := false}) [hc,hd] at this
  have ht : ∀ y∈(changeMap P (.ef c) (.ef d)).source,
      changeMap P (.ef c) (.ef d) y=transition 1 P.M P.a y := by
    intro y hy
    have h := (old_change_nontrivial P c d hcd y hy).2
    have hp : potential d-potential c=1 := by norm_num [potential,hc,hd]
    rwa [hp] at h
  have he : changeMap P (.ef c) (.ef d)=ᶠ[𝓝 x] transition 1 P.M P.a :=
    Filter.eventuallyEq_of_mem ((changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx) ht
  intro X Y
  have h := metric_native_return_regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)
    x (change_data P (.ef c) (.ef d) x hx).1
    (old_change_nontrivial P c d hcd x hx).1 X Y
  rw [ht x hx]
  simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,chartSign,hc,hd,Bool.false_eq_true,if_false,if_true,
    he.mfderiv_eq,signedKerr_ing] using h

theorem old_compatible (c d : Chart) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) : Compatible P (.ef c) (.ef d) x := by
  by_cases hpol : c.1=d.1
  · exact old_same_polarity_compatible P c d hpol x hx
  · cases hc : c.1 <;> cases hd : d.1
    · exact False.elim (hpol (hc.trans hd.symm))
    · exact old_out_to_in_compatible P c d hc hd x hx
    · apply compatible_reverse P (.ef c) (.ef d) x hx
      exact old_out_to_in_compatible P d c hd hc _ (reverse_change_source P _ _ x hx)
    · exact False.elim (hpol (hc.trans hd.symm))

theorem patch_metric_return (t : Tag) (incoming positive : Bool) (x : Space)
    (hx : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive).source)
    (X Y : Native x) :
    localMetric P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive))
      (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive x)
      (mfderiv ProductModel ProductModel
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive) x X)
      (mfderiv ProductModel ProductModel
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive) x Y)=
      localMetric P (.corner t) x X Y := by
  cases hi : t.1
  · have hs : x∈C2KerrOuterEFCharts.source P incoming positive := by
      dsimp only [C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa (config := {congrConsts := false}) only [hi,if_false,Bool.false_eq_true] using hx
    have h := C2KerrOuterEFCharts.efChart_native_metric_return P incoming positive x hs X Y
    cases incoming <;> cases positive
    all_goals
      dsimp only [localMetric,fiberMetric,C2KerrPuncturedCollarEmbeddings.patch,
        C2KerrPuncturedCollarEmbeddings.label,C2KerrOuterEFCharts.inLabel,
        C2KerrOuterEFCharts.outLabel,chartSign,C2KerrOuterBifurcation.esign] at *
      simpa (config := {congrConsts := false}) only [hi,if_false,if_true,Bool.false_eq_true] using h
  · have hs : x∈C2KerrInnerEFCharts.source P incoming positive := by
      dsimp only [C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa (config := {congrConsts := false}) only [hi,if_true] using hx
    have h := C2KerrInnerEFCharts.efChart_native_metric_return P incoming positive x hs X Y
    cases incoming <;> cases positive
    all_goals
      dsimp only [localMetric,fiberMetric,C2KerrPuncturedCollarEmbeddings.patch,
        C2KerrPuncturedCollarEmbeddings.label,C2KerrInnerEFCharts.inLabel,
        C2KerrInnerEFCharts.outLabel,chartSign,C2KerrInnerBifurcation.esign] at *
      simpa (config := {congrConsts := false}) only [hi,if_false,if_true,Bool.false_eq_true] using h

theorem collar_old_compatible (t : Tag) (c : Chart) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source) : Compatible P (.corner t) (.ef c) x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨x,(shrink_spec P t.1 x hd.1).1,collar_old_punctured P t c x hx⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  have hs : x∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
  have hl := collar_old_leaf_source P t c i s x hx hs
  have he : changeMap P (.corner t) (.ef c)=ᶠ[𝓝 x] changeMap P (.ef d) (.ef c) ∘ e := by
    filter_upwards [(changeMap P (.corner t) (.ef c)).open_source.mem_nhds hx,
      e.open_source.mem_nhds hs] with z hz hzs
    change (parameter P (.ef c)).symm (parameter P (.corner t) z)=
      (parameter P (.ef c)).symm (parameter P (.ef d) (e z))
    rw [collar_leaf_diagram P t i s z (change_data P _ _ z hz).1 hzs]
  have hD := mfderiv_comp x
    ((changeMap_analyticAt P (.ef d) (.ef c) (e x) hl).mdifferentiableAt (by simp))
    ((ef_forward_analyticAt P t.1 i s x hs).mdifferentiableAt (by simp))
  intro X Y
  rw [he.eq_of_nhds,he.mfderiv_eq,hD]
  exact (old_compatible P d c (e x) hl _ _).trans (patch_metric_return P t i s x hs X Y)

theorem corner_corner_compatible (t u : Tag) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.corner u)).source) : Compatible P (.corner t) (.corner u) x := by
  by_cases ht : t=u
  · subst u
    have he : changeMap P (.corner t) (.corner t)=ᶠ[𝓝 x] id := by
      filter_upwards [(changeMap P (.corner t) (.corner t)).open_source.mem_nhds hx] with y hy
      exact (parameter P (.corner t)).left_inv hy.1
    intro X Y
    rw [he.eq_of_nhds,he.mfderiv_eq,mfderiv_id]
    rfl
  · have hd := change_data P (.corner t) (.corner u) x hx
    have he : fullChart P u ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩=
        fullChart P t ⟨x,hd.1⟩ := by
      exact (parameter_apply P (.corner u) ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩).symm.trans
        (hd.2.2.trans (parameter_apply P (.corner t) ⟨x,hd.1⟩))
    exact False.elim (ht (fullChart_eq_implies_tag P u t _ _ he).symm)

/-- Complete actual local metric compatibility on every overlap. -/
theorem localMetric_compatible (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source) : Compatible P a b x := by
  cases a with
  | ef c =>
    cases b with
    | ef d => exact old_compatible P c d x hx
    | corner t =>
      apply compatible_reverse P (.ef c) (.corner t) x hx
      exact collar_old_compatible P t c _ (reverse_change_source P _ _ x hx)
  | corner t =>
    cases b with
    | ef c => exact collar_old_compatible P t c x hx
    | corner u => exact corner_corner_compatible P t u x hx

/-- Candidate transported forms use actual native inverse differentials. -/
def transported (a : Piece) (z : Attached P) (X Y : GlobalNative P z) : ℝ :=
  localMetric P a ((parameter P a).symm z)
    (mfderiv ProductModel ProductModel (parameter P a).symm z X)
    (mfderiv ProductModel ProductModel (parameter P a).symm z Y)

theorem inverse_change_derivative (a b : Piece) (z : Attached P)
    (ha : z∈(parameter P a).target) (hb : z∈(parameter P b).target) (X : GlobalNative P z) :
    mfderiv ProductModel ProductModel (changeMap P b a) ((parameter P b).symm z)
      (mfderiv ProductModel ProductModel (parameter P b).symm z X)=
      mfderiv ProductModel ProductModel (parameter P a).symm z X := by
  have hx : (parameter P b).symm z∈(changeMap P b a).source :=
    by
      refine ⟨(parameter P b).map_target hb,?_⟩
      change parameter P b ((parameter P b).symm z)∈(parameter P a).target
      rwa [(parameter P b).right_inv hb]
  have he : changeMap P b a ∘ (parameter P b).symm=ᶠ[𝓝 z] (parameter P a).symm := by
    filter_upwards [(parameter P b).open_target.mem_nhds hb] with w hw
    change (parameter P a).symm (parameter P b ((parameter P b).symm w))=(parameter P a).symm w
    rw [(parameter P b).right_inv hw]
  rw [←mfderiv_comp_apply z
    ((changeMap_analyticAt P b a _ hx).mdifferentiableAt (by simp))
    ((parameter_inverse_analyticAt P b z hb).mdifferentiableAt (by simp (config := {congrConsts := false}))),
    he.mfderiv_eq (I := ProductModel) (I' := ProductModel)] <;> rfl

theorem transported_independent (a b : Piece) (z : Attached P)
    (ha : z∈(parameter P a).target) (hb : z∈(parameter P b).target)
    (X Y : GlobalNative P z) : transported P a z X Y=transported P b z X Y := by
  have hx : (parameter P b).symm z∈(changeMap P b a).source :=
    by
      refine ⟨(parameter P b).map_target hb,?_⟩
      change parameter P b ((parameter P b).symm z)∈(parameter P a).target
      rwa [(parameter P b).right_inv hb]
  have h := localMetric_compatible P b a _ hx
    (mfderiv ProductModel ProductModel (parameter P b).symm z X)
    (mfderiv ProductModel ProductModel (parameter P b).symm z Y)
  rw [inverse_change_derivative P a b z ha hb X,inverse_change_derivative P a b z ha hb Y] at h
  change localMetric P a ((parameter P a).symm
    (parameter P b ((parameter P b).symm z))) _ _=_ at h
  rw [(parameter P b).right_inv hb] at h
  exact h

/-- Actual metric on the native tangent bundle of the unchanged Attached.
The choice is eliminated by transported_independent in every chart return. -/
def metric (z : Attached P) (X Y : GlobalNative P z) : ℝ :=
  transported P (chosenPiece P z) z X Y

theorem metric_transport_return (a : Piece) (z : Attached P)
    (hz : z∈(parameter P a).target) (X Y : GlobalNative P z) :
    metric P z X Y=transported P a z X Y :=
  transported_independent P _ a z (Classical.choose_spec (parameter_cover P z)) hz X Y

/-- Exact pullback on EVERY actual old EF and full inner/outer collar map. -/
theorem parameter_metric_return (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) (X Y : Native x) :
    metric P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (mfderiv ProductModel ProductModel (parameter P a) x Y)=localMetric P a x X Y := by
  rw [metric_transport_return P a _ ((parameter P a).map_source hx)]
  unfold transported
  rw [parameter_inverse_derivative P a x hx X,parameter_inverse_derivative P a x hx Y,
    (parameter P a).left_inv hx]

theorem oldEF_metric_return (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X Y : Native x) :
    metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)=
    signedKerr (chartSign c) P.M P.a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) :=
  parameter_metric_return P (.ef c) x (by rwa [parameter_source]) X Y

theorem fullCollar_metric_return (t : Tag) (x : Space) (hx : x∈collarSet P t.1) (X Y : Native x) :
    metric P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)=
    (if t.1 then C2KerrInnerBifurcation.metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
      else C2KerrOuterBifurcation.metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)) :=
  parameter_metric_return P (.corner t) x (by rwa [parameter_source]) X Y

theorem metric_symmetric (z : Attached P) (X Y : GlobalNative P z) : metric P z X Y=metric P z Y X :=
  localMetric_symmetric P _ _ _ _
theorem metric_add_left (z : Attached P) (X Y Z : GlobalNative P z) :
    metric P z (X+Y) Z=metric P z X Z+metric P z Y Z := by
  simp (config := {congrConsts := false}) only [metric,transported,map_add,localMetric_add_left]
theorem metric_smul_left (z : Attached P) (r : ℝ) (X Y : GlobalNative P z) :
    metric P z (r • X) Y=r*metric P z X Y := by
  simp (config := {congrConsts := false}) only [metric,transported,map_smul,localMetric_smul_left]
theorem metric_add_right (z : Attached P) (X Y Z : GlobalNative P z) :
    metric P z X (Y+Z)=metric P z X Y+metric P z X Z := by
  rw [metric_symmetric P z X (Y+Z),metric_add_left,metric_symmetric P z Y X,metric_symmetric P z Z X]
theorem metric_smul_right (z : Attached P) (r : ℝ) (X Y : GlobalNative P z) :
    metric P z X (r • Y)=r*metric P z X Y := by
  rw [metric_symmetric P z X (r • Y),metric_smul_left,metric_symmetric P z Y X]

/-- The metric is a genuine real bilinear form on each actual native fiber. -/
def metricBilin (z : Attached P) : LinearMap.BilinForm ℝ (GlobalNative P z) where
  toFun X :=
    { toFun := metric P z X
      map_add' := metric_add_right P z X
      map_smul' := fun r Y => metric_smul_right P z r X Y }
  map_add' := fun X Y => by ext Z; exact metric_add_left P z X Y Z
  map_smul' := fun r X => by ext Y; exact metric_smul_left P z r X Y
@[simp] theorem metricBilin_apply (z : Attached P) (X Y : GlobalNative P z) :
    metricBilin P z X Y=metric P z X Y := rfl

/-! Nondegeneracy on the FULL unbounded product collars. Punctured points
use earned EF isometries and actual inverse differentials; only the exact
corner uses corner_nondegenerate. No bounded-ball argument is extended. -/
theorem old_local_nondegenerate (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X : Native x)
    (hX : ∀ Y,localMetric P (.ef c) x X Y=0) : X=0 := by
  have hz := signed_nondegenerate_regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)
    (chartSign c) (chartSign_square c) x hx (actualProductTangentEquiv x X)
    (by
      intro v
      simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,LinearEquiv.apply_symm_apply] using
        (hX ((actualProductTangentEquiv x).symm v)))
  exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) only [map_zero] using hz)

theorem patch_mDifferentiable (inner incoming positive : Bool) :
    (C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).MDifferentiable ProductModel ProductModel := by
  constructor
  · intro x hx
    exact ((ef_forward_analyticAt P inner incoming positive x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro y hy
    exact ((ef_inverse_analyticAt P inner incoming positive y hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt

theorem collar_local_nondegenerate (t : Tag) (x : Space) (hx : x∈collarSet P t.1)
    (X : Native x) (hX : ∀ Y,localMetric P (.corner t) x X Y=0) : X=0 := by
  by_cases hc : isCorner x
  · have he : x=C2KerrOuterBifurcation.corner x.2 := by
      apply Prod.ext
      · ext i
        fin_cases i
        · change x.1 0=0; exact hc.1
        · change x.1 1=0; exact hc.2
      · rfl
    rcases x with ⟨z,p⟩
    have he' : (z,p)=C2KerrOuterBifurcation.corner p := he
    have hz : z=angles 0 0 := congrArg Prod.fst he'
    subst z
    cases hi : t.1
    · apply C2KerrOuterBifurcation.corner_native_nondegenerate P p
      simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,hi,if_false,Bool.false_eq_true] using hX
    · apply C2KerrInnerBifurcation.corner_native_nondegenerate P p
      simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,hi,if_true] using hX
  · let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
      ⟨x,(shrink_spec P t.1 x hx).1,hc⟩
    let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
    let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
    let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
    let c := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
    have hs : x∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
    have hreg := C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 i s (e.map_source hs)
    have hz : mfderiv ProductModel ProductModel e x X=0 := by
      apply old_local_nondegenerate P c (e x) hreg
      intro Z
      obtain ⟨Y,rfl⟩ := (patch_mDifferentiable P t.1 i s).mfderiv_surjective hs Z
      exact (patch_metric_return P t i s x hs X Y).trans (hX Y)
    exact (patch_mDifferentiable P t.1 i s).mfderiv_injective hs (by simpa (config := {congrConsts := false}) only [map_zero] using hz)

theorem localMetric_nondegenerate (a : Piece) (x : Space) (hx : x∈domainSet P a)
    (X : Native x) (hX : ∀ Y,localMetric P a x X Y=0) : X=0 := by
  cases a with
  | ef c => exact old_local_nondegenerate P c x hx X hX
  | corner t => exact collar_local_nondegenerate P t x hx X hX

theorem metric_nondegenerate (z : Attached P) (X : GlobalNative P z)
    (hX : ∀ Y,metric P z X Y=0) : X=0 := by
  let a := chosenPiece P z
  have hz : z∈(parameter P a).target := Classical.choose_spec (parameter_cover P z)
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target hz
  have hp : parameter P a x=z := (parameter P a).right_inv hz
  obtain ⟨U,hU⟩ := (parameter_derivative_bijective P a x hx).2 X
  have hU0 : U=0 := by
    apply localMetric_nondegenerate P a x (by rwa [←parameter_source]) U
    intro V
    have h := hX (mfderiv ProductModel ProductModel (parameter P a) x V)
    rw [←hp,←hU,parameter_metric_return P a x hx U V] at h
    exact h
  rw [←hU,hU0,map_zero]

/-! Analytic native coefficients on the actual covering stereographic
parameterizations. Vectors below are derivatives of actual maps into
Attached, rather than postulated coefficient or tangent-frame fields. -/
def nativeStereoChart (p : Sphere) : OpenPartialHomeomorph Space H :=
  (OpenPartialHomeomorph.refl E2).prod (chart p)
theorem nativeStereoChart_mem (p : Sphere) : nativeStereoChart p∈atlas H Space := by
  change nativeStereoChart p∈Set.image2 OpenPartialHomeomorph.prod (atlas E2 E2) (atlas E2 Sphere)
  refine ⟨OpenPartialHomeomorph.refl E2,?_,chart p,?_,rfl⟩
  · exact Set.mem_singleton _
  · exact ⟨p,rfl⟩
def stereoParameter (a : Piece) (p : Sphere) : StereoCoordinates → Attached P :=
  parameter P a ∘ C2GlobalSphereVolume.spacetimeStereo p
theorem globalStereoChart_inverse (a : Piece) (p : Sphere) :
    (⇑(globalChart P a (nativeStereoChart p)).symm)=stereoParameter P a p := by
  funext z
  rfl
theorem globalStereoChart_mem (a : Piece) (p : Sphere) :
    globalChart P a (nativeStereoChart p)∈atlas H (Attached P) :=
  globalChart_mem P a _ (nativeStereoChart_mem p)
def nativeEntry (a : Piece) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  metric P (stereoParameter P a p z)
    (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) z
      (AnalyticGeometry.coordinateVector i))
    (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) z
      (AnalyticGeometry.coordinateVector j))
def localEntry (a : Piece) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  match a with
  | .ef c => AnalyticGeometry.chartEntry (chartSign c) P.M P.a p z i j
  | .corner t => if t.1 then C2KerrInnerBifurcation.chartEntry P p z i j
      else C2KerrOuterBifurcation.chartEntry P p z i j

theorem stereoParameter_analyticAt (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) :
    ContMDiffAt 𝓘(ℝ,StereoCoordinates) ProductModel ω (stereoParameter P a p) z :=
  (parameter_analyticAt P a _ (by rwa [parameter_source])).comp z
    (AnalyticGeometry.spacetimeStereo_contMDiff p).contMDiffAt

/-- These coefficient parameterizations cover the actual entire carrier;
the sphere coordinate is chosen from its genuine north/south cover. -/
theorem stereoParameter_cover (q : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ z : StereoCoordinates,
      C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a ∧ stereoParameter P a p z=q := by
  obtain ⟨a,ha⟩ := parameter_cover P q
  let x := (parameter P a).symm q
  have hx : x∈domainSet P a := by
    rw [←parameter_source]; exact (parameter P a).map_target ha
  have hp : ∃ p : Sphere,x.2∈(chart p).source := by
    rcases two_chart_cover x.2 with h | h
    · exact ⟨north,h⟩
    · exact ⟨south,h⟩
  obtain ⟨p,hp⟩ := hp
  let z : StereoCoordinates := (x.1,chart p x.2)
  have hz : C2GlobalSphereVolume.spacetimeStereo p z=x := by
    apply Prod.ext
    · rfl
    · exact (chart p).left_inv hp
  refine ⟨a,p,z,?_,?_⟩
  · rwa [hz]
  · change parameter P a (C2GlobalSphereVolume.spacetimeStereo p z)=q
    rw [hz]; exact (parameter P a).right_inv ha

theorem nativeEntry_return (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i j : Fin 4) :
    nativeEntry P a p z i j=localEntry P a p z i j := by
  have hx : C2GlobalSphereVolume.spacetimeStereo p z∈(parameter P a).source := by
    rwa [parameter_source]
  have hD := mfderiv_comp z
    ((parameter_analyticAt P a _ hx).mdifferentiableAt (by simp))
    ((AnalyticGeometry.spacetimeStereo_contMDiff p).contMDiffAt.mdifferentiableAt (by simp))
  unfold nativeEntry stereoParameter
  rw [hD]
  simp (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [parameter_metric_return P a _ hx]
  unfold localMetric
  rw [AnalyticGeometry.spacetimeStereo_basis_return,AnalyticGeometry.spacetimeStereo_basis_return]
  cases a with
  | ef c => rfl
  | corner t => cases h : t.1 <;> rfl

theorem localEntry_analyticAt (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => localEntry P a p y i j) z := by
  cases a with
  | ef c =>
    exact AnalyticGeometry.chartEntry_analytic (chartSign c) P.M P.a p z hz i j
  | corner t =>
    have hb := (shrink_spec P t.1 (C2GlobalSphereVolume.spacetimeStereo p z) hz).1
    cases h : t.1
    · have hs : C2GlobalSphereVolume.spacetimeStereo p z∈C2KerrOuterEFCharts.subcollar P := by
        dsimp only [C2KerrPuncturedCollarEmbeddings.baseCollar] at hb
        simpa (config := {congrConsts := false}) only [h,if_false,Bool.false_eq_true] using hb
      have hc := C2KerrOuterEFCharts.subcollar_subset P hs
      simpa (config := {congrConsts := false}) only [localEntry,h,if_false,Bool.false_eq_true] using
        C2KerrOuterBifurcation.chartEntry_analytic P p z hc i j
    · have hs : C2GlobalSphereVolume.spacetimeStereo p z∈C2KerrInnerEFCharts.subcollar P := by
        dsimp only [C2KerrPuncturedCollarEmbeddings.baseCollar] at hb
        simpa (config := {congrConsts := false}) only [h,if_true] using hb
      have hc := C2KerrInnerEFCharts.subcollar_subset P hs
      simpa (config := {congrConsts := false}) only [localEntry,h,if_true] using
        C2KerrInnerBifurcation.chartEntry_analytic P p z hc i j

/-- Actual coefficients of the global metric in every old/collar native
stereographic parameterization are analytic throughout their real domains. -/
theorem nativeEntry_analyticAt (a : Piece) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z∈domainSet P a) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => nativeEntry P a p y i j) z := by
  have ho : IsOpen ((C2GlobalSphereVolume.spacetimeStereo p) ⁻¹' domainSet P a) :=
    (domain_open P a).preimage (AnalyticGeometry.spacetimeStereo_contMDiff p).continuous
  apply (localEntry_analyticAt P a p z hz i j).congr
  filter_upwards [ho.mem_nhds hz] with y hy
  exact (nativeEntry_return P a p y hy i j).symm

end SixBirdsQGGR.Continuum.C2KerrAttachedMetric
end
