import SixBirdsQGGR.Continuum.KerrAttachedHausdorff
import SixBirdsQGGR.Continuum.KerrRegularEFAnalytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Bases

/-! P5115 SOURCE ONLY, original V2.C2.FAMILY. Actual atlas on the FIXED
Attached topology, countability and analytic compatibility. Root owns all
compiler/import/axiom qualification. No chart-compatibility endpoint is a
caller-supplied field. Old EF geometry is imported from P5114 unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff
namespace SixBirdsQGGR.Continuum.C2KerrAttachedAnalyticAtlas
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment

variable (P : C2KerrCornerAttachment.Parameters)
abbrev E := E2 × E2
abbrev H := ModelProd E2 E2
abbrev I := C2GlobalSphere.ProductModel

/-- The native product model uses ModelProd, explicitly identified with
the actual real four-dimensional vector space E2 x E2. -/
def modelHomeomorph : H ≃ₜ E where
  toFun := fun z => (z.1,z.2)
  invFun := fun z => (z.1,z.2)
  left_inv := fun z => by cases z; rfl
  right_inv := fun z => by cases z; rfl
  continuous_toFun := continuous_fst.prodMk continuous_snd
  continuous_invFun := continuous_fst.prodMk continuous_snd
theorem model_value (z : H) : I z=modelHomeomorph z := rfl
theorem model_inverse_value (z : E) : I.symm z=modelHomeomorph.symm z := rfl
theorem model_range : Set.range I=Set.univ := by
  ext z
  simp (config := {congrConsts := false}) only [Set.mem_range,Set.mem_univ,iff_true]
  exact ⟨modelHomeomorph.symm z,modelHomeomorph.apply_symm_apply z⟩
theorem model_dimension : Module.finrank ℝ E=4 := by
  simp (config := {congrConsts := false}) [E,E2,Module.finrank_prod]

inductive Piece
  | ef (c : Chart)
  | corner (t : Tag)
  deriving Countable

def domainSet : Piece → Set Space
  | .ef _ => regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)
  | .corner t => collarSet P t.1
abbrev Domain (a : Piece) := ↥(domainSet P a)
theorem domain_open (a : Piece) : IsOpen (domainSet P a) := by
  cases a
  · exact regularSet_open (C2KerrPuncturedCollarEmbeddings.regularParameters P)
  · exact collar_open P _

def embedding : (a : Piece) → Domain P a → Attached P
  | .ef c,x => old P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c x)
  | .corner t,x => fullChart P t x
theorem embedding_open (a : Piece) : IsOpenEmbedding (embedding P a) := by
  cases a
  · exact (old_isOpenEmbedding P).comp
      (QuotientTopology.chartInto_isOpenEmbedding (C2KerrPuncturedCollarEmbeddings.regularParameters P) _)
  · exact fullChart_isOpenEmbedding P _

instance domain_nonempty (a : Piece) : Nonempty (Domain P a) := by
  cases a with
  | ef c =>
    exact ⟨(negativePoint (C2KerrPuncturedCollarEmbeddings.regularParameters P) 0 (-1) (by norm_num) north)⟩
  | corner t => exact ⟨cornerPoint P t north⟩
instance attached_nonempty : Nonempty (Attached P) := ⟨Sum.inr ((false,0),north)⟩

def embeddingPartial (a : Piece) : OpenPartialHomeomorph (Domain P a) (Attached P) :=
  (embedding_open P a).toOpenPartialHomeomorph (embedding P a)

/-- Actual Space-to-Attached parameter map, obtained by extending only
outside its independently open native domain. Its source is that domain. -/
def parameter (a : Piece) : OpenPartialHomeomorph Space (Attached P) :=
  (embeddingPartial P a).lift_openEmbedding (domain_open P a).isOpenEmbedding_subtypeVal

@[simp] theorem parameter_source (a : Piece) : (parameter P a).source=domainSet P a := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]
@[simp] theorem parameter_target (a : Piece) : (parameter P a).target=Set.range (embedding P a) := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]
theorem parameter_apply (a : Piece) (x : Domain P a) : parameter P a x.val=embedding P a x := by
  rw [parameter,OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact congrFun ((embedding_open P a).toOpenPartialHomeomorph_apply (embedding P a)) x
theorem parameter_inverse (a : Piece) (x : Domain P a) :
    (parameter P a).symm (embedding P a x)=x.val := by
  change ((embeddingPartial P a).symm (embedding P a x)).val=x.val
  exact congrArg (fun y : Domain P a => y.val)
    ((embedding_open P a).toOpenPartialHomeomorph_left_inv (embedding P a) (x := x))

theorem parameter_cover (z : Attached P) : ∃ a : Piece,z∈(parameter P a).target := by
  cases z with
  | inl q =>
    rcases chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q with ⟨c,y,hy⟩
    exact ⟨.ef c,by rw [parameter_target]; exact ⟨y,congrArg (old P) hy⟩⟩
  | inr c =>
    rcases c with ⟨t,p⟩
    exact ⟨.corner t,by rw [parameter_target]; exact ⟨cornerPoint P t p,fullChart_corner P t p⟩⟩

def changeMap (a b : Piece) : OpenPartialHomeomorph Space Space :=
  (parameter P a).trans (parameter P b).symm

theorem change_data (a b : Piece) (x : Space) (hx : x∈(changeMap P a b).source) :
    x∈domainSet P a ∧ changeMap P a b x∈domainSet P b ∧
      parameter P b (changeMap P a b x)=parameter P a x := by
  refine ⟨?_,?_,?_⟩
  · exact (parameter_source P a) ▸ hx.1
  · exact (parameter_source P b) ▸ ((parameter P b).map_target hx.2)
  · exact (parameter P b).right_inv hx.2

theorem change_eq_of_diagram (a b : Piece) (x y : Space)
    (hy : y∈domainSet P b) (h : parameter P b y=parameter P a x) : changeMap P a b x=y := by
  change (parameter P b).symm (parameter P a x)=y
  rw [←h]
  exact (parameter P b).left_inv (by rwa [parameter_source])

theorem reverse_change_source (a b : Piece) (x : Space) (hx : x∈(changeMap P a b).source) :
    changeMap P a b x∈(changeMap P b a).source := by
  have hd := change_data P a b x hx
  refine ⟨?_,?_⟩
  · change changeMap P a b x∈(parameter P b).source
    rw [parameter_source]
    exact hd.2.1
  · change parameter P b (changeMap P a b x)∈(parameter P a).target
    rw [hd.2.2]
    exact (parameter P a).map_source hx.1

theorem native_at_of_eqOn_open (f g : Space → Space) (W : Set Space) (hW : IsOpen W)
    (x : Space) (hx : x∈W) (hg : ContMDiffAt I I ω g x) (he : Set.EqOn f g W) :
    ContMDiffAt I I ω f x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hx] with y hy
  exact he hy

theorem old_change_self (c : Chart) (x : Space) (hx : x∈(changeMap P (.ef c) (.ef c)).source) :
    changeMap P (.ef c) (.ef c) x=x := by
  exact (parameter P (.ef c)).left_inv hx.1

theorem old_change_nontrivial (c d : Chart) (hcd : c≠d) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) :
    Delta P.M P.a (x.1 1)≠0 ∧ changeMap P (.ef c) (.ef d) x=
      C2KerrHorizonTransition.transition (potential d-potential c) P.M P.a x := by
  have hd := change_data P (.ef c) (.ef d) x hx
  let u : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) := ⟨x,hd.1⟩
  let v : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
    ⟨changeMap P (.ef c) (.ef d) x,hd.2.1⟩
  have hq : chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c u=
      chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) d v := by
    apply old_injective P
    change embedding P (.ef c) u=embedding P (.ef d) v
    rw [←parameter_apply P (.ef c) u,←parameter_apply P (.ef d) v]
    exact hd.2.2.symm
  have hr := (QuotientTopology.kernelRelation_fiber_mem
    (C2KerrPuncturedCollarEmbeddings.regularParameters P) c d u v).mp hq
  rcases hr with hi | ⟨b,hlabel,hb,hv⟩
  · exact False.elim (hcd hi.1)
  · have hD := block_delta_ne (C2KerrPuncturedCollarEmbeddings.regularParameters P) b u hb
    have he : v=coordinateChange (C2KerrPuncturedCollarEmbeddings.regularParameters P) c d u := by
      simpa (config := {congrConsts := false}) only [←hlabel] using hv
    exact ⟨hD,congrArg Subtype.val he⟩

theorem old_change_analyticAt (c d : Chart) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) :
    ContMDiffAt I I ω (changeMap P (.ef c) (.ef d)) x := by
  by_cases he : c=d
  · subst d
    apply native_at_of_eqOn_open _ id _ (changeMap P (.ef c) (.ef c)).open_source x hx
      contMDiff_id.contMDiffAt
    exact fun y hy => old_change_self P c y hy
  · have hd := old_change_nontrivial P c d he x hx
    apply native_at_of_eqOn_open _ _ _ (changeMap P (.ef c) (.ef d)).open_source x hx
      (AnalyticGeometry.transition_analyticAt
        (C2KerrPuncturedCollarEmbeddings.regularParameters P) _ x hd.1)
    exact fun y hy => (old_change_nontrivial P c d he y hy).2

theorem ef_forward_analyticAt (inner incoming positive : Bool) (x : Space)
    (hx : x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source) :
    ContMDiffAt I I ω (C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive) x := by
  cases inner
  · exact C2KerrOuterEFCharts.efPoint_contMDiffAt P ω incoming positive x hx
  · exact C2KerrInnerEFCharts.efPoint_contMDiffAt P ω incoming positive x hx
theorem ef_inverse_analyticAt (inner incoming positive : Bool) (y : Space)
    (hy : y∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).target) :
    ContMDiffAt I I ω (C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).symm y := by
  cases inner
  · exact C2KerrOuterEFCharts.inverseEF_contMDiffAt P ω incoming positive y hy
  · exact C2KerrInnerEFCharts.inverseEF_contMDiffAt P ω incoming positive y hy

/-- Exact local diagram, earned from the actual punctured map agreement. -/
theorem collar_leaf_diagram (t : Tag) (incoming positive : Bool) (z : Space)
    (hc : z∈collarSet P t.1)
    (hs : z∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive).source) :
    parameter P (.corner t) z=
      parameter P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive))
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive z) := by
  let x : C2KerrCornerAttachment.Punctured P t.1 :=
    ⟨z,hc,(C2KerrPuncturedCollarEmbeddings.source_subset_punctured P t.1 incoming positive hs).2⟩
  let y := C2KerrPuncturedCollarEmbeddings.regularEFPoint P t.1 incoming positive ⟨z,hs⟩
  have ha := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P t.1 t.2
    (baseInclusion P t.1 x) incoming positive hs
  change attach P t x=C2KerrPuncturedCollarEmbeddings.leafMap P t.1 t.2 incoming positive ⟨z,hs⟩ at ha
  calc
    parameter P (.corner t) z=fullChart P t ⟨z,hc⟩ := parameter_apply P (.corner t) ⟨z,hc⟩
    _=old P (attach P t x) := fullChart_punctured P t x
    _=embedding P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive)) y :=
      congrArg (old P) ha
    _=parameter P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive))
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive z) := by
      rw [←parameter_apply]
      rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val,
        ←C2KerrPuncturedCollarEmbeddings.patch_apply P t.1 incoming positive z]

theorem collar_old_punctured (t : Tag) (c : Chart) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source) : ¬isCorner x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let y : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
    ⟨changeMap P (.corner t) (.ef c) x,hd.2.1⟩
  have he : fullChart P t ⟨x,hd.1⟩=old P (chartInto
      (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y) := by
    exact (parameter_apply P (.corner t) ⟨x,hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply P (.ef c) y))
  rcases (fullChart_old_iff P t ⟨x,hd.1⟩ _).mp he with ⟨z,hz,hq⟩
  have hzv : z.val=x := congrArg Subtype.val hz
  intro hcorner
  apply z.property.2
  simpa (config := {congrConsts := false}) only [hzv] using hcorner

theorem collar_old_leaf_source (t : Tag) (c : Chart) (i s : Bool) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source)
    (hs : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).source) :
    C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x∈
      (changeMap P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s)) (.ef c)).source := by
  have hd := change_data P (.corner t) (.ef c) x hx
  constructor
  · change C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x∈
      (parameter P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s))).source
    rw [parameter_source]
    exact C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 i s
      ((C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).map_source hs)
  · change parameter P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s))
      (C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x)∈(parameter P (.ef c)).target
    rw [←collar_leaf_diagram P t i s x hd.1 hs]
    exact hx.2

theorem collar_old_analyticAt (t : Tag) (c : Chart) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source) :
    ContMDiffAt I I ω (changeMap P (.corner t) (.ef c)) x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨x,(shrink_spec P t.1 x hd.1).1,collar_old_punctured P t c x hx⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  have hs : x∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
  have hl := collar_old_leaf_source P t c i s x hx hs
  have hana : ContMDiffAt I I ω (changeMap P (.ef d) (.ef c) ∘ e) x :=
    (old_change_analyticAt P d c (e x) hl).comp x (ef_forward_analyticAt P t.1 i s x hs)
  apply native_at_of_eqOn_open _ _
    ((changeMap P (.corner t) (.ef c)).source ∩ e.source)
    ((changeMap P (.corner t) (.ef c)).open_source.inter e.open_source) x ⟨hx,hs⟩ hana
  intro z hz
  change (parameter P (.ef c)).symm (parameter P (.corner t) z)=
    (parameter P (.ef c)).symm (parameter P (.ef d) (e z))
  rw [collar_leaf_diagram P t i s z (change_data P _ _ z hz.1).1 hz.2]

theorem oph_source_inter_preimage_open (e : OpenPartialHomeomorph Space Space) (U : Set Space)
    (hU : IsOpen U) : IsOpen (e.source ∩ e ⁻¹' U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.inter_mem (e.open_source.mem_nhds hx.1)
    ((e.continuousAt hx.1).preimage_mem_nhds (hU.mem_nhds hx.2))

theorem old_collar_leaf (c : Chart) (t : Tag) (i s : Bool) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.corner t)).source)
    (hs : changeMap P (.ef c) (.corner t) x∈
      (C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).source) :
    x∈(changeMap P (.ef c) (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s))).source ∧
      changeMap P (.ef c) (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s)) x=
        C2KerrPuncturedCollarEmbeddings.patch P t.1 i s (changeMap P (.ef c) (.corner t) x) := by
  let y := changeMap P (.ef c) (.corner t) x
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  have hd := change_data P (.ef c) (.corner t) x hx
  have he := collar_leaf_diagram P t i s y hd.2.1 hs
  have hreg : e y∈domainSet P (.ef d) :=
    C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 i s (e.map_source hs)
  have hdiag : parameter P (.ef d) (e y)=parameter P (.ef c) x := he.symm.trans hd.2.2
  refine ⟨⟨hx.1,?_⟩,change_eq_of_diagram P (.ef c) (.ef d) x (e y) hreg hdiag⟩
  change parameter P (.ef c) x∈(parameter P (.ef d)).target
  rw [←hdiag]
  exact (parameter P (.ef d)).map_source (by rwa [parameter_source])

theorem old_collar_analyticAt (c : Chart) (t : Tag) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.corner t)).source) :
    ContMDiffAt I I ω (changeMap P (.ef c) (.corner t)) x := by
  let f := changeMap P (.ef c) (.corner t)
  let y := f x
  have hd := change_data P (.ef c) (.corner t) x hx
  have hyr := reverse_change_source P (.ef c) (.corner t) x hx
  let by' : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨y,(shrink_spec P t.1 y hd.2.1).1,collar_old_punctured P t c y hyr⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind y
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign y
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  have hs : y∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 by'
  have hl := old_collar_leaf P c t i s x hx hs
  have hi : ContMDiffAt I I ω e.symm (changeMap P (.ef c) (.ef d) x) := by
    rw [hl.2]
    exact ef_inverse_analyticAt P t.1 i s (e y) (e.map_source hs)
  have hana : ContMDiffAt I I ω (e.symm ∘ changeMap P (.ef c) (.ef d)) x :=
    hi.comp x (old_change_analyticAt P c d x hl.1)
  apply native_at_of_eqOn_open _ _ (f.source ∩ f ⁻¹' e.source)
    (oph_source_inter_preimage_open f e.source e.open_source) x ⟨hx,hs⟩ hana
  intro z hz
  have heq := (old_collar_leaf P c t i s z hz.1 hz.2).2
  change f z=e.symm (changeMap P (.ef c) (.ef d) z)
  rw [heq,e.left_inv hz.2]

theorem corner_change_analyticAt (t u : Tag) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.corner u)).source) :
    ContMDiffAt I I ω (changeMap P (.corner t) (.corner u)) x := by
  by_cases he : t=u
  · subst u
    apply native_at_of_eqOn_open _ id _ (changeMap P (.corner t) (.corner t)).open_source x hx
      contMDiff_id.contMDiffAt
    exact fun z hz => (parameter P (.corner t)).left_inv hz.1
  · have hd := change_data P (.corner t) (.corner u) x hx
    have hp : fullChart P u ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩=
        fullChart P t ⟨x,hd.1⟩ := by
      exact (parameter_apply P (.corner u) ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩).symm.trans
        (hd.2.2.trans (parameter_apply P (.corner t) ⟨x,hd.1⟩))
    exact False.elim (he (fullChart_eq_implies_tag P u t _ _ hp).symm)

/-- All actual piece overlaps, including old self-overlaps at Delta=0. -/
theorem changeMap_analyticAt (a b : Piece) (x : Space) (hx : x∈(changeMap P a b).source) :
    ContMDiffAt I I ω (changeMap P a b) x := by
  cases a with
  | ef c =>
    cases b with
    | ef d => exact old_change_analyticAt P c d x hx
    | corner t => exact old_collar_analyticAt P c t x hx
  | corner t =>
    cases b with
    | ef c => exact collar_old_analyticAt P t c x hx
    | corner u => exact corner_change_analyticAt P t u x hx

/-- Coordinate charts are the actual native product/stereographic charts
composed with actual parameter inverses. The attached topology is fixed. -/
def globalChart (a : Piece) (e : OpenPartialHomeomorph Space H) : OpenPartialHomeomorph (Attached P) H :=
  (parameter P a).symm.trans e
def atlasSet : Set (OpenPartialHomeomorph (Attached P) H) :=
  {g | ∃ a : Piece,∃ e : OpenPartialHomeomorph Space H,e∈atlas H Space ∧ g=globalChart P a e}
def chosenPiece (z : Attached P) : Piece := Classical.choose (parameter_cover P z)
def preferredChart (z : Attached P) : OpenPartialHomeomorph (Attached P) H :=
  globalChart P (chosenPiece P z) (chartAt H ((parameter P (chosenPiece P z)).symm z))

instance attachedChartedSpace : ChartedSpace H (Attached P) where
  atlas := atlasSet P
  chartAt := preferredChart P
  mem_chart_source z := by
    exact ⟨Classical.choose_spec (parameter_cover P z),
      mem_chart_source H ((parameter P (chosenPiece P z)).symm z)⟩
  chart_mem_atlas z :=
    ⟨chosenPiece P z,chartAt H ((parameter P (chosenPiece P z)).symm z),
      chart_mem_atlas H _,rfl⟩

theorem atlas_member_iff (g : OpenPartialHomeomorph (Attached P) H) :
    g∈atlas H (Attached P) ↔ ∃ a : Piece,∃ e : OpenPartialHomeomorph Space H,
      e∈atlas H Space ∧ g=globalChart P a e := Iff.rfl

theorem global_transition_data (a b : Piece) (e f : OpenPartialHomeomorph Space H) (z : H)
    (hz : z∈((globalChart P a e).symm.trans (globalChart P b f)).source) :
    z∈e.target ∧ e.symm z∈(changeMap P a b).source ∧
      changeMap P a b (e.symm z)∈f.source := by
  change (z∈e.target ∧ e.symm z∈(parameter P a).source) ∧
    (parameter P a (e.symm z)∈(parameter P b).target ∧
      (parameter P b).symm (parameter P a (e.symm z))∈f.source) at hz
  exact ⟨hz.1.1,⟨hz.1.2,hz.2.1⟩,hz.2.2⟩

theorem global_transition_function (a b : Piece) (e f : OpenPartialHomeomorph Space H) :
    (I ∘ ((globalChart P a e).symm.trans (globalChart P b f)) ∘ I.symm)=
      (f.extend I) ∘ changeMap P a b ∘ (e.extend I).symm := by
  funext z
  rfl

theorem native_chart_extended_inverse_at (e : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) (z : E) (hz : I.symm z∈e.target) :
    ContMDiffAt 𝓘(ℝ,E) I ω (e.extend I).symm z := by
  have hm : e∈maximalAtlas I ω Space := IsManifold.subset_maximalAtlas he
  have hi : z∈I '' e.target := by
    refine ⟨I.symm z,hz,?_⟩
    exact modelHomeomorph.apply_symm_apply z
  have ho : IsOpen (I '' e.target) := modelHomeomorph.isOpenMap _ e.open_target
  exact (contMDiffOn_extend_symm hm).contMDiffAt (ho.mem_nhds hi)

/-- Every actual atlas overlap has the exact analytic coordinate return. -/
theorem global_transition_contDiffOn (a b : Piece) (e f : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) (hf : f∈atlas H Space) :
    ContDiffOn ℝ ω (I ∘ ((globalChart P a e).symm.trans (globalChart P b f)) ∘ I.symm)
      (I.symm ⁻¹' ((globalChart P a e).symm.trans (globalChart P b f)).source ∩ Set.range I) := by
  rw [global_transition_function]
  intro z hz
  have hd := global_transition_data P a b e f (I.symm z) hz.1
  have hinv := native_chart_extended_inverse_at e he z hd.1
  have hmiddle := changeMap_analyticAt P a b (e.symm (I.symm z)) hd.2.1
  have hforward : ContMDiffAt I 𝓘(ℝ,E) ω (f.extend I)
      (changeMap P a b (e.symm (I.symm z))) :=
    contMDiffAt_extend (IsManifold.subset_maximalAtlas hf) hd.2.2
  have htotal : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ω
      ((f.extend I) ∘ changeMap P a b ∘ (e.extend I).symm) z :=
    hforward.comp z (hmiddle.comp z hinv)
  exact htotal.contDiffAt.contDiffWithinAt

instance attachedAnalyticManifold : IsManifold I ω (Attached P) := by
  apply isManifold_of_contDiffOn I ω (Attached P)
  intro g h hg hh
  rcases (atlas_member_iff P g).mp hg with ⟨a,e,he,rfl⟩
  rcases (atlas_member_iff P h).mp hh with ⟨b,f,hf,rfl⟩
  exact global_transition_contDiffOn P a b e f he hf

/-- Countability uses the actual countable EF/corner piece cover. It does
not replace the attached topology or assume a countable atlas endpoint. -/
theorem attached_secondCountable : SecondCountableTopology (Attached P) := by
  let U : Piece → Set (Attached P) := fun a => (parameter P a).target
  haveI : ∀ a : Piece,SecondCountableTopology (U a) := by
    intro a
    haveI : SecondCountableTopology (parameter P a).source := inferInstance
    exact (parameter P a).toHomeomorphSourceTarget.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) (fun a => (parameter P a).open_target)
  ext z
  simp (config := {congrConsts := false}) only [Set.mem_iUnion,Set.mem_univ,iff_true]
  exact parameter_cover P z

theorem attached_isHausdorff : T2Space (Attached P) := C2KerrAttachedHausdorff.attached_t2Space P

/-- Native tangent dimension on the actual analytic Attached manifold. -/
theorem attached_native_dimension (x : Attached P) :
    Module.finrank ℝ (TangentSpace I x)=4 := by
  change Module.finrank ℝ E=4
  exact model_dimension

end SixBirdsQGGR.Continuum.C2KerrAttachedAnalyticAtlas
end


