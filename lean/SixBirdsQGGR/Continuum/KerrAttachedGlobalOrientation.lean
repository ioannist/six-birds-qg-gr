import SixBirdsQGGR.Continuum.KerrAttachedMetric
import SixBirdsQGGR.Continuum.KerrActualTimeOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact

/-! P5133 SOURCE ONLY. ORIGINAL V2.C2.FAMILY: actual continuous global
timelike section on the unchanged Attached native tangent bundle. All
local cone compatibility, topological applicability and locally finite
gluing are earned below. Root owns compiler and axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold Bundle
open scoped Classical Topology Manifold ContDiff BigOperators RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrAttachedGlobalOrientation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2KerrHorizonTransition.Actual
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrActualTimeOrientation
variable (P : C2KerrCornerAttachment.Parameters)
abbrev Q := C2KerrPuncturedCollarEmbeddings.regularParameters P
abbrev M := Attached P
abbrev V (z : M P) := TangentSpace ProductModel z
abbrev TB := TangentBundle ProductModel (M P)

def orientationDomain : Piece → Set Space
  | .ef _ => regularSet (Q P)
  | .corner t => seedSet P t.1
theorem orientationDomain_open (a : Piece) : IsOpen (orientationDomain P a) := by
  cases a
  · exact regularSet_open (Q P)
  · exact seedSet_open P _
theorem orientationDomain_subset (a : Piece) : orientationDomain P a⊆(parameter P a).source := by
  rw [parameter_source]
  cases a with
  | ef c => exact subset_rfl
  | corner t => exact fun x hx => (seedSet_spec P t.1 x hx).1.1

def nativeReference (a : Piece) (x : Space) : Native x :=
  match a with
  | .ef c => nativeEFOrientation (Q P) c x
  | .corner t => nativeCornerDirection t.1 x

theorem reference_timelike (a : Piece) (x : Space) (hx : x∈orientationDomain P a) :
    localMetric P a x (nativeReference P a x) (nativeReference P a x)< 0 := by
  cases a with
  | ef c =>
    have h := efOrientation_unit (Q P) c x hx
    change signedKerr (efSign c.1) P.M P.a x
      (efOrientation (Q P) c x) (efOrientation (Q P) c x)= -1 at h
    simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,nativeReference,nativeEFOrientation_return,
      chartSign,efSign] using (show signedKerr (efSign c.1) P.M P.a x
        (efOrientation (Q P) c x) (efOrientation (Q P) c x)< 0 from by rw [h]; norm_num)
  | corner t =>
    have h := seed_timelike P t.1 x hx
    cases hi : t.1 <;>
      simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,nativeReference,nativeCornerDirection_return,
        hi,if_false,if_true,Bool.false_eq_true] using h

theorem old_native_cone_transitive (c : Chart) (x : Space) (hx : x∈regularSet (Q P))
    (u v w : Native x)
    (hu : localMetric P (.ef c) x u u< 0) (hv : localMetric P (.ef c) x v v< 0)
    (hw : localMetric P (.ef c) x w w< 0)
    (huv : localMetric P (.ef c) x u v< 0) (hvw : localMetric P (.ef c) x v w< 0) :
    localMetric P (.ef c) x u w< 0 :=
  signed_cone_transitive (Q P) (chartSign c) (chartSign_square c) x hx _ _ _ hu hv hw huv hvw

/-- Exact relation to the actual countable old-copy edge, no graph field. -/
theorem old_overlap_edge (c d : Chart) (hcd : c≠d) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) :
    ∃ b : Region,d=other b c ∧ (⟨x,(change_data P (.ef c) (.ef d) x hx).1⟩ : Regular (Q P))∈blockDomain (Q P) b := by
  have hd := change_data P (.ef c) (.ef d) x hx
  let u : Regular (Q P) := ⟨x,hd.1⟩
  let v : Regular (Q P) := ⟨changeMap P (.ef c) (.ef d) x,hd.2.1⟩
  have hq : chartInto (Q P) c u=chartInto (Q P) d v := by
    apply old_injective P
    change embedding P (.ef c) u=embedding P (.ef d) v
    rw [←parameter_apply P (.ef c) u,←parameter_apply P (.ef d) v]
    exact hd.2.2.symm
  rcases (QuotientTopology.kernelRelation_fiber_mem (Q P) c d u v).mp hq with hi | ⟨b,hb,hu,hv⟩
  · exact False.elim (hcd hi.1)
  · exact ⟨b,hb,hu⟩

def Comparison (a b : Piece) (x : Space) : Prop :=
  localMetric P b (changeMap P a b x)
    (mfderiv ProductModel ProductModel (changeMap P a b) x (nativeReference P a x))
    (nativeReference P b (changeMap P a b x))< 0

theorem old_comparison (c d : Chart) (x : Space)
    (hx : x∈(changeMap P (.ef c) (.ef d)).source) : Comparison P (.ef c) (.ef d) x := by
  by_cases hcd : c=d
  · subst d
    have he : changeMap P (.ef c) (.ef c)=ᶠ[𝓝 x] id := by
      filter_upwards [(changeMap P (.ef c) (.ef c)).open_source.mem_nhds hx] with y hy
      exact old_change_self P c y hy
    change localMetric P (.ef c) _ _ _< 0
    rw [old_change_self P c x hx,he.mfderiv_eq,mfderiv_id]
    exact reference_timelike P (.ef c) x (change_data P _ _ x hx).1
  · obtain ⟨b,hb,hu⟩ := old_overlap_edge P c d hcd x hx
    have he : changeMap P (.ef c) (.ef d)=ᶠ[𝓝 x]
        transition (potential d-potential c) P.M P.a := by
      filter_upwards [(changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx] with y hy
      exact (old_change_nontrivial P c d hcd y hy).2
    have h := native_old_overlap_pairing_negative (Q P) b c
      ⟨x,(change_data P (.ef c) (.ef d) x hx).1⟩ hu
    dsimp only at h
    change localMetric P (.ef d) _ _ _< 0
    rw [he.eq_of_nhds,he.mfderiv_eq]
    subst d
    simpa (config := {congrConsts := false}) only [localMetric,fiberMetric,nativeReference,chartSign,efSign] using h

theorem comparison_reverse (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source)
    (h : Comparison P b a (changeMap P a b x)) : Comparison P a b x := by
  let e := changeMap P a b
  have hi := (change_mDifferentiable P a b).symm_comp_deriv hx
  have hreturn := localMetric_compatible P a b x hx
    (nativeReference P a x)
    (mfderiv ProductModel ProductModel e.symm (e x) (nativeReference P b (e x)))
  have hir := (change_mDifferentiable P a b).comp_symm_deriv (e.map_source hx)
  have heq := congrFun (congrArg DFunLike.coe hir) (nativeReference P b (e x))
  rw [e.left_inv hx] at heq
  change mfderiv ProductModel ProductModel e x
    (mfderiv ProductModel ProductModel e.symm (e x) (nativeReference P b (e x)))=
    nativeReference P b (e x) at heq
  rw [heq] at hreturn
  have hn : localMetric P a x
      (mfderiv ProductModel ProductModel e.symm (e x) (nativeReference P b (e x)))
      (nativeReference P a x)< 0 := by
    have hrev : (⇑(changeMap P b a))=⇑e.symm := rfl
    dsimp only [Comparison] at h
    rw [hrev] at h
    change localMetric P a (e.symm (e x))
      (mfderiv ProductModel ProductModel e.symm (e x) (nativeReference P b (e x)))
      (nativeReference P a (e.symm (e x)))<0 at h
    rw [e.left_inv hx] at h
    exact h
  rw [localMetric_symmetric] at hn
  exact hreturn.trans_lt hn

theorem corner_leaf_comparison (t : Tag) (i s : Bool) (x : Space)
    (hx : x∈seedSet P t.1)
    (hs : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).source) :
    localMetric P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s))
      (C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x)
      (mfderiv ProductModel ProductModel (C2KerrPuncturedCollarEmbeddings.patch P t.1 i s) x
        (nativeReference P (.corner t) x))
      (nativeReference P (.ef (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s))
        (C2KerrPuncturedCollarEmbeddings.patch P t.1 i s x))< 0 := by
  have he : (⇑(C2KerrPuncturedCollarEmbeddings.patch P t.1 i s))=
      C2KerrPuncturedCollarEmbeddings.pointMap P t.1 i := by
    funext y; exact C2KerrPuncturedCollarEmbeddings.patch_apply P t.1 i s y
  have hop : x∈(if t.1 then C2KerrInnerBifurcation.efOverlap P i
      else C2KerrOuterBifurcation.efOverlap P i) := by
    cases h : t.1
    · rw [h] at hs
      change x∈C2KerrOuterEFCharts.source P i s at hs
      exact C2KerrOuterEFCharts.source_overlap P i s x hs
    · rw [h] at hs
      change x∈C2KerrInnerEFCharts.source P i s at hs
      exact C2KerrInnerEFCharts.source_overlap P i s x hs
  have h := corner_EF_pairing_negative P t.1 t.2 i s x hx hs
  dsimp only [localMetric,fiberMetric,nativeReference]
  rw [he,nativeEFOrientation_return,native_cornerPush_return P t.1 i x hop]
  simpa (config := {congrConsts := false}) only [chartSign,
    C2KerrPuncturedCollarEmbeddings.label_kind,efSign] using h

theorem collar_old_factor (t : Tag) (c : Chart) (i s : Bool) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source)
    (hs : x∈(C2KerrPuncturedCollarEmbeddings.patch P t.1 i s).source) :
    let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
    let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
    changeMap P (.corner t) (.ef c) x=changeMap P (.ef d) (.ef c) (e x) ∧
    mfderiv ProductModel ProductModel (changeMap P (.corner t) (.ef c)) x=
      (mfderiv ProductModel ProductModel (changeMap P (.ef d) (.ef c)) (e x)).comp
        (mfderiv ProductModel ProductModel e x) := by
  dsimp only
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  have hl := collar_old_leaf_source P t c i s x hx hs
  have he : changeMap P (.corner t) (.ef c)=ᶠ[𝓝 x] changeMap P (.ef d) (.ef c) ∘ e := by
    filter_upwards [(changeMap P (.corner t) (.ef c)).open_source.mem_nhds hx,
      e.open_source.mem_nhds hs] with y hy hys
    change (parameter P (.ef c)).symm (parameter P (.corner t) y)=
      (parameter P (.ef c)).symm (parameter P (.ef d) (e y))
    rw [collar_leaf_diagram P t i s y (change_data P _ _ y hy).1 hys]
  exact ⟨he.eq_of_nhds,he.mfderiv_eq.trans (mfderiv_comp x
    ((changeMap_analyticAt P (.ef d) (.ef c) _ hl).mdifferentiableAt (by simp))
    ((ef_forward_analyticAt P t.1 i s x hs).mdifferentiableAt (by simp)))⟩

theorem collar_old_comparison (t : Tag) (c : Chart) (x : Space)
    (hx : x∈(changeMap P (.corner t) (.ef c)).source)
    (hseed : x∈seedSet P t.1) : Comparison P (.corner t) (.ef c) x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨x,(shrink_spec P t.1 x hd.1).1,collar_old_punctured P t c x hx⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  have hs : x∈e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
  have hl := collar_old_leaf_source P t c i s x hx hs
  have hreg := C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 i s (e.map_source hs)
  let v := mfderiv ProductModel ProductModel e x (nativeReference P (.corner t) x)
  let f := changeMap P (.ef d) (.ef c)
  let A := mfderiv ProductModel ProductModel f (e x) v
  let B := mfderiv ProductModel ProductModel f (e x) (nativeReference P (.ef d) (e x))
  let C := nativeReference P (.ef c) (f (e x))
  have hv : localMetric P (.ef d) (e x) v v< 0 :=
    (patch_metric_return P t i s x hs _ _).trans_lt (reference_timelike P (.corner t) x hseed)
  have hA : localMetric P (.ef c) (f (e x)) A A< 0 :=
    (old_compatible P d c (e x) hl v v).trans_lt hv
  have hB : localMetric P (.ef c) (f (e x)) B B< 0 :=
    (old_compatible P d c (e x) hl _ _).trans_lt (reference_timelike P (.ef d) (e x) hreg)
  have hC : localMetric P (.ef c) (f (e x)) C C< 0 :=
    reference_timelike P (.ef c) _ (change_data P (.ef d) (.ef c) (e x) hl).2.1
  have hAB : localMetric P (.ef c) (f (e x)) A B< 0 :=
    (old_compatible P d c (e x) hl v _).trans_lt (corner_leaf_comparison P t i s x hseed hs)
  have hBC : localMetric P (.ef c) (f (e x)) B C< 0 := old_comparison P d c (e x) hl
  have hn := old_native_cone_transitive P c (f (e x))
    (change_data P (.ef d) (.ef c) (e x) hl).2.1 A B C hA hB hC hAB hBC
  have hf := collar_old_factor P t c i s x hx hs
  change localMetric P (.ef c) _ _ _< 0
  rw [hf.1,hf.2]
  exact hn

theorem reference_comparison (a b : Piece) (x : Space)
    (hx : x∈(changeMap P a b).source) (ha : x∈orientationDomain P a)
    (hb : changeMap P a b x∈orientationDomain P b) : Comparison P a b x := by
  cases a with
  | ef c =>
    cases b with
    | ef d => exact old_comparison P c d x hx
    | corner t =>
      apply comparison_reverse P (.ef c) (.corner t) x hx
      exact collar_old_comparison P t c _ (reverse_change_source P _ _ x hx) hb
  | corner t =>
    cases b with
    | ef c => exact collar_old_comparison P t c x hx ha
    | corner u =>
      by_cases ht : t=u
      · subst u
        have he : changeMap P (.corner t) (.corner t)=ᶠ[𝓝 x] id := by
          filter_upwards [(changeMap P (.corner t) (.corner t)).open_source.mem_nhds hx] with y hy
          exact (parameter P (.corner t)).left_inv hy.1
        change localMetric P (.corner t) _ _ _< 0
        have hp : changeMap P (.corner t) (.corner t) x=x := he.eq_of_nhds
        rw [hp,he.mfderiv_eq,mfderiv_id]
        exact reference_timelike P (.corner t) x ha
      · have hd := change_data P (.corner t) (.corner u) x hx
        have he : fullChart P u ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩=fullChart P t ⟨x,hd.1⟩ := by
          exact (parameter_apply P (.corner u)
            ⟨changeMap P (.corner t) (.corner u) x,hd.2.1⟩).symm.trans
            (hd.2.2.trans (parameter_apply P (.corner t) ⟨x,hd.1⟩))
        exact False.elim (ht (fullChart_eq_implies_tag P u t _ _ he).symm)

/-- Actual refined open cover, retaining all old points and SMALL seeds. -/
def U (a : Piece) : Set (M P) := parameter P a '' orientationDomain P a
theorem U_open (a : Piece) : IsOpen (U P a) :=
  (parameter P a).isOpen_image_of_subset_source (orientationDomain_open P a) (orientationDomain_subset P a)
theorem U_target (a : Piece) : U P a⊆(parameter P a).target := by
  rintro z ⟨x,hx,rfl⟩
  exact (parameter P a).map_source (orientationDomain_subset P a hx)
theorem U_inverse_mem (a : Piece) (z : M P) (hz : z∈U P a) :
    (parameter P a).symm z∈orientationDomain P a := by
  rcases hz with ⟨x,hx,rfl⟩
  rwa [(parameter P a).left_inv (orientationDomain_subset P a hx)]
theorem U_cover (z : M P) : ∃ a : Piece,z∈U P a := by
  rcases orientation_cover P z with ⟨c,x,hx⟩ | ⟨t,x,hs,hx⟩
  · refine ⟨.ef c,x.val,x.property,?_⟩
    exact (parameter_apply P (.ef c) x).trans hx
  · refine ⟨.corner t,x.val,hs,?_⟩
    exact (parameter_apply P (.corner t) x).trans hx

def localField (a : Piece) (z : M P) : V P z :=
  mfderiv ProductModel ProductModel (parameter P a) ((parameter P a).symm z)
    (nativeReference P a ((parameter P a).symm z))

theorem localField_timelike (a : Piece) (z : M P) (hz : z∈U P a) :
    metric P z (localField P a z) (localField P a z)< 0 := by
  have ht := U_target P a hz
  have hx := orientationDomain_subset P a (U_inverse_mem P a z hz)
  have h := parameter_metric_return P a ((parameter P a).symm z) hx
    (nativeReference P a ((parameter P a).symm z)) (nativeReference P a ((parameter P a).symm z))
  rw [(parameter P a).right_inv ht] at h
  exact h.trans_lt (reference_timelike P a _ (U_inverse_mem P a z hz))

theorem localField_pairing_negative (a b : Piece) (z : M P)
    (ha : z∈U P a) (hb : z∈U P b) : metric P z (localField P a z) (localField P b z)< 0 := by
  let x := (parameter P a).symm z
  have hat := U_target P a ha
  have hbt := U_target P b hb
  have hx : x∈(changeMap P a b).source :=
    ⟨(parameter P a).map_target hat,by
      change parameter P a x∈(parameter P b).target
      dsimp only [x]
      rw [(parameter P a).right_inv hat]
      exact hbt⟩
  have hy : changeMap P a b x=(parameter P b).symm z := by
    change (parameter P b).symm (parameter P a x)=(parameter P b).symm z
    rw [(parameter P a).right_inv hat]
  have hn := reference_comparison P a b x hx (U_inverse_mem P a z ha)
    (by rw [hy]; exact U_inverse_mem P b z hb)
  have hbinv : MDifferentiableAt ProductModel ProductModel (parameter P b).symm (parameter P a x) := by
    rw [(parameter P a).right_inv hat]
    exact (parameter_inverse_analyticAt P b z hbt).mdifferentiableAt (by simp)
  have hD := mfderiv_comp x hbinv
    ((parameter_analyticAt P a x hx.1).mdifferentiableAt (by simp))
  have hi := parameter_inverse_derivative P b ((parameter P b).symm z)
    ((parameter P b).map_target hbt) (nativeReference P b ((parameter P b).symm z))
  rw [(parameter P b).right_inv hbt] at hi
  rw [metric_transport_return P b z hbt]
  unfold transported localField
  have hD' : mfderiv ProductModel ProductModel (changeMap P a b) x=
      (mfderiv ProductModel ProductModel (parameter P b).symm z).comp
        (mfderiv ProductModel ProductModel (parameter P a) x) := by
    change mfderiv ProductModel ProductModel ((parameter P b).symm ∘ parameter P a) x=_
    have hax : parameter P a x=z := (parameter P a).right_inv hat
    rw [hax] at hD
    exact hD
  dsimp only [Comparison] at hn
  rw [hD',hy] at hn
  have hn' : localMetric P b ((parameter P b).symm z)
      (mfderiv ProductModel ProductModel (parameter P b).symm z
        (mfderiv ProductModel ProductModel (parameter P a) ((parameter P a).symm z)
          (nativeReference P a ((parameter P a).symm z))))
      (nativeReference P b ((parameter P b).symm z))<0 := by
    simpa (config := {congrConsts := false}) only [x,ContinuousLinearMap.comp_apply] using hn
  have he := congrArg
    (fun W : Native ((parameter P b).symm z) => localMetric P b ((parameter P b).symm z)
      (mfderiv ProductModel ProductModel (parameter P b).symm z
        (mfderiv ProductModel ProductModel (parameter P a) ((parameter P a).symm z)
          (nativeReference P a ((parameter P a).symm z)))) W) hi
  exact he.trans_lt hn' 

def referenceSection (a : Piece) (x : Space) : TangentBundle ProductModel Space :=
  ⟨x,nativeReference P a x⟩
theorem referenceSection_continuousOn (a : Piece) :
    ContinuousOn (referenceSection P a) (orientationDomain P a) := by
  cases a with
  | ef c =>
    exact continuousOn_iff_continuous_restrict.mpr (nativeEFOrientationSection_continuous (Q P) c)
  | corner t => exact (nativeCornerDirectionSection_continuous t.1).continuousOn

theorem parameter_tangentMap_continuousOn (a : Piece) :
    ContinuousOn (tangentMap ProductModel ProductModel (parameter P a))
      ((Bundle.TotalSpace.proj) ⁻¹' (parameter P a).source) := by
  have hf : ContMDiffOn ProductModel ProductModel ω (parameter P a) (parameter P a).source :=
    fun x hx => (parameter_analyticAt P a x hx).contMDiffWithinAt
  have h := hf.continuousOn_tangentMapWithin (by simp) (parameter P a).open_source.uniqueMDiffOn
  apply h.congr
  intro w hw
  apply Bundle.TotalSpace.ext
  · rfl
  · apply heq_of_eq
    exact (congrFun (congrArg DFunLike.coe
      (mfderivWithin_of_isOpen (I:=ProductModel) (I':=ProductModel)
        (f:=parameter P a) (parameter P a).open_source hw)) w.2).symm

theorem localField_section_continuousOn (a : Piece) :
    ContinuousOn (fun z : M P => (⟨z,localField P a z⟩ : TB P)) (U P a) := by
  have hi : ContinuousOn (parameter P a).symm (U P a) :=
    (parameter P a).continuousOn_symm.mono (U_target P a)
  have hr := (referenceSection_continuousOn P a).comp hi (U_inverse_mem P a)
  have h := (parameter_tangentMap_continuousOn P a).comp hr
    (fun z hz => orientationDomain_subset P a (U_inverse_mem P a z hz))
  apply h.congr
  intro z hz
  apply Bundle.TotalSpace.ext
  · exact ((parameter P a).right_inv (U_target P a hz)).symm
  · rfl

/-! Topological applicability comes from the constructed manifold, with
its ACTUAL topology, not an assumed paracompactness/partition record. -/
local instance attachedT2 : T2Space (M P) := attached_isHausdorff P
local instance attachedSecondCountable : SecondCountableTopology (M P) := attached_secondCountable P
local instance attachedLocallyCompact : LocallyCompactSpace (M P) :=
  Manifold.locallyCompact_of_finiteDimensional (M:=M P) ProductModel
local instance attachedSigmaCompact : SigmaCompactSpace (M P) := inferInstance
local instance attachedParacompact : ParacompactSpace (M P) := inferInstance
local instance attachedNormal : NormalSpace (M P) := inferInstance

theorem exists_partition : ∃ ρ : PartitionOfUnity Piece (M P),ρ.IsSubordinate (U P) := by
  apply PartitionOfUnity.exists_isSubordinate isClosed_univ (U P) (U_open P)
  intro z hz
  obtain ⟨a,ha⟩ := U_cover P z
  exact Set.mem_iUnion.mpr ⟨a,ha⟩
def weights : PartitionOfUnity Piece (M P) := Classical.choose (exists_partition P)
theorem weights_subordinate : (weights P).IsSubordinate (U P) := Classical.choose_spec (exists_partition P)

def weightedField (a : Piece) (z : M P) : V P z := weights P a z • localField P a z

/-- Each weighted section is continuous, including across its chart
boundary: the whole closed support lies in its actual open domain. -/
theorem weightedField_contMDiff_zero (a : Piece) :
    ContMDiff ProductModel ProductModel.tangent 0
      (fun z : M P => (⟨z,weightedField P a z⟩ : TB P)) := by
  intro z
  by_cases hz : z∈tsupport (weights P a)
  · have hu := weights_subordinate P a hz
    have hs : ContMDiffOn ProductModel ProductModel.tangent 0
        (fun z : M P => (⟨z,localField P a z⟩ : TB P)) (U P a) :=
      contMDiffOn_zero_iff.mpr (localField_section_continuousOn P a)
    have hw : ContMDiff ProductModel 𝓘(ℝ,ℝ) 0 (weights P a) :=
      contMDiff_zero_iff.mpr (weights P a).continuous
    exact hw.contMDiffAt.smul_section (hs.contMDiffAt ((U_open P a).mem_nhds hu))
  · let tangents : M P → Type := fun z => TangentSpace ProductModel z
    have hzero : ContMDiff ProductModel ProductModel.tangent 0
        (Bundle.zeroSection E tangents) :=
      Bundle.contMDiff_zeroSection (𝕜:=ℝ) (B:=M P) (F:=E) (E:=tangents)
        (IB:=ProductModel) (n:=0)
    apply hzero.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (f:=weights P a)).isOpen_compl.mem_nhds hz] with y hy
    have hw : weights P a y=0 := by
      by_contra hn
      exact hy (subset_closure hn)
    simp (config := {congrConsts := false}) only [weightedField,hw,zero_smul,Bundle.zeroSection]

theorem weightedField_locallyFinite : LocallyFinite (fun a : Piece => {z : M P | weightedField P a z≠0}) := by
  apply (weights P).locallyFinite.subset
  intro a z hz
  change weights P a z≠0
  intro hw
  exact hz (by simp (config := {congrConsts := false}) only [weightedField,hw,zero_smul])

/-- Actual locally finite native-fiber sum, with no chart selector. -/
def globalField (z : M P) : V P z := ∑ᶠ a : Piece,weightedField P a z

theorem globalField_continuous :
    Continuous (fun z : M P => (⟨z,globalField P z⟩ : TB P)) := by
  have h : ContMDiff ProductModel ProductModel.tangent 0
      (fun z : M P => (⟨z,∑ᶠ a : Piece,weightedField P a z⟩ : TB P)) :=
    ContMDiff.finsum_section_of_locallyFinite (weightedField_locallyFinite P)
      (weightedField_contMDiff_zero P)
  exact h.continuous

theorem active_weight_positive (z : M P) (a : Piece) (ha : a∈(weights P).finsupport z) :
    0< weights P a z := by
  have hn : weights P a z≠0 := ((weights P).mem_finsupport z).mp ha
  exact lt_of_le_of_ne ((weights P).nonneg a z) hn.symm
theorem active_mem_U (z : M P) (a : Piece) (ha : a∈(weights P).finsupport z) : z∈U P a := by
  have hn : z∈Function.support (weights P a) := ((weights P).mem_finsupport z).mp ha
  exact weights_subordinate P a (subset_closure hn)
theorem active_nonempty (z : M P) : ((weights P).finsupport z).Nonempty := by
  obtain ⟨a,ha⟩ := (weights P).exists_pos (Set.mem_univ z)
  exact ⟨a,((weights P).mem_finsupport z).mpr (ne_of_gt ha)⟩

theorem globalField_finite_return (z : M P) :
    globalField P z=∑ a∈(weights P).finsupport z,weights P a z • localField P a z := by
  exact ((weights P).sum_finsupport_smul_eq_finsum (φ:=fun a z => localField P a z)).symm

theorem metric_finite_sum_return (z : M P) (S : Finset Piece) :
    metric P z (∑ a∈S,weights P a z • localField P a z) (∑ a∈S,weights P a z • localField P a z)=
      ∑ a∈S,∑ b∈S,(weights P a z*weights P b z)*metric P z (localField P a z) (localField P b z) := by
  change metricBilin P z _ _= ∑ a∈S,∑ b∈S,(weights P a z*weights P b z)*metricBilin P z _ _
  simp (config := {congrConsts := false}) only [map_sum,map_smul,LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Strict negativity is earned by the finite double sum of compatible
future vectors. Every active coefficient is positive and every pairing
is strictly negative; the partition supplies at least one active index. -/
theorem globalField_timelike (z : M P) : metric P z (globalField P z) (globalField P z)< 0 := by
  simp (config := {congrConsts := false}) only [globalField_finite_return,metric_finite_sum_return]
  let S := (weights P).finsupport z
  have hS : S.Nonempty := active_nonempty P z
  have hrow : ∀ a∈S,
      (∑ b∈S,(weights P a z*weights P b z)*metric P z (localField P a z) (localField P b z))< 0 := by
    intro a ha
    have hlt : (∑ b∈S,(weights P a z*weights P b z)*metric P z (localField P a z) (localField P b z))<
        ∑ b∈S,(0:ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty hS
      intro b hb
      exact mul_neg_of_pos_of_neg (mul_pos (active_weight_positive P z a ha) (active_weight_positive P z b hb))
        (localField_pairing_negative P a b z (active_mem_U P z a ha) (active_mem_U P z b hb))
    simpa (config := {congrConsts := false}) only [Finset.sum_const_zero] using hlt
  have hlt := Finset.sum_lt_sum_of_nonempty hS hrow
  simpa (config := {congrConsts := false}) only [Finset.sum_const_zero] using hlt

/-- The actual required global section, with continuity in the genuine
native tangent bundle topology and strict negative norm at EVERY point. -/
theorem exists_continuous_timelike_section :
    ∃ T : (z : M P) → V P z,
      Continuous (fun z : M P => (⟨z,T z⟩ : TB P)) ∧ ∀ z,metric P z (T z) (T z)< 0 :=
  ⟨globalField P,globalField_continuous P,globalField_timelike P⟩

end SixBirdsQGGR.Continuum.C2KerrAttachedGlobalOrientation
end
