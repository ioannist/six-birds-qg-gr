import SixBirdsQGGR.Continuum.KerrAttachedTimeFlow
import SixBirdsQGGR.Continuum.KerrNativeEulerCoordinates

/-! P5360, original V2.C2.FAMILY. SOURCE CONSTRUCTION ONLY.
The unchanged actual Attached P, every real angle, all integer pieces,
both root families, corners and whole spheres. No action, regularity,
isometry or generator certificate is an input. Root owns compilation. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrAttachedAxialRotation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
variable (P : C2KerrCornerAttachment.Parameters)

abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters
abbrev localRotation := C2KerrAttachedTimeFlow.rotateSpace
def localGenerator (x : Space) : Native x :=
  (actualProductTangentEquiv x).symm (0,axialVector x.2)

private theorem local_zero (x : Space) : localRotation 0 x=x := by
  simp (config := {congrConsts := false}) only [localRotation,C2KerrAttachedTimeFlow.rotateSpace,sphereRotate_zero]
private theorem local_add (θ ψ : ℝ) (x : Space) :
    localRotation θ (localRotation ψ x)=localRotation (θ+ψ) x := by
  simp (config := {congrConsts := false}) only [localRotation,C2KerrAttachedTimeFlow.rotateSpace,sphereRotate_comp]
private theorem local_regular (θ : ℝ) (x : Space) :
    localRotation θ x∈regularSet (RP P) ↔ x∈regularSet (RP P) := Iff.rfl
private theorem local_collar (inner : Bool) (θ : ℝ) (x : Space) :
    localRotation θ x∈collarSet P inner ↔ x∈collarSet P inner := Iff.rfl
private theorem local_corner (θ : ℝ) (x : Space) :
    isCorner (localRotation θ x) ↔ isCorner x := Iff.rfl
private theorem local_source (a : Piece) (θ : ℝ) (x : Space) :
    localRotation θ x∈domainSet P a ↔ x∈domainSet P a := by
  cases a
  · exact local_regular P θ x
  · exact local_collar P _ θ x

private def regularRotation (θ : ℝ) (x : Regular (RP P)) : Regular (RP P) :=
  ⟨localRotation θ x,(local_regular P θ x).mpr x.property⟩
private theorem local_transition (θ ε : ℝ) (x : Space) :
    localRotation θ (transition ε P.M P.a x)=
      transition ε P.M P.a (localRotation θ x) := by
  apply Prod.ext
  · rfl
  · change sphereRotate θ (sphereRotate _ x.2)=sphereRotate _ (sphereRotate θ x.2)
    dsimp only [localRotation,C2KerrAttachedTimeFlow.rotateSpace]
    rw [sphereRotate_comp,sphereRotate_comp,add_comm θ]
private theorem regular_change (θ : ℝ) (c d : Chart) (x : Regular (RP P)) :
    regularRotation P θ (coordinateChange (RP P) c d x)=
      coordinateChange (RP P) c d (regularRotation P θ x) := by
  apply Subtype.ext
  exact local_transition P θ _ x
private def taggedRotation (θ : ℝ) (x : Tagged (RP P)) : Tagged (RP P) :=
  (x.1,regularRotation P θ x.2)
private theorem tagged_partner (θ : ℝ) (x : Tagged (RP P)) :
    taggedRotation P θ (partner (RP P) x)=partner (RP P) (taggedRotation P θ x) := by
  rcases x with ⟨c,x⟩
  have hd : Delta (RP P).M (RP P).a ((regularRotation P θ x).val.1 1)=
      Delta (RP P).M (RP P).a (x.val.1 1) := rfl
  have hc : classify (RP P) ((regularRotation P θ x).val.1 1)=
      classify (RP P) (x.val.1 1) := rfl
  by_cases h : Delta (RP P).M (RP P).a (x.val.1 1)=0
  · simp (config := {congrConsts := false}) only [partner,taggedRotation,hd,h,if_pos,dif_pos]
  · simp (config := {congrConsts := false}) only [partner,taggedRotation,hd,h,hc,if_neg,dif_neg]
    exact Prod.ext rfl (regular_change P θ c _ x)
private theorem tagged_descends (θ : ℝ) (x y : Tagged (RP P))
    (h : Identified (RP P) x y) :
    Identified (RP P) (taggedRotation P θ x) (taggedRotation P θ y) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (tagged_partner P θ x)
private def oldRotation (θ : ℝ) : Old P → Old P :=
  Quotient.map (taggedRotation P θ) (fun _ _ h => tagged_descends P θ _ _ h)
private theorem old_zero (q : Old P) : oldRotation P 0 q=q := by
  induction q using Quotient.inductionOn with | h x =>
    apply congrArg (Quotient.mk (identificationSetoid (RP P)))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact local_zero _
private theorem old_add (θ ψ : ℝ) (q : Old P) :
    oldRotation P θ (oldRotation P ψ q)=oldRotation P (θ+ψ) q := by
  induction q using Quotient.inductionOn with | h x =>
    apply congrArg (Quotient.mk (identificationSetoid (RP P)))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact local_add θ ψ _

private def collarRotation (inner : Bool) (θ : ℝ) (x : Collar P inner) : Collar P inner :=
  ⟨localRotation θ x,(local_collar P inner θ x).mpr x.property⟩
private def puncturedRotation (inner : Bool) (θ : ℝ)
    (x : C2KerrCornerAttachment.Punctured P inner) : C2KerrCornerAttachment.Punctured P inner :=
  ⟨localRotation θ x,(local_collar P inner θ x).mpr x.property.1,
    fun h => x.property.2 ((local_corner θ x).mp h)⟩
private theorem pointMap_rotation (inner incoming : Bool) (θ : ℝ) (x : Space) :
    C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming (localRotation θ x)=
      localRotation θ (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x) := by
  rw [C2KerrAttachedTimeFlow.pointMap_formula,C2KerrAttachedTimeFlow.pointMap_formula]
  apply Prod.ext
  · rfl
  · change sphereRotate _ (sphereRotate θ x.2)=sphereRotate θ (sphereRotate _ x.2)
    dsimp only [localRotation,C2KerrAttachedTimeFlow.rotateSpace]
    rw [sphereRotate_comp,sphereRotate_comp,add_comm θ]
private theorem patch_source (inner incoming positive : Bool) (θ : ℝ) (x : Space)
    (hx : x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source) :
    localRotation θ x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source := by
  rw [C2KerrPuncturedCollarEmbeddings.source_description] at hx ⊢
  cases inner <;>
    dsimp only [C2KerrPuncturedCollarEmbeddings.baseCollar,
      C2KerrOuterEFCharts.subcollar,C2KerrInnerEFCharts.subcollar,
      C2KerrOuterBifurcation.productS,C2KerrInnerBifurcation.productS,
      localRotation,C2KerrAttachedTimeFlow.rotateSpace] at hx ⊢ <;>
    exact hx
private theorem attach_rotation (t : Tag) (θ : ℝ)
    (x : C2KerrCornerAttachment.Punctured P t.1) :
    attach P t (puncturedRotation P t.1 θ x)=oldRotation P θ (attach P t x) := by
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x.val
  let b := C2KerrPuncturedCollarEmbeddings.chosenSign x.val
  have hx := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 (baseInclusion P t.1 x)
  have hy := patch_source P t.1 i b θ x.val hx
  have h0 := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P t.1 t.2
    (baseInclusion P t.1 x) i b hx
  have h1 := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P t.1 t.2
    (baseInclusion P t.1 (puncturedRotation P t.1 θ x)) i b hy
  change C2KerrPuncturedCollarEmbeddings.puncturedMap P t.1 t.2
    (baseInclusion P t.1 (puncturedRotation P t.1 θ x))=
    oldRotation P θ (C2KerrPuncturedCollarEmbeddings.puncturedMap P t.1 t.2 (baseInclusion P t.1 x))
  rw [h0,h1]
  change chartInto (RP P) (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i b) _=
    chartInto (RP P) (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i b) _
  apply congrArg (chartInto (RP P) _)
  apply Subtype.ext
  simp (config := {congrConsts := false}) only [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  dsimp only [regularRotation]
  rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  exact pointMap_rotation P t.1 i θ x.val

/-- The real-parameter axial rotation on the literal accepted carrier. -/
def rotation (θ : ℝ) : Attached P → Attached P
  | .inl q => .inl (oldRotation P θ q)
  | .inr (t,p) => .inr (t,sphereRotate θ p)

/-- Public return 1: actual action and inverse laws, every real angle/point. -/
theorem rotation_group :
    (∀ z : Attached P,rotation P 0 z=z) ∧
    (∀ θ ψ : ℝ,∀ z : Attached P,rotation P θ (rotation P ψ z)=rotation P (θ+ψ) z) ∧
    (∀ θ : ℝ,∀ z : Attached P,rotation P (-θ) (rotation P θ z)=z) := by
  have hzero : ∀ z : Attached P,rotation P 0 z=z := by
    intro z; cases z with
    | inl q => exact congrArg Sum.inl (old_zero P q)
    | inr c => simp (config := {congrConsts := false}) [rotation]
  have hadd : ∀ θ ψ : ℝ,∀ z : Attached P,
      rotation P θ (rotation P ψ z)=rotation P (θ+ψ) z := by
    intro θ ψ z; cases z with
    | inl q => exact congrArg Sum.inl (old_add P θ ψ q)
    | inr c => simp (config := {congrConsts := false}) only [rotation,sphereRotate_comp]
  refine ⟨hzero,hadd,?_⟩
  intro θ z
  rw [hadd,neg_add_cancel,hzero]

private theorem rotation_fullChart (t : Tag) (θ : ℝ) (x : Collar P t.1) :
    rotation P θ (fullChart P t x)=fullChart P t (collarRotation P t.1 θ x) := by
  by_cases hc : isCorner x.val
  · have hd := (local_corner θ x.val).mpr hc
    dsimp only [fullChart,collarRotation]
    rw [dif_pos hc,dif_pos hd]
    rfl
  · have hd := fun h => hc ((local_corner θ x.val).mp h)
    dsimp only [fullChart,collarRotation]
    rw [dif_neg hc,dif_neg hd]
    exact congrArg Sum.inl (attach_rotation P t θ ⟨x.val,x.property,hc⟩).symm
private theorem rotation_parameter (a : Piece) (θ : ℝ) (x : Space)
    (hx : x∈(parameter P a).source) :
    rotation P θ (parameter P a x)=parameter P a (localRotation θ x) := by
  have hd : x∈domainSet P a := by rwa [parameter_source] at hx
  have he := (local_source P a θ x).mpr hd
  rw [parameter_apply P a ⟨x,hd⟩,parameter_apply P a ⟨localRotation θ x,he⟩]
  cases a
  · rfl
  · exact rotation_fullChart P _ θ ⟨x,hd⟩

abbrev ActionModel := (𝓘(ℝ,ℝ)).prod ProductModel
private theorem local_joint_analytic : ContMDiff ActionModel ProductModel ω
    (fun w : ℝ × Space => localRotation w.1 w.2) := by
  have hspace : ContMDiff ActionModel ProductModel ω
      (fun w : ℝ × Space => w.2) := contMDiff_snd
  have hsphere : ContMDiff ProductModel (𝓡 2) ω
      (fun x : Space => x.2) := contMDiff_snd
  have hangle : ContMDiff ActionModel 𝓘(ℝ,ℝ) ω
      (fun w : ℝ × Space => w.1) := contMDiff_fst
  have hp : ContMDiff ActionModel C2KerrHorizonTransition.Actual.ActionModel ω
      (fun w : ℝ × Space => (w.1,w.2.2)) :=
    hangle.prodMk (hsphere.comp hspace)
  have hrad : ContMDiff ActionModel 𝓘(ℝ,E2) ω
      (fun w : ℝ × Space => w.2.1) :=
    (contMDiff_fst : ContMDiff ProductModel 𝓘(ℝ,E2) ω
      (fun x : Space => x.1)).comp hspace
  have hang : ContMDiff ActionModel (𝓡 2) ω
      (fun w : ℝ × Space => sphereRotate w.1 w.2.2) :=
    C2KerrOuterEFCharts.sphereAction_analytic.comp
      (f := fun w : ℝ × Space => (w.1,w.2.2)) hp
  exact hrad.prodMk hang

/-- Public return 2: joint native analyticity, including corner and pole points. -/
theorem rotation_joint_analytic : ContMDiff ActionModel ProductModel ω
    (fun w : ℝ × Attached P => rotation P w.1 w.2) := by
  intro w
  rcases w with ⟨θ,z⟩
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target ha
  have hx' : x∈domainSet P a := by rwa [parameter_source] at hx
  have hy : localRotation θ x∈(parameter P a).source := by
    rw [parameter_source]
    exact (local_source P a θ x).mpr hx'
  have hinv : ContMDiffAt ActionModel ActionModel ω
      (fun w : ℝ × Attached P => (w.1,(parameter P a).symm w.2)) (θ,z) :=
    contMDiff_fst.contMDiffAt.prodMk
      ((parameter_inverse_analyticAt P a z ha).comp (θ,z) contMDiff_snd.contMDiffAt)
  have hloc := local_joint_analytic.contMDiffAt.comp (θ,z) hinv
  have hout := (parameter_analyticAt P a (localRotation θ x) hy).comp (θ,z) hloc
  apply hout.congr_of_eventuallyEq
  have hn : ∀ᶠ w : ℝ × Attached P in 𝓝 (θ,z),w.2∈(parameter P a).target :=
    continuous_snd.continuousAt.eventually ((parameter P a).open_target.mem_nhds ha)
  filter_upwards [hn] with w hw
  calc
    rotation P w.1 w.2=rotation P w.1 (parameter P a ((parameter P a).symm w.2)) :=
      congrArg (rotation P w.1) ((parameter P a).right_inv hw).symm
    _=parameter P a (localRotation w.1 ((parameter P a).symm w.2)) :=
      rotation_parameter P a w.1 _ ((parameter P a).map_target hw)

private theorem rotation_analytic (θ : ℝ) :
    ContMDiff ProductModel ProductModel ω (rotation P θ) :=
  (rotation_joint_analytic P).comp (contMDiff_const.prodMk contMDiff_id)
private theorem local_analytic (θ : ℝ) :
    ContMDiff ProductModel ProductModel ω (localRotation θ) :=
  local_joint_analytic.comp (contMDiff_const.prodMk contMDiff_id)
private theorem rotation_parameter_derivative (a : Piece) (θ : ℝ) (x : Space)
    (hx : x∈(parameter P a).source) (X : Native x) :
    mfderiv ProductModel ProductModel (rotation P θ) (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=
    mfderiv ProductModel ProductModel (parameter P a) (localRotation θ x)
      (mfderiv ProductModel ProductModel (localRotation θ) x X) := by
  have hy : localRotation θ x∈(parameter P a).source := by
    rw [parameter_source] at hx ⊢
    exact (local_source P a θ x).mpr hx
  have he : (rotation P θ ∘ parameter P a)=ᶠ[𝓝 x](parameter P a ∘ localRotation θ) := by
    filter_upwards [(parameter P a).open_source.mem_nhds hx] with y hy
    exact rotation_parameter P a θ y hy
  calc
    _=mfderiv ProductModel ProductModel (rotation P θ ∘ parameter P a) x X :=
      (mfderiv_comp_apply x ((rotation_analytic P θ).contMDiffAt.mdifferentiableAt (by simp))
        ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp)) X).symm
    _=mfderiv ProductModel ProductModel (parameter P a ∘ localRotation θ) x X := by
      rw [he.mfderiv_eq]; rfl
    _=_ := mfderiv_comp_apply x ((parameter_analyticAt P a _ hy).mdifferentiableAt (by simp))
      ((local_analytic θ).contMDiffAt.mdifferentiableAt (by simp)) X
private theorem local_native_derivative (θ : ℝ) (x : Space) (X : Native x) :
    actualProductTangentEquiv (localRotation θ x)
      (mfderiv ProductModel ProductModel (localRotation θ) x X)=
        C2KerrAttachedTimeFlow.rotateFiber θ x (actualProductTangentEquiv x X) := by
  have he : C2KerrAttachedTimeFlow.affineMap 1 1 θ 0=localRotation θ := by
    funext y
    apply Prod.ext
    · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [C2KerrAttachedTimeFlow.affineMap,localRotation,C2KerrAttachedTimeFlow.rotateSpace,angles]
    · rfl
  have h := congrArg (fiberEmbed (C2KerrAttachedTimeFlow.affineMap 1 1 θ 0 x))
    (C2KerrAttachedTimeFlow.affineMap_native_derivative 1 1 θ 0 x X)
  change fiberEmbed (C2KerrAttachedTimeFlow.affineMap 1 1 θ 0 x)
      (actualProductTangentEquiv (C2KerrAttachedTimeFlow.affineMap 1 1 θ 0 x)
        (mfderiv ProductModel ProductModel (C2KerrAttachedTimeFlow.affineMap 1 1 θ 0) x X))=
    (angles (1*(actualProductTangentEquiv x X).1 0) (1*(actualProductTangentEquiv x X).1 1),
      rotate θ ((actualProductTangentEquiv x X).2:E3)) at h
  rw [he] at h
  apply fiberEmbed_injective (localRotation θ x)
  refine h.trans ?_
  apply Prod.ext
  · dsimp only [fiberEmbed]
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [C2KerrAttachedTimeFlow.rotateFiber,angles]
  · rfl
private theorem local_fiber_metric (a : Piece) (θ : ℝ) (x : Space) (X Y : Fiber x) :
    fiberMetric P a (localRotation θ x) (C2KerrAttachedTimeFlow.rotateFiber θ x X) (C2KerrAttachedTimeFlow.rotateFiber θ x Y)=
      fiberMetric P a x X Y := by
  cases a with
  | ef c =>
    dsimp only [fiberMetric,signedKerr,localRotation,C2KerrAttachedTimeFlow.rotateSpace,
      C2KerrAttachedTimeFlow.rotateFiber,rhoSq,kerrH]
    simp (config := {congrConsts := false}) only
      [tangentRotate_axial,tangentRotate_round,C2KerrAttachedTimeFlow.sphereRotate_z]
  | corner t =>
    rcases t with ⟨inner,k⟩
    cases inner
    · exact C2KerrAttachedTimeFlow.outer_metric_rotation P θ x X Y
    · exact C2KerrAttachedTimeFlow.inner_metric_rotation P θ x X Y
private theorem local_native_metric (a : Piece) (θ : ℝ) (x : Space) (X Y : Native x) :
    localMetric P a (localRotation θ x)
      (mfderiv ProductModel ProductModel (localRotation θ) x X)
      (mfderiv ProductModel ProductModel (localRotation θ) x Y)=localMetric P a x X Y := by
  unfold localMetric
  simp (config := {congrConsts := false}) only [local_native_derivative]
  exact local_fiber_metric P a θ x _ _

/-- Public return 3: actual native isometry on every pair of full tangent vectors. -/
theorem rotation_native_metric (θ : ℝ) (z : Attached P) (X Y : GlobalNative P z) :
    metric P (rotation P θ z)
      (mfderiv ProductModel ProductModel (rotation P θ) z X)
      (mfderiv ProductModel ProductModel (rotation P θ) z Y)=metric P z X Y := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target ha
  have hz : parameter P a x=z := (parameter P a).right_inv ha
  obtain ⟨U,hU⟩ := (parameter_derivative_bijective P a x hx).2 X
  obtain ⟨V,hV⟩ := (parameter_derivative_bijective P a x hx).2 Y
  have hy : localRotation θ x∈(parameter P a).source := by
    rw [parameter_source] at hx ⊢
    exact (local_source P a θ x).mpr hx
  rw [←hz,←hU,←hV,rotation_parameter_derivative P a θ x hx U,
    rotation_parameter_derivative P a θ x hx V,rotation_parameter P a θ x hx,
    parameter_metric_return P a _ hy,parameter_metric_return P a x hx]
  exact local_native_metric P a θ x U V

/-- This global field is defined by the action's actual orbit derivative. -/
def generator (z : Attached P) : GlobalNative P z :=
  mfderiv 𝓘(ℝ,ℝ) ProductModel (fun θ : ℝ => rotation P θ z) 0 1
private theorem local_orbit_analytic (x : Space) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ω (fun θ : ℝ => localRotation θ x) :=
  local_joint_analytic.comp (contMDiff_id.prodMk contMDiff_const)
private theorem local_orbit_ambient_derivative (x : Space) :
    HasDerivAt (fun θ : ℝ => nativeEmbed (localRotation θ x))
      (fiberEmbed x (0,axialVector x.2)) 0 := by
  have hang0 := rotate_curve_derivative (fun θ : ℝ => θ)
    (fun _ : ℝ => (x.2:E3)) 0 1 (0:E3) (hasDerivAt_id 0)
    (fun i => by simpa (config := {congrConsts := false}) using hasDerivAt_const (0:ℝ) ((x.2:E3) i))
  have hang : HasDerivAt (fun θ : ℝ => rotate θ (x.2:E3)) (axialVector x.2:E3) 0 := by
    simpa (config := {congrConsts := false}) [axialVector] using hang0
  exact (hasDerivAt_const (0:ℝ) x.1).prodMk hang
private theorem local_orbit_native_derivative (x : Space) :
    mfderiv 𝓘(ℝ,ℝ) ProductModel (fun θ : ℝ => localRotation θ x) 0 1=localGenerator x := by
  apply (actualProductTangentEquiv x).injective
  rw [localGenerator,LinearEquiv.apply_symm_apply]
  apply fiberEmbed_injective x
  have ho : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel
      (fun θ : ℝ => localRotation θ x) 0 :=
    (local_orbit_analytic x).contMDiffAt.mdifferentiableAt (by simp)
  calc
    _=mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (fun θ : ℝ => localRotation θ x) 0 1) :=
      (nativeEmbed_actual_derivative _ _).symm
    _=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Ambient) (fun θ : ℝ => nativeEmbed (localRotation θ x)) 0 1 :=
      (mfderiv_comp_apply_of_eq (0:ℝ) (nativeEmbed_hasMFDerivAt x).mdifferentiableAt
        ho (local_zero x) (1:ℝ)).symm
    _=_ := by
      rw [mfderiv_eq_fderiv,(local_orbit_ambient_derivative x).hasFDerivAt.fderiv]
      change (1:ℝ) • fiberEmbed x (0,axialVector x.2)=fiberEmbed x (0,axialVector x.2)
      exact one_smul ℝ _
private theorem generator_parameter (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) :
    generator P (parameter P a x)=
      mfderiv ProductModel ProductModel (parameter P a) x (localGenerator x) := by
  have he : (fun θ : ℝ => rotation P θ (parameter P a x))=
      (parameter P a ∘ fun θ : ℝ => localRotation θ x) := by
    funext θ; exact rotation_parameter P a θ x hx
  unfold generator
  rw [he]
  have hp := (parameter_analyticAt P a x hx).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel
      (fun θ : ℝ => localRotation θ x) 0 :=
    (local_orbit_analytic x).contMDiffAt.mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply_of_eq (0:ℝ) hp ho (local_zero x) (1:ℝ)).trans
    (congrArg (fun V : Native x => mfderiv ProductModel ProductModel (parameter P a) x V)
      (local_orbit_native_derivative x))
private theorem euler_azimuth (x : C2KerrNativeEulerCoordinates.Coord) :
    EulerTangent x (C2KerrNativeEulerCoordinates.coordinateVector 3)=(0,axialVector (EulerPoint x).2) := by
  apply Prod.ext
  · ext i; fin_cases i <;>
      simp (config := {congrConsts := false}) [EulerTangent,C2KerrNativeEulerCoordinates.coordinateVector,angles]
  · apply Subtype.ext
    rw [show ((EulerTangent x (C2KerrNativeEulerCoordinates.coordinateVector 3)).2:E3)=
      eulerDerivative (angles (x 2) (x 3)) (angles ((C2KerrNativeEulerCoordinates.coordinateVector 3) 2) ((C2KerrNativeEulerCoordinates.coordinateVector 3) 3)) by rfl,
      eulerDerivative_apply]
    ext i; fin_cases i <;>
      simp (config := {congrConsts := false}) [C2KerrNativeEulerCoordinates.coordinateVector,axialVector,EulerPoint,
        eulerMap,eulerAmbient,angles,vec3] <;> ring

/-- Public return 4: the actual global generator in every atlas piece,
its actual native Euler azimuth return, and its zero value on the axis.
The first/third clauses include BOTH corner families and the poles. -/
theorem rotation_generator_return :
    (∀ (a : Piece) (x : Space),x∈(parameter P a).source →
      generator P (parameter P a x)=
        mfderiv ProductModel ProductModel (parameter P a) x (localGenerator x)) ∧
    (∀ (c : Chart) (x : C2KerrNativeEulerCoordinates.Coord),x∈C2KerrNativeEulerCoordinates.eulerRegularSet P →
      generator P (C2KerrNativeEulerCoordinates.attachedEuler P c x)=
        mfderiv C2KerrNativeEulerCoordinates.CoordinateModel ProductModel (C2KerrNativeEulerCoordinates.attachedEuler P c) x (C2KerrNativeEulerCoordinates.coordinateVector 3)) ∧
    (∀ (a : Piece) (x : Space),x∈(parameter P a).source →
      (x.2:E3) 0=0 → (x.2:E3) 1=0 → generator P (parameter P a x)=0) := by
  refine ⟨generator_parameter P,?_,?_⟩
  · intro c x hx
    have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
    change generator P (parameter P (.ef c) (EulerPoint x))=_
    rw [generator_parameter P (.ef c) (EulerPoint x) hp,
      C2KerrNativeEulerCoordinates.attachedEuler_native_derivative P c x (C2KerrNativeEulerCoordinates.coordinateVector 3) hx,euler_azimuth]
    rfl
  · intro a x hx h0 h1
    have hv : axialVector x.2=0 := by
      apply Subtype.ext
      ext i; fin_cases i <;>
        simp (config := {congrConsts := false}) [axialVector,vec3,h0,h1]
    have hl : localGenerator x=0 := by
      unfold localGenerator
      rw [hv]
      exact map_zero _
    rw [generator_parameter P a x hx,hl,map_zero]

end SixBirdsQGGR.Continuum.C2KerrAttachedAxialRotation
end
