import SixBirdsQGGR.Continuum.KerrAttachedRadius

/-! P5166, original V2.C2.FAMILY. SOURCE ONLY, not compiler qualified.
The carrier is the fixed actual Attached P. All time parameters are real;
all integer labels, both signed root families and whole spheres remain.
No action, differential, isometry or Killing endpoint is an input field.
Root alone owns compilation, axiom qualification and any promotion. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrAttachedTimeFlow
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
variable (P : C2KerrCornerAttachment.Parameters)

abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters
def efFlow (τ : ℝ) (x : Space) : Space := (angles (x.1 0+τ) (x.1 1),x.2)
@[simp] theorem efFlow_zero (x : Space) : efFlow 0 x=x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [efFlow,angles]
  · rfl
theorem efFlow_add (τ σ : ℝ) (x : Space) : efFlow τ (efFlow σ x)=efFlow (τ+σ) x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [efFlow,angles] <;> ring
  · rfl
@[simp] theorem efFlow_regular (τ : ℝ) (x : Space) :
    efFlow τ x∈regularSet (RP P) ↔ x∈regularSet (RP P) := Iff.rfl
def regularFlow (τ : ℝ) (x : Regular (RP P)) : Regular (RP P) := ⟨efFlow τ x,x.property⟩
theorem efFlow_transition (τ ε : ℝ) (x : Space) :
    efFlow τ (transition ε P.M P.a x)=transition ε P.M P.a (efFlow τ x) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [efFlow,C2KerrHorizonTransition.transition,angles] <;> ring
  · rfl
theorem regularFlow_change (τ : ℝ) (c d : Chart) (x : Regular (RP P)) :
    regularFlow P τ (coordinateChange (RP P) c d x)=
      coordinateChange (RP P) c d (regularFlow P τ x) := by
  apply Subtype.ext
  exact efFlow_transition P τ _ x
def taggedFlow (τ : ℝ) (x : Tagged (RP P)) : Tagged (RP P) := (x.1,regularFlow P τ x.2)
theorem taggedFlow_partner (τ : ℝ) (x : Tagged (RP P)) :
    taggedFlow P τ (partner (RP P) x)=partner (RP P) (taggedFlow P τ x) := by
  rcases x with ⟨c,x⟩
  have hd : Delta (RP P).M (RP P).a ((regularFlow P τ x).val.1 1)=
      Delta (RP P).M (RP P).a (x.val.1 1) := rfl
  have hc : classify (RP P) ((regularFlow P τ x).val.1 1)=
      classify (RP P) (x.val.1 1) := rfl
  by_cases h : Delta (RP P).M (RP P).a (x.val.1 1)=0
  · simp (config := {congrConsts := false}) only [partner,taggedFlow,hd,h,if_pos,dif_pos]
  · simp (config := {congrConsts := false}) only [partner,taggedFlow,hd,h,hc,if_neg,dif_neg]
    exact Prod.ext rfl (regularFlow_change P τ c _ x)

theorem taggedFlow_descends (τ : ℝ) (x y : Tagged (RP P))
    (h : Identified (RP P) x y) :
    Identified (RP P) (taggedFlow P τ x) (taggedFlow P τ y) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (taggedFlow_partner P τ x)
def oldFlow (τ : ℝ) : Old P → Old P :=
  Quotient.map (taggedFlow P τ) (fun _ _ h => taggedFlow_descends P τ _ _ h)
theorem oldFlow_chart (τ : ℝ) (c : Chart) (x : Regular (RP P)) :
    oldFlow P τ (chartInto (RP P) c x)=chartInto (RP P) c (regularFlow P τ x) := rfl
theorem oldFlow_zero (q : Old P) : oldFlow P 0 q=q := by
  induction q using Quotient.inductionOn with | h x =>
    apply congrArg (Quotient.mk (identificationSetoid (RP P)))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact efFlow_zero _
theorem oldFlow_add (τ σ : ℝ) (q : Old P) : oldFlow P τ (oldFlow P σ q)=oldFlow P (τ+σ) q := by
  induction q using Quotient.inductionOn with | h x =>
    apply congrArg (Quotient.mk (identificationSetoid (RP P)))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact efFlow_add τ σ _

/-- In particular rootKappa true is the actual NEGATIVE inner κ. -/
def rootKappa (inner : Bool) : ℝ :=
  if inner then C2KerrInnerBifurcation.kappa P else C2KerrOuterBifurcation.kappa P
def rootOmega (inner : Bool) : ℝ :=
  if inner then C2KerrInnerBifurcation.omega P else C2KerrOuterBifurcation.omega P
theorem rootKappa_ne_zero (inner : Bool) : rootKappa P inner≠0 := by
  cases inner
  · exact ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)
  · exact C2KerrInnerBifurcation.kappa_ne_zero P
def collarFlow (inner : Bool) (τ : ℝ) (x : Space) : Space :=
  (angles (Real.exp (-rootKappa P inner*τ)*x.1 0)
    (Real.exp (rootKappa P inner*τ)*x.1 1),sphereRotate (-rootOmega P inner*τ) x.2)
theorem cancel_exp (k τ : ℝ) : Real.exp (-k*τ)*Real.exp (k*τ)=1 := by
  rw [←Real.exp_add]
  convert Real.exp_zero using 1 <;> ring
theorem collarFlow_s (inner : Bool) (τ : ℝ) (x : Space) : s (collarFlow P inner τ x)=s x := by
  unfold s collarFlow
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  calc
    _= -(Real.exp (-rootKappa P inner*τ)*Real.exp (rootKappa P inner*τ))*(x.1 0*x.1 1) := by ring
    _= _ := by rw [cancel_exp]; ring
theorem collarFlow_source (inner : Bool) (τ : ℝ) (x : Space) :
    collarFlow P inner τ x∈collarSet P inner ↔ x∈collarSet P inner := by
  change |s (collarFlow P inner τ x)| < size P inner ↔ _
  rw [collarFlow_s]
  rfl
theorem collarFlow_isCorner (inner : Bool) (τ : ℝ) (x : Space) :
    isCorner (collarFlow P inner τ x) ↔ isCorner x := by
  simp (config := {congrConsts := false}) [isCorner,collarFlow,angles,Real.exp_ne_zero]
theorem collarFlow_zero (inner : Bool) (x : Space) : collarFlow P inner 0 x=x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [collarFlow,angles]
  · simp (config := {congrConsts := false}) [collarFlow]
theorem collarFlow_add (inner : Bool) (τ σ : ℝ) (x : Space) :
    collarFlow P inner τ (collarFlow P inner σ x)=collarFlow P inner (τ+σ) x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [collarFlow,angles,mul_add,Real.exp_add] <;> ring
  · simp (config := {congrConsts := false}) only [collarFlow,sphereRotate_comp]
    congr 1; ring
def collarFlowOn (inner : Bool) (τ : ℝ) (x : Collar P inner) : Collar P inner :=
  ⟨collarFlow P inner τ x,(collarFlow_source P inner τ x).mpr x.property⟩
def puncturedFlowOn (inner : Bool) (τ : ℝ) (x : C2KerrCornerAttachment.Punctured P inner) :
    C2KerrCornerAttachment.Punctured P inner :=
  ⟨collarFlow P inner τ x,(collarFlow_source P inner τ x).mpr x.property.1,
    fun h => x.property.2 ((collarFlow_isCorner P inner τ x).mp h)⟩

def polarity (incoming : Bool) : ℝ := if incoming then 1 else -1
def rootTime (inner incoming : Bool) (z : E2) : ℝ :=
  if inner then C2KerrInnerBifurcation.efTime P incoming z else C2KerrOuterBifurcation.efTime P incoming z
def rootPhase (inner incoming : Bool) (z : E2) : ℝ :=
  if inner then C2KerrInnerBifurcation.efPhase P incoming z else C2KerrOuterBifurcation.efPhase P incoming z
theorem rootTime_formula (inner incoming : Bool) (z : E2) : rootTime P inner incoming z=
    polarity incoming/rootKappa P inner*Real.log (C2KerrPuncturedCollarEmbeddings.selectedCoord incoming z) := by
  cases inner <;> cases incoming <;> rfl
theorem selectedCoord_flow (inner incoming : Bool) (τ : ℝ) (x : Space) :
    C2KerrPuncturedCollarEmbeddings.selectedCoord incoming (collarFlow P inner τ x).1=
      Real.exp (polarity incoming*rootKappa P inner*τ)*
        C2KerrPuncturedCollarEmbeddings.selectedCoord incoming x.1 := by
  cases incoming <;> simp (config := {congrConsts := false}) [collarFlow,polarity,C2KerrPuncturedCollarEmbeddings.selectedCoord,angles]
theorem rootTime_flow (inner incoming : Bool) (τ : ℝ) (x : Space)
    (hx : C2KerrPuncturedCollarEmbeddings.selectedCoord incoming x.1≠0) :
    rootTime P inner incoming (collarFlow P inner τ x).1=rootTime P inner incoming x.1+τ := by
  rw [rootTime_formula,rootTime_formula,selectedCoord_flow,
    Real.log_mul (Real.exp_ne_zero _) hx,Real.log_exp]
  have hk := rootKappa_ne_zero P inner
  cases incoming <;> simp (config := {congrConsts := false}) only [polarity,Bool.false_eq_true,if_false,if_true]
  all_goals field_simp [hk]; ring
theorem rootRadius_flow (inner : Bool) (τ : ℝ) (x : Space) :
    C2KerrPuncturedCollarEmbeddings.radialValue P inner (collarFlow P inner τ x)=
      C2KerrPuncturedCollarEmbeddings.radialValue P inner x := by
  have hs := collarFlow_s P inner τ x
  cases inner
  · exact congrArg (C2KerrOuterBifurcation.radius P) hs
  · exact congrArg (C2KerrInnerBifurcation.radius P) hs
theorem rootPhase_flow (inner incoming : Bool) (τ : ℝ) (x : Space)
    (hx : C2KerrPuncturedCollarEmbeddings.selectedCoord incoming x.1≠0) :
    rootPhase P inner incoming (collarFlow P inner τ x).1=
      rootPhase P inner incoming x.1+rootOmega P inner*τ := by
  have ht := rootTime_flow P inner incoming τ x hx
  have hr := rootRadius_flow P inner τ x
  cases inner
  · change C2KerrOuterBifurcation.efTime P incoming (collarFlow P false τ x).1=
      C2KerrOuterBifurcation.efTime P incoming x.1+τ at ht
    change C2KerrOuterBifurcation.efRadius P (collarFlow P false τ x).1=
      C2KerrOuterBifurcation.efRadius P x.1 at hr
    simp (config := {congrConsts := false}) only [rootPhase,rootOmega,Bool.false_eq_true,if_false,if_true]
    simp (config := {congrConsts := false}) only [C2KerrOuterBifurcation.efPhase,ht,hr]
    ring
  · change C2KerrInnerBifurcation.efTime P incoming (collarFlow P true τ x).1=
      C2KerrInnerBifurcation.efTime P incoming x.1+τ at ht
    change C2KerrInnerBifurcation.efRadius P (collarFlow P true τ x).1=
      C2KerrInnerBifurcation.efRadius P x.1 at hr
    simp (config := {congrConsts := false}) only [rootPhase,rootOmega,Bool.false_eq_true,if_false,if_true]
    simp (config := {congrConsts := false}) only [C2KerrInnerBifurcation.efPhase,ht,hr]
    ring
theorem pointMap_formula (inner incoming : Bool) (x : Space) :
    C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x=
      (angles (rootTime P inner incoming x.1)
        (C2KerrPuncturedCollarEmbeddings.radialValue P inner x),
        sphereRotate (rootPhase P inner incoming x.1) x.2) := by
  cases inner <;> rfl
theorem pointMap_flow (inner incoming : Bool) (τ : ℝ) (x : Space)
    (hx : C2KerrPuncturedCollarEmbeddings.selectedCoord incoming x.1≠0) :
    C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming (collarFlow P inner τ x)=
      efFlow τ (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x) := by
  rw [pointMap_formula,pointMap_formula,rootTime_flow P inner incoming τ x hx,rootRadius_flow]
  apply Prod.ext
  · rfl
  · change sphereRotate (rootPhase P inner incoming (collarFlow P inner τ x).1)
      (sphereRotate (-rootOmega P inner*τ) x.2)=sphereRotate (rootPhase P inner incoming x.1) x.2
    rw [rootPhase_flow P inner incoming τ x hx,sphereRotate_comp]
    congr 1
    ring
theorem collarFlow_patch_source (inner incoming positive : Bool) (τ : ℝ) (x : Space)
    (hx : x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source) :
    collarFlow P inner τ x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source := by
  rw [C2KerrPuncturedCollarEmbeddings.source_description] at hx ⊢
  constructor
  · have hc := hx.1
    cases inner
    · change |s (collarFlow P false τ x)| < _
      rw [collarFlow_s]
      exact hc
    · change |s (collarFlow P true τ x)| < _
      rw [collarFlow_s]
      exact hc
  · rw [selectedCoord_flow]
    have hp := mul_pos (Real.exp_pos (polarity incoming*rootKappa P inner*τ)) hx.2
    convert hp using 1 <;> ring
theorem attach_flow (t : Tag) (τ : ℝ) (x : C2KerrCornerAttachment.Punctured P t.1) :
    attach P t (puncturedFlowOn P t.1 τ x)=oldFlow P τ (attach P t x) := by
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x.val
  let b := C2KerrPuncturedCollarEmbeddings.chosenSign x.val
  have hx := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 (baseInclusion P t.1 x)
  have hy := collarFlow_patch_source P t.1 i b τ x.val hx
  have h0 := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P t.1 t.2
    (baseInclusion P t.1 x) i b hx
  have h1 := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P t.1 t.2
    (baseInclusion P t.1 (puncturedFlowOn P t.1 τ x)) i b hy
  change C2KerrPuncturedCollarEmbeddings.puncturedMap P t.1 t.2
    (baseInclusion P t.1 (puncturedFlowOn P t.1 τ x))=
    oldFlow P τ (C2KerrPuncturedCollarEmbeddings.puncturedMap P t.1 t.2 (baseInclusion P t.1 x))
  rw [h0,h1]
  change chartInto (RP P) (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i b) _=
    chartInto (RP P) (C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i b) _
  apply congrArg (chartInto (RP P) _)
  apply Subtype.ext
  simp (config := {congrConsts := false}) only [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  dsimp only [regularFlow]
  rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  change C2KerrPuncturedCollarEmbeddings.pointMap P t.1 i (collarFlow P t.1 τ x.val)=
    efFlow τ (C2KerrPuncturedCollarEmbeddings.pointMap P t.1 i x.val)
  exact pointMap_flow P t.1 i τ x.val (C2KerrPuncturedCollarEmbeddings.selected_ne P t.1 i b x.val hx)

/-- The global action is on the literal accepted carrier, not a replacement. -/
def flow (τ : ℝ) : Attached P → Attached P
  | .inl q => .inl (oldFlow P τ q)
  | .inr (t,p) => .inr (t,sphereRotate (-rootOmega P t.1*τ) p)
theorem flow_zero (z : Attached P) : flow P 0 z=z := by
  cases z with
  | inl q => exact congrArg Sum.inl (oldFlow_zero P q)
  | inr c => simp (config := {congrConsts := false}) [flow]
theorem flow_add (τ σ : ℝ) (z : Attached P) : flow P τ (flow P σ z)=flow P (τ+σ) z := by
  cases z with
  | inl q => exact congrArg Sum.inl (oldFlow_add P τ σ q)
  | inr c =>
    apply congrArg Sum.inr
    apply Prod.ext
    · rfl
    · rw [sphereRotate_comp]
      congr 1
      ring
theorem flow_inverse (τ : ℝ) (z : Attached P) : flow P (-τ) (flow P τ z)=z := by
  rw [flow_add,neg_add_cancel,flow_zero]
def flowEquiv (τ : ℝ) : Attached P ≃ Attached P where
  toFun := flow P τ
  invFun := flow P (-τ)
  left_inv := flow_inverse P τ
  right_inv := by intro z; simpa (config := {congrConsts := false}) only [neg_neg] using flow_inverse P (-τ) z
theorem flow_fullChart (t : Tag) (τ : ℝ) (x : Collar P t.1) :
    flow P τ (fullChart P t x)=fullChart P t (collarFlowOn P t.1 τ x) := by
  by_cases hc : isCorner x.val
  · have hd := (collarFlow_isCorner P t.1 τ x.val).mpr hc
    dsimp only [fullChart,collarFlowOn]
    rw [dif_pos hc,dif_pos hd]
    rfl
  · have hd := fun h => hc ((collarFlow_isCorner P t.1 τ x.val).mp h)
    dsimp only [fullChart,collarFlowOn]
    rw [dif_neg hc,dif_neg hd]
    exact congrArg Sum.inl (attach_flow P t τ ⟨x.val,x.property,hc⟩).symm

def localFlow : Piece → ℝ → Space → Space
  | .ef _,τ,x => efFlow τ x
  | .corner t,τ,x => collarFlow P t.1 τ x
theorem localFlow_source (a : Piece) (τ : ℝ) (x : Space) :
    localFlow P a τ x∈domainSet P a ↔ x∈domainSet P a := by
  cases a
  · exact efFlow_regular P τ x
  · exact collarFlow_source P _ τ x
theorem flow_parameter (a : Piece) (τ : ℝ) (x : Space) (hx : x∈(parameter P a).source) :
    flow P τ (parameter P a x)=parameter P a (localFlow P a τ x) := by
  have hd : x∈domainSet P a := by rwa [parameter_source] at hx
  have he := (localFlow_source P a τ x).mpr hd
  rw [parameter_apply P a ⟨x,hd⟩,parameter_apply P a ⟨localFlow P a τ x,he⟩]
  cases a
  · rfl
  · exact flow_fullChart P _ τ ⟨x,hd⟩

/-! One genuine native differential lemma for explicit affine rotations.
The ambient affine derivative is proved, then returned through the actual
sphere inclusion mfderiv and its injectivity, including at both poles. -/
def affineMap (A B θ d : ℝ) (x : Space) : Space :=
  (angles (A*x.1 0+d) (B*x.1 1),sphereRotate θ x.2)
def affineFiber (A B θ d : ℝ) (x : Space) (X : Fiber x) : Fiber (affineMap A B θ d x) :=
  (angles (A*X.1 0) (B*X.1 1),tangentRotate θ x.2 X.2)
def ambientLinear (A B θ : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun := fun X => (angles (A*X.1 0) (B*X.1 1),rotate θ X.2)
  map_add' := by
    intro X Y; apply Prod.ext
    · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [angles] <;> ring
    · exact rotate_add θ _ _
  map_smul' := by
    intro c X; apply Prod.ext
    · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [angles,smul_eq_mul] <;> ring
    · exact rotate_smul θ c _
def ambientAffine (A B θ d : ℝ) (X : Ambient) : Ambient :=
  (ambientLinear A B θ).toContinuousLinearMap X+(angles d 0,0)
theorem ambientAffine_derivative (A B θ d : ℝ) (X : Ambient) :
    HasFDerivAt (ambientAffine A B θ d) (ambientLinear A B θ).toContinuousLinearMap X := by
  exact ((ambientLinear A B θ).toContinuousLinearMap.hasFDerivAt).add_const _
theorem affineMap_analytic (A B θ d : ℝ) : ContMDiff ProductModel ProductModel ω (affineMap A B θ d) := by
  have hv : ContDiff ℝ ω (fun z : E2 => angles (A*z 0+d) (B*z 1)) := by
    apply toE2.contDiff.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · exact (contDiff_const.mul (angleProj 0).contDiff).add contDiff_const
    · exact contDiff_const.mul (angleProj 1).contDiff
  have hr : ContMDiff ProductModel 𝓘(ℝ,E2) ω
      (fun x : Space => angles (A*x.1 0+d) (B*x.1 1)) :=
    hv.contMDiff.comp (f := fun x : Space => x.1) contMDiff_fst
  have hp : ContMDiff ProductModel C2KerrHorizonTransition.Actual.ActionModel ω
      (fun x : Space => (θ,x.2)) := contMDiff_const.prodMk contMDiff_snd
  have hs : ContMDiff ProductModel (𝓡 2) ω (fun x : Space => sphereRotate θ x.2) :=
    C2KerrOuterEFCharts.sphereAction_analytic.comp (f := fun x : Space => (θ,x.2)) hp
  exact hr.prodMk hs
theorem affineMap_native_derivative (A B θ d : ℝ) (x : Space) (X : Native x) :
    actualProductTangentEquiv (affineMap A B θ d x)
      (mfderiv ProductModel ProductModel (affineMap A B θ d) x X)=
        affineFiber A B θ d x (actualProductTangentEquiv x X) := by
  have hΦ : MDifferentiableAt ProductModel ProductModel (affineMap A B θ d) x :=
    (affineMap_analytic A B θ d).contMDiffAt.mdifferentiableAt (by simp)
  have he : nativeEmbed ∘ affineMap A B θ d=ambientAffine A B θ d ∘ nativeEmbed := by
    funext y; apply Prod.ext
    · ext i; fin_cases i <;>
        dsimp only [Function.comp_def,nativeEmbed,affineMap] <;>
        simp (config := {congrConsts := false}) [ambientAffine,ambientLinear,angles]
    · dsimp only [Function.comp_def,nativeEmbed,affineMap,sphereRotate]
      simp (config := {congrConsts := false}) [ambientAffine,ambientLinear]
  apply fiberEmbed_injective (affineMap A B θ d x)
  calc
    _=mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed (affineMap A B θ d x)
        (mfderiv ProductModel ProductModel (affineMap A B θ d) x X) :=
      (nativeEmbed_actual_derivative _ _).symm
    _=mfderiv ProductModel 𝓘(ℝ,Ambient) (nativeEmbed ∘ affineMap A B θ d) x X :=
      (mfderiv_comp_apply x (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hΦ X).symm
    _=mfderiv ProductModel 𝓘(ℝ,Ambient) (ambientAffine A B θ d ∘ nativeEmbed) x X := by rw [he]
    _=mfderiv 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) (ambientAffine A B θ d) (nativeEmbed x)
        (mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x X) :=
      mfderiv_comp_apply x (ambientAffine_derivative A B θ d _).differentiableAt.mdifferentiableAt
        (nativeEmbed_hasMFDerivAt x).mdifferentiableAt X
    _=_ := by
      rw [mfderiv_eq_fderiv,(ambientAffine_derivative A B θ d _).fderiv,nativeEmbed_actual_derivative]
      apply Prod.ext
      · rfl
      · rfl

def localScales (a : Piece) (τ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  match a with
  | .ef _ => (1,1,0,τ)
  | .corner t => (Real.exp (-rootKappa P t.1*τ),Real.exp (rootKappa P t.1*τ),-rootOmega P t.1*τ,0)
theorem localFlow_affine (a : Piece) (τ : ℝ) : localFlow P a τ=
    affineMap (localScales P a τ).1 (localScales P a τ).2.1
      (localScales P a τ).2.2.1 (localScales P a τ).2.2.2 := by
  funext x; cases a
  · simp (config := {congrConsts := false}) [localFlow,localScales,affineMap,efFlow]
  · simp (config := {congrConsts := false}) [localFlow,localScales,affineMap,collarFlow]
theorem localFlow_analytic (a : Piece) (τ : ℝ) :
    ContMDiff ProductModel ProductModel ω (localFlow P a τ) := by
  rw [localFlow_affine]
  exact affineMap_analytic _ _ _ _
def localFlowFiber : (a : Piece) → (τ : ℝ) → (x : Space) → Fiber x → Fiber (localFlow P a τ x)
  | .ef _,_,_,X => X
  | .corner t,τ,x,X =>
    (angles (Real.exp (-rootKappa P t.1*τ)*X.1 0) (Real.exp (rootKappa P t.1*τ)*X.1 1),
      tangentRotate (-rootOmega P t.1*τ) x.2 X.2)
theorem localFlow_native_derivative (a : Piece) (τ : ℝ) (x : Space) (X : Native x) :
    actualProductTangentEquiv (localFlow P a τ x)
      (mfderiv ProductModel ProductModel (localFlow P a τ) x X)=
        localFlowFiber P a τ x (actualProductTangentEquiv x X) := by
  let A := (localScales P a τ).1
  let B := (localScales P a τ).2.1
  let θ := (localScales P a τ).2.2.1
  let d := (localScales P a τ).2.2.2
  have he : affineMap A B θ d=localFlow P a τ := (localFlow_affine P a τ).symm
  have h := congrArg (fiberEmbed (affineMap A B θ d x))
    (affineMap_native_derivative A B θ d x X)
  change fiberEmbed (affineMap A B θ d x)
      (actualProductTangentEquiv (affineMap A B θ d x)
        (mfderiv ProductModel ProductModel (affineMap A B θ d) x X))=
    (angles (A*(actualProductTangentEquiv x X).1 0) (B*(actualProductTangentEquiv x X).1 1),
      rotate θ ((actualProductTangentEquiv x X).2:E3)) at h
  rw [he] at h
  apply fiberEmbed_injective (localFlow P a τ x)
  refine h.trans ?_
  cases a with
  | ef c =>
    dsimp only [A,B,θ,localScales,localFlowFiber,fiberEmbed]
    simp (config := {congrConsts := false}) only [one_mul,rotate_zero]
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  | corner t => rfl

/-! Analyticity is joint in REAL time and the actual attached point. -/
abbrev LocalActionModel := (𝓘(ℝ,ℝ)).prod ProductModel
abbrev GlobalActionModel := (𝓘(ℝ,ℝ)).prod ProductModel
def radialJoint (a : Piece) (z : ℝ × E2) : E2 :=
  match a with
  | .ef _ => angles (z.2 0+z.1) (z.2 1)
  | .corner t => angles (Real.exp (-rootKappa P t.1*z.1)*z.2 0)
      (Real.exp (rootKappa P t.1*z.1)*z.2 1)
theorem radialJoint_analytic (a : Piece) : ContDiff ℝ ω (radialJoint P a) := by
  have hu : ContDiff ℝ ω (fun z : ℝ × E2 => z.2 0) := (angleProj 0).contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ω (fun z : ℝ × E2 => z.2 1) := (angleProj 1).contDiff.comp contDiff_snd
  cases a with
  | ef c =>
    apply toE2.contDiff.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · exact hu.add contDiff_fst
    · exact hv
  | corner t =>
    apply toE2.contDiff.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · exact (contDiff_const.mul contDiff_fst).exp.mul hu
    · exact (contDiff_const.mul contDiff_fst).exp.mul hv
theorem localFlow_joint_analytic (a : Piece) :
    ContMDiff LocalActionModel ProductModel ω (fun z : ℝ × Space => localFlow P a z.1 z.2) := by
  have hr : ContMDiff LocalActionModel 𝓘(ℝ,E2) ω
      (fun z : ℝ × Space => radialJoint P a (z.1,z.2.1)) :=
    (radialJoint_analytic P a).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))
  cases a with
  | ef c => exact hr.prodMk (contMDiff_snd.comp contMDiff_snd)
  | corner t =>
    have hθ : ContMDiff LocalActionModel 𝓘(ℝ,ℝ) ω
        (fun z : ℝ × Space => -rootOmega P t.1*z.1) := contMDiff_const.mul contMDiff_fst
    have hp : ContMDiff LocalActionModel C2KerrHorizonTransition.Actual.ActionModel ω
        (fun z : ℝ × Space => (-rootOmega P t.1*z.1,z.2.2)) :=
      hθ.prodMk (contMDiff_snd.comp contMDiff_snd)
    have hs : ContMDiff LocalActionModel (𝓡 2) ω
        (fun z : ℝ × Space => sphereRotate (-rootOmega P t.1*z.1) z.2.2) :=
      C2KerrOuterEFCharts.sphereAction_analytic.comp
        (f := fun z : ℝ × Space => (-rootOmega P t.1*z.1,z.2.2)) hp
    exact hr.prodMk hs

theorem flow_joint_analyticAt (τ : ℝ) (z : Attached P) :
    ContMDiffAt GlobalActionModel ProductModel ω
      (fun w : ℝ × Attached P => flow P w.1 w.2) (τ,z) := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target ha
  have hx' : x∈domainSet P a := by rwa [parameter_source] at hx
  have hy : localFlow P a τ x∈(parameter P a).source := by
    rw [parameter_source]
    exact (localFlow_source P a τ x).mpr hx'
  have hinv : ContMDiffAt GlobalActionModel LocalActionModel ω
      (fun w : ℝ × Attached P => (w.1,(parameter P a).symm w.2)) (τ,z) :=
    contMDiff_fst.contMDiffAt.prodMk
      ((parameter_inverse_analyticAt P a z ha).comp (τ,z) contMDiff_snd.contMDiffAt)
  have hloc := (localFlow_joint_analytic P a).contMDiffAt.comp (τ,z) hinv
  have hout := (parameter_analyticAt P a (localFlow P a τ x) hy).comp (τ,z) hloc
  apply hout.congr_of_eventuallyEq
  have hn : ∀ᶠ w : ℝ × Attached P in 𝓝 (τ,z),w.2∈(parameter P a).target :=
    continuous_snd.continuousAt.eventually ((parameter P a).open_target.mem_nhds ha)
  filter_upwards [hn] with w hw
  calc
    flow P w.1 w.2=flow P w.1 (parameter P a ((parameter P a).symm w.2)) :=
      congrArg (flow P w.1) ((parameter P a).right_inv hw).symm
    _=parameter P a (localFlow P a w.1 ((parameter P a).symm w.2)) :=
      flow_parameter P a w.1 ((parameter P a).symm w.2) ((parameter P a).map_target hw)
theorem flow_joint_analytic : ContMDiff GlobalActionModel ProductModel ω
    (fun w : ℝ × Attached P => flow P w.1 w.2) := by
  intro w; exact flow_joint_analyticAt P w.1 w.2
theorem flow_analytic (τ : ℝ) : ContMDiff ProductModel ProductModel ω (flow P τ) :=
  (flow_joint_analytic P).comp (contMDiff_const.prodMk contMDiff_id)
def flowHomeomorph (τ : ℝ) : Attached P ≃ₜ Attached P where
  toEquiv := flowEquiv P τ
  continuous_toFun := (flow_analytic P τ).continuous
  continuous_invFun := (flow_analytic P (-τ)).continuous

/-- The actual native derivative commuting square. This is obtained from
the pointwise parameter square on its open source, not an assumed Jacobian. -/
theorem flow_parameter_derivative (a : Piece) (τ : ℝ) (x : Space)
    (hx : x∈(parameter P a).source) (X : Native x) :
    mfderiv ProductModel ProductModel (flow P τ) (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=
    mfderiv ProductModel ProductModel (parameter P a) (localFlow P a τ x)
      (mfderiv ProductModel ProductModel (localFlow P a τ) x X) := by
  have hy : localFlow P a τ x∈(parameter P a).source := by
    rw [parameter_source] at hx ⊢
    exact (localFlow_source P a τ x).mpr hx
  have he : (flow P τ ∘ parameter P a)=ᶠ[𝓝 x](parameter P a ∘ localFlow P a τ) := by
    filter_upwards [(parameter P a).open_source.mem_nhds hx] with y hy
    exact flow_parameter P a τ y hy
  calc
    _=mfderiv ProductModel ProductModel (flow P τ ∘ parameter P a) x X :=
      (mfderiv_comp_apply x ((flow_analytic P τ).contMDiffAt.mdifferentiableAt (by simp))
        ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp)) X).symm
    _=mfderiv ProductModel ProductModel (parameter P a ∘ localFlow P a τ) x X := by
      rw [he.mfderiv_eq]
      rfl
    _=_ := mfderiv_comp_apply x ((parameter_analyticAt P a _ hy).mdifferentiableAt (by simp))
      ((localFlow_analytic P a τ).contMDiffAt.mdifferentiableAt (by simp)) X

def rotateSpace (θ : ℝ) (x : Space) : Space := (x.1,sphereRotate θ x.2)
def rotateFiber (θ : ℝ) (x : Space) (X : Fiber x) : Fiber (rotateSpace θ x) :=
  (X.1,tangentRotate θ x.2 X.2)
theorem q_sphereRotate (θ : ℝ) (p : Sphere) : q (sphereRotate θ p)=q p := by
  rw [q_eq,q_eq]
  rfl
theorem sphereRotate_z (θ : ℝ) (p : Sphere) : (sphereRotate θ p:E3) 2=(p:E3) 2 := rfl
theorem outer_metric_rotation (θ : ℝ) (x : Space) (X Y : Fiber x) :
    C2KerrOuterBifurcation.metric P (rotateSpace θ x) (rotateFiber θ x X) (rotateFiber θ x Y)=
      C2KerrOuterBifurcation.metric P x X Y := by
  simp (config := {congrConsts := false}) only [C2KerrOuterBifurcation.metric,rotateSpace,rotateFiber,
    tangentRotate_axial,tangentRotate_round,C2KerrOuterBifurcation.rr,
    C2KerrOuterBifurcation.productS,C2KerrOuterBifurcation.eta,
    C2KerrOuterBifurcation.c0,C2KerrOuterBifurcation.aa,C2KerrOuterBifurcation.cc,
    C2KerrOuterBifurcation.J2,C2KerrOuterBifurcation.W1,C2KerrOuterBifurcation.L,
    C2KerrOuterBifurcation.Sigma,C2KerrOuterBifurcation.HH,q_sphereRotate,sphereRotate_z]
theorem inner_metric_rotation (θ : ℝ) (x : Space) (X Y : Fiber x) :
    C2KerrInnerBifurcation.metric P (rotateSpace θ x) (rotateFiber θ x X) (rotateFiber θ x Y)=
      C2KerrInnerBifurcation.metric P x X Y := by
  simp (config := {congrConsts := false}) only [C2KerrInnerBifurcation.metric,rotateSpace,rotateFiber,
    tangentRotate_axial,tangentRotate_round,C2KerrInnerBifurcation.rr,
    C2KerrInnerBifurcation.productS,C2KerrInnerBifurcation.eta,
    C2KerrInnerBifurcation.c0,C2KerrInnerBifurcation.aa,C2KerrInnerBifurcation.cc,
    C2KerrInnerBifurcation.J2,C2KerrInnerBifurcation.W1,C2KerrInnerBifurcation.L,
    C2KerrInnerBifurcation.Sigma,C2KerrInnerBifurcation.HH,q_sphereRotate,sphereRotate_z]
theorem collarFlow_fiber_metric (t : Tag) (τ : ℝ) (x : Space) (X Y : Fiber x) :
    fiberMetric P (.corner t) (localFlow P (.corner t) τ x)
      (localFlowFiber P (.corner t) τ x X) (localFlowFiber P (.corner t) τ x Y)=
        fiberMetric P (.corner t) x X Y := by
  rcases t with ⟨inner,k⟩
  cases inner
  · dsimp only [fiberMetric,localFlow,localFlowFiber,localScales,rootKappa,rootOmega,collarFlow]
    simp (config := {congrConsts := false}) only [Bool.false_eq_true,if_false,if_true]
    change C2KerrOuterBifurcation.metric P
      (rotateSpace (-C2KerrOuterBifurcation.omega P*τ) (C2KerrOuterBifurcation.boost P τ x))
      (rotateFiber (-C2KerrOuterBifurcation.omega P*τ) _ (C2KerrOuterBifurcation.boostTangent P τ x X))
      (rotateFiber (-C2KerrOuterBifurcation.omega P*τ) _ (C2KerrOuterBifurcation.boostTangent P τ x Y))=
        C2KerrOuterBifurcation.metric P x X Y
    rw [outer_metric_rotation,C2KerrOuterBifurcation.boost_metric]
  · dsimp only [fiberMetric,localFlow,localFlowFiber,localScales,rootKappa,rootOmega,collarFlow]
    simp (config := {congrConsts := false}) only [Bool.false_eq_true,if_false,if_true]
    change C2KerrInnerBifurcation.metric P
      (rotateSpace (-C2KerrInnerBifurcation.omega P*τ) (C2KerrInnerBifurcation.boost P τ x))
      (rotateFiber (-C2KerrInnerBifurcation.omega P*τ) _ (C2KerrInnerBifurcation.boostTangent P τ x X))
      (rotateFiber (-C2KerrInnerBifurcation.omega P*τ) _ (C2KerrInnerBifurcation.boostTangent P τ x Y))=
        C2KerrInnerBifurcation.metric P x X Y
    rw [inner_metric_rotation,C2KerrInnerBifurcation.boost_metric]
theorem localFlow_fiber_metric (a : Piece) (τ : ℝ) (x : Space) (X Y : Fiber x) :
    fiberMetric P a (localFlow P a τ x) (localFlowFiber P a τ x X) (localFlowFiber P a τ x Y)=
      fiberMetric P a x X Y := by
  cases a with
  | ef c =>
    dsimp only [fiberMetric,signedKerr,localFlow,efFlow,localFlowFiber,rhoSq,kerrH]
    simp (config := {congrConsts := false}) [angles]
  | corner t => exact collarFlow_fiber_metric P t τ x X Y
theorem localFlow_native_metric (a : Piece) (τ : ℝ) (x : Space) (X Y : Native x) :
    localMetric P a (localFlow P a τ x)
      (mfderiv ProductModel ProductModel (localFlow P a τ) x X)
      (mfderiv ProductModel ProductModel (localFlow P a τ) x Y)=localMetric P a x X Y := by
  unfold localMetric
  simp (config := {congrConsts := false}) only [localFlow_native_derivative]
  exact localFlow_fiber_metric P a τ x _ _

/-- Global all-tangent metric preservation for EVERY real time. -/
theorem flow_native_metric (τ : ℝ) (z : Attached P) (X Y : GlobalNative P z) :
    metric P (flow P τ z)
      (mfderiv ProductModel ProductModel (flow P τ) z X)
      (mfderiv ProductModel ProductModel (flow P τ) z Y)=metric P z X Y := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target ha
  have hz : parameter P a x=z := (parameter P a).right_inv ha
  obtain ⟨U,hU⟩ := (parameter_derivative_bijective P a x hx).2 X
  obtain ⟨V,hV⟩ := (parameter_derivative_bijective P a x hx).2 Y
  have hy : localFlow P a τ x∈(parameter P a).source := by
    rw [parameter_source] at hx ⊢
    exact (localFlow_source P a τ x).mpr hx
  rw [←hz,←hU,←hV,
    flow_parameter_derivative P a τ x hx U,flow_parameter_derivative P a τ x hx V,
    flow_parameter P a τ x hx,
    parameter_metric_return P a _ hy,parameter_metric_return P a x hx]
  exact localFlow_native_metric P a τ x U V

/-- The existing actual radius is constant under the action. -/
theorem flow_radius (τ : ℝ) (z : Attached P) :
    C2KerrAttachedHausdorff.attachedRadius P (flow P τ z)=C2KerrAttachedHausdorff.attachedRadius P z := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx := (parameter P a).map_target ha
  have hz : parameter P a x=z := (parameter P a).right_inv ha
  have hy : localFlow P a τ x∈(parameter P a).source := by
    rw [parameter_source] at hx ⊢
    exact (localFlow_source P a τ x).mpr hx
  rw [←hz,flow_parameter P a τ x hx,C2KerrAttachedRadius.radius_parameter_return P a _ hy,
    C2KerrAttachedRadius.radius_parameter_return P a x hx]
  cases a
  · rfl
  · exact congrArg (radialInverse P _) (collarFlow_s P _ τ x)

/-! The generator is DEFINED by the actual time derivative. Its local
formulas below are consequences of ambient curve derivatives and native
chain rules, not a vector field chosen independently of the action. -/
def generator (z : Attached P) : GlobalNative P z :=
  mfderiv 𝓘(ℝ,ℝ) ProductModel (fun τ : ℝ => flow P τ z) 0 1
theorem orbit_analytic (z : Attached P) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ω (fun τ : ℝ => flow P τ z) :=
  (flow_joint_analytic P).comp (contMDiff_id.prodMk contMDiff_const)
/-- The actual derivative generator is invariant under its isometric flow. -/
theorem generator_equivariant (τ : ℝ) (z : Attached P) :
    mfderiv ProductModel ProductModel (flow P τ) z (generator P z)=generator P (flow P τ z) := by
  have he : (fun σ : ℝ => flow P σ (flow P τ z))=
      (flow P τ ∘ fun σ : ℝ => flow P σ z) := by
    funext σ
    change flow P σ (flow P τ z)=flow P τ (flow P σ z)
    rw [flow_add,flow_add,add_comm σ τ]
  unfold generator
  rw [he]
  have hp : MDifferentiableAt ProductModel ProductModel (flow P τ) z :=
    (flow_analytic P τ).contMDiffAt.mdifferentiableAt (by simp)
  have ho : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel (fun σ : ℝ => flow P σ z) 0 :=
    (orbit_analytic P z).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply_of_eq (0:ℝ) hp ho (flow_zero P z) (1:ℝ)
  exact hc.symm
def localGeneratorFiber (a : Piece) (x : Space) : Fiber x :=
  match a with
  | .ef _ => (angles 1 0,0)
  | .corner t => (angles (-rootKappa P t.1*x.1 0) (rootKappa P t.1*x.1 1),
      (-rootOmega P t.1) • axialVector x.2)
def localGenerator (a : Piece) (x : Space) : Native x :=
  (actualProductTangentEquiv x).symm (localGeneratorFiber P a x)
theorem localFlow_zero (a : Piece) (x : Space) : localFlow P a 0 x=x := by
  cases a
  · exact efFlow_zero x
  · exact collarFlow_zero P _ x
theorem localOrbit_analytic (a : Piece) (x : Space) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ω (fun τ : ℝ => localFlow P a τ x) :=
  (localFlow_joint_analytic P a).comp (contMDiff_id.prodMk contMDiff_const)
theorem localOrbit_ambient_derivative (a : Piece) (x : Space) :
    HasDerivAt (fun τ : ℝ => nativeEmbed (localFlow P a τ x))
      (fiberEmbed x (localGeneratorFiber P a x)) 0 := by
  cases a with
  | ef c =>
    have ht : HasDerivAt (fun τ : ℝ => x.1 0+τ) 1 0 := by
      simpa (config := {congrConsts := false}) only [zero_add] using (hasDerivAt_const (0:ℝ) (x.1 0)).add (hasDerivAt_id 0)
    have hr := hasDerivAt_angles _ _ _ _ 0 ht (hasDerivAt_const 0 (x.1 1))
    exact hr.prodMk (hasDerivAt_const 0 (x.2:E3))
  | corner t =>
    have hU : HasDerivAt (fun τ : ℝ => Real.exp (-rootKappa P t.1*τ)*x.1 0)
        (-rootKappa P t.1*x.1 0) 0 := by
      simpa (config := {congrConsts := false}) using ((((hasDerivAt_id (0:ℝ)).const_mul (-rootKappa P t.1)).exp).mul_const (x.1 0))
    have hV : HasDerivAt (fun τ : ℝ => Real.exp (rootKappa P t.1*τ)*x.1 1)
        (rootKappa P t.1*x.1 1) 0 := by
      simpa (config := {congrConsts := false}) using ((((hasDerivAt_id (0:ℝ)).const_mul (rootKappa P t.1)).exp).mul_const (x.1 1))
    have hr := hasDerivAt_angles _ _ _ _ 0 hU hV
    have hang0 := rotate_curve_derivative (fun τ : ℝ => -rootOmega P t.1*τ)
      (fun _ : ℝ => (x.2:E3)) 0 (-rootOmega P t.1) (0:E3)
      (by simpa (config := {congrConsts := false}) using (hasDerivAt_id (0:ℝ)).const_mul (-rootOmega P t.1))
      (fun i => by simpa (config := {congrConsts := false}) using hasDerivAt_const (0:ℝ) ((x.2:E3) i))
    have hang : HasDerivAt (fun τ : ℝ => rotate (-rootOmega P t.1*τ) (x.2:E3))
        (((-rootOmega P t.1) • axialVector x.2 : Tangent x.2):E3) 0 := by
      simpa (config := {congrConsts := false}) [axialVector] using hang0
    exact hr.prodMk hang
theorem localOrbit_native_derivative (a : Piece) (x : Space) :
    mfderiv 𝓘(ℝ,ℝ) ProductModel (fun τ : ℝ => localFlow P a τ x) 0 1=localGenerator P a x := by
  apply (actualProductTangentEquiv x).injective
  rw [localGenerator,LinearEquiv.apply_symm_apply]
  apply fiberEmbed_injective x
  have ho : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel (fun τ : ℝ => localFlow P a τ x) 0 :=
    (localOrbit_analytic P a x).contMDiffAt.mdifferentiableAt (by simp)
  have h0 := localFlow_zero P a x
  calc
    _=mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (fun τ : ℝ => localFlow P a τ x) 0 1) :=
      (nativeEmbed_actual_derivative _ _).symm
    _=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Ambient) (fun τ : ℝ => nativeEmbed (localFlow P a τ x)) 0 1 := by
      exact (mfderiv_comp_apply_of_eq (0:ℝ)
        (nativeEmbed_hasMFDerivAt x).mdifferentiableAt ho h0 (1:ℝ)).symm
    _=_ := by
      rw [mfderiv_eq_fderiv,(localOrbit_ambient_derivative P a x).hasFDerivAt.fderiv]
      change (1:ℝ) • fiberEmbed x (localGeneratorFiber P a x)=fiberEmbed x (localGeneratorFiber P a x)
      exact one_smul ℝ _
theorem generator_parameter (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    generator P (parameter P a x)=
      mfderiv ProductModel ProductModel (parameter P a) x (localGenerator P a x) := by
  have he : (fun τ : ℝ => flow P τ (parameter P a x))=
      (parameter P a ∘ fun τ : ℝ => localFlow P a τ x) := by
    funext τ; exact flow_parameter P a τ x hx
  unfold generator
  rw [he]
  have hp := (parameter_analyticAt P a x hx).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel (fun τ : ℝ => localFlow P a τ x) 0 :=
    (localOrbit_analytic P a x).contMDiffAt.mdifferentiableAt (by simp)
  have h0 := localFlow_zero P a x
  have hc := mfderiv_comp_apply_of_eq (0:ℝ) hp ho h0 (1:ℝ)
  exact hc.trans (congrArg
    (fun V : Native x => mfderiv ProductModel ProductModel (parameter P a) x V)
    (localOrbit_native_derivative P a x))

/-- Actual old EF return: the time generator is ∂v in every old chart,
with no restriction on r beyond the original rhoSq>0. -/
theorem generator_oldEF (c : Chart) (x : Space) (hx : x∈regularSet (RP P)) :
    generator P (parameter P (.ef c) x)=
      mfderiv ProductModel ProductModel (parameter P (.ef c)) x
        ((actualProductTangentEquiv x).symm (angles 1 0,0)) :=
  generator_parameter P (.ef c) x (by rwa [parameter_source])
theorem generator_oldEF_norm (c : Chart) (x : Space) (hx : x∈regularSet (RP P)) :
    metric P (parameter P (.ef c) x) (generator P (parameter P (.ef c) x))
      (generator P (parameter P (.ef c) x))= -(1-kerrH P.M P.a x) := by
  simp (config := {congrConsts := false}) only [generator_oldEF P c x hx]
  rw [oldEF_metric_return P c x hx]
  dsimp only [signedKerr]
  simp (config := {congrConsts := false}) [LinearEquiv.apply_symm_apply,angles,C2GlobalSphere.round]
theorem exterior_regular (x : Space) (hx : 2*P.M < x.1 1) : x∈regularSet (RP P) := by
  apply regular_of_radius_ne_zero (RP P) x
  have hm := P.hM
  exact ne_of_gt (by linarith)
theorem exterior_kerrH_lt_one (x : Space) (hx : 2*P.M < x.1 1) : kerrH P.M P.a x < 1 := by
  have hr : 0 < x.1 1 := by have hm := P.hM; linarith
  have hs : 0 < rhoSq P.a x := exterior_regular P x hx
  apply (div_lt_one hs).mpr
  have ht : 2*P.M*x.1 1 < (x.1 1)^2 := by nlinarith [mul_pos (sub_pos.mpr hx) hr]
  dsimp only [rhoSq]
  nlinarith [mul_nonneg (sq_nonneg P.a) (sq_nonneg ((x.2:E3) 2))]
/-- Earned exterior timelikeness. No globally timelike Killing claim. -/
theorem generator_timelike_exterior (c : Chart) (x : Space) (hx : 2*P.M < x.1 1) :
    metric P (parameter P (.ef c) x) (generator P (parameter P (.ef c) x))
      (generator P (parameter P (.ef c) x)) < 0 := by
  rw [generator_oldEF_norm P c x (exterior_regular P x hx)]
  have h := exterior_kerrH_lt_one P x hx
  linarith
theorem generator_nonzero_exterior (c : Chart) (x : Space) (hx : 2*P.M < x.1 1) :
    generator P (parameter P (.ef c) x)≠0 := by
  intro hz
  have hn := generator_timelike_exterior P c x hx
  have hzero : metric P (parameter P (.ef c) x) 0 0=0 := by
    simpa (config := {congrConsts := false}) only [zero_smul,zero_mul] using
      metric_smul_left P (parameter P (.ef c) x) 0 (0:GlobalNative P (parameter P (.ef c) x)) 0
  rw [hz,hzero] at hn
  exact (lt_irrefl 0) hn
theorem generator_timelike_somewhere : ∃ z : Attached P,metric P z (generator P z) (generator P z) < 0 := by
  let x : Space := (angles 0 (2*P.M+1),north)
  exact ⟨parameter P (.ef (true,(0,false))) x,
    generator_timelike_exterior P (true,(0,false)) x (by dsimp [x,angles]; linarith)⟩

/-- For nonzero time the action moves every old point. This follows from
the exact old quotient's same-chart injection, not a coordinate slogan. -/
theorem flow_moves_old (τ : ℝ) (hτ : τ≠0) (c : Chart) (x : Regular (RP P)) :
    flow P τ (old P (chartInto (RP P) c x))≠old P (chartInto (RP P) c x) := by
  intro h
  have hq : chartInto (RP P) c (regularFlow P τ x)=chartInto (RP P) c x := old_injective P h
  have hr := chartInto_injective (RP P) c hq
  have ht := congrArg (fun y : Regular (RP P) => y.val.1 0) hr
  change x.val.1 0+τ=x.val.1 0 at ht
  apply hτ
  linarith

end SixBirdsQGGR.Continuum.C2KerrAttachedTimeFlow
end

