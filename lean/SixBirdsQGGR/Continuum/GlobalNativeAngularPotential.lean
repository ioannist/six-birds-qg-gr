import SixBirdsQGGR.Continuum.GlobalNativeRadialBounds
import SixBirdsQGGR.Continuum.KerrAttachedRadius

/-! P5391, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Actual quotient/corner latitude, actual full-native differential and whole
angular squared law. No polar/q/r/Delta/velocity division, no supplied
analyticity/angular law/constants record. All new and pending imported
owners require root qualification; no accepted scope is promoted here.
Root alone owns compiler/checker/axiom work. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2GlobalNativeAngularPotential
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrNativeEulerCoordinates (Coord)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (globalK globalQ nativeEnergy nativePhi nativeQReadout)
open C2GlobalNativeRadialBounds (latitude oldLatitude globalSigma nativeMass)

variable (P : C2KerrCornerAttachment.Parameters)
abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters

/- Reprove the genuine value returns from the actual PUBLIC latitude
definition. No private P5380 latitude_parameter declaration is imported. -/
private theorem oldLatitude_chart (c : Chart) (x : Regular (RP P)) :
    oldLatitude P (chartInto (RP P) c x)=(x.val.2:E3) 2 := rfl

private theorem latitude_attach (t : Tag) (x : Punctured P t.1) :
    oldLatitude P (attach P t x)=(x.val.2:E3) 2 := by
  rw [attach_rep,oldLatitude_chart]
  unfold rep
  rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  have hpoint (inner incoming : Bool) (y : Space) :
      ((C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming y).2:E3) 2=(y.2:E3) 2 := by
    cases inner <;> rfl
  exact hpoint t.1 (C2KerrPuncturedCollarEmbeddings.chosenKind x.val) x.val

private theorem latitude_fullChart (t : Tag) (x : Collar P t.1) :
    latitude P (fullChart P t x)=(x.val.2:E3) 2 := by
  by_cases hc : isCorner x.val
  · simp (config := {congrConsts := false}) only [fullChart,dif_pos hc,latitude]
  · simp (config := {congrConsts := false}) only [fullChart,dif_neg hc,old,latitude]
    exact latitude_attach P t ⟨x.val,x.property,hc⟩

private theorem latitude_parameter (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) : latitude P (parameter P a x)=(x.2:E3) 2 := by
  have hd : x∈domainSet P a := by rwa [←parameter_source]
  rw [parameter_apply P a ⟨x,hd⟩]
  cases a with
  | ef c => rfl
  | corner t => exact latitude_fullChart P t ⟨x,hd⟩

private def localLatitude (x : Space) : ℝ := (x.2:E3) 2
private def latitudeProjection : E3 →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2

private theorem localLatitude_analytic : ContMDiff ProductModel 𝓘(ℝ,ℝ) ω localLatitude := by
  exact latitudeProjection.contMDiff.comp
    ((contMDiff_coe_sphere (m := ω) (n := 2)).comp contMDiff_snd)

private theorem localLatitude_derivative (x : Space) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) localLatitude x X=
      (((actualProductTangentEquiv x X).2:E3) 2) := by
  let L : Ambient →L[ℝ] ℝ := latitudeProjection.comp (ContinuousLinearMap.snd ℝ E2 E3)
  have h := mfderiv_comp_apply x L.mdifferentiableAt
    (nativeEmbed_hasMFDerivAt x).mdifferentiableAt X
  change mfderiv ProductModel 𝓘(ℝ,ℝ) localLatitude x X=_ at h
  rw [mfderiv_eq_fderiv,L.hasFDerivAt.fderiv,nativeEmbed_actual_derivative] at h
  exact h

def latitudeDifferential (z : Attached P) (V : GlobalNative P z) : ℝ :=
  mfderiv ProductModel 𝓘(ℝ,ℝ) (latitude P) z V

private theorem latitude_analytic : ContMDiff ProductModel 𝓘(ℝ,ℝ) ω (latitude P) := by
  intro z
  obtain ⟨a,ha⟩ := parameter_cover P z
  have h := localLatitude_analytic.contMDiffAt.comp z (parameter_inverse_analyticAt P a z ha)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter P a).open_target.mem_nhds ha] with y hy
  have hval := latitude_parameter P a ((parameter P a).symm y) ((parameter P a).map_target hy)
  rwa [(parameter P a).right_inv hy] at hval

private theorem latitude_parameter_differential (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) (X : Native x) :
    latitudeDifferential P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=
        (((actualProductTangentEquiv x X).2:E3) 2) := by
  have he : latitude P ∘ parameter P a=ᶠ[𝓝 x] localLatitude := by
    filter_upwards [(parameter P a).open_source.mem_nhds hx] with y hy
    exact latitude_parameter P a y hy
  unfold latitudeDifferential
  rw [←mfderiv_comp_apply x ((latitude_analytic P).contMDiffAt.mdifferentiableAt (by simp))
    ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp)),he.mfderiv_eq]
  exact localLatitude_derivative x X

/-- Public return 1. Actual quotient/corner latitude is globally analytic;
its ACTUAL full-native parameter differential is ambient sphere dz in EVERY
piece/corner/pole. A genuine source-neighborhood equality earns the derivative. -/
theorem actual_latitude_analytic_differential :
    ContMDiff ProductModel 𝓘(ℝ,ℝ) ω (latitude P) ∧
    (∀ a : Piece,∀ x : Space,x∈(parameter P a).source →
      latitude P (parameter P a x)=(x.2:E3) 2) ∧
    (∀ a : Piece,∀ x : Space,∀ hx : x∈(parameter P a).source,∀ X : Native x,
      latitudeDifferential P (parameter P a x)
        (mfderiv ProductModel ProductModel (parameter P a) x X)=
          (((actualProductTangentEquiv x X).2:E3) 2)) :=
  ⟨latitude_analytic P,latitude_parameter P,latitude_parameter_differential P⟩

/- This full sphere identity is valid at poles as well. Unit norm and
actual orthogonality of w to p supply both equations; no coordinate chart
or normalization of w is chosen. -/
private theorem sphere_tangent_square (p : Sphere) (w : Tangent p) :
    q p*C2GlobalSphere.round p w w=((w:E3) 2)^2+(axial p w)^2 := by
  have hu := pole_inner p
  rw [inner_coordinates] at hu
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [inner_coordinates] at ht
  unfold q C2GlobalSphere.round axial
  rw [inner_coordinates]
  change _=((w:E3) 2)^2+((p:E3) 0*(w:E3) 1-(p:E3) 1*(w:E3) 0)^2
  linear_combination ((w:E3) 2)^2*hu+
    ((p:E3) 0*(w:E3) 0+(p:E3) 1*(w:E3) 1-(p:E3) 2*(w:E3) 2)*ht

private theorem angular_polar_algebra (a σ μ E Φ b : ℝ) (x : Space) (X : Fiber x)
    (hα : axial x.2 (C2GlobalCarterQuadraticIntegral.angularVector a σ x X b)=Φ-a*q x.2*E) :
    σ^2*(((X.2:E3) 2)^2)=
      q x.2*(C2GlobalCarterQuadraticIntegral.angularPair a σ x X X b b+
        a^2*(x.2:E3) 2^2*μ-(Φ-a*E)^2)-
      (x.2:E3) 2^2*(a^2*(μ-E^2)*q x.2+Φ^2) := by
  let W := C2GlobalCarterQuadraticIntegral.angularVector a σ x X b
  have hs := sphere_tangent_square x.2 W
  have hz : ((W:E3) 2)=σ*((X.2:E3) 2) := by
    simp (config := {congrConsts := false}) [W,C2GlobalCarterQuadraticIntegral.angularVector,
      axialVector,vec3]
  rw [hz,hα] at hs
  change q x.2*C2GlobalCarterQuadraticIntegral.angularPair a σ x X X b b=
    (σ*((X.2:E3) 2))^2+(Φ-a*q x.2*E)^2 at hs
  rw [q_eq] at hs ⊢
  nlinarith only [hs]

private theorem old_angular_axial (sign M a : ℝ) (x : Space) (X : Fiber x) :
    axial x.2 (C2GlobalCarterQuadraticIntegral.angularVector a (rhoSq a x) x X (-a*X.1 0))=
      signedKerr sign M a x X (0,axialVector x.2)-
        a*q x.2*(-signedKerr sign M a x X (angles 1 0,0)) := by
  have hr : C2GlobalSphere.round x.2 X.2 (axialVector x.2)=axial x.2 X.2 := by
    rw [round_symmetric,round_axialVector]
  dsimp only [C2GlobalSphere.round] at hr
  dsimp only [C2GlobalCarterQuadraticIntegral.angularVector,signedKerr]
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axial_axialVector,hr,
    map_zero,PiLp.zero_apply,angles,Matrix.cons_val_zero,Matrix.cons_val_one,
    C2GlobalSphere.round,Submodule.coe_zero,inner_zero_right,zero_mul,mul_zero,add_zero,zero_add]
  rw [q_eq]
  unfold rhoSq
  ring

private theorem old_fiber_angular (c : Chart) (x : Space) (X : Fiber x) :
    (rhoSq P.a x)^2*(((X.2:E3) 2)^2)=
      q x.2*(C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X-
        (signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)-
          P.a*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0)))^2)-
      (x.2:E3) 2^2*(P.a^2*((-signedKerr (chartSign c) P.M P.a x X X)-
        (-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))^2)*q x.2+
        (signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2))^2) := by
  have h := angular_polar_algebra P.a (rhoSq P.a x)
    (-signedKerr (chartSign c) P.M P.a x X X)
    (-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))
    (signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)) (-P.a*X.1 0) x X
    (old_angular_axial (chartSign c) P.M P.a x X)
  dsimp only [C2GlobalCarterQuadraticIntegral.fiberK,C2GlobalCarterQuadraticIntegral.localSigma,
    C2GlobalCarterQuadraticIntegral.localRadius,C2GlobalCarterQuadraticIntegral.angularShift,
    fiberMetric,rhoSq] at h ⊢
  simpa (config := {congrConsts := false}) only [sub_eq_add_neg,mul_neg] using h

private def rootR (inner : Bool) : ℝ := (rootRadius P inner)^2+P.a^2
private def rootSigma (inner : Bool) (p : Sphere) : ℝ :=
  (rootRadius P inner)^2+P.a^2*(p:E3) 2^2

private theorem root_coefficients (inner : Bool) (p : Sphere) :
    rootSigma P inner p≠0 ∧ rootR P inner≠0 ∧
    rootSigma P inner p+P.a^2*q p=rootR P inner ∧
    rootSigma P inner p*(2*P.M*rootRadius P inner/rootSigma P inner p)=rootR P inner ∧
    C2KerrAttachedTimeFlow.rootOmega P inner*rootR P inner=P.a := by
  have hr : 0<rootRadius P inner := by
    cases inner
    · exact (C2KerrOuterBifurcation.radii_positive P).2
    · exact (C2KerrInnerBifurcation.radii_positive P).2
  have hσpos : 0<rootSigma P inner p := by
    unfold rootSigma
    nlinarith [sq_pos_of_pos hr,mul_nonneg (sq_nonneg P.a) (sq_nonneg ((p:E3) 2))]
  have hσ := ne_of_gt hσpos
  have hRpos : 0<rootR P inner := by
    unfold rootR
    nlinarith [sq_pos_of_pos hr,sq_nonneg P.a]
  have hR := ne_of_gt hRpos
  have hroot : rootR P inner=2*P.M*rootRadius P inner := by
    cases inner
    · exact C2KerrOuterBifurcation.outer_R P
    · exact C2KerrInnerBifurcation.center_R P
  refine ⟨hσ,hR,?_,?_,?_⟩
  · unfold rootSigma rootR
    rw [q_eq]
    ring
  · calc
      rootSigma P inner p*(2*P.M*rootRadius P inner/rootSigma P inner p)=2*P.M*rootRadius P inner := by
        field_simp [hσ]
      _=rootR P inner := hroot.symm
  · cases inner
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrOuterBifurcation.R_positive P _))
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrInnerBifurcation.R_positive P _))

private theorem corner_fiber_phi (t : Tag) (p : Sphere) (X : Fiber (angles 0 0,p)) :
    fiberMetric P (.corner t) (angles 0 0,p) X (0,axialVector p)=
      (rootSigma P t.1 p+P.a^2*(1+2*P.M*rootRadius P t.1/rootSigma P t.1 p)*q p)*axial p X.2 := by
  have hr : C2GlobalSphere.round p X.2 (axialVector p)=axial p X.2 := by
    rw [round_symmetric,round_axialVector]
  cases hi : t.1
  · simp (config := {congrConsts := false}) only [fiberMetric,hi,Bool.false_eq_true,if_false]
    change C2KerrOuterBifurcation.metric P (C2KerrOuterBifurcation.corner p) X (0,axialVector p)=_
    rw [C2KerrOuterBifurcation.metric_corner,hr,axial_axialVector]
    simp (config := {congrConsts := false}) only [PiLp.zero_apply,mul_zero,zero_add,add_zero]
    dsimp only [rootSigma,rootRadius,rootR,C2KerrOuterBifurcation.Sigma,
      C2KerrOuterBifurcation.HH,C2KerrOuterBifurcation.outer]
    simp (config := {congrConsts := false}) only [hi,Bool.false_eq_true,if_false]
    ring
  · simp (config := {congrConsts := false}) only [fiberMetric,hi,if_true]
    change C2KerrInnerBifurcation.metric P (C2KerrInnerBifurcation.corner p) X (0,axialVector p)=_
    rw [C2KerrInnerBifurcation.metric_corner,hr,axial_axialVector]
    simp (config := {congrConsts := false}) only [PiLp.zero_apply,mul_zero,zero_add,add_zero]
    dsimp only [rootSigma,rootRadius,rootR,C2KerrInnerBifurcation.Sigma,
      C2KerrInnerBifurcation.HH,C2KerrInnerBifurcation.center]
    simp (config := {congrConsts := false}) only [hi,if_true]
    ring

private theorem corner_fiber_angular (t : Tag) (p : Sphere) (X : Fiber (angles 0 0,p)) :
    let x : Space := (angles 0 0,p)
    let T := C2KerrAttachedTimeFlow.localGeneratorFiber P (.corner t) x
    let μ := -fiberMetric P (.corner t) x X X
    let E := -fiberMetric P (.corner t) x X T
    let Φ := fiberMetric P (.corner t) x X (0,axialVector p)
    (rootSigma P t.1 p)^2*(((X.2:E3) 2)^2)=
      q p*(C2GlobalCarterQuadraticIntegral.fiberK P (.corner t) x X X-(Φ-P.a*E)^2)-
        (p:E3) 2^2*(P.a^2*(μ-E^2)*q p+Φ^2) := by
  let x : Space := (angles 0 0,p)
  let μ := -fiberMetric P (.corner t) x X X
  let E := -fiberMetric P (.corner t) x X (C2KerrAttachedTimeFlow.localGeneratorFiber P (.corner t) x)
  let Φ := fiberMetric P (.corner t) x X (0,axialVector p)
  let σ := rootSigma P t.1 p
  let R := rootR P t.1
  let Ω := C2KerrAttachedTimeFlow.rootOmega P t.1
  obtain ⟨hσ,hR,hsum,hSH,hΩ⟩ := root_coefficients P t.1 p
  change σ+P.a^2*q p=R at hsum
  change σ*(2*P.M*rootRadius P t.1/σ)=R at hSH
  change Ω*R=P.a at hΩ
  have hT : C2KerrAttachedTimeFlow.localGeneratorFiber P (.corner t) x=
      (-Ω) • (0,axialVector p) := by
    dsimp only [C2KerrAttachedTimeFlow.localGeneratorFiber,C2KerrAttachedTimeFlow.localScales,x,angles,Ω]
    simp (config := {congrConsts := false})
  have hE : E=Ω*Φ := by
    dsimp only [E]
    rw [hT,fiberMetric_symmetric,fiberMetric_smul_left,fiberMetric_symmetric]
    dsimp only [Φ]
    ring
  have hΦ : σ*Φ=R^2*axial p X.2 := by
    dsimp only [Φ]
    rw [corner_fiber_phi]
    change σ*((σ+P.a^2*(1+2*P.M*rootRadius P t.1/σ)*q p)*axial p X.2)=R^2*axial p X.2
    calc
      _=(σ*(σ+P.a^2*q p)+P.a^2*(σ*(2*P.M*rootRadius P t.1/σ))*q p)*axial p X.2 := by ring
      _=(σ*R+P.a^2*R*q p)*axial p X.2 := by rw [hsum,hSH]
      _=R^2*axial p X.2 := by rw [←hsum]; ring
  have hcomb : Φ-P.a*q p*E=R*axial p X.2 := by
    apply (mul_left_cancel₀ hR)
    change R*(Φ-P.a*q p*E)=R*(R*axial p X.2)
    rw [hE]
    calc
      _=(R-P.a^2*q p)*Φ := by linear_combination -P.a*q p*Φ*hΩ
      _=σ*Φ := by rw [←hsum]; ring
      _=R*(R*axial p X.2) := by rw [hΦ]; ring
  have hα : axial p (C2GlobalCarterQuadraticIntegral.angularVector P.a σ x X 0)=Φ-P.a*q p*E := by
    rw [hcomb]
    dsimp only [x]
    simp (config := {congrConsts := false}) only [C2GlobalCarterQuadraticIntegral.angularVector,map_add,map_smul,
      smul_eq_mul,axial_axialVector,add_zero]
    rw [←hsum]
    ring
  have h := angular_polar_algebra P.a σ μ E Φ 0 x X hα
  change σ^2*((X.2:E3) 2)^2=q p*
    (C2GlobalCarterQuadraticIntegral.fiberK P (.corner t) x X X-(Φ-P.a*E)^2)-
      (p:E3) 2^2*(P.a^2*(μ-E^2)*q p+Φ^2)
  cases hi : t.1
  all_goals
    dsimp only [C2GlobalCarterQuadraticIntegral.fiberK,C2GlobalCarterQuadraticIntegral.localSigma,
      C2GlobalCarterQuadraticIntegral.localRadius,C2GlobalCarterQuadraticIntegral.angularShift,
      C2KerrCornerAttachment.radialInverse,s,x,σ,μ,rootSigma,rootRadius,angles] at h ⊢
    simpa (config := {congrConsts := false}) only [C2KerrOuterBifurcation.radius_zero,
      C2KerrInnerBifurcation.radius_zero,hi,Bool.false_eq_true,if_false,if_true,
      Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,mul_zero,neg_zero,
      sub_self,mul_neg,sub_eq_add_neg] using h

private theorem sigma_parameter (a : Piece) (x : Space) (hx : x∈(parameter P a).source) :
    globalSigma P (parameter P a x)=C2GlobalCarterQuadraticIntegral.localSigma P a x := by
  unfold globalSigma C2GlobalCarterQuadraticIntegral.localSigma
  rw [C2KerrAttachedRadius.radius_parameter_return P a x hx,latitude_parameter P a x hx]
  cases a <;> rfl

private theorem parameter_mass (a : Piece) (x : Space) (hx : x∈(parameter P a).source) (X : Native x) :
    nativeMass P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x X)=
      -fiberMetric P a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x X) := by
  unfold nativeMass
  rw [parameter_metric_return P a x hx]
  rfl

private theorem parameter_energy (a : Piece) (x : Space) (hx : x∈(parameter P a).source) (X : Native x) :
    nativeEnergy P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x X)=
      -fiberMetric P a x (actualProductTangentEquiv x X)
        (C2KerrAttachedTimeFlow.localGeneratorFiber P a x) := by
  unfold nativeEnergy
  rw [C2KerrAttachedTimeFlow.generator_parameter P a x hx,parameter_metric_return P a x hx]
  simp (config := {congrConsts := false}) only [localMetric,C2KerrAttachedTimeFlow.localGenerator,LinearEquiv.apply_symm_apply]

private theorem parameter_phi (a : Piece) (x : Space) (hx : x∈(parameter P a).source) (X : Native x) :
    nativePhi P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x X)=
      fiberMetric P a x (actualProductTangentEquiv x X) (0,axialVector x.2) := by
  unfold nativePhi
  rw [(C2KerrAttachedAxialRotation.rotation_generator_return P).1 a x hx,
    parameter_metric_return P a x hx]
  simp (config := {congrConsts := false}) only [localMetric,C2KerrAttachedAxialRotation.localGenerator,LinearEquiv.apply_symm_apply]

private theorem parameter_K (a : Piece) (x : Space) (hx : x∈(parameter P a).source) (X : Native x) :
    globalK P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (mfderiv ProductModel ProductModel (parameter P a) x X)=
      C2GlobalCarterQuadraticIntegral.fiberK P a x
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x X) :=
  (C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 a x hx X X

private theorem old_native_angular (c : Chart) (x : Space)
    (hx : x∈(parameter P (.ef c)).source) (X : Native x) :
    let z := parameter P (.ef c) x
    let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x X
    (globalSigma P z)^2*(latitudeDifferential P z V)^2=
      (1-(latitude P z)^2)*globalQ P z V V-
        (latitude P z)^2*(P.a^2*(nativeMass P z V-(nativeEnergy P z V)^2)*
          (1-(latitude P z)^2)+(nativePhi P z V)^2) := by
  dsimp only
  simp (config := {congrConsts := false}) only [globalQ,parameter_mass P (.ef c) x hx X,parameter_energy P (.ef c) x hx X,
    parameter_phi P (.ef c) x hx X,parameter_K P (.ef c) x hx X,
    sigma_parameter P (.ef c) x hx,latitude_parameter P (.ef c) x hx,
    latitude_parameter_differential P (.ef c) x hx X]
  have h := old_fiber_angular P c x (actualProductTangentEquiv x X)
  dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
    C2KerrAttachedTimeFlow.localGeneratorFiber,fiberMetric,rhoSq] at h ⊢
  simpa (config := {congrConsts := false}) only [q_eq,pow_two] using h

private theorem corner_native_angular (t : Tag) (p : Sphere) (X : Native (angles 0 0,p))
    (hx : (angles 0 0,p)∈(parameter P (.corner t)).source) :
    let z := parameter P (.corner t) (angles 0 0,p)
    let V := mfderiv ProductModel ProductModel (parameter P (.corner t)) (angles 0 0,p) X
    (globalSigma P z)^2*(latitudeDifferential P z V)^2=
      (1-(latitude P z)^2)*globalQ P z V V-
        (latitude P z)^2*(P.a^2*(nativeMass P z V-(nativeEnergy P z V)^2)*
          (1-(latitude P z)^2)+(nativePhi P z V)^2) := by
  dsimp only
  simp (config := {congrConsts := false}) only [globalQ,parameter_mass P (.corner t) (angles 0 0,p) hx X,
    parameter_energy P (.corner t) (angles 0 0,p) hx X,
    parameter_phi P (.corner t) (angles 0 0,p) hx X,
    parameter_K P (.corner t) (angles 0 0,p) hx X,
    sigma_parameter P (.corner t) (angles 0 0,p) hx,
    latitude_parameter P (.corner t) (angles 0 0,p) hx,
    latitude_parameter_differential P (.corner t) (angles 0 0,p) hx X]
  have h := corner_fiber_angular P t p (actualProductTangentEquiv (angles 0 0,p) X)
  cases hi : t.1
  all_goals
    dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
      C2KerrCornerAttachment.radialInverse,rootSigma,rootRadius,s,angles] at h ⊢
    simp (config := {congrConsts := false}) only [Matrix.cons_val_zero,Matrix.cons_val_one,
      zero_mul,neg_zero,hi,Bool.false_eq_true,if_false,if_true,
      C2KerrOuterBifurcation.radius_zero,C2KerrInnerBifurcation.radius_zero] at h ⊢
    dsimp only [C2KerrOuterBifurcation.outer,C2KerrInnerBifurcation.center] at h ⊢
    simpa (config := {congrConsts := false}) only [q_eq,pow_two] using h

/-- Public return 2. Literal EVERY-point/FULL-native-vector angular square,
with q=1-z^2 and actual native mass/E/Phi/Q. No polar/q/r/Delta/velocity
division or supplied angular law. Full transverse corner vectors retained. -/
theorem actual_all_native_angular_identity (z : Attached P) (V : GlobalNative P z) :
    (globalSigma P z)^2*(latitudeDifferential P z V)^2=
      (1-(latitude P z)^2)*globalQ P z V V-
        (latitude P z)^2*(P.a^2*(nativeMass P z V-(nativeEnergy P z V)^2)*
          (1-(latitude P z)^2)+(nativePhi P z V)^2) := by
  revert V
  cases z with
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (RP P) q
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
    rw [←hp]
    intro V
    have hs : x.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact x.property
    obtain ⟨X,hX⟩ := (parameter_derivative_bijective P (.ef c) x.val hs).2 V
    rw [←hX]
    exact old_native_angular P c x.val hs X
  | inr tp =>
    rcases tp with ⟨t,p⟩
    let x := cornerPoint P t p
    have hp : parameter P (.corner t) x.val=Sum.inr (t,p) :=
      (parameter_apply P (.corner t) x).trans (fullChart_corner P t p)
    rw [←hp]
    intro V
    have hs : x.val∈(parameter P (.corner t)).source := by rw [parameter_source]; exact x.property
    obtain ⟨X,hX⟩ := (parameter_derivative_bijective P (.corner t) x.val hs).2 V
    rw [←hX]
    exact corner_native_angular P t p X hs

private theorem latitude_curve_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (fun u => latitude P (δ u))
      (latitudeDifferential P (δ t) (nativeVelocity P δ t)) t := by
  have hL : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (latitude P) (δ t) :=
    (latitude_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
  have hd := (hL.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [latitudeDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] using hd

/-- Public return 3. Whole native affine CLOSED-interval angular potential,
with every constant fixed to its ACTUAL base-time readout. The actual
latitude-curve derivative is earned on the SAME full curve, including curves
remaining on a pole or corner sphere. No single Euler/chart retention input. -/
theorem actual_affine_angular_potential
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (l r b : ℝ) (hb : b∈Icc l r) (hclosed : Icc l r⊆J) :
    ∀ t∈Icc l r,
      HasDerivAt (fun u => latitude P (δ u))
        (latitudeDifferential P (δ t) (nativeVelocity P δ t)) t ∧
      (globalSigma P (δ t))^2*(latitudeDifferential P (δ t) (nativeVelocity P δ t))^2=
        (1-(latitude P (δ t))^2)*nativeQReadout P δ b-
          (latitude P (δ t))^2*(P.a^2*((C2NativeNoetherConstants.massSquared P δ b)-
            (C2NativeNoetherConstants.energy P δ b)^2)*(1-(latitude P (δ t))^2)+
              (C2NativeNoetherConstants.axialMomentum P δ b)^2) := by
  intro t ht
  have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
    l r b hb hclosed t ht
  have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
    P δ J hJ hδ haff l r b hb hclosed t ht
  have h := actual_all_native_angular_identity P (δ t) (nativeVelocity P δ t)
  change (globalSigma P (δ t))^2*(latitudeDifferential P (δ t) (nativeVelocity P δ t))^2=
    (1-(latitude P (δ t))^2)*nativeQReadout P δ t-
      (latitude P (δ t))^2*(P.a^2*((C2NativeNoetherConstants.massSquared P δ t)-
        (C2NativeNoetherConstants.energy P δ t)^2)*(1-(latitude P (δ t))^2)+
          (C2NativeNoetherConstants.axialMomentum P δ t)^2) at h
  rw [hn.1,hn.2.1,hn.2.2,hc.2] at h
  exact ⟨latitude_curve_derivative P δ t
    ((hδ.contMDiffAt (hJ.mem_nhds (hclosed ht))).mdifferentiableAt (by norm_num)),h⟩

end SixBirdsQGGR.Continuum.C2GlobalNativeAngularPotential
end

