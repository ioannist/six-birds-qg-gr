import SixBirdsQGGR.Continuum.KerrNativeMusicalChristoffel
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! P5190 SOURCE ONLY, original V2.C2.FAMILY. Actual native fields,
actual Euler mpullback, native regularity, field laws and native torsion.
P5187 is a SOURCE-ONLY parent until root qualification. This consumer was
not compiled. Arbitrary-field metric compatibility, global Koszul/gluing,
intrinsic Riemann and naturality remain separate obligations. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeLocalConnection
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
variable (P : C2KerrCornerAttachment.Parameters)
abbrev Field := ∀ z : Attached P,GlobalNative P z

/-- Native regularity of a genuine tangent-bundle section. This premise
contains no coordinate derivative identity or connection/curvature claim. -/
noncomputable def FieldC1At (V : Field P) (z : Attached P) : Prop :=
  ContMDiffAt NativeModel NativeModel.tangent 1
    (fun y => (V y : TangentBundle NativeModel (Attached P))) z

/-- Mathlib's actual native pullback; it uses the actual mfderiv inverse. -/
noncomputable def pulled (c : Chart) (V : Field P) : E4 → E4 :=
  VectorField.mpullback CoordinateModel NativeModel (attachedEuler P c) V

theorem Euler_mfderiv_isInvertible (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x).IsInvertible := by
  refine ⟨attachedDerivativeEquiv P c x hx hθ,?_⟩
  ext u
  exact attachedDerivativeEquiv_apply P c x hx hθ u

theorem pulled_eq_native_inverse (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V : Field P) :
    pulled P c V x=(attachedDerivativeEquiv P c x hx hθ).symm (V (attachedEuler P c x)) := by
  have he : (attachedDerivativeEquiv P c x hx hθ : E4 →L[ℝ]
      GlobalNative P (attachedEuler P c x))=
        mfderiv CoordinateModel NativeModel (attachedEuler P c) x := by
    ext u
    exact attachedDerivativeEquiv_apply P c x hx hθ u
  change (mfderiv CoordinateModel NativeModel (attachedEuler P c) x).inverse
    (V (attachedEuler P c x))=_
  rw [←he,ContinuousLinearMap.inverse_equiv]; rfl

theorem pushed_pulled (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V : Field P) :
    attachedDerivativeEquiv P c x hx hθ (pulled P c V x)=V (attachedEuler P c x) := by
  rw [pulled_eq_native_inverse P c x hx hθ V,ContinuousLinearEquiv.apply_symm_apply]

/-- Essential field-regularity bridge: native C1 section regularity earns
ordinary C1 regularity of the ACTUAL mpullback, not an assumed derivative. -/
theorem pulled_contDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) :
    ContDiffAt ℝ 1 (pulled P c V) x := by
  have hv : ContMDiffAt NativeModel NativeModel.tangent 1
      (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x) := hV
  have h := hv.mpullback_vectorField_preimage (attachedEuler_analyticAt P c x hx)
      (Euler_mfderiv_isInvertible P c x hx hθ) (by simp)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp h

theorem pulled_differentiableAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) :
    DifferentiableAt ℝ (pulled P c V) x :=
  (pulled_contDiffAt P c x hx hθ V hV).differentiableAt (by norm_num)

theorem pulled_add (c : Chart) (U V : Field P) :
    pulled P c (fun z => U z+V z)=fun y => pulled P c U y+pulled P c V y := by
  funext y
  simp (config := {congrConsts := false}) only [pulled,VectorField.mpullback,map_add]

theorem pulled_scale (c : Chart) (phi : Attached P → ℝ) (V : Field P) :
    pulled P c (fun z => phi z • V z)=
      fun y => phi (attachedEuler P c y) • pulled P c V y := by
  funext y
  simp (config := {congrConsts := false}) only [pulled,VectorField.mpullback,map_smul]

theorem pulled_eventuallyEq (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (U V : Field P) (h : U=ᶠ[𝓝 (attachedEuler P c x)]V) :
    pulled P c U=ᶠ[𝓝 x]pulled P c V := by
  have hn := (attachedEuler_analyticAt P c x hx).continuousAt.tendsto.eventually h
  filter_upwards [hn] with y hy
  simp (config := {congrConsts := false}) only [pulled,VectorField.mpullback,hy]

noncomputable def correction (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v : E4) :
    GlobalNative P (attachedEuler P c x) :=
  ∑ b,∑ d,(u b*v d) • nativeChristoffel P c x hx hθ b d

theorem correction_add_left (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v w : E4) :
    correction P c x hx hθ (u+v) w=
      correction P c x hx hθ u w+correction P c x hx hθ v w := by
  simp (config := {congrConsts := false}) only [correction,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]

theorem correction_scale_left (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (a : ℝ) (u v : E4) :
    correction P c x hx hθ (a • u) v=a • correction P c x hx hθ u v := by
  simp (config := {congrConsts := false}) only [correction,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,mul_assoc]

theorem correction_symmetric (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v : E4) :
    correction P c x hx hθ u v=correction P c x hx hθ v u := by
  unfold correction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  rw [nativeChristoffel_symmetric P c x hx hθ d b]
  congr 1
  ring

theorem correction_add_right (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v w : E4) :
    correction P c x hx hθ u (v+w)=
      correction P c x hx hθ u v+correction P c x hx hθ u w := by
  rw [correction_symmetric,correction_add_left,
    correction_symmetric P c x hx hθ v u,correction_symmetric P c x hx hθ w u]

theorem correction_scale_right (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (a : ℝ) (u v : E4) :
    correction P c x hx hθ u (a • v)=a • correction P c x hx hθ u v := by
  rw [correction_symmetric,correction_scale_left,correction_symmetric P c x hx hθ v u]

/-- Local native covariant-derivative operator along the actual Euler
parameter. Inputs are native fields; derivative is of their actual native
mpullback; correction consists of actual metric-derived native vectors. -/
noncomputable def localCovariant (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P) :
    GlobalNative P (attachedEuler P c x) :=
  attachedDerivativeEquiv P c x hx hθ
      (fderiv ℝ (pulled P c V) x (pulled P c U x))+
    correction P c x hx hθ (pulled P c U x) (pulled P c V x)

theorem localCovariant_germ (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U U' V V' : Field P)
    (hU : U=ᶠ[𝓝 (attachedEuler P c x)]U') (hV : V=ᶠ[𝓝 (attachedEuler P c x)]V') :
    localCovariant P c x hx hθ U V=localCovariant P c x hx hθ U' V' := by
  have hu := pulled_eventuallyEq P c x hx U U' hU
  have hv := pulled_eventuallyEq P c x hx V V' hV
  simp (config := {congrConsts := false}) only [localCovariant,hu.eq_of_nhds,hv.eq_of_nhds,hv.fderiv_eq]

theorem localCovariant_add_first (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U W V : Field P) :
    localCovariant P c x hx hθ (fun z => U z+W z) V=
      localCovariant P c x hx hθ U V+localCovariant P c x hx hθ W V := by
  simp (config := {congrConsts := false}) only [localCovariant,pulled_add,Pi.add_apply,map_add,correction_add_left]
  abel

theorem localCovariant_scale_first (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (phi : Attached P → ℝ) (U V : Field P) :
    localCovariant P c x hx hθ (fun z => phi z • U z) V=
      phi (attachedEuler P c x) • localCovariant P c x hx hθ U V := by
  simp (config := {congrConsts := false}) only [localCovariant,pulled_scale,map_smul,correction_scale_left,smul_add]

theorem localCovariant_add_second (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) :
    localCovariant P c x hx hθ U (fun z => V z+W z)=
      localCovariant P c x hx hθ U V+localCovariant P c x hx hθ U W := by
  have hv := pulled_differentiableAt P c x hx hθ V hV
  have hw := pulled_differentiableAt P c x hx hθ W hW
  simp (config := {congrConsts := false}) only [localCovariant,pulled_add]
  rw [fderiv_fun_add hv hw]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,map_add,correction_add_right]
  abel

theorem scalar_composite_differentiable (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (phi : Attached P → ℝ)
    (hphi : MDifferentiableAt NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x)) :
    DifferentiableAt ℝ (phi ∘ attachedEuler P c) x := by
  exact mdifferentiableAt_iff_differentiableAt.mp
    (hphi.comp x ((attachedEuler_analyticAt P c x hx).mdifferentiableAt (by simp)))

/-- Actual native scalar differential, not a coordinate derivative premise. -/
theorem scalar_fderiv_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (phi : Attached P → ℝ) (U : Field P)
    (hphi : MDifferentiableAt NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x)) :
    fderiv ℝ (phi ∘ attachedEuler P c) x (pulled P c U x)=
      mfderiv NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x) (U (attachedEuler P c x)) := by
  have hf := (attachedEuler_analyticAt P c x hx).mdifferentiableAt (by simp)
  calc
    _=mfderiv CoordinateModel 𝓘(ℝ,ℝ) (phi ∘ attachedEuler P c) x (pulled P c U x) := by
      rw [mfderiv_eq_fderiv]; rfl
    _=mfderiv NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x)
        (mfderiv CoordinateModel NativeModel (attachedEuler P c) x (pulled P c U x)) :=
      mfderiv_comp_apply x hphi hf _
    _=_ := by rw [←attachedDerivativeEquiv_apply P c x hx hθ,pushed_pulled]

/-- Genuine native second-slot scalar Leibniz law. Native C1 regularity
earns the field derivative, and the scalar coefficient is actual mfderiv. -/
theorem localCovariant_scale_second (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (phi : Attached P → ℝ) (U V : Field P)
    (hphi : MDifferentiableAt NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x)) :
    localCovariant P c x hx hθ U (fun z => phi z • V z)=
      phi (attachedEuler P c x) • localCovariant P c x hx hθ U V+
        (mfderiv NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x)
          (U (attachedEuler P c x))) • V (attachedEuler P c x) := by
  have hv := pulled_differentiableAt P c x hx hθ V hV
  have hp := scalar_composite_differentiable P c x hx phi hphi
  simp (config := {congrConsts := false}) only [localCovariant,pulled_scale]
  have hprod := fderiv_fun_smul hp hv
  change fderiv ℝ (fun y : E4 => phi (attachedEuler P c y) • pulled P c V y) x=_ at hprod
  rw [hprod]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,correction_scale_right,smul_add,Function.comp_apply]
  rw [scalar_fderiv_return P c x hx hθ phi U hphi,pushed_pulled]
  abel

/-- Actual native Lie-bracket transport is supplied by Mathlib's proven
pullback theorem, with native field regularity and the earned Euler map. -/
theorem pulled_native_bracket (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (U V : Field P) (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x)) :
    pulled P c (VectorField.mlieBracket NativeModel U V) x=
      VectorField.lieBracket ℝ (pulled P c U) (pulled P c V) x := by
  change ContMDiffAt NativeModel NativeModel.tangent 1
    (fun z => (U z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x) at hU
  change ContMDiffAt NativeModel NativeModel.tangent 1
    (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x) at hV
  have hu : MDifferentiableAt NativeModel NativeModel.tangent
      (fun z => (U z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x) :=
    hU.mdifferentiableAt (by norm_num)
  have hv : MDifferentiableAt NativeModel NativeModel.tangent
      (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x) :=
    hV.mdifferentiableAt (by norm_num)
  have h := VectorField.mpullback_mlieBracket hu hv
    (attachedEuler_analyticAt P c x hx) (by simp)
  calc
    _=VectorField.mlieBracket CoordinateModel (pulled P c U) (pulled P c V) x := h
    _=_ := by
      change VectorField.mlieBracketWithin CoordinateModel (pulled P c U) (pulled P c V) univ x=_
      rw [VectorField.mlieBracketWithin_eq_lieBracketWithin,VectorField.lieBracketWithin_univ]

/-- Genuine torsion identity on actual native fields and the native Lie
bracket. This is stronger than symmetry of Christoffel coefficients alone. -/
theorem localCovariant_torsion (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x)) :
    localCovariant P c x hx hθ U V-localCovariant P c x hx hθ V U=
      VectorField.mlieBracket NativeModel U V (attachedEuler P c x) := by
  have hc := correction_symmetric P c x hx hθ (pulled P c U x) (pulled P c V x)
  calc
    _=attachedDerivativeEquiv P c x hx hθ
        (fderiv ℝ (pulled P c V) x (pulled P c U x)-
          fderiv ℝ (pulled P c U) x (pulled P c V x)) := by
      unfold localCovariant
      rw [hc,map_sub]
      abel
    _=attachedDerivativeEquiv P c x hx hθ
        (VectorField.lieBracket ℝ (pulled P c U) (pulled P c V) x) := rfl
    _=attachedDerivativeEquiv P c x hx hθ
        (pulled P c (VectorField.mlieBracket NativeModel U V) x) := by
      rw [pulled_native_bracket P c x hx U V hU hV]
    _=_ := pushed_pulled P c x hx hθ _

/-- An actual native-point operator on the earned Euler neighborhood.
The equality f(inverse z)=z transports the genuine native fiber. Outside
that neighborhood the explicit junk value is zero, with no asserted law. -/
noncomputable def localNativeCovariant (c : Chart) (x₀ : E4)
    (hθ₀ : Real.sin (x₀ 2)≠0) (U V : Field P) (z : Attached P) : GlobalNative P z :=
  let y := attachedEulerInverse P c x₀ hθ₀ z
  if h : y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z then
    h.2.2 ▸ localCovariant P c y h.1 h.2.1 U V
  else 0

/-- All three constructor conditions hold on a GENUINE native neighborhood,
earned from the accepted analytic inverse and its actual right-inverse law. -/
theorem localNative_domain_eventually (c : Chart) (x₀ : E4)
    (hx₀ : x₀∈eulerRegularSet P) (hθ₀ : Real.sin (x₀ 2)≠0) :
    ∀ᶠ z in 𝓝 (attachedEuler P c x₀),
      let y := attachedEulerInverse P c x₀ hθ₀ z
      y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z := by
  have hi := (attachedEulerInverse_analyticAt P c x₀ hx₀ hθ₀).continuousAt
  have hv := attachedEulerInverse_value P c x₀ hx₀ hθ₀
  have hit : Tendsto (attachedEulerInverse P c x₀ hθ₀)
      (𝓝 (attachedEuler P c x₀)) (𝓝 x₀) := by
    simpa (config := {congrConsts := false}) only [hv] using hi.tendsto
  have hr : ∀ᶠ y in 𝓝 x₀,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx₀
  have hc : ContinuousAt (fun y : E4 => Real.sin (y 2)) x₀ :=
    Real.continuous_sin.continuousAt.comp (continuous_apply 2).continuousAt
  have hn := hc.eventually_ne hθ₀
  filter_upwards [hit.eventually hr,hit.eventually hn,
    attachedEulerInverse_right P c x₀ hx₀ hθ₀] with z hz₁ hz₂ hz₃
  exact ⟨hz₁,hz₂,hz₃⟩

theorem localNativeCovariant_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P) :
    localNativeCovariant P c x hθ U V (attachedEuler P c x)=
      localCovariant P c x hx hθ U V := by
  let y := attachedEulerInverse P c x hθ (attachedEuler P c x)
  have hy : y=x := attachedEulerInverse_value P c x hx hθ
  have hyr : y∈eulerRegularSet P := by rw [hy]; exact hx
  have hyθ : Real.sin (y 2)≠0 := by rw [hy]; exact hθ
  have hs : (⟨y,hyr,hyθ⟩ : {q : E4 // q∈eulerRegularSet P ∧ Real.sin (q 2)≠0})=
      ⟨x,hx,hθ⟩ := Subtype.ext hy
  have hv := congrArg
    (fun q : {q : E4 // q∈eulerRegularSet P ∧ Real.sin (q 2)≠0} =>
      (localCovariant P c q.1 q.2.1 q.2.2 U V : E2 × E2)) hs
  simp (config := {congrConsts := false}) only
    [localNativeCovariant,attachedEulerInverse_value P c x hx hθ]
  simp (config := {congrConsts := false}) [hx,hθ]
  exact hv

/-- Torsion at the actual native point for the actual native-point operator. -/
theorem localNativeCovariant_torsion_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x)) :
    localNativeCovariant P c x hθ U V (attachedEuler P c x)-
      localNativeCovariant P c x hθ V U (attachedEuler P c x)=
        VectorField.mlieBracket NativeModel U V (attachedEuler P c x) := by
  rw [localNativeCovariant_center P c x hx hθ,localNativeCovariant_center P c x hx hθ]
  exact localCovariant_torsion P c x hx hθ U V hU hV

theorem localNativeCovariant_Leibniz_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (phi : Attached P → ℝ) (U V : Field P)
    (hphi : MDifferentiableAt NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x)) :
    localNativeCovariant P c x hθ U (fun z => phi z • V z) (attachedEuler P c x)=
      phi (attachedEuler P c x) • localNativeCovariant P c x hθ U V (attachedEuler P c x)+
        (mfderiv NativeModel 𝓘(ℝ,ℝ) phi (attachedEuler P c x)
          (U (attachedEuler P c x))) • V (attachedEuler P c x) := by
  rw [localNativeCovariant_center P c x hx hθ,localNativeCovariant_center P c x hx hθ]
  exact localCovariant_scale_second P c x hx hθ phi U V hphi hV

end SixBirdsQGGR.Continuum.C2KerrNativeLocalConnection
end
